import TcpEngineRefines.Send.BoardKeep
import TcpEngineRefines.Lift

/-! # The SACK blocks of an arriving ACK (RFC 2018, RFC 5681 section 3.2)

`ack_advance` first reads the SACK blocks of the arrival (`sack_blocks`):
each block lifted about SND.UNA, kept when it lies inside the flight
`[SND.UNA, SND.NXT)` and is not empty (`TcpSpec.peerSackBlocks`), and
whether one of them is new SACK information (`TcpSpec.newSackInfo` over
`currentBoard`). The engine tests a block against its scoreboard bitmap
(`Scoreboard::covers`, every position marked); the spec asks whether one
current range contains it. The two agree because the spec's ranges are
separated (`Scoreboard.Sep`, kept by every step: `ReceiveReach.run_sack`):
then a block whose every position is covered lies inside one range
(`one_range_of_covered`, Astra 23:07 hint 3). For ranges that are not
separated they can differ (Astra 19:07 must-fix 5), so `Sep` is a premise.

- `peerSackBlocks_segment`: the spec's blocks of a decoded segment, read
  from its one SACK option.
- `contained_iff_covered`: for separated ranges, a nonempty block lies in
  one range exactly when each of its positions is covered.
- `sack_blocks_loop_spec`, `sack_blocks_spec`: the translated reading is
  the spec's blocks and its new-information test, and the scoreboard is
  unchanged.

`lift_seq` is exact for a base in `[2^32, 2^63)`. The upper bound is
`Within`'s; the lower one is decision 1's invariant (`holdsSequence` gives
`2^32 ≤ SND.UNA`), a premise here until it is in `Ready`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## Covered positions and containing ranges -/

/-- Separated ranges that cover every position of a nonempty `[lo, hi)`
hold it in one range: a range that stopped short would leave its right
end, which no later range reaches, uncovered. -/
theorem one_range_of_covered {lo hi : Int} (ne : lo < hi) :
    ∀ (l : List (Int × Int)), TcpSpec.Scoreboard.Sep l →
      (∀ p, lo ≤ p → p < hi → covered l p) → ∃ b ∈ l, b.1 ≤ lo ∧ hi ≤ b.2 := by
  intro l
  induction l with
  | nil =>
    intro _ allp
    obtain ⟨b, hb, _⟩ := allp lo (le_refl _) ne
    cases hb
  | cons r rs ih =>
    intro sep allp
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp sep.2
    by_cases past : r.2 ≤ lo
    · have tailSep : TcpSpec.Scoreboard.Sep rs :=
        ⟨fun b hb => sep.1 b (List.mem_cons_of_mem _ hb), rest⟩
      have tailAll : ∀ p, lo ≤ p → p < hi → covered rs p := by
        intro p hp hq
        obtain ⟨b, hb, h₁, h₂⟩ := allp p hp hq
        rcases List.mem_cons.mp hb with eq | tail
        · subst eq; omega
        · exact ⟨b, tail, h₁, h₂⟩
      obtain ⟨b, hb, h₁, h₂⟩ := ih tailSep tailAll
      exact ⟨b, List.mem_cons_of_mem _ hb, h₁, h₂⟩
    · have left : r.1 ≤ lo := by
        obtain ⟨b, hb, h₁, h₂⟩ := allp lo (le_refl _) ne
        rcases List.mem_cons.mp hb with eq | tail
        · subst eq; exact h₁
        · have gap := before b tail; omega
      refine ⟨r, List.mem_cons_self, left, ?_⟩
      by_contra cut
      obtain ⟨b, hb, h₁, h₂⟩ := allp r.2 (by omega) (by omega)
      rcases List.mem_cons.mp hb with eq | tail
      · subst eq; omega
      · have gap := before b tail; omega

/-- For separated ranges, a nonempty block lies inside one of them exactly
when each of its positions is covered. -/
theorem contained_iff_covered (rs : List (Int × Int)) (lo hi : Int)
    (sep : TcpSpec.Scoreboard.Sep rs) (pos : lo < hi) :
    rs.any (fun old => decide (old.1 ≤ lo ∧ hi ≤ old.2)) = true ↔
      ∀ p, lo ≤ p → p < hi → covered rs p := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩ p hl hh
    simp only [decide_eq_true_eq] at h
    exact ⟨b, hb, by omega, by omega⟩
  · intro all
    obtain ⟨b, hb, h₁, h₂⟩ := one_range_of_covered pos rs sep all
    exact ⟨b, hb, by simp only [decide_eq_true_eq]; exact ⟨h₁, h₂⟩⟩

/-! ## The spec's blocks of a decoded segment -/

/-- The lifted, in-flight test `peerSackBlocks` applies to one block. -/
def liftBlock (una : Int) (b : types.SackBlock) : Int × Int :=
  (TcpSpec.liftSeq una (seq b.left), TcpSpec.liftSeq una (seq b.right))

/-- Whether a lifted block lies in the flight and is not empty. -/
def inFlight (una next : Int) (b : Int × Int) : Bool :=
  decide (una ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ next)

theorem liftBlock_eq (una : Int) :
    liftBlock una = fun b => (TcpSpec.liftSeq una (seq b.left), TcpSpec.liftSeq una (seq b.right)) :=
  rfl

theorem inFlight_eq (una next : Int) :
    inFlight una next = fun b => decide (una ≤ b.1) && (decide (b.1 < b.2) && decide (b.2 ≤ next)) := by
  funext b; simp [inFlight]

/-- RFC 2018 section 3: a decoded segment has one SACK option, holding
its first `sack_len` blocks (at most four); `peerSackBlocks` reads it. -/
theorem peerSackBlocks_segment (view : B → Slice U8) (t : TcpSpec.Tcb) (p : types.Segment B) :
    TcpSpec.peerSackBlocks t (segment view p) =
      if t.sackEnabled then
        ((p.options.sack.val.take p.options.sack_len.val).map (liftBlock t.sndUna)).filter
          (inFlight t.sndUna t.sndNext)
      else [] := by
  unfold TcpSpec.peerSackBlocks
  cases t.sackEnabled
  · rfl
  · simp only [↓reduceIte, segment, options]
    cases p.options.mss <;> cases p.options.window_scale <;> cases p.options.timestamps <;>
      cases p.options.sack_permitted <;> by_cases h : p.options.sack_len.val = 0 <;>
      simp [h, List.flatMap, liftBlock_eq, inFlight_eq, sackBlock, Function.comp_def]

/-- The SACK option of a decoded segment (`TcpSpec.sackOption`). -/
theorem sackOption_segment (view : B → Slice U8) (p : types.Segment B) :
    TcpSpec.sackOption (segment view p) = decide (p.options.sack_len.val ≠ 0) := by
  unfold TcpSpec.sackOption
  simp only [segment, options]
  cases p.options.mss <;> cases p.options.window_scale <;> cases p.options.timestamps <;>
    cases p.options.sack_permitted <;> by_cases h : p.options.sack_len.val = 0 <;>
    simp [h]

/-! ## The bitmap test against the spec's -/

/-- RFC 6675 section 3: `covers` of a block in flight answers whether one
current range contains it, for separated ranges; the scoreboard is
unchanged. -/
theorem covers_block {Wd : Usize} (sb : send.Scoreboard Wd) {t : TcpSpec.Tcb}
    (bv : BoardView sb t) (hW : 0 < Wd.val)
    (sep : TcpSpec.Scoreboard.Sep (TcpSpec.currentBoard t)) (l r : U64)
    (hl : t.sndUna ≤ l.val) (hlr : l.val < r.val) (hr : (r.val : Int) ≤ t.sndNext) :
    ∃ c, send.Scoreboard.covers sb l r = ok (c, sb) ∧
      c = (TcpSpec.currentBoard t).any (fun old => decide (old.1 ≤ l.val ∧ (r.val : Int) ≤ old.2)) := by
  obtain ⟨c, h, hiff⟩ := covers_spec sb (boardOk_of_view bv hW) l r
  refine ⟨c, h, Bool.eq_iff_iff.mpr ?_⟩
  rw [hiff, contained_iff_covered _ _ _ sep (by omega)]
  constructor
  · intro all p p1 p2
    have h0 : 0 ≤ p := by have := bv.una; omega
    have e : p = (p.toNat : Int) := by omega
    rw [e]
    have m := bv.marked p.toNat (by omega) (by omega)
    unfold boardBit at m
    exact m.mp (all p.toNat (by omega) (by omega))
  · intro all p p1 p2
    have m := bv.marked p (by omega) (by omega)
    unfold boardBit at m
    exact m.mpr (all p (by omega) (by omega))

/-! ## The reading loop -/

/-- An engine block pair as positions. -/
def blockVal (x : U64 × U64) : Int × Int := ((x.1.val : Int), (x.2.val : Int))

/-- The spec's blocks among the first `n` of the option's array. -/
def accBlocks (una next : Int) (a : Array types.SackBlock 4#usize) (n : Nat) : List (Int × Int) :=
  ((a.val.take n).map (liftBlock una)).filter (inFlight una next)

theorem accBlocks_succ (una next : Int) (a : Array types.SackBlock 4#usize) (n : Nat)
    (hl : n < a.val.length) :
    accBlocks una next a (n + 1) = accBlocks una next a n ++
      (if inFlight una next (liftBlock una a.val[n]) then [liftBlock una a.val[n]] else []) := by
  unfold accBlocks
  rw [List.take_add_one, List.getElem?_eq_getElem hl, List.map_append, List.filter_append]
  simp only [Option.toList_some, List.map_cons, List.map_nil]
  cases h : inFlight una next (liftBlock una a.val[n]) <;> simp [h]

theorem accBlocks_past (una next : Int) (a : Array types.SackBlock 4#usize) (n : Nat)
    (hn : 4 ≤ n) : accBlocks una next a (n + 1) = accBlocks una next a n := by
  have hl : a.val.length = 4 := by simp
  unfold accBlocks
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- RFC 5681 section 3.2: one more block is new information exactly when no
current range contains it. -/
theorem newSackInfo_snoc (board l : List (Int × Int)) (b : Int × Int) :
    TcpSpec.newSackInfo board (l ++ [b]) =
      (TcpSpec.newSackInfo board l || !board.any (fun old => decide (old.1 ≤ b.1 ∧ b.2 ≤ old.2))) := by
  unfold TcpSpec.newSackInfo
  simp [List.any_append]

theorem take_set_end (l : List (U64 × U64)) (k : Nat) (hk : k < l.length) (x : U64 × U64) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.getElem?_set_self hk, List.take_set_of_le (le_refl k)]
  rfl

theorem cast_sack_len (x : U8) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have : x.val < 2 ^ 8 := by scalar_tac
  have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  exact Nat.mod_eq_of_lt (by omega)

/-- The loop of `sack_blocks`: from option block `i` on, the lifted blocks
in flight are appended to `blocks` and `fresh` turns true at a block no
current range contains; the scoreboard is unchanged. -/
theorem sack_blocks_loop_spec {Wd : Usize} (sb : send.Scoreboard Wd) {t : TcpSpec.Tcb}
    (bv : BoardView sb t) (hW : 0 < Wd.val)
    (sep : TcpSpec.Scoreboard.Sep (TcpSpec.currentBoard t))
    (p : types.Segment B) (una next : U64) (hu : (una.val : Int) = t.sndUna)
    (hn : (next.val : Int) = t.sndNext) (low : 2 ^ 32 ≤ una.val) (high : una.val < 2 ^ 63) :
    ∀ (d : Nat) (i count : Usize) (blocks : Array (U64 × U64) 4#usize) (fresh : Bool),
      p.options.sack_len.val - i.val = d → i.val ≤ p.options.sack_len.val →
      count.val ≤ min i.val 4 →
      (blocks.val.take count.val).map blockVal =
        accBlocks t.sndUna t.sndNext p.options.sack i.val →
      fresh = TcpSpec.newSackInfo (TcpSpec.currentBoard t)
        (accBlocks t.sndUna t.sndNext p.options.sack i.val) →
      ∃ blocks' count' fresh', rules.TcpConnection.sack_blocks_loop sb p una next blocks count fresh i =
          ok (sb, blocks', count', fresh') ∧ count'.val ≤ 4 ∧
        (blocks'.val.take count'.val).map blockVal =
          accBlocks t.sndUna t.sndNext p.options.sack p.options.sack_len.val ∧
        fresh' = TcpSpec.newSackInfo (TcpSpec.currentBoard t)
          (accBlocks t.sndUna t.sndNext p.options.sack p.options.sack_len.val) := by
  have hcast := cast_sack_len p.options.sack_len
  intro d
  induction d with
  | zero =>
    intro i count blocks fresh hd hle hc hb hf
    have e : i.val = p.options.sack_len.val := by omega
    refine ⟨blocks, count, fresh, ?_, by omega, by rw [hb, e], by rw [hf, e]⟩
    unfold rules.TcpConnection.sack_blocks_loop
    have stop : ¬ i < UScalar.cast .Usize p.options.sack_len := by
      intro c; have : i.val < (UScalar.cast .Usize p.options.sack_len).val := c; omega
    simp only [lift, bind_ok, stop, ↓reduceIte]
  | succ d ih =>
    intro i count blocks fresh hd hle hc hb hf
    have hi : i.val < p.options.sack_len.val := by omega
    have go : i < UScalar.cast .Usize p.options.sack_len := by
      show i.val < (UScalar.cast .Usize p.options.sack_len).val; omega
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have i1v : i1.val = i.val + 1 := by rw [hi1v]; rfl
    by_cases h4 : i < 4#usize
    · have h4' : i.val < 4 := h4
      obtain ⟨b, hbx, hbv⟩ := TableProofs.ok_of_spec
        (Array.index_usize_spec p.options.sack i (by simp; omega))
      obtain ⟨left, hlx, hlv⟩ := TableProofs.ok_of_spec (lift_seq_spec una b.left low high)
      obtain ⟨right, hrx, hrv⟩ := TableProofs.ok_of_spec (lift_seq_spec una b.right low high)
      have hbe : liftBlock t.sndUna (p.options.sack.val[i.val]'(by simp; omega)) =
          blockVal (left, right) := by
        rw [← hbv]; unfold liftBlock blockVal; rw [← hu]; simp only [hlv, hrv]
      have acc := accBlocks_succ t.sndUna t.sndNext p.options.sack i.val (by simp; omega)
      rw [hbe] at acc
      by_cases fl : ((una ≤ left) && (left < right)) && (right ≤ next)
      · have fl' : una.val ≤ left.val ∧ left.val < right.val ∧ right.val ≤ next.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at fl
          exact ⟨fl.1.1, fl.1.2, fl.2⟩
        have inf : inFlight t.sndUna t.sndNext (blockVal (left, right)) = true := by
          unfold inFlight blockVal; simp only [decide_eq_true_eq]; omega
        rw [inf] at acc
        simp only [↓reduceIte] at acc
        obtain ⟨c, hcx, hcv⟩ := covers_block sb bv hW sep left right (by omega) fl'.2.1
          (by omega)
        have hlt : count.val < blocks.val.length := by simp; omega
        obtain ⟨a, hax, hav⟩ := TableProofs.ok_of_spec
          (Array.update_spec blocks count (left, right) (by simp; omega))
        obtain ⟨c1, hc1, hc1v⟩ := TableProofs.ok_of_spec
          (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
        have c1v : c1.val = count.val + 1 := by rw [hc1v]; rfl
        obtain ⟨b', c', f', run, hc', hb', hf'⟩ := ih i1 c1 a (fresh || !c) (by omega) (by omega)
          (by omega)
          (by
            rw [i1v, acc, ← hb, c1v, hav, Array.set_val_eq, take_set_end _ _ hlt, List.map_append]
            rfl)
          (by
            rw [i1v, acc, newSackInfo_snoc, ← hf, hcv]
            rfl)
        refine ⟨b', c', f', ?_, hc', hb', hf'⟩
        unfold rules.TcpConnection.sack_blocks_loop
        simp only [lift, bind_ok, go, h4, ↓reduceIte, hbx, hlx, hrx, fl, hcx, hax, hc1, hi1]
        cases c <;> simpa using run
      · have inf : inFlight t.sndUna t.sndNext (blockVal (left, right)) = false := by
          unfold inFlight blockVal
          rw [decide_eq_false_iff_not]
          rintro ⟨a1, a2, a3⟩
          simp only at a1 a2 a3
          apply fl
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨(show una.val ≤ left.val by omega), (show left.val < right.val by omega)⟩,
            (show right.val ≤ next.val by omega)⟩
        rw [inf] at acc
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at acc
        obtain ⟨b', c', f', run, hc', hb', hf'⟩ := ih i1 count blocks fresh (by omega) (by omega)
          (by omega) (by rw [i1v, acc]; exact hb) (by rw [i1v, acc]; exact hf)
        refine ⟨b', c', f', ?_, hc', hb', hf'⟩
        unfold rules.TcpConnection.sack_blocks_loop
        simp only [lift, bind_ok, go, h4, ↓reduceIte, hbx, hlx, hrx, fl, Bool.false_eq_true, hi1]
        exact run
    · have h4' : 4 ≤ i.val := by
        have : ¬ i.val < 4 := h4
        omega
      have acc := accBlocks_past t.sndUna t.sndNext p.options.sack i.val h4'
      obtain ⟨b', c', f', run, hc', hb', hf'⟩ := ih i1 count blocks fresh (by omega) (by omega)
        (by omega) (by rw [i1v, acc]; exact hb) (by rw [i1v, acc]; exact hf)
      refine ⟨b', c', f', ?_, hc', hb', hf'⟩
      unfold rules.TcpConnection.sack_blocks_loop
      simp only [lift, bind_ok, go, h4, ↓reduceIte, hi1]
      exact run

/-- RFC 2018 sections 3 and 4 and RFC 5681 section 3.2: `sack_blocks` reads
the spec's blocks of the arrival (`peerSackBlocks`) and whether one is new
SACK information (`newSackInfo` over `currentBoard`); the engine is
unchanged. -/
theorem sack_blocks_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (bv : BoardView s.peer t) (hW : 0 < SACK_WORDS.val)
    (sep : TcpSpec.Scoreboard.Sep t.peerSacks) (low : 2 ^ 32 ≤ t.sndUna)
    (high : t.sndUna < 2 ^ 63) (p : types.Segment B) :
    ∃ blocks count fresh, rules.TcpConnection.sack_blocks W.asRef W.asMut W.clone W.services s p
        s.tcb.snd_una s.tcb.snd_next = ok ((blocks, count, fresh), s) ∧ count.val ≤ 4 ∧
      (blocks.val.take count.val).map blockVal = TcpSpec.peerSackBlocks t (segment W.view p) ∧
      fresh = TcpSpec.newSackInfo (TcpSpec.currentBoard t)
        (TcpSpec.peerSackBlocks t (segment W.view p)) := by
  have hu : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have hn : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  rw [peerSackBlocks_segment, ← r.sackEnabled]
  unfold rules.TcpConnection.sack_blocks
  cases he : s.tcb.sack_enabled
  · refine ⟨Array.repeat 4#usize (0#u64, 0#u64), 0#usize, false, ?_, by simp, by simp,
      by simp [TcpSpec.newSackInfo]⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨b', c', f', run, hc', hb', hf'⟩ :=
      sack_blocks_loop_spec s.peer bv hW (TcpSpec.Scoreboard.Sep.filter _ sep) p
        s.tcb.snd_una s.tcb.snd_next hu hn (by omega) (by omega) (p.options.sack_len.val - 0) 0#usize 0#usize
        (Array.repeat 4#usize (0#u64, 0#u64)) false (by simp) (by simp) (by simp)
        (by simp [accBlocks]) (by simp [accBlocks, TcpSpec.newSackInfo])
    refine ⟨b', c', f', ?_, hc', ?_, ?_⟩
    · simp only [↓reduceIte, run, bind_ok]; rfl
    · simp only [↓reduceIte]; exact hb'
    · simp only [↓reduceIte]; exact hf'

#print axioms one_range_of_covered
#print axioms covers_block
#print axioms sack_blocks_loop_spec
#print axioms sack_blocks_spec

end TcpEngineRefines
