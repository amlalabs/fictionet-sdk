import IpRustPacket4
import IpRustFreeSlot
import IpRustSlotOf
import IpGood
import IpRustCharge
import IpRustDueReports
import IpRustKeep

/-! # `fragment4`: the arms other than `finish`

`reassembly::Ip::fragment4` takes one IPv4 fragment that `packet4` has
checked (well formed, addressed, options clean, More Fragments or an offset;
`packet4_refines_of`'s `frag`). Each theorem here is one way the Rust goes,
named by the `IpSpec.Receive4` case it makes, and stated with that case's
premises on the spec side, in the order the Rust tests them:

* `fragment4_irregularShape`: unaligned, or too long with the smallest header
  (`Receive4.irregularDrop`, the first two disjuncts of `Irregular4`);
* `fragment4_full`: a new datagram and no free reassembly slot
  (`Receive4.full`, RFC 1122 3.2.2.3);
* `fragment4_irregularEnd`: an end that disagrees with the held one
  (`Receive4.irregularDrop`, the `EndFits` disjunct);
* `fragment4_ecnConflict`: CE with Not-ECT (`Receive4.ecnConflict`, RFC 3168
  5.3);
* `fragment4_finishOversize`: complete, but too large with the offset-zero
  header (`Receive4.finishOversize`);
* `fragment4_keep`: not complete (`Receive4.keep`, or `Admitted.congested`
  when the engine has no room for it).

The premises partition the inputs with `finish` (`IpRustFinish4.lean`), so
`fragment4_refines` is a case split. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Fragment4

variable {B : Type} (bytes : B → List U8)

/-! ## `scan`: one pass along a reassembly's fragments

`scan` walks the chain of held fragments `fs` (in chain order) with the new
fragment `[start, finish)` of codepoint `code`, and returns how far the data
reaches from octet 0 with the new one counted where it goes (before the first
held fragment starting after it), where the held fragments end, the
codepoints seen, the codepoint of the fragment that came first, and the row
the new one goes after. -/

/-- Where a held fragment's data ends. -/
def pieceEnd (f : engine.Fragment B) : Nat := f.start.val + (held bytes f.data).length

/-- How far from octet 0 the ranges, taken in order, reach without a gap:
`reassembly::reach_over` folded along them. -/
def reachOf (ranges : List (Nat × Nat)) : Nat :=
  ranges.foldl (fun r x => if x.1 ≤ r ∧ r < x.2 then x.2 else r) 0

/-- The held fragments that start at or before `start`: the new fragment goes
after them. -/
def before (start : Nat) (fs : List (engine.Fragment B)) : List (engine.Fragment B) :=
  fs.takeWhile (fun f => decide (f.start.val ≤ start))

/-- The ranges in the order `scan` counts them: the held fragments, with the
new one `[start, finish)` placed before the first that starts after it. -/
def scanRanges (fs : List (engine.Fragment B)) (start finish : Nat) : List (Nat × Nat) :=
  (before start fs).map (fun f => (f.start.val, pieceEnd bytes f)) ++
    (start, finish) :: (fs.dropWhile (fun f => decide (f.start.val ≤ start))).map
      (fun f => (f.start.val, pieceEnd bytes f))

private theorem scan_code (c : U8) : (c &&& 3#u8).val = c.val % 4 := by
  rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem scan_bit (c : U8) (hc : c.val < 4) :
    ∃ b, 1#u8 <<< c = ok b ∧ b.val = 2 ^ c.val := by
  obtain ⟨b, hb, hv, _⟩ := ok_of_spec (U8.ShiftLeft_spec 1#u8 c (by omega))
  refine ⟨b, hb, ?_⟩
  rw [hv]
  simp only [show (1#u8).val = 1 from rfl, Nat.shiftLeft_eq, one_mul]
  rw [show U8.size = 2 ^ 8 by scalar_tac]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt
    (Nat.pow_le_pow_right (by omega) (show c.val ≤ 3 by omega)) (by decide))

private theorem scan_reach (r a b : U64) :
    reassembly.reach_over r a b = ok (if a.val ≤ r.val ∧ r.val < b.val then b else r) := by
  simp only [reassembly.reach_over, UScalar.le_equiv, UScalar.lt_equiv]
  split_ifs <;> simp_all

private theorem scan_piece (inst : core.convert.AsRef B (Slice U8))
    (f : engine.Fragment B) (hin : FragmentIn bytes f)
    (hs : pieceEnd bytes f < 2 ^ 64) :
    ∃ p, reassembly.piece_of inst f = ok p ∧ p.present = true ∧
      p.start.val = f.start.val ∧ p.end.val = pieceEnd bytes f ∧
      p.ecn.val = f.ecn.val % 4 ∧ p.arrival = f.arrival := by
  obtain ⟨n, hn, hv⟩ := held_len bytes inst f.data hin
  have cast : (UScalar.cast .U64 f.start).val = f.start.val := by
    rw [U32.cast_U64_val_eq]
  obtain ⟨e, he, hev⟩ := ok_of_spec
    (U64.add_spec (x := UScalar.cast .U64 f.start) (y := n) (by
      rw [cast, hv]
      have := hs
      unfold pieceEnd at this
      scalar_tac))
  refine ⟨⟨true, UScalar.cast .U64 f.start, e, f.ecn &&& 3#u8, f.arrival⟩,
    by simp only [reassembly.piece_of, hn, lift, bind_ok, he], rfl, cast,
    ?_, scan_code _, rfl⟩
  simpa only [pieceEnd, cast, hv] using hev

private theorem scan_step (s : reassembly.Scan) (p : reassembly.Piece)
    (present : p.present = true) (code : p.ecn.val < 4)
    (row : Usize) (start finish : U64) :
    ∃ t, reassembly.step s p row start finish = ok t ∧
      t.reach.val =
        (let r := if s.placed = false ∧ start.val < p.start.val then
          (if start.val ≤ s.reach.val ∧ s.reach.val < finish.val then finish.val else s.reach.val)
          else s.reach.val
        if p.start.val ≤ r ∧ r < p.end.val then p.end.val else r) ∧
      t.held_end.val = max s.held_end.val p.end.val ∧
      t.seen.val = s.seen.val ||| 2 ^ p.ecn.val ∧
      t.first_code.val = (if p.arrival.val = 0 then p.ecn.val else s.first_code.val) ∧
      t.placed = (s.placed || decide (start.val < p.start.val)) ∧
      t.after = (if s.placed || decide (start.val < p.start.val) then s.after else row) := by
  obtain ⟨b, hb, hv⟩ := scan_bit p.ecn code
  have arrival : (p.arrival = 0#u32) ↔ p.arrival.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply UScalar.eq_of_val_eq; exact h
  have val (c : Prop) [Decidable c] (a b : U64) :
      (if c then a else b).val = if c then a.val else b.val := by
    split_ifs <;> rfl
  simp only [reassembly.step, present, ↓reduceIte, reassembly.place, scan_reach,
    UScalar.lt_equiv, arrival]
  cases hp : s.placed <;> by_cases hs : start.val < p.start.val <;>
    by_cases ha : p.arrival.val = 0 <;> by_cases hm : s.held_end.val < p.end.val <;>
    simp [hp, hs, ha, hm, hb, hv, lift, val] <;> omega

private theorem scan_walk {F : Usize} (inst : core.convert.AsRef B (Slice U8))
    (links : types.Links (engine.Fragment B) F) (count : Usize) (start finish : U64)
    (gs : List (engine.Fragment B)) (s : reassembly.Scan) (row k : Usize)
    (remaining : k.val + gs.length = count.val)
    (items : ∀ j (hj : j < gs.length),
      links.items.val[((nextOf links)^[j] row.val)]? = some (some gs[j]))
    (inside : ∀ f ∈ gs, FragmentIn bytes f)
    (small : ∀ f ∈ gs, pieceEnd bytes f < 2 ^ 64) :
    ∃ t, (do
        let t ← reassembly.scan_loop inst links count start finish s row k
        if t.placed then ok t else reassembly.place t start finish) = ok t ∧
      t.reach.val =
        (if s.placed then gs.map (fun f => (f.start.val, pieceEnd bytes f))
          else scanRanges bytes gs start.val finish.val).foldl
          (fun r x => if x.1 ≤ r ∧ r < x.2 then x.2 else r) s.reach.val ∧
      t.held_end.val = (gs.map (pieceEnd bytes)).foldl max s.held_end.val ∧
      t.seen.val = (gs.map (fun f => 2 ^ (f.ecn.val % 4))).foldl (· ||| ·) s.seen.val ∧
      t.first_code.val =
        gs.foldl (fun c f => if f.arrival.val = 0 then f.ecn.val % 4 else c) s.first_code.val ∧
      (s.placed = true → t.after = s.after) ∧
      (s.placed = false → (before start.val gs).length = 0 → t.after = s.after) ∧
      (s.placed = false → 0 < (before start.val gs).length →
        (nextOf links)^[(before start.val gs).length - 1] row.val = t.after.val) := by
  let run := fun s row k => do
    let t ← reassembly.scan_loop inst links count start finish s row k
    if t.placed then ok t else reassembly.place t start finish
  change ∃ t, run s row k = ok t ∧ _
  have step (s : reassembly.Scan) (row k : Usize) : run s row k = (do
      if k < count then
        let p ← reassembly.piece_at inst links row
        let s' ← reassembly.step s p row start finish
        let row' ← types.Links.impl.next links row
        let k' ← k + 1#usize
        run s' row' k'
      else if s.placed then ok s else reassembly.place s start finish) := by
    dsimp only [run]
    rw [reassembly.scan_loop]
    split <;> simp only [bind_tc_eq, Std.bind_assoc, bind_ok]
  induction gs generalizing s row k with
  | nil =>
    have stop : ¬ k < count := by
      rw [UScalar.lt_equiv]
      simp only [List.length_nil, Nat.add_zero] at remaining
      omega
    rw [step]
    simp only [stop, ↓reduceIte]
    cases hp : s.placed with
    | true =>
      refine ⟨s, rfl, ?_⟩
      simp [before]
    | false =>
      refine ⟨{ s with reach := if start.val ≤ s.reach.val ∧ s.reach.val < finish.val
          then finish else s.reach, placed := true }, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, reassembly.place, scan_reach, bind_ok]
      · simp only [Bool.false_eq_true, ↓reduceIte, scanRanges, before,
          List.takeWhile_nil, List.dropWhile_nil, List.map_nil, List.nil_append,
          List.foldl_cons, List.foldl_nil, List.length_nil]
        split_ifs <;> simp_all
  | cons f gs ih =>
    have more : k < count := by
      rw [UScalar.lt_equiv]
      simp only [List.length_cons] at remaining
      omega
    have item : links.items.val[row.val]? = some (some f) := by
      have h := items 0 (by simp)
      change links.items.val[row.val]? = some (some f) at h
      exact h
    have rowBound : row.val < F.val := by
      have h := (List.getElem?_eq_some_iff.mp item).1
      have := links.items.property
      omega
    obtain ⟨p, hp, pp, ps, pe, pc, pa⟩ := scan_piece bytes inst f
      (inside f (by simp)) (small f (by simp))
    have piece : reassembly.piece_at inst links row = ok p := by
      simp only [reassembly.piece_at, links_get_some links row rowBound f item, bind_ok, hp]
    obtain ⟨s', hs, sr, se, sb, sc, sp, sa⟩ := scan_step s p pp (by rw [pc]; omega)
      row start finish
    simp only [ps, pe, pc, pa] at sr se sb sc sp sa
    obtain ⟨row', hr, rv⟩ := links_next_spec links row rowBound
    obtain ⟨k', hk, kv⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by
      have := count.hBounds
      simp only [List.length_cons] at remaining
      scalar_tac))
    have kval : k'.val = k.val + 1 := by simpa using kv
    obtain ⟨t, ht, tr, te, tb, tc, tp, tz, ta⟩ := ih s' row' k' (by
      simp only [List.length_cons] at remaining
      omega) (by
      intro j hj
      have h := items (j + 1) (by simp; omega)
      simpa only [Function.iterate_succ_apply, ← rv, List.getElem_cons_succ] using h)
      (fun g hg => inside g (by simp [hg])) (fun g hg => small g (by simp [hg]))
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [step]
      simp only [more, ↓reduceIte, piece, hs, hr, hk, bind_ok, ht]
    · rw [tr, sr]
      cases hp : s.placed <;> by_cases le : f.start.val ≤ start.val <;>
        have lt : (start.val < f.start.val) = (¬ f.start.val ≤ start.val) := propext (by omega)
      all_goals simp [hp, sp, lt, le, scanRanges, before, List.foldl_append]
    · simpa only [List.map_cons, List.foldl_cons, se] using te
    · simpa only [List.map_cons, List.foldl_cons, sb] using tb
    · simpa only [List.foldl_cons, sc] using tc
    · intro h
      have h' : s'.placed = true := by simp [sp, h]
      rw [tp h', sa]
      simp [h]
    · intro h zero
      have gt : start.val < f.start.val := by
        by_contra no
        have le : f.start.val ≤ start.val := by omega
        simp [before, le] at zero
      have h' : s'.placed = true := by simp [sp, h, gt]
      rw [tp h', sa]
      simp [gt]
    · intro h positive
      have le : f.start.val ≤ start.val := by
        by_contra no
        simp [before, no] at positive
      have h' : s'.placed = false := by simp [sp, h, Nat.not_lt.mpr le]
      have after : s'.after = row := by simp [sa, h, Nat.not_lt.mpr le]
      by_cases zero : (before start.val gs).length = 0
      · rw [tz h' zero, after]
        change (List.takeWhile (fun f => decide (f.start.val ≤ start.val)) gs).length = 0 at zero
        simp [before, le, zero]
      · have positive' : 0 < (before start.val gs).length := by omega
        rw [← ta h' positive']
        simp only [before, List.takeWhile_cons, decide_eq_true_eq, le, ↓reduceIte,
          List.length_cons, Nat.add_sub_cancel]
        rw [rv, ← Function.iterate_succ_apply]
        have len : (List.takeWhile (fun f => decide (f.start.val ≤ start.val)) gs).length =
            (before start.val gs).length := rfl
        rw [len]
        congr 2
        omega

/-- `scan` along chain `chain` of `links`, holding `fs`, every one inside its
buffer and ending below `2 ^ 64`: it returns the reach of `scanRanges`, the
furthest held end, one bit per codepoint seen (the new one's and each held
one's, two bits each), the codepoint of the held fragment numbered 0 (else
the new one's), and the row of the last held fragment starting at or before
`start` (`END` when none does). -/
theorem scan_spec {F : Usize} (inst : core.convert.AsRef B (Slice U8))
    (links : types.Links (engine.Fragment B) F) (chain : types.Chain)
    (fs : List (engine.Fragment B)) (hold : ChainHolds links chain fs)
    (inside : ∀ f ∈ fs, FragmentIn bytes f) (small : ∀ f ∈ fs, pieceEnd bytes f < 2 ^ 64)
    (start finish : U64) (code : U8) :
    ∃ sc, reassembly.scan inst links chain start finish code = ok sc ∧
      sc.reach.val = reachOf (scanRanges bytes fs start.val finish.val) ∧
      sc.held_end.val = (fs.map (pieceEnd bytes)).foldl max 0 ∧
      sc.seen.val = (fs.map (fun f => 2 ^ (f.ecn.val % 4))).foldl (· ||| ·) (2 ^ (code.val % 4)) ∧
      sc.first_code.val =
        fs.foldl (fun c f => if f.arrival.val = 0 then f.ecn.val % 4 else c) (code.val % 4) ∧
      ((before start.val fs).length = 0 → sc.after = types.END) ∧
      (0 < (before start.val fs).length →
        (rowsOf links chain)[(before start.val fs).length - 1]? = some sc.after.val) := by
  obtain ⟨b, hb, bv⟩ := scan_bit (code &&& 3#u8) (by rw [scan_code]; omega)
  let s : reassembly.Scan := ⟨0#u64, 0#u64, b, code &&& 3#u8, types.END, false⟩
  obtain ⟨t, ht, tr, te, tb, tc, _, tz, ta⟩ := scan_walk bytes inst links chain.len
    start finish fs s chain.head 0#usize (by simpa using hold.length.symm) (by
      intro j hj
      obtain ⟨r, hr, item⟩ := hold.items j hj
      have atRow : (rowsOf links chain)[j]? =
          some ((nextOf links)^[j] chain.head.val) := by
        simp only [rowsOf, chainRows_get, hold.length, hj, ↓reduceIte]
      have eq : r = (nextOf links)^[j] chain.head.val := Option.some.inj (hr.symm.trans atRow)
      simpa only [eq] using item) inside small
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [reassembly.scan, lift, bind_ok, hb, s] using ht
  · simpa [s, reachOf] using tr
  · simpa [s] using te
  · simpa only [s, bv, scan_code] using tb
  · simpa only [s, scan_code] using tc
  · exact tz rfl
  · intro positive
    have bound : (before start.val fs).length - 1 < chain.len.val := by
      have h : (before start.val fs).length ≤ fs.length :=
        (List.takeWhile_sublist (fun f : engine.Fragment B => decide (f.start.val ≤ start.val))).length_le
      rw [hold.length]
      omega
    simp only [rowsOf, chainRows_get, bound, ↓reduceIte, ta rfl positive]


/-! ## The reach, the ends and the codepoints, as lists -/

/-- `reachOf` from a running reach `r`. -/
def reachFrom (r : Nat) (ranges : List (Nat × Nat)) : Nat :=
  ranges.foldl (fun r x => if x.1 ≤ r ∧ r < x.2 then x.2 else r) r

theorem reachOf_eq (ranges : List (Nat × Nat)) : reachOf ranges = reachFrom 0 ranges := rfl

theorem reachFrom_cons (r : Nat) (x : Nat × Nat) (xs : List (Nat × Nat)) :
    reachFrom r (x :: xs) = reachFrom (if x.1 ≤ r ∧ r < x.2 then x.2 else r) xs := rfl

/-- The reach never goes back. -/
theorem le_reachFrom (r : Nat) (ranges : List (Nat × Nat)) : r ≤ reachFrom r ranges := by
  induction ranges generalizing r with
  | nil => exact Nat.le_refl r
  | cons x xs ih =>
    rw [reachFrom_cons]
    by_cases h : x.1 ≤ r ∧ r < x.2
    · rw [ite_eq_left h]; exact Nat.le_trans (Nat.le_of_lt h.2) (ih x.2)
    · rw [ite_eq_right h]; exact ih r

/-- Every octet between the running reach and the final one is in a range. -/
theorem reachFrom_covers (r : Nat) (ranges : List (Nat × Nat)) (pos : Nat) (from_ : r ≤ pos)
    (below : pos < reachFrom r ranges) : ∃ x ∈ ranges, x.1 ≤ pos ∧ pos < x.2 := by
  induction ranges generalizing r with
  | nil => exact absurd below (Nat.not_lt.mpr from_)
  | cons x xs ih =>
    rw [reachFrom_cons] at below
    by_cases h : x.1 ≤ r ∧ r < x.2
    · rw [ite_eq_left h] at below
      by_cases inX : pos < x.2
      · exact ⟨x, List.mem_cons_self, Nat.le_trans h.1 from_, inX⟩
      · obtain ⟨y, hy, cover⟩ := ih x.2 (Nat.le_of_not_lt inX) below
        exact ⟨y, List.mem_cons_of_mem _ hy, cover⟩
    · rw [ite_eq_right h] at below
      obtain ⟨y, hy, cover⟩ := ih r from_ below
      exact ⟨y, List.mem_cons_of_mem _ hy, cover⟩

/-- Ranges that all start past the running reach leave it where it is. -/
theorem reachFrom_past (r : Nat) (ranges : List (Nat × Nat)) (past : ∀ y ∈ ranges, r < y.1) :
    reachFrom r ranges = r := by
  induction ranges with
  | nil => rfl
  | cons x xs ih =>
    rw [reachFrom_cons]
    have no : ¬ (x.1 ≤ r ∧ r < x.2) := fun h => Nat.lt_irrefl r
      (Nat.lt_of_lt_of_le (past x List.mem_cons_self) h.1)
    rw [ite_eq_right no]
    exact ih (fun y hy => past y (List.mem_cons_of_mem _ hy))

/-- Along ranges sorted by where they start, no range holds the octet at the
final reach. -/
theorem reachFrom_gap (r : Nat) (ranges : List (Nat × Nat))
    (sorted : ranges.Pairwise (fun a b => a.1 ≤ b.1)) :
    ∀ x ∈ ranges, ¬ (x.1 ≤ reachFrom r ranges ∧ reachFrom r ranges < x.2) := by
  induction ranges generalizing r with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    rw [List.pairwise_cons] at sorted
    intro y hy
    rw [reachFrom_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · by_cases h : y.1 ≤ r ∧ r < y.2
      · rw [ite_eq_left h]
        intro c
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_reachFrom y.2 xs) c.2)
      · rw [ite_eq_right h]
        by_cases low : y.1 ≤ r
        · have : y.2 ≤ r := Nat.le_of_not_lt (fun lt => h ⟨low, lt⟩)
          intro c
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le c.2 (Nat.le_trans this (le_reachFrom r xs)))
        · have past : ∀ z ∈ xs, r < z.1 := fun z hz =>
            Nat.lt_of_lt_of_le (Nat.lt_of_not_le low) (sorted.1 z hz)
          rw [reachFrom_past r xs past]
          intro c
          exact low c.1
    · exact ih _ sorted.2 y hy

/-- RFC 815 3: along ranges sorted by where they start, the reach is past `n`
exactly when every octet below `n` is in some range. -/
theorem reachOf_iff (ranges : List (Nat × Nat)) (sorted : ranges.Pairwise (fun a b => a.1 ≤ b.1))
    (n : Nat) : n ≤ reachOf ranges ↔ ∀ pos, pos < n → ∃ x ∈ ranges, x.1 ≤ pos ∧ pos < x.2 := by
  rw [reachOf_eq]
  constructor
  · intro le pos lt
    exact reachFrom_covers 0 ranges pos (Nat.zero_le _) (Nat.lt_of_lt_of_le lt le)
  · intro all
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨x, hx, cover⟩ := all _ lt
    exact reachFrom_gap 0 ranges sorted x hx cover

/-- The bits of an `|||` fold. -/
theorem testBit_foldl_or (a : Nat) (l : List Nat) (c : Nat) :
    (l.foldl (· ||| ·) a).testBit c = true ↔ a.testBit c = true ∨ ∃ x ∈ l, x.testBit c = true := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨y, hy, h⟩)
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_self, h⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rintro (h | ⟨y, hy, h⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl (.inr h)
        · exact .inr ⟨y, hy, h⟩

theorem foldl_or_lt (a : Nat) (l : List Nat) (k : Nat) (ha : a < 2 ^ k) (hl : ∀ x ∈ l, x < 2 ^ k) :
    l.foldl (· ||| ·) a < 2 ^ k := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih _ (Nat.or_lt_two_pow ha (hl x List.mem_cons_self))
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- `seen & 0b1001 == 0b1001`: Not-ECT (bit 0) and CE (bit 3) both seen. -/
theorem and9 (v : Nat) (small : v < 16) :
    v &&& 9 = 9 ↔ v.testBit 0 = true ∧ v.testBit 3 = true := by
  have : ∀ v, v < 16 → (v &&& 9 = 9 ↔ v.testBit 0 = true ∧ v.testBit 3 = true) := by decide
  exact this v small

/-- The furthest end of a fold of `max`. -/
theorem foldl_max_lt (a : Nat) (l : List Nat) (b : Nat) :
    b < l.foldl max a ↔ b < a ∨ ∃ x ∈ l, b < x := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    have split : b < max a x ↔ b < a ∨ b < x := by
      simp only [Nat.max_def]; split <;> omega
    rw [split]
    constructor
    · rintro ((h | h) | ⟨y, hy, h⟩)
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_self, h⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rintro (h | ⟨y, hy, h⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl (.inr h)
        · exact .inr ⟨y, hy, h⟩


/-- What `packet4` has checked when it hands `packet` to `fragment4` with the
header length `ihl` and Total Length `total` (`packet4_refines_of`'s
`frag`). -/
structure Fragment4Call {Q S F H : Usize} (s : engine.Ip B Q S F H) (packet : B)
    (ihl total : Usize) (link : types.LinkCast) : Prop where
  wf : IpSpec.WellFormed4 (octets (bytes packet))
  addressed : IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link)
  clean : IpSpec.Clean4 (octets (bytes packet))
  fragmented : ¬ (FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧
    FictionetSpec.Ip.v4FragmentOffset (octets (bytes packet)) = 0)
  ihl : ihl.val = FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4
  total : total.val = FictionetSpec.Ip.v4TotalLength (octets (bytes packet))

/-- The reassembly the spec makes of `p` under `m` (`Receive4.keep`,
`ecnConflict`, `finish`, `finishOversize`), with the fragment as it came
(`Shaped4`'s left disjunct; an aligned fragment has no other shape). -/
def accumulated4 (cfg : IpSpec.Config) (m : IpSpec.Machine) (p : List UInt8) (b : IpSpec.LinkCast) :
    IpSpec.Reassembly :=
  IpSpec.accumulate m.now (m.lookup (IpSpec.key4 p)) (IpSpec.piece4 p)
    (IpSpec.zeroIf4 cfg p b (IpSpec.piece4 p))

/-- `fragment4` from `s` runs, takes the fragment, and is a spec step from
`m`. -/
def Fragment4Step {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (packet : B) (ihl total : Usize)
    (link : types.LinkCast) : Prop :=
  ∃ s', reassembly.Ip.fragment4 inst s packet ihl total link = ok (true, s') ∧
    LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s'

/-! ## What `fragment4` reads before its first test -/

/-- The fields `fragment4` reads from the header are the spec's: More
Fragments (`more`), the data's start `8 * offset`, its length
(`payload4`) and end (`piece4`'s `finish`), and the key `key4`; and
`slot_of` finds the row of that key. -/
theorem fragment4_front {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (packet : B) (ihl total : Usize) (link : types.LinkCast)
    (call : Fragment4Call bytes s packet ihl total link) :
    ∃ (sl : Slice U8) (flags : U16) (start : U32) (length : Usize) (finish : U32)
      (src dst : U32) (pr : U8) (idn : U16),
      inst.coreconvertAsRefSelfSliceU8Inst.as_ref packet = ok sl ∧ sl.val = bytes packet ∧
      wire.be16 sl 6#usize = ok flags ∧
      ((flags &&& 8192#u16) != 0#u16) = FictionetSpec.Ip.v4MF (octets (bytes packet)) ∧
      UScalar.cast .U32 (flags &&& 8191#u16) * 8#u32 = ok start ∧
      start.val = (IpSpec.piece4 (octets (bytes packet))).start ∧
      total - ihl = ok length ∧
      length.val = (IpSpec.piece4 (octets (bytes packet))).bytes.length ∧
      start + UScalar.cast .U32 length = ok finish ∧
      finish.val = (IpSpec.piece4 (octets (bytes packet))).finish ∧
      wire.be32 sl 12#usize = ok src ∧ wire.be32 sl 16#usize = ok dst ∧
      Slice.index_usize sl 9#usize = ok pr ∧ wire.be16 sl 4#usize = ok idn ∧
      key (.V4 src dst pr idn) = IpSpec.key4 (octets (bytes packet)) := by
  obtain ⟨len20, -, ihl5, ihlTotal, totalLen, -⟩ := call.wf
  obtain ⟨sl, hsl, hv⟩ := laws.read packet
  have long : 20 ≤ sl.val.length := by rw [← hv, octets_length] at len20; exact len20
  have b6 := IpSpec.Interface.byteAt_lt (octets (bytes packet)) 6
  have b7 := IpSpec.Interface.byteAt_lt (octets (bytes packet)) 7
  have word : FictionetSpec.Ip.be16 (octets (bytes packet)) 6 =
      FictionetSpec.Ip.byteAt (octets (bytes packet)) 6 * 256 +
        FictionetSpec.Ip.byteAt (octets (bytes packet)) 7 := by
    simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ]
  obtain ⟨flags, hf, hfv⟩ := ok_of_spec (be16_val sl 6#usize (by simp))
  rw [hv] at hfv
  simp only [show (6#usize).val = 6 from rfl, Nat.reduceAdd] at hfv
  have flagsLt : flags.val < 65536 := by have := flags.hBounds; simpa using this
  -- More Fragments, bit 13.
  have moreBit : (flags &&& 8192#u16).val = 8192 * (flags.val / 8192 % 2) := by
    rw [UScalar.val_and, show (8192#u16).val = 2 ^ 13 from rfl, Nat.and_two_pow,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (flags.val / 8192) with h | h <;>
      simp only [Nat.reducePow, h] <;> rfl
  have more : ((flags &&& 8192#u16) != 0#u16) = FictionetSpec.Ip.v4MF (octets (bytes packet)) := by
    have iff : (flags &&& 8192#u16) ≠ 0#u16 ↔
        FictionetSpec.Ip.byteAt (octets (bytes packet)) 6 / 32 % 2 = 1 := by
      constructor
      · intro ne
        have : (flags &&& 8192#u16).val ≠ 0 := fun h => ne (UScalar.eq_of_val_eq (by rw [h]; rfl))
        omega
      · intro h eq
        have := congrArg UScalar.val eq
        rw [moreBit] at this
        simp at this
        omega
    simp only [FictionetSpec.Ip.v4MF]
    by_cases h : FictionetSpec.Ip.byteAt (octets (bytes packet)) 6 / 32 % 2 = 1
    · simp [iff.mpr h, h]
    · have : (flags &&& 8192#u16) = 0#u16 := by
        by_contra ne; exact h (iff.mp ne)
      simp [this, h]
  -- The offset, the low 13 bits, in units of 8 octets.
  have low : (flags &&& 8191#u16).val = flags.val % 8192 := by
    rw [UScalar.val_and, show (8191#u16).val = 2 ^ 13 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have c32 : (UScalar.cast .U32 (flags &&& 8191#u16)).val = flags.val % 8192 := by
    rw [U16.cast_U32_val_eq, low]
  obtain ⟨start, hstart, hsv⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U32 (flags &&& 8191#u16)) (y := 8#u32)
      (by rw [c32]; scalar_tac))
  have startV : start.val = (IpSpec.piece4 (octets (bytes packet))).start := by
    simp only [IpSpec.piece4, FictionetSpec.Ip.v4FragmentOffset, word]
    rw [hsv, c32, hfv]; simp; omega
  -- The data's length and end.
  have ihlLe : ihl.val ≤ total.val := by rw [call.ihl, call.total]; exact ihlTotal
  obtain ⟨length, hlen, hlv⟩ := ok_of_spec (Usize.sub_spec (x := total) (y := ihl) ihlLe)
  have lengthV : length.val = (IpSpec.piece4 (octets (bytes packet))).bytes.length := by
    simp only [IpSpec.piece4, IpSpec.payload4, FictionetSpec.Ip.slice, List.length_take,
      List.length_drop]
    rw [hlv.1, call.total, call.ihl]
    omega
  have lenLt : length.val < 65536 := by
    have tl : total.val ≤ 65535 := by
      rw [call.total]
      simp only [FictionetSpec.Ip.v4TotalLength]
      have := IpSpec.Interface.byteAt_lt (octets (bytes packet)) 2
      have := IpSpec.Interface.byteAt_lt (octets (bytes packet)) 3
      simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ]
      omega
    omega
  have cl : (UScalar.cast .U32 length).val = length.val := by
    rw [UScalar.cast_val_eq]; simp; omega
  obtain ⟨finish, hfin, hfinv⟩ := ok_of_spec
    (UScalar.add_spec (x := start) (y := UScalar.cast .U32 length)
      (by rw [cl, hsv, c32]; scalar_tac))
  have finishV : finish.val = (IpSpec.piece4 (octets (bytes packet))).finish := by
    rw [hfinv, cl, startV, lengthV]; rfl
  -- The key.
  obtain ⟨src, dst, hsrc, hdst, es, ed⟩ := addresses4 sl long
  rw [hv] at es ed
  obtain ⟨pr, hpr, hprv⟩ := ok_of_spec
    (Slice.index_usize_spec sl 9#usize (by simp [Slice.length]; omega))
  have prv : pr.val = FictionetSpec.Ip.v4Protocol (octets (bytes packet)) := by
    rw [← hv]
    simp [FictionetSpec.Ip.v4Protocol, FictionetSpec.Ip.byteAt, octets,
      List.getElem?_eq_getElem (show 9 < sl.val.length by omega), hprv, octet_toNat]
  obtain ⟨idn, hidn, hidv⟩ := ok_of_spec (be16_val sl 4#usize (by simp))
  have idv : idn.val = FictionetSpec.Ip.v4Identification (octets (bytes packet)) := by
    rw [hidv, ← hv]
    simp [FictionetSpec.Ip.v4Identification, FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat,
      List.range_succ]
  have hk : key (.V4 src dst pr idn) = IpSpec.key4 (octets (bytes packet)) := by
    simp only [key, IpSpec.key4, es, ed, prv, idv]
  exact ⟨sl, flags, start, length, finish, src, dst, pr, idn, hsl, hv, hf, more, hstart, startV,
    hlen, lengthV, hfin, finishV, hsrc, hdst, hpr, hidn, hk⟩

/-- The reassembly slots the engine will use: the configured count, at most
`S` (`conf`'s `slots`). -/
theorem slot_limit_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) :
    ∃ k, reassembly.Ip.slot_limit inst s = ok k ∧ k.val = (conf s.config Q S F H).slots := by
  unfold reassembly.Ip.slot_limit
  have cv : (UScalar.cast .Usize s.config.slots).val = s.config.slots.val := by
    rw [U32.cast_Usize_val_eq]
  by_cases lt : UScalar.cast .Usize s.config.slots < S
  · have := (UScalar.lt_equiv _ _).mp lt
    have lt' : s.config.slots.val < S.val := by rw [← cv]; exact this
    refine ⟨UScalar.cast .Usize s.config.slots, by simp [lift, lt'], ?_⟩
    simp only [conf, cv]; omega
  · have : ¬ (UScalar.cast .Usize s.config.slots).val < S.val :=
      fun h => lt ((UScalar.lt_equiv _ _).mpr h)
    have nlt : ¬ s.config.slots.val < S.val := by rw [← cv]; exact this
    refine ⟨S, by simp [lift, nlt], ?_⟩
    simp only [conf]; rw [cv] at this; omega

/-- Position `j` of the slot chain holds the spec's slot `j`, under the
reassembly's key. -/
theorem slot_key {Q S F H : Usize} {s : engine.Ip B Q S F H} {xs : List (engine.Reassembly B)}
    {ms : List (IpSpec.Key × IpSpec.Reassembly)}
    (inSlots : List.Forall₂ (fun r e => ∃ fs, ChainHolds s.fragments r.fragments fs ∧
      Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) xs ms)
    (j : Nat) (hj : j < xs.length) (hjm : j < ms.length) : ms[j].1 = key xs[j].key := by
  obtain ⟨fs, -, ⟨-, gs, -, -, -, ej⟩, -⟩ := inSlots.get hj hjm
  simp only [List.get_eq_getElem] at ej
  rw [ej]; rfl

/-- `slot_of` with an IPv4 key finds no row exactly when the spec has no
reassembly of that key, and otherwise the row of the spec's reassembly. -/
theorem slot_of_v4 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (xs : List (engine.Reassembly B))
    (okS : LinksOk s.slots [s.slot_chain]) (holdS : ChainHolds s.slots s.slot_chain xs)
    (inSlots : List.Forall₂ (fun r e => ∃ fs, ChainHolds s.fragments r.fragments fs ∧
      Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) xs m.slots)
    (src dst : U32) (pr : U8) (idn : U16) :
    ∃ found, reassembly.Ip.slot_of inst s (.V4 src dst pr idn) = ok found ∧
      ((found = types.END ∧ m.lookup (key (.V4 src dst pr idn)) = none) ∨
        ∃ p, ∃ hp : p < xs.length, ∃ hpm : p < m.slots.length,
          (rowsOf s.slots s.slot_chain)[p]? = some found.val ∧
          xs[p].key = .V4 src dst pr idn ∧ m.slots[p].1 = key (.V4 src dst pr idn) ∧
          m.lookup (key (.V4 src dst pr idn)) = some m.slots[p].2) := by
  obtain ⟨found, hfound, where_⟩ := slot_of_spec inst s xs okS holdS (.V4 src dst pr idn)
  refine ⟨found, hfound, ?_⟩
  have len := inSlots.length_eq
  rcases where_ with ⟨rfl, absent⟩ | ⟨p, hp, hrow, hkey, before⟩
  · refine .inl ⟨rfl, ?_⟩
    simp only [IpSpec.Machine.lookup, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
    intro e he same
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hjx : j < xs.length := by rw [len]; exact hj
    rw [slot_key bytes inSlots j hjx hj] at same
    exact absent _ (List.getElem_mem hjx) (key_v4_eq same)
  · have hpm : p < m.slots.length := by rw [← len]; exact hp
    have kp : m.slots[p].1 = key (.V4 src dst pr idn) := by
      rw [slot_key bytes inSlots p hp hpm, hkey]
    refine .inr ⟨p, hp, hpm, hrow, hkey, kp, ?_⟩
    have find : m.slots.find? (fun e => e.1 == key (.V4 src dst pr idn)) = some m.slots[p] := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp [kp], m.slots.take p, m.slots.drop (p + 1), ?_, ?_⟩
      · rw [← List.drop_eq_getElem_cons hpm, List.take_append_drop]
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        have hjp : j < p := by simp at hj; omega
        rw [List.getElem_take]
        have hjx : j < xs.length := by omega
        rw [slot_key bytes inSlots j hjx (by omega)]
        simp only [Bool.not_eq_true']
        rw [beq_eq_false_iff_ne]
        intro same
        exact before j hjp (key_v4_eq same)
    simp [IpSpec.Machine.lookup, find]

/-- A fragment the Rust leaves, untouched, is the spec's discard from `m`
(`Machine.drop` keeps the state). -/
theorem fragment4_drop {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (packet : B) (link : types.LinkCast)
    (receive : IpSpec.Receive4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link) m) :
    LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s :=
  ⟨rfl, HandlesStep.refl s, m, drop_admitted bytes rel _ _ receive, rel⟩

/-- RFC 791 3.2, `Receive4.irregularDrop`: an unaligned fragment (More
Fragments set, data not a multiple of 8 octets), or one whose data ends past
the receive limit even with the smallest header, is dropped. -/
theorem fragment4_irregularShape {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (_kept : IpSpec.Kept (conf s.config Q S F H) m) (packet : B) (ihl total : Usize)
    (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (irregular : ¬ IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))) ∨
      IpSpec.limit4 (conf s.config Q S F H) < 20 + (IpSpec.piece4 (octets (bytes packet))).finish) :
    Fragment4Step bytes inst s m packet ihl total link := by
  obtain ⟨sl, flags, start, length, finish, src, dst, pr, idn, hsl, hv, hf, more, hstart, startV,
    hlen, lengthV, hfin, finishV, hsrc, hdst, hpr, hidn, hk⟩ :=
    fragment4_front bytes laws s packet ihl total link call
  obtain ⟨okS, xs, holdS, -⟩ := rel.slots
  obtain ⟨found, hfound, -⟩ := slot_of_spec inst s xs okS holdS (.V4 src dst pr idn)
  obtain ⟨r8, h8, h8v⟩ := ok_of_spec (UScalar.rem_spec length (y := 8#usize) (by simp))
  have step := fragment4_drop bytes s m rel packet link
    (.irregularDrop m _ _ call.wf call.addressed call.clean call.fragmented
      (irregular.elim Or.inl (fun h => Or.inr (Or.inl h))))
  refine ⟨s, ?_, step⟩
  unfold reassembly.Ip.fragment4
  simp only [hsl, hf, lift, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, h8, more, bind_ok]
  by_cases c1 : FictionetSpec.Ip.v4MF (octets (bytes packet)) = true ∧ r8 ≠ 0#usize
  · simp [c1]
  · have limit := limit4_spec s.config Q S F H
    obtain ⟨lim, hlim, hlimv⟩ := limit
    have fv : (UScalar.cast .U64 finish).val = finish.val := by
      rw [UScalar.cast_val_eq]; have := finish.hBounds; simp at this ⊢; omega
    obtain ⟨t, ht, htv⟩ := ok_of_spec
      (UScalar.add_spec (x := 20#u64) (y := UScalar.cast .U64 finish) (by
        rw [fv]; have := finish.hBounds; scalar_tac))
    have long : lim < t := by
      rcases irregular with bad | big
      · exfalso
        apply c1
        simp only [IpSpec.Aligned, not_imp] at bad
        refine ⟨bad.1, fun z => bad.2 ?_⟩
        rw [← lengthV]
        have := congrArg UScalar.val z
        simp only [h8v] at this
        simpa using this
      · rw [UScalar.lt_equiv, htv, fv, finishV, hlimv]
        simpa using big
    have c1' : ¬ (FictionetSpec.Ip.v4MF (octets (bytes packet)) && (r8 != 0#usize)) = true := by
      simpa using c1
    have nle : ¬ t.val ≤ lim.val := by rw [UScalar.lt_equiv] at long; omega
    simp [c1', ht, hlim, nle]

/-- An aligned fragment that fits the receive limit with the smallest header
passes `fragment4`'s first two tests. -/
theorem shape_ok {Q S F H : Usize} (s : engine.Ip B Q S F H) (p : List UInt8)
    (length r8 : Usize) (finish : U32) (h8v : r8.val = length.val % 8#usize)
    (lengthV : length.val = (IpSpec.piece4 p).bytes.length)
    (finishV : finish.val = (IpSpec.piece4 p).finish)
    (aligned : IpSpec.Aligned (IpSpec.piece4 p))
    (fits : 20 + (IpSpec.piece4 p).finish ≤ IpSpec.limit4 (conf s.config Q S F H)) :
    (FictionetSpec.Ip.v4MF p && (r8 != 0#usize)) = false ∧
      ∃ t lim, 20#u64 + UScalar.cast .U64 finish = ok t ∧
        engine.Config.limit4 s.config = ok lim ∧ t.val ≤ lim.val := by
  constructor
  · cases mf : FictionetSpec.Ip.v4MF p
    · rfl
    · have := aligned mf
      rw [← lengthV] at this
      have z : r8 = 0#usize := UScalar.eq_of_val_eq (by rw [h8v]; simpa using this)
      simp [z]
  · obtain ⟨lim, hlim, hlimv⟩ := limit4_spec s.config Q S F H
    have fv : (UScalar.cast .U64 finish).val = finish.val := by
      rw [UScalar.cast_val_eq]; have := finish.hBounds; simp at this ⊢; omega
    obtain ⟨t, ht, htv⟩ := ok_of_spec
      (UScalar.add_spec (x := 20#u64) (y := UScalar.cast .U64 finish) (by
        rw [fv]; have := finish.hBounds; scalar_tac))
    refine ⟨t, lim, ht, hlim, ?_⟩
    rw [htv, fv, finishV, hlimv]
    simpa using fits

/-- RFC 1122 3.2.2.3, `Receive4.full`: the first fragment of a new datagram
when every reassembly slot is taken is dropped. -/
theorem fragment4_full {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (_kept : IpSpec.Kept (conf s.config Q S F H) m) (packet : B) (ihl total : Usize)
    (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (aligned : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))))
    (fits : 20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤
      IpSpec.limit4 (conf s.config Q S F H))
    (absent : m.lookup (IpSpec.key4 (octets (bytes packet))) = none)
    (occupied : (conf s.config Q S F H).slots ≤ m.slots.length) :
    Fragment4Step bytes inst s m packet ihl total link := by
  obtain ⟨sl, flags, start, length, finish, src, dst, pr, idn, hsl, hv, hf, more, hstart, startV,
    hlen, lengthV, hfin, finishV, hsrc, hdst, hpr, hidn, hk⟩ :=
    fragment4_front bytes laws s packet ihl total link call
  obtain ⟨okS, xs, holdS, -, inSlots, -⟩ := rel.slots
  obtain ⟨found, hfound, where_⟩ := slot_of_v4 bytes inst s m xs okS holdS inSlots src dst pr idn
  rw [hk] at where_
  have isEnd : found = types.END := by
    rcases where_ with ⟨e, -⟩ | ⟨_, _, _, _, _, _, look⟩
    · exact e
    · rw [absent] at look; cases look
  obtain ⟨r8, h8, h8v⟩ := ok_of_spec (UScalar.rem_spec length (y := 8#usize) (by simp))
  obtain ⟨c1, t, lim, ht, hlim, tle⟩ := shape_ok s _ length r8 finish h8v lengthV finishV aligned fits
  obtain ⟨k, hk', hkv⟩ := slot_limit_spec inst s
  have chainLen : k.val ≤ s.slot_chain.len.val := by
    rw [hkv, holdS.length, inSlots.length_eq]; exact occupied
  have endS : S.val ≤ found.val := by rw [isEnd, end_val]; exact rel.sizes.2.1
  have step := fragment4_drop bytes s m rel packet link
    (.full m _ _ call.wf call.addressed call.clean call.fragmented absent occupied)
  refine ⟨s, ?_, step⟩
  unfold reassembly.Ip.fragment4
  simp [hsl, hf, lift, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, h8, ht, hlim, hk',
    endS, chainLen]

/-! ## The held reassembly `fragment4` checks the fragment against -/

/-- The empty chain holds no item. -/
theorem chainHolds_empty {T : Type} {N : Usize} (l : types.Links T N) (big : N.val ≤ endRow) :
    ChainHolds l types.Chain.EMPTY [] := by
  refine ⟨by simp [types.Chain.EMPTY], fun k hk => absurd hk (by simp), ?_, ?_, ?_, ?_⟩
  · simp [types.Chain.EMPTY, chainEnd, end_val, big]
  · exact .inr ⟨by simp [rowsOf, types.Chain.EMPTY, chainRows],
      by simp [types.Chain.EMPTY, end_val, big]⟩
  · simp [rowsOf, types.Chain.EMPTY, chainRows]
  · simp [rowsOf, types.Chain.EMPTY, chainRows]

/-- What `hold` gives for the row `slot_of` finds: the chain of the held
fragments `fs` (sorted by where they start, inside their buffers, the spec's
fragments in some order), the known end and whether the offset-zero
fragment is in, each as the spec's reassembly of the key has them; for no
row, nothing. Given every held codepoint has two bits (`Kept.ecn`) and every
held fragment ends by octet 65535 (`fragmentEnd`). -/
theorem fragment4_held {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (codes : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.ecn < 4)
    (fragmentEnd : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.finish ≤ 65535)
    (src dst : U32) (pr : U8) (idn : U16) :
    ∃ found hd fs, reassembly.Ip.slot_of inst s (.V4 src dst pr idn) = ok found ∧
      reassembly.Ip.hold inst s found = ok hd ∧
      ChainHolds s.fragments hd.chain fs ∧ (∀ f ∈ fs, FragmentIn bytes f) ∧
      fs.Pairwise (fun a b => a.start.val ≤ b.start.val) ∧
      (∀ f ∈ fs, pieceEnd bytes f ≤ 65535) ∧ (∀ f ∈ fs, f.ecn.val < 4) ∧
      (fs.map (fragment bytes)).Perm
        (((m.lookup (key (.V4 src dst pr idn))).map (·.fragments)).getD []) ∧
      hd.last.map (·.val) = (m.lookup (key (.V4 src dst pr idn))).bind (·.last) ∧
      hd.has_zero = ((m.lookup (key (.V4 src dst pr idn))).bind (·.zero)).isSome ∧
      (S.val ≤ found.val ↔ m.lookup (key (.V4 src dst pr idn)) = none) ∧
      Frees s m found (m.put (key (.V4 src dst pr idn)) none) ∧
      (∃ ro, types.Links.get s.slots found = ok ro ∧
        (ro.bind (·.zero)).map (zero bytes) = (m.lookup (key (.V4 src dst pr idn))).bind (·.zero) ∧
        ∀ r, ro = some r → ReassemblyIn bytes r) ∧
      (∀ r, found.val < S.val → s.slots.items.val[found.val]? = some (some r) →
        r.fragments = hd.chain) ∧
      ((S.val ≤ found.val ∧ m.lookup (key (.V4 src dst pr idn)) = none) ∨
        ∃ p : Nat, (rowsOf s.slots s.slot_chain)[p]? = some found.val ∧
          (m.slots[p]?).map Prod.fst = some (key (.V4 src dst pr idn))) := by
  obtain ⟨okS, xs, holdS, okF, inSlots, rin⟩ := rel.slots
  obtain ⟨found, hfound, where_⟩ := slot_of_v4 bytes inst s m xs okS holdS inSlots src dst pr idn
  rcases where_ with ⟨rfl, absent⟩ | ⟨p, hp, hpm, hrow, hkey, kp, look⟩
  · have big : types.END ≥ S := end_ge rel
    refine ⟨types.END, reassembly.NO_HOLD, [], hfound, ?_, ?_, by simp, by simp, by simp,
      by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [reassembly.Ip.hold, links_get_end s.slots _ big]
    · simpa [reassembly.NO_HOLD] using chainHolds_empty s.fragments rel.sizes.2.2
    · simp [absent]
    · simp [reassembly.NO_HOLD, absent]
    · simp [reassembly.NO_HOLD, absent]
    · simp only [absent, iff_true]
      exact (UScalar.le_equiv _ _).mp big
    · refine .inl ⟨rfl, put_absent m _ ?_⟩
      intro e he same
      have none_ := absent
      simp only [IpSpec.Machine.lookup, Option.map_eq_none_iff, List.find?_eq_none,
        beq_iff_eq] at none_
      exact none_ e he same
    · refine ⟨none, links_get_end s.slots _ big, by simp [absent], by simp⟩
    · intro r1 lt; exact absurd lt (Nat.not_lt.mpr ((UScalar.le_equiv _ _).mp big))
    · exact .inl ⟨(UScalar.le_equiv _ _).mp big, absent⟩
  · obtain ⟨r, hr, hv⟩ := holdS.items p hp
    rw [hrow] at hr
    cases hr
    have rS : found.val < S.val := by
      have rows1 : [s.slot_chain].flatMap (rowsOf s.slots) = rowsOf s.slots s.slot_chain := by
        simp
      have := okS.below found.val (by rw [rows1]; exact List.mem_of_getElem? hrow)
      have := okS.fresh
      omega
    obtain ⟨fs, holdF, ⟨sorted, gs, perm, -, -, ej⟩, inside⟩ := inSlots.get hp hpm
    simp only [List.get_eq_getElem] at ej
    have memE : m.slots[p] ∈ m.slots := List.getElem_mem hpm
    have memF : ∀ f ∈ fs, fragment bytes f ∈ m.slots[p].2.fragments := by
      intro f hf
      rw [ej]
      exact List.mem_map.mpr ⟨f, perm.symm.mem_iff.mp hf, rfl⟩
    refine ⟨found, reassembly.Hold.mk xs[p].fragments xs[p].last xs[p].zero.isSome,
      fs, hfound, ?_, holdF, inside, sorted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [reassembly.Ip.hold, links_get_some s.slots found rS xs[p] hv, reassembly.hold_of,
        core.option.Option.is_some]
    · intro f hf
      exact fragmentEnd _ memE _ (memF f hf)
    · intro f hf
      exact codes _ memE _ (memF f hf)
    · rw [look, ej]
      exact (perm.symm.map _)
    · rw [look, ej]; rfl
    · rw [look, ej]
      simp [slot]
    · rw [look]
      simp only [reduceCtorEq, iff_false, Nat.not_le]
      exact rS
    · exact .inr ⟨p, _, hrow, by rw [List.getElem?_eq_getElem hpm]; simp [kp], rfl⟩
    · refine ⟨some xs[p], links_get_some s.slots found rS xs[p] hv, ?_, ?_⟩
      · rw [look, ej]; simp [slot]
      · rintro r ⟨⟩
        exact rin _ (List.getElem_mem hp)
    · intro r1 _ item
      rw [hv] at item
      cases item
      rfl
    · exact .inr ⟨p, hrow, by rw [List.getElem?_eq_getElem hpm]; simp [kp]⟩

/-! ## What `scan` finds, in the spec's terms -/

/-- Along fragments sorted by where they start, those past the run that
start at or before `start` all start after it. -/
theorem dropWhile_after (start : Nat) (fs : List (engine.Fragment B))
    (sorted : fs.Pairwise (fun a b => a.start.val ≤ b.start.val)) :
    ∀ f ∈ fs.dropWhile (fun f => decide (f.start.val ≤ start)), start < f.start.val := by
  induction fs with
  | nil => intro f hf; cases hf
  | cons x xs ih =>
    rw [List.pairwise_cons] at sorted
    intro f hf
    by_cases h : x.start.val ≤ start
    · rw [List.dropWhile_cons_of_pos (by simpa using h)] at hf
      exact ih sorted.2 f hf
    · rw [List.dropWhile_cons_of_neg (by simpa using h)] at hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Nat.lt_of_not_le h
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le h) (sorted.1 f hf)

/-- The ranges `scan` counts are the held fragments' and the new one. -/
theorem mem_scanRanges (fs : List (engine.Fragment B)) (start finish : Nat) (x : Nat × Nat) :
    x ∈ scanRanges bytes fs start finish ↔
      x = (start, finish) ∨ ∃ f ∈ fs, x = (f.start.val, pieceEnd bytes f) := by
  have split := List.takeWhile_append_dropWhile (p := fun f : engine.Fragment B =>
    decide (f.start.val ≤ start)) (l := fs)
  unfold scanRanges before
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨f, List.takeWhile_subset _ hf, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl rfl
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
        exact .inr ⟨f, List.dropWhile_subset _ hf, rfl⟩
  · rintro (rfl | ⟨f, hf, rfl⟩)
    · exact List.mem_append_right _ List.mem_cons_self
    · rw [← split, List.mem_append] at hf
      rcases hf with hf | hf
      · exact List.mem_append_left _ (List.mem_map_of_mem hf)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))

/-- With the held fragments sorted by where they start, so are the ranges
`scan` counts. -/
theorem scanRanges_sorted (fs : List (engine.Fragment B)) (start finish : Nat)
    (sorted : fs.Pairwise (fun a b => a.start.val ≤ b.start.val)) :
    (scanRanges bytes fs start finish).Pairwise (fun a b => a.1 ≤ b.1) := by
  have split := List.takeWhile_append_dropWhile (p := fun f : engine.Fragment B =>
    decide (f.start.val ≤ start)) (l := fs)
  have sortedParts := sorted
  rw [← split, List.pairwise_append] at sortedParts
  unfold scanRanges before
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · exact List.pairwise_map.mpr sortedParts.1
  · intro y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    exact Nat.le_of_lt (dropWhile_after start fs sorted f hf)
  · exact List.pairwise_map.mpr sortedParts.2.1
  · intro a ha b hb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    have low : f.start.val ≤ start := by
      simpa using List.all_eq_true.mp (List.all_takeWhile (l := fs)) f hf
    rcases List.mem_cons.mp hb with rfl | hb
    · exact low
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
      exact Nat.le_trans low (Nat.le_of_lt (dropWhile_after start fs sorted g hg))

/-- RFC 815 3: `scan`'s reach passes `n` exactly when every octet below `n`
is in the spec's fragments of the reassembly or the new one (`Complete`). -/
theorem scan_reach_iff (fs : List (engine.Fragment B))
    (sorted : fs.Pairwise (fun a b => a.start.val ≤ b.start.val))
    (frags : List IpSpec.Fragment) (perm : (fs.map (fragment bytes)).Perm frags)
    (g : IpSpec.Fragment) (n : Nat) :
    n ≤ reachOf (scanRanges bytes fs g.start g.finish) ↔
      ∀ pos, pos < n → ∃ f ∈ frags ++ [g], f.start ≤ pos ∧ pos < f.finish := by
  rw [reachOf_iff _ (scanRanges_sorted bytes fs g.start g.finish sorted)]
  apply forall_congr'
  intro pos
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨x, hx, cover⟩
    rcases (mem_scanRanges bytes fs g.start g.finish x).mp hx with rfl | ⟨f, hf, rfl⟩
    · exact ⟨g, List.mem_append_right _ List.mem_cons_self, cover⟩
    · exact ⟨fragment bytes f, List.mem_append_left _ (perm.mem_iff.mp (List.mem_map_of_mem hf)),
        cover⟩
  · rintro ⟨f, hf, cover⟩
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp (perm.symm.mem_iff.mp hf)
      exact ⟨_, (mem_scanRanges bytes fs _ _ _).mpr (.inr ⟨f', hf', rfl⟩), cover⟩
    · rw [List.mem_singleton] at hf
      subst hf
      exact ⟨_, (mem_scanRanges bytes fs _ _ _).mpr (.inl rfl), cover⟩

/-- `held_end` passes `finish` exactly when a held fragment of the spec's
reassembly ends past it. -/
theorem scan_heldEnd_iff (fs : List (engine.Fragment B)) (frags : List IpSpec.Fragment)
    (perm : (fs.map (fragment bytes)).Perm frags) (finish : Nat) :
    finish < (fs.map (pieceEnd bytes)).foldl max 0 ↔ ∃ f ∈ frags, finish < f.finish := by
  rw [foldl_max_lt]
  constructor
  · rintro (h | ⟨x, hx, h⟩)
    · exact absurd h (Nat.not_lt_zero _)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      exact ⟨fragment bytes f, perm.mem_iff.mp (List.mem_map_of_mem hf), h⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨f', hf', rfl⟩ := List.mem_map.mp (perm.symm.mem_iff.mp hf)
    exact .inr ⟨pieceEnd bytes f', List.mem_map_of_mem hf', h⟩

/-- RFC 3168 5.3: bits 0 and 3 of `seen` are both set exactly when the
reassembly with the new fragment mixes Not-ECT (0) and CE (3), every
codepoint having two bits. -/
theorem scan_seen_iff (fs : List (engine.Fragment B)) (frags : List IpSpec.Fragment)
    (perm : (fs.map (fragment bytes)).Perm frags) (codes : ∀ f ∈ fs, f.ecn.val < 4)
    (g : IpSpec.Fragment) (gc : g.ecn < 4) :
    (fs.map (fun f => 2 ^ (f.ecn.val % 4))).foldl (· ||| ·) (2 ^ (g.ecn % 4)) &&& 9 = 9 ↔
      0 ∈ (frags ++ [g]).map IpSpec.Fragment.ecn ∧ 3 ∈ (frags ++ [g]).map IpSpec.Fragment.ecn := by
  have small : (fs.map (fun f => 2 ^ (f.ecn.val % 4))).foldl (· ||| ·) (2 ^ (g.ecn % 4)) < 2 ^ 4 :=
    foldl_or_lt _ _ 4 (Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (by omega))) (by
      intro x hx
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
      exact Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (by omega)))
  have bit : ∀ c, c < 4 →
      (((fs.map (fun f : engine.Fragment B => 2 ^ (f.ecn.val % 4))).foldl (· ||| ·)
        (2 ^ (g.ecn % 4))).testBit c = true ↔
        c ∈ (frags ++ [g]).map IpSpec.Fragment.ecn) := by
    intro c hc
    rw [testBit_foldl_or, Nat.testBit_two_pow]
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
      List.mem_map, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨x, ⟨f, hf, rfl⟩, h⟩)
      · exact .inr (by rw [Nat.mod_eq_of_lt gc] at h; exact h.symm)
      · rw [Nat.testBit_two_pow] at h
        simp only [decide_eq_true_eq] at h
        refine .inl ⟨fragment bytes f, perm.mem_iff.mp (List.mem_map_of_mem hf), ?_⟩
        show f.ecn.val = c
        rw [Nat.mod_eq_of_lt (codes f hf)] at h
        exact h
    · rintro (⟨f, hf, rfl⟩ | h)
      · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp (perm.symm.mem_iff.mp hf)
        refine .inr ⟨_, ⟨f', hf', rfl⟩, ?_⟩
        rw [Nat.testBit_two_pow]
        simp only [decide_eq_true_eq]
        exact Nat.mod_eq_of_lt (codes f' hf')
      · exact .inl (by rw [Nat.mod_eq_of_lt gc]; exact h.symm)
  rw [and9 _ small, bit 0 (by omega), bit 3 (by omega)]

/-- The spec's fragments of the reassembly of `p` under `m` (none for a new
datagram). -/
def heldFrags (m : IpSpec.Machine) (p : List UInt8) : List IpSpec.Fragment :=
  ((m.lookup (IpSpec.key4 p)).map (·.fragments)).getD []

theorem accumulated4_fragments (cfg : IpSpec.Config) (m : IpSpec.Machine) (p : List UInt8)
    (b : IpSpec.LinkCast) :
    (accumulated4 cfg m p b).fragments = heldFrags m p ++ [IpSpec.piece4 p] := by
  unfold accumulated4 heldFrags
  cases m.lookup (IpSpec.key4 p) <;> rfl

theorem accumulated4_last (cfg : IpSpec.Config) (m : IpSpec.Machine) (p : List UInt8)
    (b : IpSpec.LinkCast) :
    (accumulated4 cfg m p b).last =
      IpSpec.FinalEnd ((m.lookup (IpSpec.key4 p)).bind (·.last)) (IpSpec.piece4 p) := by
  unfold accumulated4
  cases m.lookup (IpSpec.key4 p) <;> rfl

theorem accumulated4_zero (cfg : IpSpec.Config) (m : IpSpec.Machine) (p : List UInt8)
    (b : IpSpec.LinkCast) :
    (accumulated4 cfg m p b).zero =
      match IpSpec.zeroIf4 cfg p b (IpSpec.piece4 p) with
      | some z => some z
      | none => (m.lookup (IpSpec.key4 p)).bind (·.zero) := by
  unfold accumulated4
  cases m.lookup (IpSpec.key4 p) <;> cases IpSpec.zeroIf4 cfg p b (IpSpec.piece4 p) <;> rfl

/-- Everything `fragment4` computes before its end tests, in the spec's
terms: the header fields (`fragment4_front`), the row of the held
reassembly and what `hold` gives (`fragment4_held`), and what `scan` finds
(`scan_spec`): the reach is past `n` exactly when the held and new fragments
cover every octet below `n`, `held_end` passes the new end exactly when a
held fragment ends past it, and `seen` has Not-ECT and CE exactly when the
fragments with the new one mix them. -/
theorem fragment4_setup {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (codes : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.ecn < 4)
    (fragmentEnd : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.finish ≤ 65535)
    (packet : B) (ihl total : Usize) (link : types.LinkCast)
    (call : Fragment4Call bytes s packet ihl total link) :
    ∃ (sl : Slice U8) (flags : U16) (start : U32) (length : Usize) (finish : U32)
      (src dst : U32) (pr : U8) (idn : U16) (found : Usize) (hd : reassembly.Hold)
      (fs : List (engine.Fragment B)) (i13 : U8) (sc : reassembly.Scan),
      inst.coreconvertAsRefSelfSliceU8Inst.as_ref packet = ok sl ∧ sl.val = bytes packet ∧
      wire.be16 sl 6#usize = ok flags ∧
      ((flags &&& 8192#u16) != 0#u16) = FictionetSpec.Ip.v4MF (octets (bytes packet)) ∧
      UScalar.cast .U32 (flags &&& 8191#u16) * 8#u32 = ok start ∧
      total - ihl = ok length ∧ start + UScalar.cast .U32 length = ok finish ∧
      wire.be32 sl 12#usize = ok src ∧ wire.be32 sl 16#usize = ok dst ∧
      Slice.index_usize sl 9#usize = ok pr ∧ wire.be16 sl 4#usize = ok idn ∧
      reassembly.Ip.slot_of inst s (.V4 src dst pr idn) = ok found ∧
      reassembly.Ip.hold inst s found = ok hd ∧
      Slice.index_usize sl 1#usize = ok i13 ∧
      reassembly.scan inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain
        (UScalar.cast .U64 start) (UScalar.cast .U64 finish) (i13 &&& 3#u8) = ok sc ∧
      start.val = (IpSpec.piece4 (octets (bytes packet))).start ∧
      length.val = (IpSpec.piece4 (octets (bytes packet))).bytes.length ∧
      finish.val = (IpSpec.piece4 (octets (bytes packet))).finish ∧
      key (.V4 src dst pr idn) = IpSpec.key4 (octets (bytes packet)) ∧
      ChainHolds s.fragments hd.chain fs ∧
      (fs.map (fragment bytes)).Perm (heldFrags m (octets (bytes packet))) ∧
      hd.last.map (·.val) = (m.lookup (IpSpec.key4 (octets (bytes packet)))).bind (·.last) ∧
      hd.has_zero = ((m.lookup (IpSpec.key4 (octets (bytes packet)))).bind (·.zero)).isSome ∧
      (S.val ≤ found.val ↔ m.lookup (IpSpec.key4 (octets (bytes packet))) = none) ∧
      Frees s m found (m.put (IpSpec.key4 (octets (bytes packet))) none) ∧
      (∃ ro, types.Links.get s.slots found = ok ro ∧
        (ro.bind (·.zero)).map (zero bytes) =
          (m.lookup (IpSpec.key4 (octets (bytes packet)))).bind (·.zero) ∧
        ∀ r, ro = some r → ReassemblyIn bytes r) ∧
      (∀ n, n ≤ sc.reach.val ↔ ∀ pos, pos < n →
        ∃ f ∈ heldFrags m (octets (bytes packet)) ++ [IpSpec.piece4 (octets (bytes packet))],
          f.start ≤ pos ∧ pos < f.finish) ∧
      ((IpSpec.piece4 (octets (bytes packet))).finish < sc.held_end.val ↔
        ∃ f ∈ heldFrags m (octets (bytes packet)),
          (IpSpec.piece4 (octets (bytes packet))).finish < f.finish) ∧
      (sc.seen &&& 9#u8 = 9#u8 ↔
        0 ∈ (heldFrags m (octets (bytes packet)) ++ [IpSpec.piece4 (octets (bytes packet))]).map
          IpSpec.Fragment.ecn ∧
        3 ∈ (heldFrags m (octets (bytes packet)) ++ [IpSpec.piece4 (octets (bytes packet))]).map
          IpSpec.Fragment.ecn) ∧
      ((before start.val fs).length = 0 → sc.after = types.END) ∧
      (0 < (before start.val fs).length →
        (rowsOf s.fragments hd.chain)[(before start.val fs).length - 1]? = some sc.after.val) ∧
      (∀ r, found.val < S.val → s.slots.items.val[found.val]? = some (some r) →
        r.fragments = hd.chain) ∧
      ((S.val ≤ found.val ∧ m.lookup (IpSpec.key4 (octets (bytes packet))) = none) ∨
        ∃ p : Nat, (rowsOf s.slots s.slot_chain)[p]? = some found.val ∧
          (m.slots[p]?).map Prod.fst = some (IpSpec.key4 (octets (bytes packet)))) ∧
      (i13 &&& 3#u8).val = (IpSpec.piece4 (octets (bytes packet))).ecn := by
  obtain ⟨sl, flags, start, length, finish, src, dst, pr, idn, hsl, hv, hf, more, hstart, startV,
    hlen, lengthV, hfin, finishV, hsrc, hdst, hpr, hidn, hk⟩ :=
    fragment4_front bytes laws s packet ihl total link call
  obtain ⟨found, hd, fs, hfound, hhold, holdF, inside, sorted, ends, ecns, perm, lastV, zeroV,
    foundV, frees, row0, owned, at_⟩ :=
    fragment4_held bytes inst s m rel codes fragmentEnd src dst pr idn
  rw [hk] at perm lastV zeroV foundV frees row0 at_
  have long : 20 ≤ sl.val.length := by
    have := call.wf.1; rw [← hv, octets_length] at this; exact this
  obtain ⟨i13, hi13, hi13v⟩ := ok_of_spec
    (Slice.index_usize_spec sl 1#usize (by simp [Slice.length]; omega))
  have codeV : (i13 &&& 3#u8).val % 4 = (IpSpec.piece4 (octets (bytes packet))).ecn := by
    rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [IpSpec.piece4, Nat.mod_mod]
    rw [← hv]
    simp [FictionetSpec.Ip.byteAt, octets,
      List.getElem?_eq_getElem (show 1 < sl.val.length by omega), hi13v, octet_toNat]
  have c64 : ∀ x : U32, (UScalar.cast .U64 x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]; have := x.hBounds; simp at this ⊢; omega
  obtain ⟨sc, hscan, reachV, heldV, seenV, -, aZ, aP⟩ := scan_spec bytes
    inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain fs holdF inside
    (fun f hf => Nat.lt_of_le_of_lt (ends f hf) (by decide))
    (UScalar.cast .U64 start) (UScalar.cast .U64 finish) (i13 &&& 3#u8)
  have gc : (IpSpec.piece4 (octets (bytes packet))).ecn < 4 := by
    simp only [IpSpec.piece4]; omega
  refine ⟨sl, flags, start, length, finish, src, dst, pr, idn, found, hd, fs, i13, sc, hsl, hv, hf,
    more, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, hhold, hi13, hscan, startV, lengthV,
    finishV, hk, holdF, perm, lastV, zeroV, foundV, frees, row0, ?_, ?_, ?_, ?_, ?_, owned, at_, ?_⟩
  · intro n
    rw [reachV, c64, c64, startV, finishV]
    exact scan_reach_iff bytes fs sorted _ perm _ n
  · rw [heldV]
    exact scan_heldEnd_iff bytes fs _ perm _
  · rw [← scan_seen_iff bytes fs (heldFrags m (octets (bytes packet))) perm ecns _ gc,
      Nat.mod_eq_of_lt gc, ← codeV, ← seenV]
    constructor
    · intro h; have := congrArg UScalar.val h; simpa [UScalar.val_and] using this
    · intro h; apply UScalar.eq_of_val_eq; simpa [UScalar.val_and] using h
  · rw [← c64 start]; exact aZ
  · rw [← c64 start]; exact aP
  · rw [← codeV, Nat.mod_eq_of_lt]
    rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- RFC 791 3.2 and RFC 1122 3.3.2, `Receive4.irregularDrop`: a fragment
whose end disagrees with the end its reassembly already knows (past it, a
last fragment not at it, or a last fragment before data already held,
`EndFits`) is dropped. -/
theorem fragment4_irregularEnd {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (packet : B) (ihl total : Usize)
    (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (aligned : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))))
    (fits : 20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤
      IpSpec.limit4 (conf s.config Q S F H))
    (r : IpSpec.Reassembly) (held : m.lookup (IpSpec.key4 (octets (bytes packet))) = some r)
    (bad : ¬ IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet)))) :
    Fragment4Step bytes inst s m packet ihl total link := by
  obtain ⟨sl, flags, start, length, finish, src, dst, pr, idn, found, hd, fs, i13, sc, hsl, hv, hf,
    more, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, hhold, hi13, hscan, startV, lengthV,
    finishV, hk, holdF, perm, lastV, zeroV, foundV, frees, row0, reachV, endV, seenV, -, -, -, -, -⟩ :=
    fragment4_setup bytes laws s m rel kept.ecn kept.fragmentEnd packet ihl total link call
  obtain ⟨r8, h8, h8v⟩ := ok_of_spec (UScalar.rem_spec length (y := 8#usize) (by simp))
  obtain ⟨c1, t, lim, ht, hlim, tle⟩ := shape_ok s _ length r8 finish h8v lengthV finishV aligned fits
  obtain ⟨k, hk', -⟩ := slot_limit_spec inst s
  have frags : heldFrags m (octets (bytes packet)) = r.fragments := by simp [heldFrags, held]
  rw [held] at lastV
  simp only [Option.bind_some] at lastV
  rw [frags] at endV
  have c64 : (UScalar.cast .U64 finish).val = finish.val := by
    rw [UScalar.cast_val_eq]; have := finish.hBounds; simp at this ⊢; omega
  have step := fragment4_drop bytes s m rel packet link
    (.irregularDrop m _ _ call.wf call.addressed call.clean call.fragmented
      (Or.inr (Or.inr ⟨r, held, bad⟩)))
  refine ⟨s, ?_, step⟩
  -- Which part of `EndFits` fails, in the Rust's terms.
  simp only [IpSpec.EndFits, not_and_or, not_forall] at bad
  unfold reassembly.Ip.fragment4
  simp only [hsl, hf, lift, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, h8, more, bind_ok,
    c1, Bool.false_eq_true, ↓reduceIte, ht, hlim, hk', hhold, hi13, hscan]
  have notLe : ¬ t.val > lim.val := Nat.not_lt.mpr tle
  simp only [gt_iff_lt, UScalar.lt_equiv, notLe, ↓reduceIte]
  cases hl : hd.last with
  | none =>
    rw [hl] at lastV
    rcases bad with ⟨n, hn, -⟩ | ⟨mf, old, hold, past⟩
    · rw [← lastV] at hn; cases hn
    · have endPast : (IpSpec.piece4 (octets (bytes packet))).finish < sc.held_end.val :=
        endV.mpr ⟨old, hold, Nat.lt_of_not_le past⟩
      have mf' : FictionetSpec.Ip.v4MF (octets (bytes packet)) = false := mf
      simp [mf', c64, finishV, endPast]
  | some n =>
    rw [hl] at lastV
    simp only [Option.map_some] at lastV
    rcases bad with ⟨n', hn, viol⟩ | ⟨mf, old, hold, past⟩
    · rw [← lastV] at hn
      cases hn
      by_cases big : n.val < finish.val
      · simp [big]
      · have mf : FictionetSpec.Ip.v4MF (octets (bytes packet)) = false ∧ finish ≠ n := by
          rcases viol with h | ⟨mf, ne⟩
          · exact absurd (by rw [← finishV]; exact Nat.le_of_not_lt big) h
          · refine ⟨mf, fun e => ne ?_⟩
            rw [← finishV, e]
        simp [big, mf.1, mf.2]
    · have endPast : (IpSpec.piece4 (octets (bytes packet))).finish < sc.held_end.val :=
        endV.mpr ⟨old, hold, Nat.lt_of_not_le past⟩
      have mf' : FictionetSpec.Ip.v4MF (octets (bytes packet)) = false := mf
      simp [mf', c64, finishV, endPast]

/-- A fragment that agrees with the end its reassembly knows (`EndFits`)
passes `fragment4`'s end tests: not past a known end, a last one at it, and
no held data past a last one. -/
theorem ends_pass (m : IpSpec.Machine) (p : List UInt8) (hd : reassembly.Hold)
    (sc : reassembly.Scan) (finish : U32) (finishV : finish.val = (IpSpec.piece4 p).finish)
    (lastV : hd.last.map (·.val) = (m.lookup (IpSpec.key4 p)).bind (·.last))
    (endV : (IpSpec.piece4 p).finish < sc.held_end.val ↔
      ∃ f ∈ heldFrags m p, (IpSpec.piece4 p).finish < f.finish)
    (ends : ∀ r, m.lookup (IpSpec.key4 p) = some r →
      IpSpec.EndFits r.fragments r.last (IpSpec.piece4 p)) :
    (∀ n, hd.last = some n → finish.val ≤ n.val ∧
      (FictionetSpec.Ip.v4MF p = false → finish = n)) ∧
    (FictionetSpec.Ip.v4MF p = false → sc.held_end.val ≤ finish.val) := by
  cases look : m.lookup (IpSpec.key4 p) with
  | none =>
    rw [look] at lastV
    have none_ : hd.last = none := by simpa using lastV
    refine ⟨fun n h => (by rw [none_] at h; cases h), fun _ => ?_⟩
    apply Nat.le_of_not_lt
    intro past
    obtain ⟨f, hf, -⟩ := endV.mp (by rw [← finishV]; exact past)
    simp [heldFrags, look] at hf
  | some r =>
    obtain ⟨atEnd, noneAfter⟩ := ends r look
    rw [look] at lastV
    simp only [Option.bind_some] at lastV
    refine ⟨fun n h => ?_, fun mf => ?_⟩
    · rw [h] at lastV
      obtain ⟨le, eq⟩ := atEnd n.val (by rw [← lastV]; rfl)
      refine ⟨by rw [finishV]; exact le, fun mf => UScalar.eq_of_val_eq ?_⟩
      rw [finishV]; exact eq mf
    · apply Nat.le_of_not_lt
      intro past
      obtain ⟨f, hf, beyond⟩ := endV.mp (by rw [← finishV]; exact past)
      have frags : heldFrags m p = r.fragments := by simp [heldFrags, look]
      rw [frags] at hf
      exact Nat.not_le.mpr beyond (noneAfter mf f hf)

/-- The spec's fragments of a reassembly, and the new one, each have a
two-bit codepoint. -/
theorem accumulated4_codes (cfg : IpSpec.Config) (m : IpSpec.Machine) (p : List UInt8)
    (b : IpSpec.LinkCast) (codes : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.ecn < 4) :
    ∀ f ∈ (accumulated4 cfg m p b).fragments, f.ecn < 4 := by
  rw [accumulated4_fragments]
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · cases look : m.lookup (IpSpec.key4 p) with
    | none => simp [heldFrags, look] at hf
    | some r =>
      obtain ⟨e, he, -, rfl⟩ := IpSpec.lookup_mem look
      simp only [heldFrags, look, Option.map_some, Option.getD_some] at hf
      exact codes e he f hf
  · rw [List.mem_singleton] at hf
    subst hf
    simp only [IpSpec.piece4]
    omega

/-- RFC 3168 5.3, `Receive4.ecnConflict`: a fragment that makes its
reassembly mix CE with Not-ECT abandons the reassembly at once; the engine
frees it with its fragments and storage. -/
theorem fragment4_ecnConflict {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (packet : B) (ihl total : Usize)
    (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (aligned : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))))
    (fits : 20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤
      IpSpec.limit4 (conf s.config Q S F H))
    (room : IpSpec.Available (conf s.config Q S F H) m (IpSpec.key4 (octets (bytes packet))))
    (ends : ∀ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r →
      IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet))))
    (conflict : ∀ code, ¬ IpSpec.ReassemblyEcn
      (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)).fragments
        code) :
    Fragment4Step bytes inst s m packet ihl total link := by
  obtain ⟨sl, flags, start, length, finish, src, dst, pr, idn, found, hd, fs, i13, sc, hsl, hv, hf,
    more, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, hhold, hi13, hscan, startV, lengthV,
    finishV, hk, holdF, perm, lastV, zeroV, foundV, frees, row0, reachV, endV, seenV, -, -, -, -, -⟩ :=
    fragment4_setup bytes laws s m rel kept.ecn kept.fragmentEnd packet ihl total link call
  obtain ⟨r8, h8, h8v⟩ := ok_of_spec (UScalar.rem_spec length (y := 8#usize) (by simp))
  obtain ⟨c1, t, lim, ht, hlim, tle⟩ := shape_ok s _ length r8 finish h8v lengthV finishV aligned fits
  obtain ⟨k, hk', hkv⟩ := slot_limit_spec inst s
  obtain ⟨okS, xs, holdS, -, inSlots, -⟩ := rel.slots
  -- A slot is free or the reassembly is held, so the `full` test fails.
  have notFull : ¬ (S.val ≤ found.val ∧ k.val ≤ s.slot_chain.len.val) := by
    rintro ⟨big, many⟩
    rcases room with present | free
    · exact present (foundV.mp big)
    · rw [hkv, holdS.length, inSlots.length_eq] at many
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le free many)
  obtain ⟨atEnd, noneAfter⟩ := ends_pass m _ hd sc finish finishV lastV endV ends
  -- CE and Not-ECT both seen.
  have mixed : sc.seen &&& 9#u8 = 9#u8 := by
    apply seenV.mpr
    rw [← accumulated4_fragments (conf s.config Q S F H) m _ (linkCast link)]
    by_contra no
    obtain ⟨code, ok⟩ := IpSpec.reassemblyEcn_available _
      (accumulated4_codes _ m _ _ kept.ecn) no
    exact conflict code ok
  -- The engine frees the reassembly: the spec's machine without it.
  obtain ⟨s1, ⟨c, l, ch, f, v, -, -, hfree, hs1, -⟩, rel1⟩ :=
    frees_rel bytes inst s m rel found _ frees
  have c64 : (UScalar.cast .U64 finish).val = finish.val := by
    rw [UScalar.cast_val_eq]; have := finish.hBounds; simp at this ⊢; omega
  have cfg1 : s1.config = s.config := by rw [hs1]
  have hstep : HandlesStep s s1 := by
    rw [hs1]; exact handlesStep_freed s _ l ch f v (HandlesStep.refl _)
  refine ⟨s1, ?_, cfg1, hstep, _, .accept (.packet4 m _ _ _ _ (.ecnConflict m _ _ _ call.wf
      call.addressed call.clean call.fragmented (Or.inl rfl) ends conflict)
      (.done _ rel1.controls rel1.errors)) (by rw [← cfg1]; exact rel1.fits), rel1⟩
  unfold reassembly.Ip.fragment4
  simp only [hsl, hf, lift, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, h8, more, bind_ok,
    c1, Bool.false_eq_true, ↓reduceIte, ht, hlim, hk', hhold, hi13, hscan]
  have notLe : ¬ t.val > lim.val := Nat.not_lt.mpr tle
  simp only [gt_iff_lt, UScalar.lt_equiv, notLe, ↓reduceIte]
  cases hl : hd.last with
  | none =>
    cases mf : FictionetSpec.Ip.v4MF (octets (bytes packet))
    · have le := noneAfter mf
      simp [c64, Nat.not_lt.mpr le, mixed, hfree, notFull]
    · simp [mixed, hfree, notFull]
  | some n =>
    obtain ⟨le, eq⟩ := atEnd n hl
    cases mf : FictionetSpec.Ip.v4MF (octets (bytes packet))
    · have le' : ¬ n.val < sc.held_end.val := by
        rw [← eq mf]; exact Nat.not_lt.mpr (noneAfter mf)
      simp [le', eq mf, mixed, hfree, notFull]
    · simp [Nat.not_lt.mpr le, mixed, hfree, notFull]

/-! ## The offset-zero record and `finish4`'s size test -/

/-- What `fragment4` reads to build the offset-zero record (`IpSpec.zero4of`):
the datagram `may_report4` checks (`datagram4`), a clone of the packet, and
whether it came by link-layer broadcast or multicast. -/
theorem zero_parts {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (packet : B) (sl : Slice U8) (hv : sl.val = bytes packet)
    (ihl total : Usize) (link : types.LinkCast)
    (call : Fragment4Call bytes s packet ihl total link) :
    ∃ s1 t lk, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sl
        { «end» := total } = ok s1 ∧
      receive.Ip.may_report4 inst s s1 ihl link =
        ok (IpSpec.mayReport4 (conf s.config Q S F H) (IpSpec.datagram4 (octets (bytes packet)))
          (linkCast link)) ∧
      inst.corecloneCloneInst.clone packet = ok t ∧ bytes t = bytes packet ∧
      core.cmp.PartialEq.ne.trait_default types.LinkCast.Insts.CoreCmpPartialEqLinkCast link
        types.LinkCast.Unicast = ok lk ∧
      lk = (linkCast link != .unicast) := by
  obtain ⟨len20, -, -, -, totalLen, -⟩ := call.wf
  obtain ⟨s1, hs1, hs1v, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := total } sl
      (by simp [Slice.length, hv]; rw [call.total]; rw [← octets_length]; exact totalLen))
  have d1 : octets s1.val = IpSpec.datagram4 (octets (bytes packet)) := by
    rw [hs1v, hv]
    simp [octets, List.slice, IpSpec.datagram4, call.total, List.map_take]
  have long1 : 20 ≤ s1.val.length := by
    rw [← octets_length, d1, IpSpec.datagram4, List.length_take]
    have := call.wf.2.2.2.1
    have := call.wf.2.2.1
    omega
  have ihl1 : ihl.val = FictionetSpec.Ip.v4Ihl (octets s1.val) * 4 := by
    rw [d1, ihl_datagram4 _ call.wf]; exact call.ihl
  have mr := may_report4_spec (B := B) inst s s1 ihl link long1 ihl1
  rw [d1] at mr
  obtain ⟨t, ht, htv⟩ := laws.clone packet
  refine ⟨s1, t, linkCast link != .unicast,
    by simp [core.slice.index.Slice.index, hs1], mr, ht, htv, ?_, rfl⟩
  cases link <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      types.LinkCast.Insts.CoreCmpPartialEqLinkCast.eq, types.LinkCast.read_discriminant,
      linkCast]

/-- `finish4` with an offset-zero header too long for the datagram frees the
reassembly and takes the fragment (`Receive4.finishOversize`). -/
theorem finish4_oversize {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (found : Usize) (piece : engine.Fragment B)
    (zero : Option (engine.Zero B)) (n : U32) (sc : reassembly.Scan)
    (first : reassembly.First B) (hfirst : reassembly.Ip.first_of inst s found zero = ok (some first))
    (head : Slice U8)
    (hhead : types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst first.header = ok head)
    (small : head.val.length ≤ 60)
    (big : IpSpec.limit4 (conf s.config Q S F H) < head.val.length + n.val) :
    reassembly.Ip.finish4 inst s found piece zero n sc =
      (do let s1 ← reassembly.Ip.free_slot inst s found; ok (true, s1)) := by
  obtain ⟨lim, hlim, hlimv⟩ := limit4_spec s.config Q S F H
  have c1 : (UScalar.cast .U64 (Slice.len head)).val = head.val.length := by
    rw [UScalar.cast_val_eq]; simp [Slice.len]; omega
  have c2 : (UScalar.cast .U64 n).val = n.val := by
    rw [UScalar.cast_val_eq]; have := n.hBounds; simp at this ⊢; omega
  obtain ⟨sum, hsum, hsumv⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 (Slice.len head)) (y := UScalar.cast .U64 n)
      (by rw [c1, c2]; have := n.hBounds; scalar_tac))
  have over : lim.val < sum.val := by rw [hsumv, c1, c2, hlimv]; exact big
  unfold reassembly.Ip.finish4
  simp [hfirst, hhead, lift, hsum, hlim, over]

/-- Mixing CE with Not-ECT leaves no codepoint for the reassembly (RFC 3168
5.3): a reassembly with a codepoint does not mix them. -/
theorem not_mixed {fragments : List IpSpec.Fragment} {code : Nat}
    (ok : IpSpec.ReassemblyEcn fragments code) :
    ¬ (0 ∈ fragments.map IpSpec.Fragment.ecn ∧ 3 ∈ fragments.map IpSpec.Fragment.ecn) := by
  rintro ⟨zero, ce⟩
  exact (ok.2.1 ce).1 zero

/-! ## The rest of `fragment4`, once its tests pass

When a fragment passes the shape, slot, end and ECN tests, `fragment4`
builds the offset-zero record (for offset 0), the end and the new row, and
either finishes the datagram (`finish4`) or keeps the fragment (`keep`). -/

/-- The offset-zero record `fragment4` builds from a clone `t` of the
packet: the header (`ihl` octets), Protocol at octet 9, and the datagram up
to Total Length. -/
def newZero4 (t : B) (ihl total : Usize) (pr : U8) (reportable linkGroup : Bool) :
    engine.Zero B :=
  { header := { buf := t, span := { start := 0#usize, «end» := ihl } },
    next_header_field := 9#u32, next_header := pr,
    invoking := { buf := t, span := { start := 0#usize, «end» := total } },
    reportable := reportable, link_group := linkGroup }

/-- The row `fragment4` adds for the fragment: its offset, More Fragments,
codepoint, arrival count and data (after the header, up to Total Length). -/
def newPiece4 (packet : B) (ihl total : Usize) (start : U32) (more : Bool) (code : U8)
    (arrival : U32) : engine.Fragment B :=
  { start := start, more := more, ecn := code, arrival := arrival,
    data := { buf := packet, span := { start := ihl, «end» := total } } }

/-- What `fragment4` does after its tests: with a known end `n` that the
data reaches and an offset-zero record, `finish4`; otherwise `keep`. -/
def fragment4Rest {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (found : Usize) (k : engine.Key) (piece : engine.Fragment B)
    (zero : Option (engine.Zero B)) (last : Option U32) (hasZero : Bool)
    (sc : reassembly.Scan) : Result (Bool × engine.Ip B Q S F H) :=
  match last with
  | none => reassembly.Ip.keep inst s found k piece zero none sc.after
  | some n =>
    if n.val ≤ sc.reach.val ∧ hasZero = true then reassembly.Ip.finish4 inst s found piece zero n sc
    else reassembly.Ip.keep inst s found k piece zero (some n) sc.after

/-- `fragment4` on a fragment that passes its tests (aligned, short enough,
a slot for it, an end that fits, no CE with Not-ECT) is `fragment4Rest`:
the offset-zero record is `newZero4` of a clone for offset 0 and none
otherwise, the end is the held one or, for a last fragment, its own. -/
theorem fragment4_rest {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (ihl total : Usize) (link : types.LinkCast)
    (call : Fragment4Call bytes s packet ihl total link)
    (aligned : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))))
    (fits : 20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤
      IpSpec.limit4 (conf s.config Q S F H))
    (room : IpSpec.Available (conf s.config Q S F H) m (IpSpec.key4 (octets (bytes packet))))
    (ends : ∀ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r →
      IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet))))
    (sl : Slice U8) (flags : U16) (start : U32) (length : Usize) (finish : U32)
    (src dst : U32) (pr : U8) (idn : U16) (found : Usize) (hd : reassembly.Hold)
    (i13 : U8) (sc : reassembly.Scan)
    (hsl : inst.coreconvertAsRefSelfSliceU8Inst.as_ref packet = ok sl)
    (hv : sl.val = bytes packet)
    (hf : wire.be16 sl 6#usize = ok flags)
    (more : ((flags &&& 8192#u16) != 0#u16) = FictionetSpec.Ip.v4MF (octets (bytes packet)))
    (hstart : UScalar.cast .U32 (flags &&& 8191#u16) * 8#u32 = ok start)
    (hlen : total - ihl = ok length) (hfin : start + UScalar.cast .U32 length = ok finish)
    (hsrc : wire.be32 sl 12#usize = ok src) (hdst : wire.be32 sl 16#usize = ok dst)
    (hpr : Slice.index_usize sl 9#usize = ok pr) (hidn : wire.be16 sl 4#usize = ok idn)
    (hfound : reassembly.Ip.slot_of inst s (.V4 src dst pr idn) = ok found)
    (hhold : reassembly.Ip.hold inst s found = ok hd)
    (hi13 : Slice.index_usize sl 1#usize = ok i13)
    (hscan : reassembly.scan inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain
        (UScalar.cast .U64 start) (UScalar.cast .U64 finish) (i13 &&& 3#u8) = ok sc)
    (lengthV : length.val = (IpSpec.piece4 (octets (bytes packet))).bytes.length)
    (finishV : finish.val = (IpSpec.piece4 (octets (bytes packet))).finish)
    (lastV : hd.last.map (·.val) = (m.lookup (IpSpec.key4 (octets (bytes packet)))).bind (·.last))
    (foundV : S.val ≤ found.val ↔ m.lookup (IpSpec.key4 (octets (bytes packet))) = none)
    (endV : (IpSpec.piece4 (octets (bytes packet))).finish < sc.held_end.val ↔
        ∃ f ∈ heldFrags m (octets (bytes packet)),
          (IpSpec.piece4 (octets (bytes packet))).finish < f.finish)
    (unmixed : ¬ sc.seen &&& 9#u8 = 9#u8) :
    ∃ zero : Option (engine.Zero B),
      (start.val = 0 → ∃ t, bytes t = bytes packet ∧
        zero = some (newZero4 t ihl total pr
          (IpSpec.mayReport4 (conf s.config Q S F H) (IpSpec.datagram4 (octets (bytes packet)))
            (linkCast link)) (linkCast link != .unicast))) ∧
      (start.val ≠ 0 → zero = none) ∧
      reassembly.Ip.fragment4 inst s packet ihl total link =
        fragment4Rest inst s found (.V4 src dst pr idn)
          (newPiece4 packet ihl total start (FictionetSpec.Ip.v4MF (octets (bytes packet)))
            (i13 &&& 3#u8) (UScalar.cast .U32 hd.chain.len))
          zero (if FictionetSpec.Ip.v4MF (octets (bytes packet)) then hd.last else some finish)
          (zero.isSome || hd.has_zero) sc := by
  obtain ⟨r8, h8, h8v⟩ := ok_of_spec (UScalar.rem_spec length (y := 8#usize) (by simp))
  obtain ⟨c1, t, lim, ht, hlim, tle⟩ := shape_ok s _ length r8 finish h8v lengthV finishV aligned fits
  obtain ⟨k, hk', hkv⟩ := slot_limit_spec inst s
  obtain ⟨-, xs, holdS, -, inSlots, -⟩ := rel.slots
  have notFull : ¬ (S.val ≤ found.val ∧ k.val ≤ s.slot_chain.len.val) := by
    rintro ⟨big, many⟩
    rcases room with present | free
    · exact present (foundV.mp big)
    · rw [hkv, holdS.length, inSlots.length_eq] at many
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le free many)
  obtain ⟨atEnd, noneAfter⟩ := ends_pass m _ hd sc finish finishV lastV endV ends
  have c64 : (UScalar.cast .U64 finish).val = finish.val := by
    rw [UScalar.cast_val_eq]; have := finish.hBounds; simp at this ⊢; omega
  obtain ⟨s1, tc, lk, hs1, hmr, htc, htcv, hlk, lkv⟩ := zero_parts bytes laws s packet sl hv ihl total
    link call
  let zr : Option (engine.Zero B) :=
    if start = 0#u32 then
      some (newZero4 tc ihl total pr
        (IpSpec.mayReport4 (conf s.config Q S F H) (IpSpec.datagram4 (octets (bytes packet)))
          (linkCast link)) lk)
    else none
  have hz : (if start = 0#u32 then do
      let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sl
        { «end» := total }
      let reportable ← receive.Ip.may_report4 inst s s1 ihl link
      let t ← inst.corecloneCloneInst.clone packet
      let b ← core.cmp.PartialEq.ne.trait_default types.LinkCast.Insts.CoreCmpPartialEqLinkCast
        link types.LinkCast.Unicast
      ok (some ({ header := { buf := t, span := { start := 0#usize, «end» := ihl } },
                  next_header_field := 9#u32, next_header := pr,
                  invoking := { buf := t, span := { start := 0#usize, «end» := total } },
                  reportable, link_group := b } : engine.Zero B))
      else ok none) = ok zr := by
    by_cases z0 : start = 0#u32
    · simp [zr, z0, hs1, hmr, htc, hlk, newZero4]
    · simp [zr, z0]
  refine ⟨zr, fun z0 => ⟨tc, htcv, ?_⟩, fun z0 => ?_, ?_⟩
  · have : start = 0#u32 := UScalar.eq_of_val_eq (by simpa using z0)
    simp [zr, this, lkv]
  · have : start ≠ 0#u32 := fun e => z0 (by rw [e]; rfl)
    simp [zr, this]
  unfold reassembly.Ip.fragment4
  simp only [hsl, hf, lift, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, h8, more, bind_ok,
    c1, Bool.false_eq_true, ↓reduceIte, ht, hlim, hk', hhold, hi13, hscan]
  have notLe : ¬ t.val > lim.val := Nat.not_lt.mpr tle
  simp only [gt_iff_lt, UScalar.lt_equiv, notLe, ↓reduceIte, decide_eq_true_eq, notFull,
    Bool.and_eq_true, UScalar.le_equiv]
  rw [hz]
  clear_value zr
  simp only [bind_ok, unmixed, ↓reduceIte, c64]
  cases hl : hd.last with
  | none =>
    cases mf : FictionetSpec.Ip.v4MF (octets (bytes packet))
    · have le := noneAfter mf
      cases zr <;> simp [Nat.not_lt.mpr le, fragment4Rest, newPiece4]
    · cases zr <;> simp [fragment4Rest, newPiece4]
  | some n =>
    obtain ⟨le, eq⟩ := atEnd n hl
    cases mf : FictionetSpec.Ip.v4MF (octets (bytes packet))
    · have le' : ¬ n.val < sc.held_end.val := by
        rw [← eq mf]; exact Nat.not_lt.mpr (noneAfter mf)
      cases zr <;> simp [le', eq mf, fragment4Rest, newPiece4]
    · cases zr <;> simp [Nat.not_lt.mpr le, fragment4Rest, newPiece4]

/-- `first_of` hands back a copy of the header of the offset-zero record
`zr`: the new one, or the one the reassembly in row `found` holds. -/
theorem first_of_header {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (found : Usize) (zero : Option (engine.Zero B))
    (zr : engine.Zero B)
    (which : zero = some zr ∨ (zero = none ∧ ∃ r, types.Links.get s.slots found = ok (some r) ∧
      r.zero = some zr)) :
    ∃ fst, reassembly.Ip.first_of inst s found zero = ok (some fst) ∧
      held bytes fst.header = held bytes zr.header ∧
      (HeldIn bytes zr.header → HeldIn bytes fst.header) := by
  obtain ⟨h, hh, hhv, hhin⟩ := held_clone bytes laws zr.header
  obtain ⟨h1, hh1, -, -⟩ := held_clone bytes laws zr.invoking
  refine ⟨⟨h, UScalar.cast UScalarTy.Usize zr.next_header_field, zr.next_header, h1,
    zr.reportable⟩, ?_, hhv, hhin⟩
  rcases which with rfl | ⟨rfl, r, get, hz⟩
  · simp [reassembly.Ip.first_of, hh, hh1, lift]
  · simp [reassembly.Ip.first_of, get, hz, hh, hh1, lift]

/-- RFC 791 3.2, `Receive4.finishOversize`: a fragment that completes its
datagram, whose offset-zero header makes it longer than the receive limit,
frees the reassembly. -/
theorem fragment4_finishOversize {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (packet : B) (ihl total : Usize)
    (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (aligned : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))))
    (fits : 20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤
      IpSpec.limit4 (conf s.config Q S F H))
    (room : IpSpec.Available (conf s.config Q S F H) m (IpSpec.key4 (octets (bytes packet))))
    (ends : ∀ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r →
      IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet))))
    (compatible : ∃ code, IpSpec.ReassemblyEcn
      (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)).fragments
        code)
    (n : Nat) (z : IpSpec.Zero)
    (done : IpSpec.Finished
      (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)) n z)
    (oversize : IpSpec.limit4 (conf s.config Q S F H) < z.header.length + n) :
    Fragment4Step bytes inst s m packet ihl total link := by
  obtain ⟨sl, flags, start, length, finish, src, dst, pr, idn, found, hd, fs, i13, sc, hsl, hv, hf,
    more, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, hhold, hi13, hscan, startV, lengthV,
    finishV, hk, holdF, perm, lastV, zeroV, foundV, frees, row0, reachV, endV, seenV, -, -, -, -, -⟩ :=
    fragment4_setup bytes laws s m rel kept.ecn kept.fragmentEnd packet ihl total link call
  have unmixed : ¬ sc.seen &&& 9#u8 = 9#u8 := by
    rw [seenV, ← accumulated4_fragments (conf s.config Q S F H) m _ (linkCast link)]
    obtain ⟨code, ok⟩ := compatible
    exact not_mixed ok
  obtain ⟨zero, newZ, noZ, run⟩ := fragment4_rest bytes laws s m rel packet ihl total link call
    aligned fits room ends sl flags start length finish src dst pr idn found hd i13 sc hsl hv hf
    more hstart hlen hfin hsrc hdst hpr hidn hfound hhold hi13 hscan lengthV finishV lastV foundV
    endV unmixed
  obtain ⟨lastN, cover, zeroZ⟩ := done
  -- The engine's end is the spec's `n`.
  have lastR : ∃ nr : U32, (if FictionetSpec.Ip.v4MF (octets (bytes packet)) then hd.last
      else some finish) = some nr ∧ nr.val = n := by
    rw [accumulated4_last] at lastN
    unfold IpSpec.FinalEnd at lastN
    have pm : (IpSpec.piece4 (octets (bytes packet))).more = FictionetSpec.Ip.v4MF (octets (bytes packet)) := rfl
    cases mf : FictionetSpec.Ip.v4MF (octets (bytes packet))
    · simp only [pm, mf] at lastN
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at lastN
      refine ⟨finish, rfl, ?_⟩
      rw [finishV, ← lastN]
    · simp only [pm, mf] at lastN
      simp only [↓reduceIte] at lastN ⊢
      rw [lastN] at lastV
      cases hl : hd.last with
      | none => rw [hl] at lastV; cases lastV
      | some nr =>
        rw [hl] at lastV
        exact ⟨nr, rfl, Option.some.inj lastV⟩
  obtain ⟨nr, hnr, nrV⟩ := lastR
  -- The data reaches the end.
  have reached : nr.val ≤ sc.reach.val := by
    rw [reachV, nrV]
    obtain ⟨n', lastN', cov⟩ := cover
    rw [lastN] at lastN'
    cases lastN'
    rw [accumulated4_fragments] at cov
    exact cov
  -- The offset-zero record: the new one, or the held one; its header is `z`'s.
  have zeroAcc := zeroZ
  rw [accumulated4_zero] at zeroZ
  obtain ⟨zr, which, hin, hlenZ, short⟩ : ∃ zr : engine.Zero B,
      (zero = some zr ∨ (zero = none ∧ ∃ r, types.Links.get s.slots found = ok (some r) ∧
        r.zero = some zr)) ∧ HeldIn bytes zr.header ∧
      (held bytes zr.header).length = z.header.length ∧ z.header.length ≤ 60 := by
    by_cases z0 : start.val = 0
    · obtain ⟨tc, htcv, hzr⟩ := newZ z0
      have st : (IpSpec.piece4 (octets (bytes packet))).start = 0 := by rw [← startV]; exact z0
      simp only [IpSpec.zeroIf4, st, ↓reduceIte, Option.some.injEq] at zeroZ
      obtain ⟨len20, -, ihl5, ihlTotal, totalLen, -⟩ := call.wf
      have plen : (octets (bytes packet)).length = (bytes packet).length := octets_length _
      have ihlV := call.ihl
      have ihl16 : FictionetSpec.Ip.v4Ihl (octets (bytes packet)) < 16 := by
        unfold FictionetSpec.Ip.v4Ihl; omega
      refine ⟨_, .inl hzr, ⟨by simp [newZero4], by simp [newZero4, htcv]; omega⟩, ?_, ?_⟩
      · rw [← zeroZ]
        simp only [newZero4, held_range, htcv, IpSpec.zero4of, IpSpec.header4]
        simp [ihlV]
      · rw [← zeroZ]
        simp only [IpSpec.zero4of, IpSpec.header4, List.length_take]
        omega
    · have nz := noZ z0
      have st : (IpSpec.piece4 (octets (bytes packet))).start ≠ 0 := by rw [← startV]; exact z0
      simp only [IpSpec.zeroIf4, st, ↓reduceIte] at zeroZ
      obtain ⟨ro, get, roZ, roIn⟩ := row0
      rw [zeroZ] at roZ
      cases ro with
      | none => cases roZ
      | some r =>
        cases hrz : r.zero with
        | none => rw [Option.bind_some, hrz] at roZ; cases roZ
        | some zr =>
          rw [Option.bind_some, hrz] at roZ
          have zz : IpRust.zero bytes zr = z := Option.some.inj roZ
          obtain ⟨r', look', zr'⟩ : ∃ r', m.lookup (IpSpec.key4 (octets (bytes packet))) = some r' ∧
              r'.zero = some z := by
            cases look : m.lookup (IpSpec.key4 (octets (bytes packet))) with
            | none => rw [look] at zeroZ; cases zeroZ
            | some r' => rw [look] at zeroZ; exact ⟨r', rfl, zeroZ⟩
          obtain ⟨e, he, ek, er⟩ := IpSpec.lookup_mem look'
          obtain ⟨-, -, v4⟩ := kept.zeroStored e he z (by rw [er]; exact zr')
          obtain ⟨-, sh, -, -⟩ := v4 _ _ _ _ (by rw [ek]; rfl)
          refine ⟨zr, .inr ⟨nz, r, get, hrz⟩, (roIn r rfl zr hrz).1, ?_, sh⟩
          rw [← zz]
          simp [IpRust.zero]
  obtain ⟨fst, hfst, hfh, hfin'⟩ := first_of_header bytes laws s found zero zr which
  obtain ⟨head, hhead, headV⟩ := held_bytes bytes laws fst.header (hfin' hin)
  have headLen : head.val.length = z.header.length := by
    rw [← hlenZ, ← hfh, ← headV, octets_length]
  have hasZ : (zero.isSome || hd.has_zero) = true := by
    rcases which with e | ⟨-, r, get, hz⟩
    · simp [e]
    · obtain ⟨ro, get', roZ, -⟩ := row0
      rw [get] at get'
      simp only [ok.injEq] at get'; subst get'
      rw [zeroV]
      simp only [Bool.or_eq_true, Option.isSome_iff_exists]
      refine .inr ⟨IpRust.zero bytes zr, ?_⟩
      rw [← roZ]
      simp [hz]
  -- The engine frees the reassembly.
  obtain ⟨s1, ⟨c, l, ch, f, v, -, -, hfree, hs1, -⟩, rel1⟩ :=
    frees_rel bytes inst s m rel found _ frees
  have cfg1 : s1.config = s.config := by rw [hs1]
  have hstep : HandlesStep s s1 := by
    rw [hs1]; exact handlesStep_freed s _ l ch f v (HandlesStep.refl _)
  refine ⟨s1, ?_, cfg1, hstep, _, .accept (.packet4 m _ _ _ _ (.finishOversize m _ _ _ n z call.wf
      call.addressed call.clean call.fragmented (Or.inl rfl) fits room ends
      ⟨lastN, cover, zeroAcc⟩ oversize)
      (.done _ rel1.controls rel1.errors)) (by rw [← cfg1]; exact rel1.fits), rel1⟩
  rw [run, hnr]
  simp only [fragment4Rest, reached, hasZ, and_self, ↓reduceIte]
  rw [finish4_oversize inst s found _ zero nr sc fst hfst head hhead (by rw [headLen]; exact short)
    (by rw [headLen, nrV]; exact oversize)]
  simp [hfree]

/-! ## `keep`: the fragment joins its reassembly -/

/-- A chain holds one list. -/
theorem chainHolds_unique {T : Type} {N : Usize} {l : types.Links T N} {c : types.Chain}
    {xs ys : List T} (hx : ChainHolds l c xs) (hy : ChainHolds l c ys) : xs = ys := by
  apply List.ext_getElem
  · rw [← hx.length, ← hy.length]
  · intro k hk hk'
    obtain ⟨r, hr, hv⟩ := hx.items k hk
    obtain ⟨r', hr', hv'⟩ := hy.items k hk'
    rw [hr] at hr'
    cases hr'
    rw [hv] at hv'
    simpa using hv'

/-- The row `fragment4` adds is the spec's fragment (`piece4`). -/
theorem newPiece4_view {Q S F H : Usize} (s : engine.Ip B Q S F H) (packet : B)
    (ihl total : Usize) (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (start : U32) (code : U8) (arrival : U32)
    (startV : start.val = (IpSpec.piece4 (octets (bytes packet))).start)
    (codeV : code.val = (IpSpec.piece4 (octets (bytes packet))).ecn) :
    fragment bytes (newPiece4 packet ihl total start (FictionetSpec.Ip.v4MF (octets (bytes packet)))
      code arrival) = IpSpec.piece4 (octets (bytes packet)) := by
  have hihl := call.ihl
  have htotal := call.total
  simp only [fragment, newPiece4, held_range, startV, codeV]
  simp only [IpSpec.piece4, IpSpec.payload4, FictionetSpec.Ip.slice, hihl, htotal]

/-- The offset-zero record `fragment4` builds is the spec's (`zero4of`). -/
theorem newZero4_view {Q S F H : Usize} (s : engine.Ip B Q S F H) (packet t : B)
    (htv : bytes t = bytes packet) (ihl total : Usize) (link : types.LinkCast)
    (call : Fragment4Call bytes s packet ihl total link) (pr : U8)
    (prV : octet pr = (octets (bytes packet))[9]?.getD 0) :
    zero bytes (newZero4 t ihl total pr
        (IpSpec.mayReport4 (conf s.config Q S F H) (IpSpec.datagram4 (octets (bytes packet)))
          (linkCast link)) (linkCast link != .unicast)) =
      IpSpec.zero4of (conf s.config Q S F H) (octets (bytes packet)) (linkCast link) := by
  obtain ⟨len20, -, ihl5, ihlTotal, totalLen, -⟩ := call.wf
  have hihl := call.ihl
  have htotal := call.total
  have plen : (octets (bytes packet)).length = (bytes packet).length := octets_length _
  have n9 : 9 < (octets (bytes packet)).length := by omega
  have p9 : (octets (bytes packet))[9]?.getD 0 = (octets (bytes packet))[9] := by
    simp [List.getElem?_eq_getElem n9]
  have ihl9 : 9 < ihl.val := by omega
  have hdr : ((octets (bytes packet)).take ihl.val).set 9 (octet pr) =
      (octets (bytes packet)).take ihl.val := by
    rw [prV, p9]
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      rw [List.getElem_set]
      split
      · subst j; simp
      · rfl
  have prN : pr.val = FictionetSpec.Ip.v4Protocol (octets (bytes packet)) := by
    have := congrArg UInt8.toNat prV
    rw [p9, octet_toNat] at this
    simp only [FictionetSpec.Ip.v4Protocol, FictionetSpec.Ip.byteAt,
      List.getElem?_eq_getElem n9]
    simpa using this
  simp only [zero, newZero4, held_range, htv, IpSpec.zero4of, IpSpec.header4, IpSpec.datagram4,
    show (0#usize).val = 0 from rfl, Nat.sub_zero, List.drop_zero]
  rw [← hihl, ← htotal]
  simp only [show (9#u32).val = 9 from rfl, hdr, prN]

/-- RFC 791 3.2, `Receive4.keep`: a fragment that does not complete its
datagram joins its reassembly; when the engine has no fragment row, no
reassembly row or not the storage for it, the engine is left as it was
and no result of the transition fits (`Admitted.congested`). -/
theorem fragment4_keep {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (packet : B) (ihl total : Usize)
    (link : types.LinkCast) (call : Fragment4Call bytes s packet ihl total link)
    (aligned : IpSpec.Aligned (IpSpec.piece4 (octets (bytes packet))))
    (fits : 20 + (IpSpec.piece4 (octets (bytes packet))).finish ≤
      IpSpec.limit4 (conf s.config Q S F H))
    (room : IpSpec.Available (conf s.config Q S F H) m (IpSpec.key4 (octets (bytes packet))))
    (ends : ∀ r, m.lookup (IpSpec.key4 (octets (bytes packet))) = some r →
      IpSpec.EndFits r.fragments r.last (IpSpec.piece4 (octets (bytes packet))))
    (compatible : ∃ code, IpSpec.ReassemblyEcn
      (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)).fragments
        code)
    (incomplete : ∀ n z, ¬ IpSpec.Finished
      (accumulated4 (conf s.config Q S F H) m (octets (bytes packet)) (linkCast link)) n z) :
    Fragment4Step bytes inst s m packet ihl total link := by
  obtain ⟨sl, flags, start, length, finish, src, dst, pr, idn, found, hd, fs, i13, sc, hsl, hv, hf,
    more, hstart, hlen, hfin, hsrc, hdst, hpr, hidn, hfound, hhold, hi13, hscan, startV, lengthV,
    finishV, hk, holdF, perm, lastV, zeroV, foundV, frees, row0, reachV, endV, seenV, afterZ,
    afterP, owned, at_, codeV⟩ :=
    fragment4_setup bytes laws s m rel kept.ecn kept.fragmentEnd packet ihl total link call
  have unmixed : ¬ sc.seen &&& 9#u8 = 9#u8 := by
    rw [seenV, ← accumulated4_fragments (conf s.config Q S F H) m _ (linkCast link)]
    obtain ⟨code, ok⟩ := compatible
    exact not_mixed ok
  obtain ⟨zero, newZ, noZ, run⟩ := fragment4_rest bytes laws s m rel packet ihl total link call
    aligned fits room ends sl flags start length finish src dst pr idn found hd i13 sc hsl hv hf
    more hstart hlen hfin hsrc hdst hpr hidn hfound hhold hi13 hscan lengthV finishV lastV foundV
    endV unmixed
  obtain ⟨len20, -, ihl5, ihlTotal, totalLen, -⟩ := call.wf
  have plen : (octets (bytes packet)).length = (bytes packet).length := octets_length _
  have hihl := call.ihl
  have htotal := call.total
  -- Names for the spec side.
  set p := octets (bytes packet) with hp
  set cfg := conf s.config Q S F H with hcfg
  set acc := accumulated4 cfg m p (linkCast link) with hacc
  have tl : FictionetSpec.Ip.v4TotalLength p < 65536 := by
    unfold FictionetSpec.Ip.v4TotalLength FictionetSpec.Ip.be16 FictionetSpec.Ip.beNat
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
      List.cons_append, Nat.add_zero, show (2 : Nat) + 1 = 3 from rfl]
    have a := IpSpec.Interface.byteAt_lt p 2
    have b := IpSpec.Interface.byteAt_lt p 3
    omega
  let piece := newPiece4 packet ihl total start (FictionetSpec.Ip.v4MF p) (i13 &&& 3#u8)
    (UScalar.cast .U32 hd.chain.len)
  have pieceV : fragment bytes piece = IpSpec.piece4 p :=
    newPiece4_view bytes s packet ihl total link call start _ _ startV codeV
  -- The offset-zero record is the spec's.
  obtain ⟨pr9, hpr9, pr9v⟩ := ok_of_spec
    (Slice.index_usize_spec sl 9#usize (by simp [Slice.length]; rw [hv]; omega))
  rw [hpr] at hpr9
  simp only [ok.injEq] at hpr9
  subst hpr9
  have prV : octet pr = p[9]?.getD 0 := by
    rw [hp, ← hv]
    simp [octets, List.getElem?_eq_getElem (show 9 < sl.val.length by rw [hv]; omega), pr9v]
  have zeroMap : zero.map (IpRust.zero bytes) = IpSpec.zeroIf4 cfg p (linkCast link) (IpSpec.piece4 p) := by
    by_cases z0 : start.val = 0
    · obtain ⟨tc, htcv, hzr⟩ := newZ z0
      have st : (IpSpec.piece4 p).start = 0 := by rw [← startV]; exact z0
      rw [hzr, IpSpec.zeroIf4, Option.map_some]; simp only [st, ↓reduceIte]
      exact congrArg some (newZero4_view bytes s packet tc htcv ihl total link call pr prV)
    · have st : (IpSpec.piece4 p).start ≠ 0 := by rw [← startV]; exact z0
      rw [noZ z0, IpSpec.zeroIf4]; simp only [st, ↓reduceIte]
      rfl
  -- The end the engine passes is the spec's.
  set L : Option U32 := if FictionetSpec.Ip.v4MF p then hd.last else some finish with hL
  have lastAcc : L.map (·.val) = acc.last := by
    rw [hacc, accumulated4_last]
    unfold IpSpec.FinalEnd
    have pm : (IpSpec.piece4 p).more = FictionetSpec.Ip.v4MF p := rfl
    cases mf : FictionetSpec.Ip.v4MF p
    · simp only [hL, mf, pm, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      rw [finishV]
    · simp only [hL, mf, pm, ↓reduceIte]
      exact lastV
  -- The engine keeps the fragment: the data does not reach a known end
  -- with an offset-zero record in hand.
  have notDone : ∀ n : U32, L = some n → ¬ (n.val ≤ sc.reach.val ∧
      (zero.isSome || hd.has_zero) = true) := by
    rintro n hn ⟨reached, hasZ⟩
    have lastN : acc.last = some n.val := by rw [← lastAcc, hn]; rfl
    have zeroSome : ∃ z, acc.zero = some z := by
      rw [hacc, accumulated4_zero, ← zeroMap]
      cases hz : zero with
      | some zr => exact ⟨_, rfl⟩
      | none =>
        rw [hz] at hasZ
        simp only [Option.isSome_none, Bool.false_or] at hasZ
        rw [zeroV] at hasZ
        simp only [Option.map_none]
        exact Option.isSome_iff_exists.mp hasZ
    obtain ⟨z, hz⟩ := zeroSome
    refine incomplete n.val z ⟨lastN, ⟨n.val, lastN, ?_⟩, hz⟩
    rw [hacc, accumulated4_fragments]
    exact (reachV n.val).mp reached
  have toKeep : fragment4Rest inst s found (.V4 src dst pr idn) piece zero L
      (zero.isSome || hd.has_zero) sc =
      reassembly.Ip.keep inst s found (.V4 src dst pr idn) piece zero L sc.after := by
    cases hl : L with
    | none => rfl
    | some n =>
      simp only [fragment4Rest]
      simp only [notDone n hl, ↓reduceIte]
  -- `keep`'s premises.
  have keyV : key (.V4 src dst pr idn) = IpSpec.key4 p := hk
  have keptV : IpRust.kept bytes m (.V4 src dst pr idn) piece zero =
      m.put (IpSpec.key4 p) (some acc) := by
    unfold IpRust.kept
    rw [keyV, pieceV, zeroMap]
    rfl
  have heldLen : (heldFrags m p).length = fs.length := by
    rw [← perm.length_eq, List.length_map]
  have chainLt : hd.chain.len.val < 2 ^ 32 := by
    rw [holdF.length, ← heldLen]
    have fr := rel.fits.2.2.2.2.2.1
    rw [← hcfg] at fr
    have sz := rel.sizes.2.2
    have le : (heldFrags m p).length ≤ (m.slots.map (fun e => e.2.fragments.length)).sum := by
      cases look : m.lookup (IpSpec.key4 p) with
      | none => simp [heldFrags, look]
      | some r =>
        obtain ⟨e, he, -, rfl⟩ := IpSpec.lookup_mem look
        simp only [heldFrags, look, Option.map_some, Option.getD_some]
        exact List.le_sum_of_mem (List.mem_map_of_mem he)
    simp only [endRow] at sz
    have : cfg.fragmentRows = F.val := rfl
    omega
  have arrivalV : piece.arrival.val = (((m.lookup (key (.V4 src dst pr idn))).map
      (·.fragments)).getD []).length := by
    rw [keyV]
    show (UScalar.cast .U32 hd.chain.len).val = (heldFrags m p).length
    rw [UScalar.cast_val_eq, heldLen, ← holdF.length]
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt chainLt
  have lastK : L.map (·.val) = IpSpec.FinalEnd ((m.lookup (key (.V4 src dst pr idn))).bind (·.last))
      (fragment bytes piece) := by
    rw [lastAcc, keyV, pieceV, hacc, accumulated4_last]
  have placeK : ∀ r fs', found.val < S.val → s.slots.items.val[found.val]? = some (some r) →
      ChainHolds s.fragments r.fragments fs' →
      ((fs'.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length = 0 ∧
          F.val ≤ sc.after.val) ∨
        (0 < (fs'.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length ∧
          (rowsOf s.fragments r.fragments)[
            (fs'.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length - 1]? =
            some sc.after.val) := by
    intro r fs' lt item hold'
    have same := owned r lt item
    rw [same] at hold' ⊢
    obtain rfl := chainHolds_unique holdF hold'
    show ((before start.val fs).length = 0 ∧ F.val ≤ sc.after.val) ∨
      (0 < (before start.val fs).length ∧
        (rowsOf s.fragments hd.chain)[(before start.val fs).length - 1]? = some sc.after.val)
    by_cases z : (before start.val fs).length = 0
    · refine .inl ⟨z, ?_⟩
      rw [afterZ z, end_val]
      exact rel.sizes.2.2
    · exact .inr ⟨Nat.pos_of_ne_zero z, afterP (Nat.pos_of_ne_zero z)⟩
  have pieceIn : FragmentIn bytes piece := by
    show HeldIn bytes { buf := packet, span := { start := ihl, «end» := total } }
    refine ⟨?_, ?_⟩ <;> simp only <;> omega
  have pieceSmall : (held bytes piece.data).length ≤ 65535 := by
    show (held bytes { buf := packet, span := { start := ihl, «end» := total } }).length ≤ 65535
    rw [held_range]
    simp only [List.length_take, List.length_drop]
    omega
  have zeroIn : ∀ zr, zero = some zr → HeldIn bytes zr.header ∧ HeldIn bytes zr.invoking := by
    intro zr hz
    by_cases z0 : start.val = 0
    · obtain ⟨tc, htcv, hzr⟩ := newZ z0
      rw [hzr] at hz
      cases hz
      refine ⟨⟨by simp [newZero4], ?_⟩, ⟨by simp [newZero4], ?_⟩⟩ <;>
        simp only [newZero4, htcv] <;> omega
    · rw [noZ z0] at hz; cases hz
  have zeroSize : ∀ zr, zero = some zr →
      0 < (held bytes zr.header).length + (held bytes zr.invoking).length ∧
      (held bytes zr.header).length + (held bytes zr.invoking).length ≤ 262144 := by
    intro zr hz
    by_cases z0 : start.val = 0
    · obtain ⟨tc, htcv, hzr⟩ := newZ z0
      rw [hzr] at hz
      cases hz
      simp only [newZero4, held_range, htcv, List.length_take, List.length_drop, octets_length,
        show (0#usize).val = 0 from rfl, Nat.sub_zero]
      have i16 : FictionetSpec.Ip.v4Ihl p < 16 := by unfold FictionetSpec.Ip.v4Ihl; omega
      constructor <;> omega
    · rw [noZ z0] at hz; cases hz
  -- The spec's transition to the kept state.
  have tr : IpSpec.Transition cfg m (.packet4 p (linkCast link)) (m.put (IpSpec.key4 p) (some acc)) :=
    .packet4 m _ _ _ _ (.keep m _ _ _ call.wf call.addressed call.clean call.fragmented (Or.inl rfl)
      fits room ends incomplete) (.done _ rel.controls rel.errors)
  have fresh' : IpSpec.Fresh cfg (IpRust.kept bytes m (.V4 src dst pr idn) piece zero) := by
    rw [keptV]; exact IpSpec.transition_fresh rel.valid tr rel.freshSlots
  have headers' : ∀ e ∈ (IpRust.kept bytes m (.V4 src dst pr idn) piece zero).slots,
      IpSpec.ZeroHasHeader e := by
    rw [keptV]
    refine IpSpec.put_zeroHeaders m _ _ rel.zeroHeaders ?_
    rintro r ⟨⟩ z hz
    simp only at hz
    rw [hacc, accumulated4_zero] at hz
    cases hzi : IpSpec.zeroIf4 cfg p (linkCast link) (IpSpec.piece4 p) with
    | some z' =>
      rw [hzi] at hz
      cases hz
      have : IpSpec.zeroIf4 cfg p (linkCast link) (IpSpec.piece4 p) =
          some (IpSpec.zero4of cfg p (linkCast link)) := by
        unfold IpSpec.zeroIf4 at hzi ⊢
        split at hzi
        · rename_i h; simp only [h, ↓reduceIte]
        · cases hzi
      rw [this] at hzi
      cases hzi
      simp only [IpSpec.key4, IpSpec.headerOf, IpSpec.zero4of, IpSpec.datagram4, List.length_take]
      omega
    | none =>
      rw [hzi] at hz
      cases look : m.lookup (IpSpec.key4 p) with
      | none => rw [look] at hz; cases hz
      | some r0 =>
        rw [look] at hz
        obtain ⟨e, he, ek, er⟩ := IpSpec.lookup_mem look
        have := rel.zeroHeaders e he z (by rw [er]; exact hz)
        rw [ek] at this
        exact this
  obtain ⟨s', hkeep, cfg', handles, out⟩ := keep_spec bytes inst s m rel found (.V4 src dst pr idn)
    piece zero L sc.after (by rw [keyV]; exact room) (by rw [keyV]; exact at_) pieceIn pieceSmall
    zeroIn zeroSize arrivalV lastK placeK fresh' headers'
  rw [keptV] at out
  have stepR : reassembly.Ip.fragment4 inst s packet ihl total link = ok (true, s') := by
    rw [run, toKeep, hkeep]
  rcases out with rel' | ⟨rfl, full⟩
  · exact ⟨s', stepR, cfg', handles, _, .accept tr (by rw [← cfg']; exact rel'.fits), rel'⟩
  · refine ⟨s', stepR, rfl, HandlesStep.refl _, m, .congested trivial ⟨_, tr⟩ ?_, rel⟩
    rintro ⟨after, tr', fit⟩
    apply full
    -- With `aligned`, `fits`, `ends`, `compatible` and `incomplete`, the
    -- only transition is `keep` with the fragment itself, to the kept state.
    have notIrr : ¬ IpSpec.Irregular4 cfg m p := by
      rintro (h | h | ⟨r, look, bad⟩)
      · exact h aligned
      · omega
      · exact bad (ends r look)
    have shapeEq : ∀ g, IpSpec.Shaped4 (IpSpec.piece4 p) g → g = IpSpec.piece4 p :=
      fun g h => h.elim id (fun h' => absurd aligned h'.1)
    have drainDone : ∀ k v y, IpSpec.IcmpDrain cfg (m.put k v) y → y = m.put k v := by
      intro k v y d
      cases d with
      | done => rfl
      | control _ _ _ _ _ head => rw [show (m.put k v).controls = [] from rel.controls] at head; cases head
      | error _ _ _ _ _ head => rw [show (m.put k v).errors = [] from rel.errors] at head; cases head
    cases tr' with
    | packet4 =>
      cases ‹IpSpec.Receive4 _ _ _ _ _› with
      | malformed => exact absurd call.wf ‹¬ IpSpec.WellFormed4 _›
      | misaddressed => exact absurd call.addressed ‹¬ IpSpec.Addressed4 _ _ _›
      | badOption =>
        exact absurd (call.clean.1.symm.trans ‹IpSpec.optionsFault4 _ = some _›) (by simp)
      | sourceRouteFailed =>
        exact absurd (call.clean.2.symm.trans ‹IpSpec.routeOpen4 _ = true›) (by simp)
      | whole =>
        exact absurd ‹FictionetSpec.Ip.v4MF _ = false ∧ FictionetSpec.Ip.v4FragmentOffset _ = 0›
          call.fragmented
      | full =>
        have occupied : _ ≤ m.slots.length := ‹_ ≤ m.slots.length›
        rcases room with present | free
        · exact absurd ‹m.lookup _ = none› present
        · exact absurd (Nat.lt_of_lt_of_le free occupied) (Nat.lt_irrefl _)
      | irregularDrop => exact absurd ‹IpSpec.Irregular4 _ m _› notIrr
      | irregularAbandon => exact absurd ‹IpSpec.Irregular4 _ m _› notIrr
      | keep =>
        obtain rfl := shapeEq _ ‹IpSpec.Shaped4 (IpSpec.piece4 _) _›
        obtain rfl := drainDone _ _ _ ‹IpSpec.IcmpDrain _ (IpSpec.Machine.put _ _ _) _›
        exact fit
      | ecnConflict =>
        obtain rfl := shapeEq _ ‹IpSpec.Shaped4 (IpSpec.piece4 _) _›
        obtain ⟨c, h⟩ := compatible
        exact absurd h (‹∀ code, ¬ IpSpec.ReassemblyEcn _ code› c)
      | finish =>
        obtain rfl := shapeEq _ ‹IpSpec.Shaped4 (IpSpec.piece4 _) _›
        exact absurd ‹IpSpec.Finished _ _ _› (incomplete _ _)
      | finishOversize =>
        obtain rfl := shapeEq _ ‹IpSpec.Shaped4 (IpSpec.piece4 _) _›
        exact absurd ‹IpSpec.Finished _ _ _› (incomplete _ _)
    | finishFull4 =>
      obtain rfl := shapeEq _ ‹IpSpec.Shaped4 (IpSpec.piece4 _) _›
      exact absurd ‹IpSpec.Finished _ _ _› (incomplete _ _)

end Fragment4

end IpRust

#print axioms IpRust.scan_spec
#print axioms IpRust.reachOf_iff
#print axioms IpRust.fragment4_front
#print axioms IpRust.fragment4_held
#print axioms IpRust.fragment4_setup
#print axioms IpRust.ends_pass
#print axioms IpRust.fragment4_irregularShape
#print axioms IpRust.fragment4_full
#print axioms IpRust.fragment4_irregularEnd
#print axioms IpRust.fragment4_ecnConflict
#print axioms IpRust.fragment4_rest
#print axioms IpRust.first_of_header
#print axioms IpRust.fragment4_finishOversize
#print axioms IpRust.chainHolds_unique
#print axioms IpRust.newZero4_view
#print axioms IpRust.fragment4_keep
