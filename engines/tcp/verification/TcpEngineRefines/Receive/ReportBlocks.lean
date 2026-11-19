import TcpEngineRefines.Receive.ReceiveText
import TcpEngineRefines.Receive.RunScan
import TcpEngineRefines.Receive.BlockRuns
import TcpEngineRefines.ReportCount
import TcpEngineRefines.Report

/-! # `report_blocks` against `TcpSpec.reportBlocks`

RFC 2018 section 4, both sides. The spec lists the block containing the
segment that triggered the report, then the blocks it reported last time
that are still held, then every held block, each once, as many as fit
(`(first ++ recent ++ blocks).eraseDups.take count`). The engine never
builds the list of held blocks: it scans the held bits of its window
(`run_at` for the trigger and for each block of the history, `run_from`
for the fill) and adds each block it finds with `add_block`.

- `held_iff`: a position is held exactly when its slot's bit is set and it
  lies between the next position and the window's end.
- `run_at_view`, `hist_block_view`: the scans' answers are the spec's
  `find?` answers on `heldBlocks` (`BlockRuns`).
- `history_loop_spec`, `fill_loop_spec`: the two loops add the spec's
  `recent` and then `heldBlocks`, in order.
- `report_blocks_spec`: the whole list.

One premise beyond the relation: every block of the history is nonempty
(`hist`). The spec's `recent` test (`b.1 ≤ old.1 ∧ old.2 ≤ b.2`) and the
engine's (the block containing `old.1` reaches `old.2`) agree only on
nonempty ranges; the history holds only blocks this receiver reported, so
it is a spec invariant (`TcpSpec.Ready`, fork S).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-! ## Positions as the spec's -/

/-- An engine block in the spec's positions (`rpos`). -/
def unpos (x : U64 × U64) : Int × Int := ((x.1.val : Int) - 2 ^ 32, (x.2.val : Int) - 2 ^ 32)

theorem unpos_inj : Function.Injective unpos := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [unpos, Prod.mk.injEq] at h
  have e1 : a1 = b1 := UScalar.eq_of_val_eq (by omega)
  have e2 : a2 = b2 := UScalar.eq_of_val_eq (by omega)
  rw [e1, e2]

theorem mem_map_unpos (l : List (U64 × U64)) (b : U64 × U64) :
    unpos b ∈ l.map unpos ↔ b ∈ l := by
  constructor
  · intro h
    obtain ⟨x, hx, e⟩ := List.mem_map.mp h
    rw [← unpos_inj e]
    exact hx
  · exact List.mem_map_of_mem

theorem map_addBlock (c : Nat) (l : List (U64 × U64)) (b : U64 × U64) :
    (addBlock c l b).map unpos = addBlock c (l.map unpos) (unpos b) := by
  unfold addBlock
  by_cases h : c ≤ l.length ∨ 4 ≤ l.length ∨ b ∈ l
  · have h' : c ≤ (l.map unpos).length ∨ 4 ≤ (l.map unpos).length ∨ unpos b ∈ l.map unpos := by
      rwa [List.length_map, mem_map_unpos]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  · have h' : ¬ (c ≤ (l.map unpos).length ∨ 4 ≤ (l.map unpos).length ∨
        unpos b ∈ l.map unpos) := by
      rwa [List.length_map, mem_map_unpos]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      List.map_append]
    rfl

/-- Once the list holds `count` blocks, adding more changes nothing. -/
theorem foldl_addBlock_full {α : Type} [DecidableEq α] (c : Nat) :
    ∀ (xs l : List α), c ≤ l.length → xs.foldl (addBlock c) l = l
  | [], _, _ => rfl
  | x :: xs, l, h => by
    rw [List.foldl_cons]
    have e : addBlock c l x = l := by
      unfold addBlock
      simp only [h, true_or, ↓reduceIte]
    rw [e]
    exact foldl_addBlock_full c xs l h

theorem take_take_length {α : Type} (l : List α) (n : Nat) :
    l.take (l.take n).length = l.take n := by
  rw [List.length_take]
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]

/-- The history as the spec's: `rpos` on both ends of each block. -/
theorem forall2_unpos {l : List (U64 × U64)} {m : List (Int × Int)}
    (h : List.Forall₂ (fun x p => rpos x.1 p.1 ∧ rpos x.2 p.2) l m) : l.map unpos = m := by
  induction h with
  | nil => rfl
  | @cons x p xs ps hp _ ih =>
    rw [List.map_cons, ih]
    congr 1
    obtain ⟨h1, h2⟩ := hp
    unfold rpos at h1 h2
    exact Prod.ext (by simp only [unpos]; omega) (by simp only [unpos]; omega)

/-! ## The held positions as the window's bits -/

variable {N WORDS : Usize}

/-- A position is held exactly when its slot's bit is set and it lies
between the next position and the window's end. -/
theorem held_iff {w : receive.Window N WORDS} {t : TcpSpec.Tcb} (v : WindowView w t) (p : Int) :
    (∃ e ∈ t.held, e.1 = p) ↔ ∃ q : Nat, w.start.val + w.ready.val ≤ q ∧
      q < w.start.val + N.val ∧ bitOf w.held.val (q % N.val) = true ∧ p = (q : Int) - 2 ^ 32 := by
  have hr := v.shape.ready_le
  have e1 : (∃ e ∈ t.held, e.1 = p) ↔ p ∈ (heldList w).map Prod.fst := by
    rw [← (v.held.map Prod.fst).mem_iff, List.mem_map]
  rw [e1]
  unfold heldList
  rw [heldFrom_mem]
  constructor
  · rintro ⟨q, h1, h2, h3, h4⟩
    exact ⟨q, h1, by omega, h3, h4⟩
  · rintro ⟨q, h1, h2, h3, h4⟩
    exact ⟨q, h1, by omega, h3, h4⟩

theorem held_nat {w : receive.Window N WORDS} {t : TcpSpec.Tcb} (v : WindowView w t) (q : Nat) :
    (∃ e ∈ t.held, e.1 = (q : Int) - 2 ^ 32) ↔ w.start.val + w.ready.val ≤ q ∧
      q < w.start.val + N.val ∧ bitOf w.held.val (q % N.val) = true := by
  rw [held_iff v]
  constructor
  · rintro ⟨q', h1, h2, h3, h4⟩
    have e : q' = q := by omega
    subst e
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨q, h1, h2, h3, rfl⟩

/-- The next position is never held: text there is taken at once. -/
theorem floor_not_held {w : receive.Window N WORDS} {t : TcpSpec.Tcb} (v : WindowView w t)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) :
    ¬ ∃ e ∈ t.held, e.1 = ((w.start.val + w.ready.val : Nat) : Int) - 2 ^ 32 := by
  rintro ⟨e, he, h⟩
  have h1 := above e he
  have h2 := v.next
  unfold nextPos at h2
  split at h2 <;> omega

/-! ## The scans against `heldBlocks` -/

/-- `run_at` is the spec's `find?` of the block containing a position. -/
theorem run_at_view {w : receive.Window N WORDS} {t : TcpSpec.Tcb} (v : WindowView w t)
    (x floor limit : U64) (hf : floor.val = w.start.val + w.ready.val)
    (hl : limit.val = w.start.val + N.val) :
    ∃ o, receive.Window.run_at w x floor limit = ok o ∧
      o.map unpos = (TcpSpec.heldBlocks t).find?
        (fun b => b.1 ≤ (x.val : Int) - 2 ^ 32 && (x.val : Int) - 2 ^ 32 < b.2) := by
  have br := heldBlocks_blockRuns t
  obtain ⟨o, ho, hnone, hsome⟩ := run_at_spec w v.shape x floor limit
  refine ⟨o, ho, ?_⟩
  cases o with
  | none =>
    have nh : ¬ ∃ e ∈ t.held, e.1 = (x.val : Int) - 2 ^ 32 := by
      rw [held_nat v, ← hf, ← hl]
      exact hnone.mp rfl
    rw [br.find_cover_none nh]
    rfl
  | some lr =>
    obtain ⟨l, r⟩ := lr
    obtain ⟨fl, lx, xr, rl, inside, left, right⟩ := hsome l r rfl
    have mem : ((l.val : Int) - 2 ^ 32, (r.val : Int) - 2 ^ 32) ∈ TcpSpec.heldBlocks t := by
      apply br.mem_of_run (by omega)
      · intro q h1 h2
        have := (held_nat v (Int.toNat (q + 2 ^ 32))).mpr
          ⟨by omega, by omega, inside _ (by omega) (by omega)⟩
        have e : ((Int.toNat (q + 2 ^ 32) : Nat) : Int) - 2 ^ 32 = q := by omega
        rw [e] at this
        exact this
      · rintro hh
        obtain ⟨q, h1, h2, h3, h4⟩ := (held_iff v _).mp hh
        have hq : q = l.val - 1 := by omega
        rw [hq, left (by omega)] at h3
        exact Bool.false_ne_true h3
      · rintro hh
        obtain ⟨q, h1, h2, h3, h4⟩ := (held_iff v _).mp hh
        have hq : q = r.val := by omega
        rw [hq, right (by omega)] at h3
        exact Bool.false_ne_true h3
    rw [br.find_cover mem ⟨by omega, by omega⟩]
    rfl

/-- `history_block`, read only through the history and the window. -/
def histBlock (h : Array (U64 × U64) 4#usize) (w : receive.Window N WORDS) (i : Usize)
    (floor limit : U64) : Result (Option (U64 × U64)) := do
  let p ← Array.index_usize h i
  let (left, _) := p
  let (_, right) := p
  let o ← receive.Window.run_at w left floor limit
  match o with
  | none => ok none
  | some block =>
    let (_, i1) := block
    if right <= i1 then ok o else ok none

theorem history_block_eq {B S : Type _} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}
    (i1 : core.convert.AsRef B (Slice U8)) (i2 : core.convert.AsMut B (Slice U8))
    (i3 : core.clone.Clone B) (i4 : types.Services S B)
    (X : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (i : Usize)
    (floor limit : U64) :
    rules.Tcp.history_block i1 i2 i3 i4 X i floor limit =
      histBlock X.tcb.sack_history X.window i floor limit := rfl

/-- `history_block` is the spec's `recent` test on one block of the
history, for a nonempty block. -/
theorem hist_block_view {w : receive.Window N WORDS} {t : TcpSpec.Tcb} (v : WindowView w t)
    (h : Array (U64 × U64) 4#usize) (i : Usize) (y : U64 × U64) (hy : h.val[i.val]? = some y)
    (floor limit : U64)
    (hf : floor.val = w.start.val + w.ready.val) (hl : limit.val = w.start.val + N.val)
    (lt : (unpos y).1 < (unpos y).2) :
    ∃ o, histBlock h w i floor limit = ok o ∧
      o.map unpos = (TcpSpec.heldBlocks t).find? (fun b =>
        b.1 ≤ (unpos y).1 && (unpos y).2 ≤ b.2) := by
  have br := heldBlocks_blockRuns t
  have hi : i.val < h.val.length := by
    by_contra c
    rw [List.getElem?_eq_none (by omega)] at hy
    cases hy
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec h i hi)
  have exy : x = y := by
    rw [List.getElem?_eq_getElem hi] at hy
    rw [hxv]
    exact Option.some.inj hy
  subst exy
  rw [br.find_within _ lt]
  obtain ⟨xl, xr⟩ := x
  obtain ⟨o, ho, hov⟩ := run_at_view v xl floor limit hf hl
  have unfolded : histBlock h w i floor limit = (do
      let o ← receive.Window.run_at w xl floor limit
      match o with
      | none => ok none
      | some block => if xr ≤ block.2 then ok o else ok none) := by
    unfold histBlock
    simp only [hx, bind_ok]
    rfl
  rw [unfolded]
  simp only [ho, bind_ok]
  have e : (unpos (xl, xr)).1 = (xl.val : Int) - 2 ^ 32 := rfl
  rw [e, ← hov]
  cases o with
  | none => exact ⟨none, rfl, rfl⟩
  | some lr =>
    obtain ⟨l, r⟩ := lr
    simp only [Option.map_some, Option.bind_some]
    by_cases c : xr ≤ r
    · have c' : (unpos (xl, xr)).2 ≤ (unpos (l, r)).2 := by
        show (xr.val : Int) - 2 ^ 32 ≤ (r.val : Int) - 2 ^ 32
        have : xr.val ≤ r.val := c
        omega
      refine ⟨some (l, r), ?_, ?_⟩
      · show (if xr ≤ r then ok (some (l, r)) else ok none) = _
        simp only [c, ↓reduceIte]
      · simp only [c', ↓reduceIte, Option.map_some]
    · have c' : ¬ (unpos (xl, xr)).2 ≤ (unpos (l, r)).2 := by
        show ¬ (xr.val : Int) - 2 ^ 32 ≤ (r.val : Int) - 2 ^ 32
        have : ¬ xr.val ≤ r.val := c
        omega
      refine ⟨none, ?_, ?_⟩
      · show (if xr ≤ r then ok (some (l, r)) else ok none) = _
        simp only [c, ↓reduceIte]
      · simp only [c', ↓reduceIte, Option.map_none]

/-! ## The fill -/

/-- `reportBlocks`' fill: from the next position, `run_from` finds every
held block in order; each is added unless the list is full. `P` is what
was listed before (the trigger's block and the history's). -/
theorem fill_loop_spec {w : receive.Window N WORDS} {t : TcpSpec.Tcb} (v : WindowView w t)
    (limit : U64)
    (hl : limit.val = w.start.val + N.val) (count : Usize)
    (P : List (Int × Int)) :
    ∀ (d : Nat) (out : Array (U64 × U64) 4#usize) (len : Usize) (at' : U64)
      (pre rest : List (Int × Int)), rest.length = d →
      TcpSpec.heldBlocks t = pre ++ rest →
      (∀ b ∈ pre, b.2 ≤ (at'.val : Int) - 2 ^ 32) → (∀ b ∈ rest, (at'.val : Int) - 2 ^ 32 ≤ b.1) →
      (¬ ∃ e ∈ t.held, e.1 = (at'.val : Int) - 2 ^ 32) →
      w.start.val + w.ready.val ≤ at'.val → len.val ≤ 4 →
      (listed out len).map unpos = (P ++ pre).foldl (addBlock count.val) [] →
      ∃ out' len', rules.Tcp.report_blocks_loop1 w out len count limit at' = ok (out', len') ∧
        len'.val ≤ 4 ∧
        (listed out' len').map unpos = (P ++ TcpSpec.heldBlocks t).foldl (addBlock count.val) [] := by
  have br := heldBlocks_blockRuns t
  have size : ∀ (o : Array (U64 × U64) 4#usize) (n : Usize), n.val ≤ 4 →
      ((listed o n).map unpos).length = n.val := by
    intro o n hn
    have := o.property
    simp [listed, this, hn]
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro out len at' pre rest hd hB hpre hrest na fa hlen inv
  unfold rules.Tcp.report_blocks_loop1
  by_cases full : len < count
  · simp only [full, ↓reduceIte]
    obtain ⟨o, ho, hnone, hsome⟩ := run_from_loop_spec w v.shape limit at'
    simp only [receive.Window.run_from, ho, bind_ok]
    cases o with
    | none =>
      have nil : rest = [] := br.next_none hB hrest (by
        intro q hq hh
        obtain ⟨q', h1, h2, h3, h4⟩ := (held_iff v _).mp hh
        rw [hnone rfl q' (by omega) (by omega)] at h3
        exact Bool.false_ne_true h3)
      subst nil
      rw [List.append_nil] at hB
      exact ⟨out, len, rfl, hlen, by rw [inv, hB]⟩
    | some lr =>
      obtain ⟨l, r⟩ := lr
      obtain ⟨al, lr, rl, gap, inside, right⟩ := hsome l r rfl
      obtain ⟨rest', hr, hpre', hrest'⟩ := br.next hB hpre hrest na
        (l := (l.val : Int) - 2 ^ 32) (r := (r.val : Int) - 2 ^ 32) (by omega) (by omega)
        (by
          intro q h1 h2 hh
          obtain ⟨q', g1, g2, g3, g4⟩ := (held_iff v _).mp hh
          rw [gap q' (by omega) (by omega)] at g3
          exact Bool.false_ne_true g3)
        (by
          intro q h1 h2
          have := (held_nat v (Int.toNat (q + 2 ^ 32))).mpr
            ⟨by omega, by omega, inside _ (by omega) (by omega)⟩
          have e : ((Int.toNat (q + 2 ^ 32) : Nat) : Int) - 2 ^ 32 = q := by omega
          rw [e] at this
          exact this)
        (by
          rintro hh
          obtain ⟨q, h1, h2, h3, h4⟩ := (held_iff v _).mp hh
          have hq : q = r.val := by omega
          rw [hq, right (by omega)] at h3
          exact Bool.false_ne_true h3)
      obtain ⟨len1, out1, hadd, hv, hle⟩ := add_block_spec out len count (by omega) (l, r)
      simp only [hadd, bind_ok]
      have hB' : TcpSpec.heldBlocks t = (pre ++ [unpos (l, r)]) ++ rest' := by
        rw [hB, hr, List.append_assoc]
        rfl
      apply ih rest'.length (by rw [← hd, hr, List.length_cons]; omega) out1 len1 r
        (pre ++ [unpos (l, r)]) rest' rfl hB' hpre' hrest'
      · rintro hh
        obtain ⟨q, h1, h2, h3, h4⟩ := (held_iff v _).mp hh
        have hq : q = r.val := by omega
        rw [hq, right (by omega)] at h3
        exact Bool.false_ne_true h3
      · omega
      · exact hle
      · rw [hv, map_addBlock, inv]
        simp [List.foldl_append]
  · simp only [full, ↓reduceIte]
    refine ⟨out, len, rfl, hlen, ?_⟩
    have hc : count.val ≤ ((P ++ pre).foldl (addBlock count.val) []).length := by
      rw [← inv, size out len hlen]
      have : ¬ len.val < count.val := full
      omega
    rw [inv]
    conv_rhs => rw [hB, ← List.append_assoc, List.foldl_append]
    rw [foldl_addBlock_full _ _ _ hc]

/-! ## The history -/

/-- `reportBlocks`' `recent` test on one block. -/
def recentOf (t : TcpSpec.Tcb) (old : Int × Int) : Option (Int × Int) :=
  (TcpSpec.heldBlocks t).find? (fun b => b.1 ≤ old.1 && old.2 ≤ b.2)

/-- The history loop: for each block of the history, in order, the block
`history_block` finds is added. -/
theorem history_loop_spec
    {B : Type _} {S : Type _} {SLOTS : Std.Usize} {SENT : Std.Usize} {SACK_WORDS
    : Std.Usize} {RECV : Std.Usize} {RECV_WORDS : Std.Usize} {IPQ : Std.Usize}
    {USERQ : Std.Usize} {DEFER : Std.Usize} (coreconvertAsRefBSliceU8Inst :
    core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst :
    core.convert.AsMut B (Slice Std.U8)) (corecloneCloneInst : core.clone.Clone
    B) (typesServicesInst : types.Services S B) (i : Std.U64) (i1 : Std.U64)
    (i2 : Std.U64) (i3 : Std.U64) (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64)
    (i7 : Std.U64) (i8 : Std.U64) (i9 : Std.U64) (c : control.Congestion)
    (s : types.State) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (bsr : Bool) (b4 : Bool)
    (b5 : Bool) (b6 : Bool) (b7 : Bool) (b8 : Bool) (b9 : Bool) (i10 : Std.U8)
    (i11 : Std.U8) (i12 : Std.U64) (i13 : Std.U64) (o : Option Std.U16)
    (o1 : Option Std.U64) (o2 : Option Std.U64) (o3 : Option Std.U64)
    (o4 : Option Std.U64) (i14 : Std.U64) (i15 : Std.U64) (o5 : Option Std.U64)
    (tt : fictionet_core.timers.TimerTable 8#usize 8#usize) (i16 : Std.U64)
    (i17 : Std.U64) (i18 : Std.U64) (o6 : Option control.Timed) (i19 : Std.U64)
    (i20 : Std.U64) (t : fictionet_core.rtt.Tcp)
    (tc : fictionet_core.rtt.TcpConfig) (o7 : Option Std.U64)
    (o8 : Option (Std.U32 × Std.U64)) (o9 : Option Std.U32) (i21 : Std.U32)
    (i22 : Std.I128) (b10 : Bool) (b11 : Bool) (i23 : Std.U64)
    (o10 : Option Std.U64) (o11 : Option Std.U64)
    (a : Array (Std.U64 × Std.U64) 4#usize) (i24 : Std.Usize) (i25 : Std.U64)
    (i26 : Std.U64) (o12 : Option Std.U64) (o13 : Option types.Route)
    (b12 : Bool) (b13 : Bool) (b14 : Bool) (b15 : Bool) (b16 : Bool) (b17 : Bool)
    (b18 : Bool) (b19 : Bool) (b20 : Bool) (b21 : Bool) (b22 : Bool) (b23 : Bool)
    (b24 : Bool) (i27 : Std.U8) (i28 : Std.U8) (i29 : Std.U8) (i30 : Std.U64)
    (i31 : Std.U64) (o14 : Option Std.U64) (i32 : Std.U64) (i33 : Std.U64)
    (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U64) (i37 : Std.U64)
    (i38 : Std.U64) (i39 : Std.U64) (p : (Std.U64 × Std.U64))
    (p1 : (Std.U64 × Std.U64)) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
    (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
    (i47 : Std.U64) (sr : send.SentRing SENT) (r : send.Ranges B SLOTS)
    (w : receive.Window RECV RECV_WORDS) (s1 : send.Scoreboard SACK_WORDS)
    (q : fictionet_core.queue.Queue (types.IpOutput B) IPQ)
    (q1 : fictionet_core.queue.Queue (types.Notice B) USERQ)
    (a1 : Array (Option (rules.Fx B)) 24#usize) (i48 : Std.Usize)
    (a2 : Array (Option (types.Segment B)) DEFER) (i49 : Std.Usize)
    (i50 : Std.Usize) (o15 : Option (types.Segment B)) (t1 : S)
    (c1 : control.Choice) (i51 : Std.Usize) (b25 : Bool)
    (count : Std.Usize) (floor : Std.U64) (limit : Std.U64)
    (ts : TcpSpec.Tcb) (v : WindowView w ts) (hf : floor.val = w.start.val + w.ready.val)
    (hl : limit.val = w.start.val + RECV.val) (h24 : i24.val ≤ 4)
    (lt : ∀ h ∈ (a.val.take i24.val).map unpos, h.1 < h.2) (P : List (Int × Int)) :
    ∀ (d : Nat) (out : Array (U64 × U64) 4#usize) (len i52 : Usize), i24.val - i52.val = d →
      i52.val ≤ i24.val → len.val ≤ 4 →
      (listed out len).map unpos =
        (P ++ (((a.val.take i24.val).map unpos).take i52.val).filterMap (recentOf ts)).foldl
          (addBlock count.val) [] →
      ∃ out' len', rules.Tcp.report_blocks_loop0
        coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst corecloneCloneInst typesServicesInst i i1 i2
        i3 i4 i5 i6 i7 i8 i9 c s b b1 b2 b3 bsr b4 b5 b6 b7 b8 b9 i10 i11 i12 i13 o
        o1 o2 o3 o4 i14 i15 o5 tt i16 i17 i18 o6 i19 i20 t tc o7 o8 o9 i21 i22
        b10 b11 i23 o10 o11 a i24 i25 i26 o12 o13 b12 b13 b14 b15 b16 b17 b18 b19
        b20 b21 b22 b23 b24 i27 i28 i29 i30 i31 o14 i32 i33 i34 i35 i36 i37 i38
        i39 p p1 i40 i41 i42 i43 i44 i45 i46 i47 sr r w s1 q q1 a1 i48 a2 i49 i50
        o15 t1 c1 i51 b25 out len count floor limit i52
          = ok (out', len') ∧ len'.val ≤ 4 ∧
        (listed out' len').map unpos =
          (P ++ ((a.val.take i24.val).map unpos).filterMap (recentOf ts)).foldl
            (addBlock count.val) [] := by
  have size : a.val.length = 4 := by simp
  intro d
  induction d with
  | zero =>
    intro out len i52 hd hi hlen inv
    have e : i52.val = i24.val := by omega
    unfold rules.Tcp.report_blocks_loop0
    have hn : ¬ i52 < i24 := by
      intro c
      have : i52.val < i24.val := c
      omega
    simp only [hn, ↓reduceIte]
    refine ⟨out, len, rfl, hlen, ?_⟩
    rw [inv, List.take_of_length_le (by simp; omega)]
  | succ d ih =>
    intro out len i52 hd hi hlen inv
    have hlt : i52.val < i24.val := by omega
    have hc : i52 < i24 := hlt
    unfold rules.Tcp.report_blocks_loop0
    simp only [hc, ↓reduceIte, history_block_eq]
    have get : ((a.val.take i24.val).map unpos)[i52.val]'(by simp; omega) =
        unpos (a.val[i52.val]'(by omega)) := by
      simp
    obtain ⟨o, ho, hov⟩ := hist_block_view v a i52 _
      (List.getElem?_eq_getElem (by omega)) floor limit hf hl
      (by rw [← get]; exact lt _ (List.getElem_mem _))
    rw [ho, bind_ok]
    obtain ⟨i53, h53, h53v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := i52) (y := 1#usize) (by scalar_tac))
    have l53 : i53.val = i52.val + 1 := by rw [h53v]; rfl
    have step : (((a.val.take i24.val).map unpos).take i53.val).filterMap (recentOf ts) =
        (((a.val.take i24.val).map unpos).take i52.val).filterMap (recentOf ts) ++
          (o.map unpos).toList := by
      rw [l53, List.take_add_one, List.filterMap_append, getElem?_eq_getElem_of_lt (by simp; omega) get, hov]
      congr 1
    cases o with
    | none =>
      simp only [h53, bind_ok]
      exact ih out len i53 (by omega) (by omega) hlen (by
        rw [step, inv]
        simp)
    | some block =>
      obtain ⟨len1, out1, hadd, hv, hle⟩ := add_block_spec out len count (by omega) block
      simp only [hadd, bind_ok]
      refine exists_pair_bind (fun o l => o = out1 ∧ l = len1) ⟨out1, len1, rfl, rfl, rfl⟩ ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [h53, bind_ok]
      exact ih _ _ i53 (by omega) (by omega) hle (by
        rw [step, hv, map_addBlock, inv]
        simp [List.foldl_append])
where
  getElem?_eq_getElem_of_lt {l : List (Int × Int)} {i : Nat} {x : Int × Int} (hi : i < l.length)
      (h : l[i] = x) : l[i]? = some x := by
    rw [List.getElem?_eq_getElem hi, h]

/-! ## `report_blocks` -/

/-- A bind whose first step returns a value meeting `P`, followed by a step
that answers for every such value. -/
theorem exists_bind_ok {α γ δ : Type} {m : Result α} {k : α → Result (γ × δ)}
    (P : α → Prop) {R : γ → δ → Prop} (h : ∃ a, m = ok a ∧ P a)
    (hk : ∀ a, P a → ∃ c d, k a = ok (c, d) ∧ R c d) :
    ∃ c d, (m >>= k) = ok (c, d) ∧ R c d := by
  obtain ⟨a, hm, hp⟩ := h
  obtain ⟨c, d, hka, hr⟩ := hk a hp
  exact ⟨c, d, by rw [hm, bind_tc_ok]; exact hka, hr⟩

/-- `reportBlocks`' `first`. -/
def firstOf (t : TcpSpec.Tcb) : List (Int × Int) :=
  t.sackTrigger.toList.flatMap (fun pos =>
    ((TcpSpec.heldBlocks t).find? (fun b => b.1 ≤ pos && pos < b.2)).toList)

theorem reportBlocks_list (t : TcpSpec.Tcb) (wd : Bool) (hsp : t.sackPeer = true) :
    TcpSpec.reportBlocks t wd =
      (firstOf t ++ t.sackHistory.filterMap (recentOf t) ++ TcpSpec.heldBlocks t).eraseDups.take
        (blockBudget t wd) := by
  unfold TcpSpec.reportBlocks
  rw [hsp]
  rfl

/-- RFC 2018 section 4 (`TcpSpec.reportBlocks`), both sides: `report_blocks`
returns normally, lists at most four blocks, and they are the spec's, in
the spec's order, for every state the relation allows whose SACK history
holds nonempty blocks. -/
theorem report_blocks_spec {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}
    (W : World B S) {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER}
    {t : TcpSpec.Tcb} (body : Body W s t) (serves : W.Serves s.services)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) (hist : ∀ h ∈ t.sackHistory, h.1 < h.2)
    (wd : Bool) :
    ∃ out len, rules.Tcp.report_blocks W.asRef W.asMut W.clone W.services s wd = ok (out, len) ∧
      len.val ≤ 4 ∧ (listed out len).map unpos = TcpSpec.reportBlocks t wd := by
  have v := body.window
  have r := body.tcb
  have sh := v.shape
  have br := heldBlocks_blockRuns t
  have hH : (s.tcb.sack_history.val.take s.tcb.sack_history_len.val).map unpos = t.sackHistory :=
    forall2_unpos r.sackHistory
  unfold rules.Tcp.report_blocks
  rw [r.sackPeer]
  cases hsp : t.sackPeer
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, 0#usize, rfl, by simp, ?_⟩
    simp [listed, TcpSpec.reportBlocks, hsp]
  simp only [↓reduceIte, receive.Window.impl.held, bind_ok]
  by_cases h0 : s.window.held_count = 0#u64
  · simp only [h0, ↓reduceIte]
    have hnil : t.held = [] := by
      have e := v.held.length_eq
      rw [heldList_length _ sh, h0] at e
      exact List.length_eq_zero_iff.mp e
    have hb : TcpSpec.heldBlocks t = [] := by
      simp [TcpSpec.heldBlocks, hnil, TcpSpec.mergeBlocks]
    refine ⟨_, 0#usize, rfl, by simp, ?_⟩
    rw [reportBlocks_list t wd hsp]
    have f : firstOf t = [] := by
      unfold firstOf
      rw [hb]
      cases t.sackTrigger <;> rfl
    have rc : t.sackHistory.filterMap (recentOf t) = [] := by
      unfold recentOf
      rw [hb]
      simp
    rw [f, rc, hb]
    simp [listed]
  simp only [h0, ↓reduceIte]
  -- The count (`report_count`), the next position and the window's end.
  obtain ⟨cnt, hcnt, hcntv⟩ := report_count_read W body serves above wd
  have c4 : cnt.val ≤ 4 := by
    have hb4 : blockBudget t wd ≤ 4 := by
      unfold blockBudget
      exact le_trans (Nat.min_le_right _ _) (by split <;> omega)
    rw [hcntv, reportBlocks_length]
    split <;> omega
  have hcount : (UScalar.cast .Usize cnt).val = cnt.val := narrow cnt (by scalar_tac)
  obtain ⟨fl, hfl, hflv⟩ := add_ok s.window.start s.window.ready (by
    have := sh.room; have := sh.ready_le; scalar_tac)
  obtain ⟨lm, hlm, hlmv⟩ : ∃ lm : U64,
      rules.Tcp.held_limit W.asRef W.asMut W.clone W.services s = ok lm ∧
        lm.val = s.window.start.val + RECV.val := by
    unfold rules.Tcp.held_limit
    simp only [receive.Window.next, hfl, bind_ok, receive.Window.impl.ready]
    obtain ⟨d, hd, hdv, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := fl) (y := s.window.ready) (by omega))
    simp only [hd, bind_ok, lift]
    obtain ⟨z, hz, hzv⟩ := add_ok d (UScalar.cast .U64 RECV) (by
      rw [wide]; have := sh.room; have := sh.ready_le; scalar_tac)
    exact ⟨z, hz, by rw [hzv, wide, hdv, hflv]; omega⟩
  simp only [hcnt, bind_ok, lift, receive.Window.next, hfl, hlm]
  set count := UScalar.cast .Usize cnt with hcdef
  have c4' : count.val ≤ 4 := by omega
  have hl' : lm.val = s.window.start.val + RECV.val := hlmv
  -- The spec's list, and the length the engine reports.
  set L := firstOf t ++ t.sackHistory.filterMap (recentOf t) ++ TcpSpec.heldBlocks t with hL
  have spec := reportBlocks_list t wd hsp
  have final : ∀ out len, (listed out len).map unpos = L.foldl (addBlock count.val) [] →
      (listed out len).map unpos = TcpSpec.reportBlocks t wd := by
    intro out len h
    rw [h, spec]
    have f := addBlock_fold count.val c4' L []
    simp only [List.eraseDups_nil, List.take_nil, List.nil_append] at f
    rw [f, hcount, hcntv, spec, take_take_length]
  have lt : ∀ h ∈ (s.tcb.sack_history.val.take s.tcb.sack_history_len.val).map unpos, h.1 < h.2 := by
    rw [hH]; exact hist
  -- The trigger's block (`first`).
  have l0 : listed (Array.repeat 4#usize (0#u64, 0#u64)) 0#usize = [] := by simp [listed]
  refine exists_bind_ok (fun x => x.2.2.val ≤ 4 ∧
      (listed x.2.1 x.2.2).map unpos = (firstOf t).foldl (addBlock count.val) []) ?_ ?_
  · cases htr : s.tcb.sack_trigger with
    | none =>
      have ts : t.sackTrigger = none := by
        cases h : t.sackTrigger with
        | none => rfl
        | some p =>
          obtain ⟨x, hx, -⟩ := (r.sackTrigger p).mp h
          rw [htr] at hx
          cases hx
      refine ⟨_, rfl, by simp, ?_⟩
      rw [l0]
      simp [firstOf, ts]
    | some x =>
      have ts : t.sackTrigger = some ((x.val : Int) - 2 ^ 32) :=
        (r.sackTrigger _).mpr ⟨x, htr, by unfold rpos; omega⟩
      obtain ⟨o1, ho1, hov1⟩ := run_at_view v x fl lm hflv hl'
      simp only [ho1, bind_ok]
      cases o1 with
      | none =>
        refine ⟨(some x, Array.repeat 4#usize (0#u64, 0#u64), 0#usize), by simp, by simp, ?_⟩
        rw [l0]
        simp only [firstOf, ts, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ← hov1]
        rfl
      | some block =>
        obtain ⟨len2, out2, hadd, hv, hle⟩ := add_block_spec (Array.repeat 4#usize (0#u64, 0#u64)) 0#usize count (by simp) block
        refine ⟨(some x, out2, len2), by simp [hadd], hle, ?_⟩
        rw [hv, map_addBlock, l0]
        simp only [firstOf, ts, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ← hov1]
        rfl
  rintro ⟨o, out1, len1⟩ ⟨hlen1, hv1⟩
  -- The history (`recent`), then the fill.
  refine exists_pair_bind (fun o l => l.val ≤ 4 ∧ (listed o l).map unpos =
      (firstOf t ++ t.sackHistory.filterMap (recentOf t)).foldl (addBlock count.val) [])
    ?_ ?_
  · obtain ⟨o2, l2, h2, h24, hv2⟩ := history_loop_spec
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        count fl lm t v hflv hl' r.sackHistoryLen lt (firstOf t)
        s.tcb.sack_history_len.val out1 len1 0#usize (by simp) (by simp) hlen1
        (by rw [hv1]; simp)
    rw [hH] at hv2
    exact ⟨o2, l2, h2, h24, hv2⟩
  · rintro o2 l2 ⟨h24, hv2⟩
    obtain ⟨o3, l3, h3, h34, hv3⟩ := fill_loop_spec v lm hl' count
      (firstOf t ++ t.sackHistory.filterMap (recentOf t)) _ o2 l2 fl [] (TcpSpec.heldBlocks t) rfl
      rfl (by simp) (by
        intro b hb
        have := br.nonempty b hb
        obtain ⟨q, h1, -, -, h4⟩ : ∃ q : Nat, s.window.start.val + s.window.ready.val ≤ q ∧
            q < s.window.start.val + RECV.val ∧ bitOf s.window.held.val (q % RECV.val) = true ∧
            b.1 = (q : Int) - 2 ^ 32 :=
          (held_iff v _).mp ((br.covers b.1).mpr ⟨b, hb, le_rfl, this⟩)
        omega)
      (by rw [hflv]; exact floor_not_held v above) (by omega) h24 (by rw [hv2]; simp)
    exact ⟨o3, l3, h3, h34, final o3 l3 (by rw [hv3, hL])⟩

#print axioms unpos_inj
#print axioms held_iff
#print axioms run_at_view
#print axioms hist_block_view
#print axioms fill_loop_spec
#print axioms history_loop_spec
#print axioms report_blocks_spec

end TcpEngineRefines
