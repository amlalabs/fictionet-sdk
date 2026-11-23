import TcpLayerTopInv

/-! # Phase 4: the host's wake (`Tcp::earliest`)

`Tcp::earliest` (layers/tcp/src/lib.rs) answers `Layer::wake`: `0` while a
reset is owed and not deferred; the deferred walk (`earliest_deferred`) while
anything is deferred; else the walk over rows, which answers `0` at the first
row that owes a reset or a planned segment, and otherwise the least
`timers.wake` of the rows (`FAR` when there is none).

Proves, per function:
* `earliest_loop_none`, `earliest_loop_cold`, `earliest_loop_owes`: one turn
  of the row walk.
* `earliest_loop_spec`: the walk over rows `at..count`: `0` when some row
  in range is hot (`Hot`), else the least of `wake` and the rows'
  `timers.wake`.
* `earliest_spec`: `Tcp::earliest` when nothing is deferred.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersWake

section Walk

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- What a row asks of the walk: work now (a reset owed, or a segment or
held text the next pull handles) when it owes and its plan is not
`Nothing`. -/
def Hot (row : conn.Conn Bf Rn) (p : output.Planned) : Prop :=
  row.owes = true ∧ (row.reset ≠ conn.Reset.None ∨ p ≠ output.Planned.Nothing)

/-- The plan of a row, as the walk asks it. -/
abbrev planOf (row : conn.Conn Bf Rn) : Result output.Planned :=
  output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row

/-- The wake after a row: the less of the two. -/
def lessWake (row : conn.Conn Bf Rn) (wake : U64) : U64 :=
  if row.timers.wake < wake then row.timers.wake else wake

theorem lessWake_le (row : conn.Conn Bf Rn) (wake : U64) :
    (lessWake row wake).val ≤ wake.val ∧ (lessWake row wake).val ≤ row.timers.wake.val ∧
      (lessWake row wake = wake ∨ lessWake row wake = row.timers.wake) := by
  unfold lessWake
  split
  · rename_i h
    have h' : row.timers.wake.val < wake.val := h
    exact ⟨by omega, le_refl _, Or.inr rfl⟩
  · rename_i h
    have h' : ¬ row.timers.wake.val < wake.val := h
    exact ⟨le_refl _, by omega, Or.inl rfl⟩

theorem reset_with_self (row : conn.Conn Bf Rn) :
    ({ row with reset := row.reset } : conn.Conn Bf Rn) = row := rfl

theorem earliest_loop_none (t : Rw) (count at_ at1 : Usize) (w : U64)
    (hlt : at_ < count)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t at_ = ok none)
    (hat1 : at_ + 1#usize = ok at1) :
    Tcp.earliest_loop mem t count w at_ = Tcp.earliest_loop mem t count w at1 := by
  conv_lhs => rw [Tcp.earliest_loop]
  simp [hlt, hrow, hat1]

theorem earliest_loop_cold (t : Rw) (count at_ at1 : Usize) (w : U64)
    (row : conn.Conn Bf Rn) (hlt : at_ < count)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t at_ = ok (some row))
    (howes : row.owes = false)
    (hat1 : at_ + 1#usize = ok at1) :
    Tcp.earliest_loop mem t count w at_ =
      Tcp.earliest_loop mem t count (lessWake row w) at1 := by
  conv_lhs => rw [Tcp.earliest_loop]
  unfold lessWake
  by_cases hw : row.timers.wake.val < w.val
  · have hw' : row.timers.wake < w := hw
    simp [hlt, hrow, howes, hat1, hw, hw']
  · have hw' : ¬ row.timers.wake < w := hw
    simp [hlt, hrow, howes, hat1, hw, hw']

theorem earliest_loop_owes (t : Rw) (count at_ at1 : Usize) (w : U64)
    (row : conn.Conn Bf Rn) (p : output.Planned) (hlt : at_ < count)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t at_ = ok (some row))
    (howes : row.owes = true) (hp : planOf mem row = ok p)
    (hat1 : at_ + 1#usize = ok at1) :
    (Hot row p → Tcp.earliest_loop mem t count w at_ = ok 0#u64) ∧
    (¬ Hot row p → Tcp.earliest_loop mem t count w at_ =
      Tcp.earliest_loop mem t count (lessWake row w) at1) := by
  have hp' : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p := hp
  rcases hr : row.reset with _ | ⟨e, sq, tos, hl⟩
  · -- no reset owed: hot iff the plan is not `Nothing`
    have hwith : ({ row with reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
      rw [← hr]
    have hp'' : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with reset := conn.Reset.None } : conn.Conn Bf Rn) = ok p := by
      rw [hwith]; exact hp'
    have hp3 : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = ok p := by
      have : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
        rw [← howes, ← hr]
      rw [this]; exact hp'
    constructor
    · intro hhot
      have hpn : p ≠ output.Planned.Nothing := by
        rcases hhot.2 with h | h
        · exact absurd hr h
        · exact h
      conv_lhs => rw [Tcp.earliest_loop]
      cases p with
      | Segment pl => simp [hlt, hrow, howes, hr, hp'', hp3]
      | Held => simp [hlt, hrow, howes, hr, hp'', hp3]
      | Nothing => exact absurd rfl hpn
    · intro hnot
      have hpn : p = output.Planned.Nothing := by
        by_contra h
        exact hnot ⟨howes, Or.inr h⟩
      subst hpn
      conv_lhs => rw [Tcp.earliest_loop]
      unfold lessWake
      by_cases hw : row.timers.wake.val < w.val
      · have hw' : row.timers.wake < w := hw
        simp [hlt, hrow, howes, hr, hp'', hp3, hat1, hw, hw']
      · have hw' : ¬ row.timers.wake < w := hw
        simp [hlt, hrow, howes, hr, hp'', hp3, hat1, hw, hw']
  · -- a reset owed: always hot
    have hwith : ({ row with reset := conn.Reset.Owed e sq tos hl } : conn.Conn Bf Rn) = row := by
      rw [← hr]
    have hp'' : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with reset := conn.Reset.Owed e sq tos hl } : conn.Conn Bf Rn) = ok p := by
      rw [hwith]; exact hp'
    have hp3 : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with owes := true, reset := conn.Reset.Owed e sq tos hl } : conn.Conn Bf Rn) = ok p := by
      have : ({ row with owes := true, reset := conn.Reset.Owed e sq tos hl } : conn.Conn Bf Rn) = row := by
        rw [← howes, ← hr]
      rw [this]; exact hp'
    have hhot : Hot row p := ⟨howes, Or.inl (by rw [hr]; exact fun h => by cases h)⟩
    refine ⟨fun _ => ?_, fun h => absurd hhot h⟩
    conv_lhs => rw [Tcp.earliest_loop]
    cases p <;> simp [hlt, hrow, howes, hr, hp'', hp3]

/-- The walk over rows `at_..count`. Every row in range that owes has a plan
(`hplan`). The answer is `0` when a row in range is hot, and otherwise the
least of `wake` and the `timers.wake` of the rows in range. -/
theorem earliest_loop_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (t : Rw) (count at_ : Usize) (wake : U64),
      count.val - at_.val ≤ fuel →
      (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) →
        row.owes = true → ∃ p, planOf mem row = ok p) →
      ∃ w, Tcp.earliest_loop mem t count wake at_ = ok w ∧
        ((∃ (j : Usize) (row : conn.Conn Bf Rn) (p : output.Planned), at_.val ≤ j.val ∧ j.val < count.val ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧
            planOf mem row = ok p ∧ Hot row p) → w = 0#u64) ∧
        ((¬ ∃ (j : Usize) (row : conn.Conn Bf Rn) (p : output.Planned), at_.val ≤ j.val ∧ j.val < count.val ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧
            planOf mem row = ok p ∧ Hot row p) →
          w.val ≤ wake.val ∧
          (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) →
            w.val ≤ row.timers.wake.val) ∧
          (w = wake ∨ ∃ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val ∧ j.val < count.val ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧
            w = row.timers.wake)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t count at_ wake hfuel _
    have hge : ¬ (at_ < count) := fun hlt => by
      have : at_.val < count.val := hlt; omega
    refine ⟨wake, ?_, ?_, ?_⟩
    · rw [Tcp.earliest_loop]; simp only [hge, ↓reduceIte]
    · rintro ⟨j, row, p, h1, h2, -⟩; omega
    · intro _
      exact ⟨le_refl _, fun j row h1 h2 => by omega, Or.inl rfl⟩
  | succ fuel ih =>
    intro t count at_ wake hfuel hplan
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      obtain ⟨at1, hat1, hat1v⟩ :=
        ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hat1v' : at1.val = at_.val + 1 := by simpa using hat1v
      have hplan' : ∀ (j : Usize) (row : conn.Conn Bf Rn), at1.val ≤ j.val → j.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) →
          row.owes = true → ∃ p, planOf mem row = ok p :=
        fun j row h1 h2 => hplan j row (by omega) h2
      -- splitting the range: `at_` itself, then `at1..count`
      have hsplit : ∀ j : Usize, at_.val ≤ j.val → j.val < count.val →
          j = at_ ∨ (at1.val ≤ j.val ∧ j.val < count.val) := by
        intro j h1 h2
        by_cases hj : j.val = at_.val
        · exact Or.inl (UScalar.eq_of_val_eq hj)
        · exact Or.inr ⟨by omega, h2⟩
      obtain ⟨o0, -, hrow0, -⟩ := hRows.1 t at_
      -- the case where the walk goes on past `at_` with wake `w'`
      have hcont : ∀ w' : U64, Tcp.earliest_loop mem t count wake at_ =
            Tcp.earliest_loop mem t count w' at1 →
          w'.val ≤ wake.val →
          (∀ row, o0 = some row → w'.val ≤ row.timers.wake.val ∧
            (w' = wake ∨ w' = row.timers.wake)) →
          (o0 = none → w' = wake) →
          (∀ row p, o0 = some row → planOf mem row = ok p → ¬ Hot row p) →
          ∃ w, Tcp.earliest_loop mem t count wake at_ = ok w ∧
            ((∃ (j : Usize) (row : conn.Conn Bf Rn) (p : output.Planned), at_.val ≤ j.val ∧ j.val < count.val ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧
                planOf mem row = ok p ∧ Hot row p) → w = 0#u64) ∧
            ((¬ ∃ (j : Usize) (row : conn.Conn Bf Rn) (p : output.Planned), at_.val ≤ j.val ∧ j.val < count.val ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧
                planOf mem row = ok p ∧ Hot row p) →
              w.val ≤ wake.val ∧
              (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) →
                w.val ≤ row.timers.wake.val) ∧
              (w = wake ∨ ∃ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val ∧ j.val < count.val ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧
                w = row.timers.wake)) := by
        intro w' heq hle hrowle hnone hcold
        obtain ⟨w, hloop, hhot, hmin⟩ := ih t count at1 w' (by omega) hplan'
        refine ⟨w, heq.trans hloop, ?_, ?_⟩
        · rintro ⟨j, row, p, h1, h2, hr, hp, hh⟩
          rcases hsplit j h1 h2 with rfl | hj
          · rw [hrow0] at hr
            exact absurd hh (hcold row p (ok_inj hr) hp)
          · exact hhot ⟨j, row, p, hj.1, hj.2, hr, hp, hh⟩
        · intro hno
          have hno' : ¬ ∃ (j : Usize) (row : conn.Conn Bf Rn) (p : output.Planned), at1.val ≤ j.val ∧ j.val < count.val ∧
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧
              planOf mem row = ok p ∧ Hot row p :=
            fun ⟨j, row, p, h1, h2, hr, hp, hh⟩ =>
              hno ⟨j, row, p, by omega, h2, hr, hp, hh⟩
          obtain ⟨hw1, hw2, hw3⟩ := hmin hno'
          refine ⟨by omega, ?_, ?_⟩
          · intro j row h1 h2 hr
            rcases hsplit j h1 h2 with rfl | hj
            · rw [hrow0] at hr
              have hrr : o0 = some row := ok_inj hr
              have := (hrowle row hrr).1
              omega
            · exact hw2 j row hj.1 hj.2 hr
          · rcases hw3 with hw | ⟨j, row, h1, h2, hr, hw⟩
            · cases o0 with
              | none => exact Or.inl (hw.trans (hnone rfl))
              | some row =>
                rcases (hrowle row rfl).2 with h | h
                · exact Or.inl (hw.trans h)
                · exact Or.inr ⟨at_, row, le_refl _, hlt, hrow0, hw.trans h⟩
            · exact Or.inr ⟨j, row, by omega, h2, hr, hw⟩
      cases o0 with
      | none =>
        refine hcont wake (earliest_loop_none mem t count at_ at1 wake hlt' hrow0 hat1)
          (le_refl _) (fun row h => by cases h) (fun _ => rfl) (fun row p h => by cases h)
      | some row =>
        have hlw := lessWake_le row wake
        cases howes : row.owes with
        | false =>
          refine hcont (lessWake row wake)
            (earliest_loop_cold mem t count at_ at1 wake row hlt' hrow0 howes hat1)
            hlw.1 (fun r h => by cases h; exact ⟨hlw.2.1, hlw.2.2⟩)
            (fun h => by cases h) (fun r p h _ hh => ?_)
          cases h
          have h1 := hh.1
          rw [howes] at h1
          exact Bool.false_ne_true h1
        | true =>
          obtain ⟨p, hp⟩ := hplan at_ row (le_refl _) hlt hrow0 howes
          have hstep := earliest_loop_owes mem t count at_ at1 wake row p hlt' hrow0 howes hp hat1
          by_cases hh : Hot row p
          · refine ⟨0#u64, hstep.1 hh, fun _ => rfl, fun hno => ?_⟩
            exact absurd ⟨at_, row, p, le_refl _, hlt, hrow0, hp, hh⟩ hno
          · refine hcont (lessWake row wake) (hstep.2 hh) hlw.1
              (fun r h => by cases h; exact ⟨hlw.2.1, hlw.2.2⟩)
              (fun h => by cases h) (fun r p' h hp' => ?_)
            cases h
            rw [hp] at hp'
            obtain rfl := ok_inj hp'
            exact hh
    · have hge : ¬ (at_ < count) := fun h0 => hlt h0
      refine ⟨wake, ?_, ?_, ?_⟩
      · rw [Tcp.earliest_loop]; simp only [hge, ↓reduceIte]
      · rintro ⟨j, row, p, h1, h2, -⟩; omega
      · intro _
        exact ⟨le_refl _, fun j row h1 h2 => by omega, Or.inl rfl⟩

end Walk

end TcpLayerTopTimersWake
