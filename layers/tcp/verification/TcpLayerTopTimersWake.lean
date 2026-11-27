import TcpLayerScoreboard
import StorageLaws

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
  if row.incarnation.timers.wake < wake then row.incarnation.timers.wake else wake

theorem lessWake_le (row : conn.Conn Bf Rn) (wake : U64) :
    (lessWake row wake).val ≤ wake.val ∧ (lessWake row wake).val ≤ row.incarnation.timers.wake.val ∧
      (lessWake row wake = wake ∨ lessWake row wake = row.incarnation.timers.wake) := by
  unfold lessWake
  split
  · rename_i h
    have h' : row.incarnation.timers.wake.val < wake.val := h
    exact ⟨by omega, le_refl _, Or.inr rfl⟩
  · rename_i h
    have h' : ¬ row.incarnation.timers.wake.val < wake.val := h
    exact ⟨le_refl _, by omega, Or.inl rfl⟩

/-- The row walk of `Tcp::earliest` over the host `s`'s rows. -/
abbrev walk (s : Tcp M Bf Rn Rw Ow) (count : Usize) (wake : U64) (at_ : Usize) : Result U64 :=
  Tcp.earliest_loop mem s.rows s.owed s.owed_start s.owed_len s.key s.turn s.prepared s.built
    s.reports_owed s.advice_owed s.deferred_mask s.deferred_at s.clock s.link_mtu count wake at_

theorem reset_with_self (row : conn.Conn Bf Rn) :
    ({ row with reset := row.reset } : conn.Conn Bf Rn) = row := rfl

theorem earliest_loop_none (s : Tcp M Bf Rn Rw Ow) (count at_ at1 : Usize) (w : U64)
    (hlt : at_ < count)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok none)
    (hat1 : at_ + 1#usize = ok at1) :
    walk mem s count w at_ = walk mem s count w at1 := by
  conv_lhs => unfold walk; rw [Tcp.earliest_loop]
  simp [hlt, hrow, hat1]

theorem earliest_loop_cold (s : Tcp M Bf Rn Rw Ow) (count at_ at1 : Usize) (w : U64)
    (row : conn.Conn Bf Rn) (hlt : at_ < count)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (howes : row.owes = false)
    (hat1 : at_ + 1#usize = ok at1) :
    walk mem s count w at_ =
      walk mem s count (lessWake row w) at1 := by
  conv_lhs => unfold walk; rw [Tcp.earliest_loop]
  unfold lessWake
  by_cases hw : row.incarnation.timers.wake.val < w.val
  · have hw' : row.incarnation.timers.wake < w := hw
    simp [hlt, hrow, howes, hat1, hw, hw']
  · have hw' : ¬ row.incarnation.timers.wake < w := hw
    simp [hlt, hrow, howes, hat1, hw, hw']

theorem earliest_loop_owes (s : Tcp M Bf Rn Rw Ow) (count at_ at1 : Usize) (w : U64)
    (row : conn.Conn Bf Rn) (p : output.Planned) (hlt : at_ < count)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (howes : row.owes = true) (hp : planOf mem row = ok p)
    (hat1 : at_ + 1#usize = ok at1) :
    (Hot row p → walk mem s count w at_ = ok 0#u64) ∧
    (¬ Hot row p → walk mem s count w at_ =
      walk mem s count (lessWake row w) at1) := by
  have hp' : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p := hp
  rcases hr : row.reset with _ | ⟨e, sq, tos, hl, ts_p, ts_v, ts_e⟩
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
      conv_lhs => unfold walk; rw [Tcp.earliest_loop]
      cases p with
      | Segment pl => simp [hlt, hrow, howes, hr, hp'', hp3]
      | Held => simp [hlt, hrow, howes, hr, hp'', hp3]
      | Nothing => exact absurd rfl hpn
    · intro hnot
      have hpn : p = output.Planned.Nothing := by
        by_contra h
        exact hnot ⟨howes, Or.inr h⟩
      subst hpn
      conv_lhs => unfold walk; rw [Tcp.earliest_loop]
      unfold lessWake
      by_cases hw : row.incarnation.timers.wake.val < w.val
      · have hw' : row.incarnation.timers.wake < w := hw
        simp [hlt, hrow, howes, hr, hp'', hp3, hat1, hw, hw']
      · have hw' : ¬ row.incarnation.timers.wake < w := hw
        simp [hlt, hrow, howes, hr, hp'', hp3, hat1, hw, hw']
  · -- a reset owed: always hot
    have hwith : ({ row with reset := conn.Reset.Owed e sq tos hl ts_p ts_v ts_e } : conn.Conn Bf Rn) = row := by
      rw [← hr]
    have hp'' : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with reset := conn.Reset.Owed e sq tos hl ts_p ts_v ts_e } : conn.Conn Bf Rn) = ok p := by
      rw [hwith]; exact hp'
    have hp3 : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with owes := true, reset := conn.Reset.Owed e sq tos hl ts_p ts_v ts_e } : conn.Conn Bf Rn) = ok p := by
      have : ({ row with owes := true, reset := conn.Reset.Owed e sq tos hl ts_p ts_v ts_e } : conn.Conn Bf Rn) = row := by
        rw [← howes, ← hr]
      rw [this]; exact hp'
    have hhot : Hot row p := ⟨howes, Or.inl (by rw [hr]; exact fun h => by cases h)⟩
    refine ⟨fun _ => ?_, fun h => absurd hhot h⟩
    conv_lhs => unfold walk; rw [Tcp.earliest_loop]
    cases p <;> simp [hlt, hrow, howes, hr, hp'', hp3]

/-- Some row in `at_..count` is hot. -/
def HotIn (s : Tcp M Bf Rn Rw Ow) (count at_ : Usize) : Prop :=
  ∃ (j : Usize) (row : conn.Conn Bf Rn) (p : output.Planned), at_.val ≤ j.val ∧ j.val < count.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) ∧
    planOf mem row = ok p ∧ Hot row p

/-- `m` is the least of `wake` and the `timers.wake` of the rows in `at_..count`. -/
def MinIn (s : Tcp M Bf Rn Rw Ow) (count at_ : Usize) (wake m : U64) : Prop :=
  m.val ≤ wake.val ∧
  (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
    m.val ≤ row.incarnation.timers.wake.val) ∧
  (m = wake ∨ ∃ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val ∧ j.val < count.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) ∧
    m = row.incarnation.timers.wake)

/-- How the walk ends with least wake `m`: `earliest_near_max` when every
row deadline is `FAR` and the host clock is past `FAR / 2`, else `m`. -/
def walkEnd (s : Tcp M Bf Rn Rw Ow) (m : U64) : Result U64 :=
  if m = seq.FAR ∧ seq.FAR.val / 2 ≤ s.clock.val then Tcp.earliest_near_max mem s else ok m

theorem far_val : seq.FAR.val = 18446744073709551615 := by
  simp [seq.FAR, core.num.U64.MAX, U64.rMax]

theorem tcp_eta (s : Tcp M Bf Rn Rw Ow) :
    ({ rows := s.rows, owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
       key := s.key, turn := s.turn, prepared := s.prepared, built := s.built,
       reports_owed := s.reports_owed, advice_owed := s.advice_owed,
       deferred_mask := s.deferred_mask,
       deferred_at := s.deferred_at, clock := s.clock, link_mtu := s.link_mtu } : Tcp M Bf Rn Rw Ow) = s := rfl

theorem far_half : ∃ h : U64, seq.FAR / 2#u64 = ok h ∧ h.val = seq.FAR.val / 2 := by
  obtain ⟨h, hh, hhv⟩ := UScalar.div_spec (x := seq.FAR) (y := 2#u64) (by simp)
  exact ⟨h, hh, by simpa using hhv⟩

/-- The walk past its last row. -/
theorem walk_end (s : Tcp M Bf Rn Rw Ow) (count at_ : Usize) (wake : U64)
    (hge : ¬ at_ < count) :
    walk mem s count wake at_ = walkEnd mem s wake := by
  obtain ⟨h, hh, hhv⟩ := far_half
  unfold walk walkEnd
  rw [Tcp.earliest_loop]
  simp only [hge, ↓reduceIte, hh, bind_ok]
  by_cases hc : wake = seq.FAR ∧ seq.FAR.val / 2 ≤ s.clock.val
  · have hge2 : s.clock >= h := by
      show h.val ≤ s.clock.val
      omega
    have hb : ((wake = seq.FAR) && (s.clock >= h)) = true := by
      simp [hc.1, hge2]
    simp only [hb, ↓reduceIte]
    simp only [hc.1, hc.2, and_self, ↓reduceIte]
  · have hb : ((wake = seq.FAR) && (s.clock >= h)) = false := by
      rw [← Bool.not_eq_true]
      intro hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have : h.val ≤ s.clock.val := hb.2
      exact hc ⟨hb.1, by omega⟩
    simp only [hb, hc, Bool.false_eq_true, ↓reduceIte]

/-- The walk over rows `at_..count`. Every row in range that owes has a plan
(`hplan`). Either a row in range is hot and the walk answers `0`, or none is
and the walk ends (`walkEnd`) with the least `m` of `wake` and the
`timers.wake` of the rows in range. -/
theorem earliest_loop_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) :
    ∀ (fuel : Nat) (count at_ : Usize) (wake : U64),
      count.val - at_.val ≤ fuel →
      (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
        row.owes = true → ∃ p, planOf mem row = ok p) →
      (HotIn mem s count at_ ∧ walk mem s count wake at_ = ok 0#u64) ∨
      (¬ HotIn mem s count at_ ∧ ∃ m, MinIn mem s count at_ wake m ∧
        walk mem s count wake at_ = walkEnd mem s m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro count at_ wake hfuel _
    have hge : ¬ (at_ < count) := fun hlt => by
      have : at_.val < count.val := hlt; omega
    refine Or.inr ⟨?_, wake, ⟨le_refl _, fun j row h1 h2 => by omega, Or.inl rfl⟩,
      walk_end mem s count at_ wake hge⟩
    rintro ⟨j, row, p, h1, h2, -⟩; omega
  | succ fuel ih =>
    intro count at_ wake hfuel hplan
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      obtain ⟨at1, hat1, hat1v⟩ :=
        ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hat1v' : at1.val = at_.val + 1 := by simpa using hat1v
      have hplan' : ∀ (j : Usize) (row : conn.Conn Bf Rn), at1.val ≤ j.val → j.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
          row.owes = true → ∃ p, planOf mem row = ok p :=
        fun j row h1 h2 => hplan j row (by omega) h2
      have hsplit : ∀ j : Usize, at_.val ≤ j.val → j.val < count.val →
          j = at_ ∨ (at1.val ≤ j.val ∧ j.val < count.val) := by
        intro j h1 h2
        by_cases hj : j.val = at_.val
        · exact Or.inl (UScalar.eq_of_val_eq hj)
        · exact Or.inr ⟨by omega, h2⟩
      obtain ⟨o0, -, hrow0, -⟩ := hRows.1 s.rows at_
      have hcont : ∀ w' : U64, walk mem s count wake at_ = walk mem s count w' at1 →
          w'.val ≤ wake.val →
          (∀ row, o0 = some row → w'.val ≤ row.incarnation.timers.wake.val ∧
            (w' = wake ∨ w' = row.incarnation.timers.wake)) →
          (o0 = none → w' = wake) →
          (∀ row p, o0 = some row → planOf mem row = ok p → ¬ Hot row p) →
          (HotIn mem s count at_ ∧ walk mem s count wake at_ = ok 0#u64) ∨
          (¬ HotIn mem s count at_ ∧ ∃ m, MinIn mem s count at_ wake m ∧
            walk mem s count wake at_ = walkEnd mem s m) := by
        intro w' heq hle hrowle hnone hcold
        have hback : HotIn mem s count at_ → HotIn mem s count at1 := by
          rintro ⟨j, row, p, h1, h2, hr, hp, hh⟩
          rcases hsplit j h1 h2 with rfl | hj
          · rw [hrow0] at hr
            exact absurd hh (hcold row p (ok_inj hr) hp)
          · exact ⟨j, row, p, hj.1, hj.2, hr, hp, hh⟩
        rcases ih count at1 w' (by omega) hplan' with ⟨hh, hw⟩ | ⟨hno, m, ⟨hm1, hm2, hm3⟩, hw⟩
        · obtain ⟨j, row, p, h1, h2, hr, hp, hh'⟩ := hh
          exact Or.inl ⟨⟨j, row, p, by omega, h2, hr, hp, hh'⟩, heq.trans hw⟩
        · refine Or.inr ⟨fun h => hno (hback h), m, ⟨by omega, ?_, ?_⟩, heq.trans hw⟩
          · intro j row h1 h2 hr
            rcases hsplit j h1 h2 with rfl | hj
            · rw [hrow0] at hr
              have hrr : o0 = some row := ok_inj hr
              have := (hrowle row hrr).1
              omega
            · exact hm2 j row hj.1 hj.2 hr
          · rcases hm3 with hw' | ⟨j, row, h1, h2, hr, hw'⟩
            · cases o0 with
              | none => exact Or.inl (hw'.trans (hnone rfl))
              | some row =>
                rcases (hrowle row rfl).2 with h | h
                · exact Or.inl (hw'.trans h)
                · exact Or.inr ⟨at_, row, le_refl _, hlt, hrow0, hw'.trans h⟩
            · exact Or.inr ⟨j, row, by omega, h2, hr, hw'⟩
      cases o0 with
      | none =>
        exact hcont wake (earliest_loop_none mem s count at_ at1 wake hlt' hrow0 hat1)
          (le_refl _) (fun row h => by cases h) (fun _ => rfl) (fun row p h => by cases h)
      | some row =>
        have hlw := lessWake_le row wake
        cases howes : row.owes with
        | false =>
          refine hcont (lessWake row wake)
            (earliest_loop_cold mem s count at_ at1 wake row hlt' hrow0 howes hat1)
            hlw.1 (fun r h => by cases h; exact ⟨hlw.2.1, hlw.2.2⟩)
            (fun h => by cases h) (fun r p h _ hh => ?_)
          cases h
          have h1 := hh.1
          rw [howes] at h1
          exact Bool.false_ne_true h1
        | true =>
          obtain ⟨p, hp⟩ := hplan at_ row (le_refl _) hlt hrow0 howes
          have hstep := earliest_loop_owes mem s count at_ at1 wake row p hlt' hrow0 howes hp hat1
          by_cases hh : Hot row p
          · exact Or.inl ⟨⟨at_, row, p, le_refl _, hlt, hrow0, hp, hh⟩, hstep.1 hh⟩
          · refine hcont (lessWake row wake) (hstep.2 hh) hlw.1
              (fun r h => by cases h; exact ⟨hlw.2.1, hlw.2.2⟩)
              (fun h => by cases h) (fun r p' h hp' => ?_)
            cases h
            rw [hp] at hp'
            obtain rfl := ok_inj hp'
            exact hh
    · have hge : ¬ (at_ < count) := fun h0 => hlt h0
      refine Or.inr ⟨?_, wake, ⟨le_refl _, fun j row h1 h2 => by omega, Or.inl rfl⟩,
        walk_end mem s count at_ wake hge⟩
      rintro ⟨j, row, p, h1, h2, -⟩; omega

/-! ## `earliest_near_max` -/

/-- A row the near-max check counts as having unfinished timer-governed work. -/
def NearWork (row : conn.Conn Bf Rn) : Prop :=
  row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧
  (row.incarnation.state = .TimeWait ∨ row.incarnation.send.una.val < row.incarnation.send.max.val ∨
    0 < row.send_buffer.len.val ∨ row.incarnation.send.fin ≠ conn.Fin.None ∨ row.incarnation.idle = conn.Idle.On)

/-- The near-max check on one row, as the Rust computes it. -/
def nearB (row : conn.Conn Bf Rn) : Bool :=
  (!(match row.incarnation.state with
      | conn.State.Closed => true | conn.State.Listen => true | _ => false)) &&
  ((match row.incarnation.state with | conn.State.TimeWait => true | _ => false) ||
    decide (row.incarnation.send.una < row.incarnation.send.max) || decide (row.send_buffer.len > 0#usize) ||
    (!(match row.incarnation.send.fin with | conn.Fin.None => true | _ => false)) ||
    (match row.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true))

theorem nearB_iff (row : conn.Conn Bf Rn) : nearB row = true ↔ NearWork row := by
  unfold nearB NearWork
  rcases hs : row.incarnation.state <;> rcases hf : row.incarnation.send.fin <;> rcases hi : row.incarnation.idle <;>
    simp [UScalar.lt_equiv]

theorem near_loop_row (t : Rw) (count at_ at1 : Usize) (row : conn.Conn Bf Rn)
    (hlt : at_ < count)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t at_ = ok (some row))
    (hat1 : at_ + 1#usize = ok at1) :
    Tcp.earliest_near_max_loop mem t count at_ =
      if nearB row then seq.FAR - 1#u64 else Tcp.earliest_near_max_loop mem t count at1 := by
  conv_lhs => rw [Tcp.earliest_near_max_loop]
  simp only [hlt, ↓reduceIte, hrow, bind_ok]
  unfold nearB
  rcases hs : row.incarnation.state <;> rcases hf : row.incarnation.send.fin <;> rcases hi : row.incarnation.idle <;>
    simp [alive.Conn.idle_on, hat1]

theorem near_max_loop_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (t : Rw) :
    ∀ (fuel : Nat) (count at_ : Usize), count.val - at_.val ≤ fuel →
      ∃ w, Tcp.earliest_near_max_loop mem t count at_ = ok w ∧
        ((∃ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val ∧ j.val < count.val ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧ NearWork row) →
          w.val = seq.FAR.val - 1) ∧
        ((¬ ∃ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val ∧ j.val < count.val ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧ NearWork row) →
          w = seq.FAR) := by
  intro fuel
  induction fuel with
  | zero =>
    intro count at_ hfuel
    have hge : ¬ (at_ < count) := fun hlt => by
      have : at_.val < count.val := hlt; omega
    refine ⟨seq.FAR, ?_, ?_, fun _ => rfl⟩
    · rw [Tcp.earliest_near_max_loop]; simp only [hge, ↓reduceIte]
    · rintro ⟨j, row, h1, h2, -⟩; omega
  | succ fuel ih =>
    intro count at_ hfuel
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      obtain ⟨at1, hat1, hat1v⟩ :=
        ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hat1v' : at1.val = at_.val + 1 := by simpa using hat1v
      obtain ⟨o0, -, hrow0, -⟩ := hRows.1 t at_
      have hsplit : ∀ j : Usize, at_.val ≤ j.val → j.val < count.val →
          j = at_ ∨ (at1.val ≤ j.val ∧ j.val < count.val) := by
        intro j h1 h2
        by_cases hj : j.val = at_.val
        · exact Or.inl (UScalar.eq_of_val_eq hj)
        · exact Or.inr ⟨by omega, h2⟩
      obtain ⟨w, hw, hw1, hw2⟩ := ih count at1 (by omega)
      have hm1 : ∃ m : U64, seq.FAR - 1#u64 = ok m ∧ m.val = seq.FAR.val - 1 := by
        obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64)
          (by rw [far_val]; simp))
        exact ⟨m, hm, by simp at hmv; exact hmv.1⟩
      obtain ⟨m, hm, hmv⟩ := hm1
      -- the walk past `at_` when the row there does not count
      have hpass : (∀ row, o0 = some row → ¬ NearWork row) →
          Tcp.earliest_near_max_loop mem t count at_ =
            Tcp.earliest_near_max_loop mem t count at1 →
          ∃ w, Tcp.earliest_near_max_loop mem t count at_ = ok w ∧
            ((∃ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val ∧ j.val < count.val ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧ NearWork row) →
              w.val = seq.FAR.val - 1) ∧
            ((¬ ∃ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val ∧ j.val < count.val ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) ∧ NearWork row) →
              w = seq.FAR) := by
        intro hnot heq
        refine ⟨w, heq.trans hw, ?_, ?_⟩
        · rintro ⟨j, row, h1, h2, hr, hn⟩
          rcases hsplit j h1 h2 with rfl | hj
          · rw [hrow0] at hr
            exact absurd hn (hnot row (ok_inj hr))
          · exact hw1 ⟨j, row, hj.1, hj.2, hr, hn⟩
        · intro hno
          exact hw2 (fun ⟨j, row, h1, h2, hr, hn⟩ => hno ⟨j, row, by omega, h2, hr, hn⟩)
      cases o0 with
      | none =>
        refine hpass (fun row h => by cases h) ?_
        conv_lhs => rw [Tcp.earliest_near_max_loop]
        simp [hlt', hrow0, hat1]
      | some row =>
        have hstep := near_loop_row mem t count at_ at1 row hlt' hrow0 hat1
        by_cases hn : NearWork row
        · have hb := (nearB_iff row).2 hn
          simp only [hb, ↓reduceIte] at hstep
          refine ⟨m, hstep.trans hm, fun _ => hmv,
            fun hno => absurd ⟨at_, row, le_refl _, hlt, hrow0, hn⟩ hno⟩
        · have hb : nearB row = false := by
            rw [← Bool.not_eq_true]; exact fun h => hn ((nearB_iff row).1 h)
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep
          exact hpass (fun r h => by cases h; exact hn) hstep
    · have hge : ¬ (at_ < count) := fun h0 => hlt h0
      refine ⟨seq.FAR, ?_, ?_, fun _ => rfl⟩
      · rw [Tcp.earliest_near_max_loop]; simp only [hge, ↓reduceIte]
      · rintro ⟨j, row, h1, h2, -⟩; omega

end Walk

end TcpLayerTopTimersWake
