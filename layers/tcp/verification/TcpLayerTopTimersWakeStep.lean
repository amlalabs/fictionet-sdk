import TcpLayerTopRecoverableOnTime
import TcpLayerTopTimersPlan

/-! # Phase 4: `Tcp::earliest_deferred` walk and `wake_step`

Proves:
* `earliest_deferred_loop_spec` and `earliest_deferred_spec`: complete walk
  specification of `Tcp::earliest_deferred` over all rows.
* `recoverable_of_rel_due_at_sync`: `DueInv`-powered `Recoverable` theorem
  allowing `COLD_DEFERRED` rows to be discharged via `AckDeferredBelow` (from
  `deferred_row_logged` when `s.clock = s.deferred_at`).
* `wake_step_core`: proves `Phase4Timers.wake_step` (given the `#163` `clock != deferred_at`
  and `deferred_row_logged` conditions, plus `plan_lost` `h_cwnd` until Bug #1 lands).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerTopTimersWake (Hot planOf lessWake walk HotIn MinIn walkEnd far_val
  earliest_loop_spec near_max_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec)
open TcpLayerTopTimersPlan (planOf_total ack_owed_plan_not_nothing)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersWakeStep

section DeferredWalk

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Whether a row is marked `COLD_DEFERRED` when deferred rows exist. -/
def isDefRow {Bf Rn : Type} (hasDef : Bool) (row : conn.Conn Bf Rn) : Prop :=
  hasDef = true ∧ (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

/-- Some non-deferred row in `at_..count` is hot. -/
def HotNonDefIn (s : Tcp M Bf Rn Rw Ow) (hasDef : Bool) (count at_ : Usize) : Prop :=
  ∃ (j : Usize) (row : conn.Conn Bf Rn) (p : output.Planned),
    at_.val ≤ j.val ∧ j.val < count.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) ∧
    ¬ isDefRow hasDef row ∧ planOf mem row = ok p ∧ Hot row p

/-- The wake contribution of a single row in `earliest_deferred_loop`, bounded
above by `row.incarnation.timers.wake` for non-deferred rows. -/
def NonDefLeIn (s : Tcp M Bf Rn Rw Ow) (hasDef : Bool) (count at_ : Usize) (wake m : U64) : Prop :=
  m.val ≤ wake.val ∧
  (∀ (j : Usize) (row : conn.Conn Bf Rn),
    at_.val ≤ j.val → j.val < count.val →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
    ¬ isDefRow hasDef row →
    m.val ≤ row.incarnation.timers.wake.val)

/-- Shorthand for `Tcp.earliest_deferred_loop` on host `s`. -/
abbrev dwalk (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool)
    (floor : U64) (count : Usize) (wake : U64) (at_ : Usize) : Result U64 :=
  Tcp.earliest_deferred_loop mem far1 s.rows s.owed s.owed_start s.owed_len s.key
    s.turn s.prepared s.built s.reports_owed s.advice_owed s.deferred_mask s.deferred_at s.clock
    s.link_mtu hasDef floor count wake at_

/-- How `earliest_deferred_loop` finishes at `at_ ≥ count`. -/
def dwalkEnd (s : Tcp M Bf Rn Rw Ow) (far1 m : U64) : Result U64 :=
  if (s.owed_len > 0#usize) && (m = seq.FAR) then ok far1
  else walkEnd mem s m

private theorem u8_and_ne_zero_iff (a b : U8) :
    ((a &&& b) != 0#u8) = true ↔ (a.val &&& b.val) ≠ 0 := by
  rw [bne_iff_ne, ← UScalar.val_and]
  constructor
  · intro h hv; exact h (UScalar.eq_of_val_eq (by rw [hv]; rfl))
  · intro h heq; exact h (by rw [heq]; rfl)

private theorem dwalk_end (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool)
    (floor : U64) (count at_ : Usize) (wake : U64) (hge : ¬ at_ < count) :
    dwalk mem s far1 hasDef floor count wake at_ = dwalkEnd mem s far1 wake := by
  unfold dwalk dwalkEnd walkEnd
  rw [Tcp.earliest_deferred_loop]
  simp only [hge, ↓reduceIte]
  split
  · rfl
  · obtain ⟨h, hh, hhv⟩ := TcpLayerTopTimersWake.far_half
    simp only [hh, bind_ok]
    by_cases hc : wake = seq.FAR ∧ seq.FAR.val / 2 ≤ s.clock.val
    · have hge2 : s.clock >= h := by show h.val ≤ s.clock.val; omega
      have hb : ((wake = seq.FAR) && (s.clock >= h)) = true := by simp [hc.1, hge2]
      simp only [hb, ↓reduceIte]
      simp only [hc.1, hc.2, and_self, ↓reduceIte]
    · have hb : ((wake = seq.FAR) && (s.clock >= h)) = false := by
        rw [← Bool.not_eq_true]; intro hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have : h.val ≤ s.clock.val := hb.2
        exact hc ⟨hb.1, by omega⟩
      simp only [hb, hc, Bool.false_eq_true, ↓reduceIte]

private theorem dwalkEnd_total
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (far1 m : U64) :
    ∃ w, dwalkEnd mem s far1 m = ok w ∧ (m ≠ seq.FAR → w = m) := by
  unfold dwalkEnd walkEnd
  by_cases hm : m = seq.FAR
  · by_cases ho : ((s.owed_len > 0#usize) && (m = seq.FAR)) = true
    · exact ⟨far1, by simp only [ho, ↓reduceIte], fun h => absurd hm h⟩
    · simp only [ho, ↓reduceIte]
      by_cases hclk : seq.FAR.val / 2 ≤ s.clock.val
      · simp only [hm, hclk, and_self, ↓reduceIte]
        unfold Tcp.earliest_near_max
        obtain ⟨w, hw, _, _⟩ := near_max_loop_spec mem hRows s.rows count.val count 0#usize (by simp)
        exact ⟨w, by simp [hcnt, hw], fun h => absurd rfl h⟩
      · exact ⟨m, by simp [hclk], fun h => absurd hm h⟩
  · have ho : ((s.owed_len > 0#usize) && (m = seq.FAR)) = false := by simp [hm]
    exact ⟨m, by simp [ho, hm], fun _ => rfl⟩

/-- The exact wake contributed by a deferred row. -/
def defWake {Bf Rn : Type} (far1 floor : U64) (row : conn.Conn Bf Rn) : Nat :=
  if row.incarnation.timers.wake.val < seq.FAR.val then max floor.val row.incarnation.timers.wake.val else far1.val

/-- Every deferred occupied slot bounds the accumulated wake from above. -/
def DefLeIn (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool) (floor : U64)
    (count at_ : Usize) (m : U64) : Prop :=
  ∀ j row, at_.val ≤ j.val → j.val < count.val →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
    isDefRow hasDef row → m.val ≤ defWake far1 floor row

/-- Complete walk specification for `Tcp.earliest_deferred_loop`:
* Either some non-deferred row in `at_..count` is hot and the loop answers `ok 0`,
* Or no non-deferred row is hot and the loop ends at `dwalkEnd mem s far1 m` for some
  `m` with `NonDefLeIn mem s hasDef count at_ wake m` (and when `m` is clamped by `floor`,
  `m.val ≥ min wake.val floor.val` whenever all non-deferred rows have `wake ≥ floor`). -/
theorem earliest_deferred_loop_with_bounds
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool) (floor : U64) :
    ∀ (fuel : Nat) (count at_ : Usize) (wake : U64),
      count.val - at_.val ≤ fuel →
      (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
        ∃ p, planOf mem row = ok p) →
      (HotNonDefIn mem s hasDef count at_ ∧ dwalk mem s far1 hasDef floor count wake at_ = ok 0#u64) ∨
      (¬ HotNonDefIn mem s hasDef count at_ ∧ ∃ m,
        NonDefLeIn mem s hasDef count at_ wake m ∧
        DefLeIn mem s far1 hasDef floor count at_ m ∧
        (floor.val ≤ wake.val → floor.val ≤ far1.val →
          (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
            ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
          floor.val ≤ m.val) ∧
        dwalk mem s far1 hasDef floor count wake at_ = dwalkEnd mem s far1 m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro count at_ wake hfuel _
    have hge : ¬ (at_ < count) := fun h => by have : at_.val < count.val := h; omega
    refine Or.inr ⟨?_, wake, ⟨le_refl _, fun _ _ h1 h2 _ _ => by omega⟩,
      (by intro j row h1 h2; omega), fun hw _ _ => hw, dwalk_end mem s far1 hasDef floor count at_ wake hge⟩
    rintro ⟨j, _, _, h1, h2, -⟩; omega
  | succ fuel ih =>
    intro count at_ wake hfuel hplan
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      obtain ⟨at1, hat1, hat1v⟩ :=
        ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hat1v' : at1.val = at_.val + 1 := by simpa using hat1v
      have hplan' : ∀ (j : Usize) (row : conn.Conn Bf Rn), at1.val ≤ j.val → j.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
          ∃ p, planOf mem row = ok p :=
        fun j row h1 h2 => hplan j row (by omega) h2
      have hsplit : ∀ j : Usize, at_.val ≤ j.val → j.val < count.val →
          j = at_ ∨ (at1.val ≤ j.val ∧ j.val < count.val) := by
        intro j h1 h2
        by_cases hj : j.val = at_.val
        · exact Or.inl (UScalar.eq_of_val_eq hj)
        · exact Or.inr ⟨by omega, h2⟩
      obtain ⟨o0, -, hrow0, -⟩ := hRows.1 s.rows at_
      have hcont : ∀ w' : U64,
          dwalk mem s far1 hasDef floor count wake at_ =
            dwalk mem s far1 hasDef floor count w' at1 →
          w'.val ≤ wake.val →
          (∀ row, o0 = some row → ¬ isDefRow hasDef row → w'.val ≤ row.incarnation.timers.wake.val) →
          (∀ row, o0 = some row → isDefRow hasDef row → w'.val ≤ defWake far1 floor row) →
          (floor.val ≤ wake.val → floor.val ≤ far1.val →
            (∀ row, o0 = some row → ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
            floor.val ≤ w'.val) →
          (∀ row p, o0 = some row → ¬ isDefRow hasDef row → planOf mem row = ok p → ¬ Hot row p) →
          (HotNonDefIn mem s hasDef count at_ ∧ dwalk mem s far1 hasDef floor count wake at_ = ok 0#u64) ∨
          (¬ HotNonDefIn mem s hasDef count at_ ∧ ∃ m,
            NonDefLeIn mem s hasDef count at_ wake m ∧
            DefLeIn mem s far1 hasDef floor count at_ m ∧
            (floor.val ≤ wake.val → floor.val ≤ far1.val →
              (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
                ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
              floor.val ≤ m.val) ∧
            dwalk mem s far1 hasDef floor count wake at_ = dwalkEnd mem s far1 m) := by
        intro w' heq hle hrowle hdefle hfl hcold
        have hback : HotNonDefIn mem s hasDef count at_ → HotNonDefIn mem s hasDef count at1 := by
          rintro ⟨j, row, p, h1, h2, hr, hnd, hp, hh⟩
          rcases hsplit j h1 h2 with rfl | hj
          · rw [hrow0] at hr
            exact absurd hh (hcold row p (ok_inj hr) hnd hp)
          · exact ⟨j, row, p, hj.1, hj.2, hr, hnd, hp, hh⟩
        rcases ih count at1 w' (by omega) hplan' with ⟨hh, hw⟩ | ⟨hno, m, ⟨hm1, hm2⟩, hmdef, hmfl, hw⟩
        · obtain ⟨j, row, p, h1, h2, hr, hnd, hp, hh'⟩ := hh
          exact Or.inl ⟨⟨j, row, p, by omega, h2, hr, hnd, hp, hh'⟩, heq.trans hw⟩
        · refine Or.inr ⟨fun h => hno (hback h), m, ⟨by omega, ?_⟩, ?_, ?_, heq.trans hw⟩
          · intro j row h1 h2 hr hnd
            rcases hsplit j h1 h2 with rfl | hj
            · rw [hrow0] at hr
              have := hrowle row (ok_inj hr) hnd
              omega
            · exact hm2 j row hj.1 hj.2 hr hnd
          · intro j row h1 h2 hr hd
            rcases hsplit j h1 h2 with rfl | hj
            · rw [hrow0] at hr
              exact hm1.trans (hdefle row (ok_inj hr) hd)
            · exact hmdef j row hj.1 hj.2 hr hd
          · intro hfw hff hall
            apply hmfl (hfl hfw hff (fun row ho hnd => by
              subst ho; exact hall at_ row (le_refl _) hlt hrow0 hnd)) hff
            exact fun j row h1 h2 hr hnd => hall j row (by omega) h2 hr hnd
      cases o0 with
      | none =>
        refine hcont wake ?_ (le_refl _) (fun _ h => by cases h) (fun _ h => by cases h) (fun hw _ _ => hw) (fun _ _ h => by cases h)
        unfold dwalk; rw [Tcp.earliest_deferred_loop]; simp [hlt', hrow0, hat1]
      | some row =>
        have hnondef_branch : ¬ isDefRow hasDef row →
            (dwalk mem s far1 hasDef floor count wake at_ =
              if row.owes then
                do let (r, b2) ← match row.reset with
                    | conn.Reset.None => ok (conn.Reset.None, false)
                    | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, true)
                   let p1 ← planOf mem { row with reset := r }
                   let b3 ← match p1 with
                    | output.Planned.Segment _ => ok false
                    | output.Planned.Held => ok false
                    | output.Planned.Nothing => ok true
                   if b2 || (¬ b3) then ok 0#u64
                   else dwalk mem s far1 hasDef floor count (lessWake row wake) at1
              else dwalk mem s far1 hasDef floor count (lessWake row wake) at1) →
            (HotNonDefIn mem s hasDef count at_ ∧ dwalk mem s far1 hasDef floor count wake at_ = ok 0#u64) ∨
            (¬ HotNonDefIn mem s hasDef count at_ ∧ ∃ m,
              NonDefLeIn mem s hasDef count at_ wake m ∧
              DefLeIn mem s far1 hasDef floor count at_ m ∧
              (floor.val ≤ wake.val → floor.val ≤ far1.val →
                (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
                  ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
                floor.val ≤ m.val) ∧
              dwalk mem s far1 hasDef floor count wake at_ = dwalkEnd mem s far1 m) := by
          intro hnd hstep
          have hlw := TcpLayerTopTimersWake.lessWake_le row wake
          have hfl_lw : floor.val ≤ wake.val → floor.val ≤ row.incarnation.timers.wake.val →
              floor.val ≤ (lessWake row wake).val := by
            intro h1 h2; rcases hlw.2.2 with he | he <;> rw [he] <;> assumption
          cases howes : row.owes with
          | false =>
            simp only [howes, Bool.false_eq_true, ↓reduceIte] at hstep
            refine hcont (lessWake row wake) hstep hlw.1
              (fun r h _ => by cases h; exact hlw.2.1)
              (fun r h hd => by cases h; exact False.elim (hnd hd))
              (fun hw _ hall => hfl_lw hw (hall row rfl hnd))
              (fun r p h _ _ hh => by cases h; have := hh.1; rw [howes] at this; cases this)
          | true =>
            simp only [howes, ↓reduceIte] at hstep
            obtain ⟨p, hp⟩ := hplan at_ row (le_refl _) hlt hrow0
            rcases hr : row.reset with _ | ⟨e, sq, tos, hl, tp, tv, te⟩
            · have hwr : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
                rw [← howes, ← hr]
              simp only [hr, bind_ok, uncurry_apply_pair, hwr, hp] at hstep
              cases p with
              | Nothing =>
                simp only [bind_ok, Bool.false_or, decide_eq_true_eq, not_true_eq_false, ↓reduceIte] at hstep
                refine hcont (lessWake row wake) hstep hlw.1
                  (fun r h _ => by cases h; exact hlw.2.1)
                  (fun r h hd => by cases h; exact False.elim (hnd hd))
                  (fun hw _ hall => hfl_lw hw (hall row rfl hnd))
                  (fun r p' h _ hp' hh => by
                    cases h; rw [hp] at hp'; obtain rfl := ok_inj hp'
                    rcases hh.2 with h1 | h2
                    · exact absurd hr h1
                    · exact absurd rfl h2)
              | Segment sg =>
                simp only [bind_ok, Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at hstep
                exact Or.inl ⟨⟨at_, row, .Segment sg, le_refl _, hlt, hrow0, hnd, hp,
                  ⟨howes, Or.inr (by intro hc; cases hc)⟩⟩, hstep⟩
              | Held =>
                simp only [bind_ok, Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at hstep
                exact Or.inl ⟨⟨at_, row, .Held, le_refl _, hlt, hrow0, hnd, hp,
                  ⟨howes, Or.inr (by intro hc; cases hc)⟩⟩, hstep⟩
            · have hwr : ({ row with owes := true, reset := conn.Reset.Owed e sq tos hl tp tv te } : conn.Conn Bf Rn) = row := by
                rw [← howes, ← hr]
              simp only [hr, bind_ok, uncurry_apply_pair, hwr, hp] at hstep
              have hstep0 : dwalk mem s far1 hasDef floor count wake at_ = ok 0#u64 := by
                cases p <;> simp only [bind_ok, Bool.true_or, ↓reduceIte] at hstep <;> exact hstep
              exact Or.inl ⟨⟨at_, row, p, le_refl _, hlt, hrow0, hnd, hp,
                ⟨howes, Or.inl (by rw [hr]; intro hc; cases hc)⟩⟩, hstep0⟩
        cases hasDef with
        | false =>
          apply hnondef_branch (fun h => by cases h.1)
          unfold dwalk; rw [Tcp.earliest_deferred_loop]
          simp only [hlt', ↓reduceIte, hrow0, Bool.false_eq_true, bind_ok]
          cases howes : row.owes with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold lessWake
            by_cases hw : row.incarnation.timers.wake.val < wake.val
            · have hw' : row.incarnation.timers.wake < wake := hw; simp [hw', hat1]
            · have hw' : ¬ (row.incarnation.timers.wake < wake) := hw; simp [hw', hat1]
          | true =>
            simp only [↓reduceIte]
            obtain ⟨p, hp⟩ := hplan at_ row (le_refl _) hlt hrow0
            have hp' : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p := hp
            rcases hr : row.reset with _ | ⟨e, sq, tos, hl, tp, tv, te⟩
            · have hwr : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
                rw [← howes, ← hr]
              simp only [bind_ok, uncurry_apply_pair, hwr, hp', hp]
              cases p with
              | Segment _ => simp
              | Held => simp
              | Nothing =>
                simp only [bind_ok, Bool.or_false, decide_eq_true_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
                unfold lessWake
                by_cases hw : row.incarnation.timers.wake.val < wake.val
                · have hw' : row.incarnation.timers.wake < wake := hw; simp [hw', hat1]
                · have hw' : ¬ (row.incarnation.timers.wake < wake) := hw; simp [hw', hat1]
            · have hwr : ({ row with owes := true, reset := conn.Reset.Owed e sq tos hl tp tv te } : conn.Conn Bf Rn) = row := by
                rw [← howes, ← hr]
              simp only [bind_ok, uncurry_apply_pair, hwr, hp', hp]
              cases p <;> simp
        | true =>
          by_cases hbit : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
          · -- Deferred row: updates `wake` to `w' ≤ wake` with `w' ≥ min wake floor` (and `≥ min wake far1`).
            have hbitb : ((row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true :=
              (u8_and_ne_zero_iff _ _).2 hbit
            have hisdef : isDefRow true row := ⟨rfl, hbit⟩
            have hstep : ∃ w' : U64,
                dwalk mem s far1 true floor count wake at_ = dwalk mem s far1 true floor count w' at1 ∧
                w'.val ≤ wake.val ∧
                w'.val ≤ defWake far1 floor row ∧
                (floor.val ≤ wake.val → floor.val ≤ far1.val → floor.val ≤ w'.val) := by
              by_cases hwf : row.incarnation.timers.wake.val < seq.FAR.val
              · have hwf' : row.incarnation.timers.wake < seq.FAR := hwf
                let w0 : U64 := if row.incarnation.timers.wake < floor then floor else row.incarnation.timers.wake
                let w' : U64 := if w0 < wake then w0 else wake
                have hw0_ge : floor.val ≤ w0.val := by
                  dsimp [w0]; split
                  · exact le_refl _
                  · rename_i h; have : ¬ row.incarnation.timers.wake.val < floor.val := h; omega
                refine ⟨w', ?_, ?_, ?_, ?_⟩
                · unfold dwalk; rw [Tcp.earliest_deferred_loop]
                  simp only [hlt', ↓reduceIte, hrow0, lift, bind_ok, hbitb, hwf']
                  have hw0_eq : (if row.incarnation.timers.wake < floor then ok floor else ok row.incarnation.timers.wake) = ok w0 := by
                    dsimp [w0]; split <;> rfl
                  have hw'_eq : (if w0 < wake then ok w0 else ok wake) = ok w' := by
                    dsimp [w']; split <;> rfl
                  rw [hw0_eq, bind_ok, hw'_eq, bind_ok, hat1, bind_ok]
                · dsimp [w']; split
                  · rename_i h; have : w0.val < wake.val := h; omega
                  · exact le_refl _
                · dsimp [defWake]; rw [ite_eq_left hwf]
                  dsimp [w', w0]; split <;> split <;> scalar_tac
                · intro hfw _; dsimp [w']; split
                  · exact hw0_ge
                  · exact hfw
              · have hwf' : ¬ (row.incarnation.timers.wake < seq.FAR) := hwf
                let wfar : U64 := if far1 < wake then far1 else wake
                have hwfar_eq : (if far1 < wake then ok far1 else ok wake) = ok wfar := by
                  dsimp [wfar]; split <;> rfl
                have hwfar_le : wfar.val ≤ wake.val := by
                  dsimp [wfar]; split
                  · rename_i h; have : far1.val < wake.val := h; omega
                  · exact le_refl _
                have hwfar_fl : floor.val ≤ wake.val → floor.val ≤ far1.val → floor.val ≤ wfar.val := by
                  intro hfw hff; dsimp [wfar]; split
                  · exact hff
                  · exact hfw
                refine ⟨wfar, ?_, hwfar_le, ?_, hwfar_fl⟩
                · unfold dwalk; rw [Tcp.earliest_deferred_loop]
                  simp only [hlt', ↓reduceIte, hrow0, lift, bind_ok, hbitb, hwf', hwfar_eq, hat1]
                · simp only [defWake, hwf, ↓reduceIte]
                  dsimp [wfar]; split <;> scalar_tac
            obtain ⟨w', heq, hle, hdefle, hfl⟩ := hstep
            exact hcont w' heq hle
              (fun r h hnd => by cases h; exact absurd hisdef hnd)
              (fun r h _ => by cases h; exact hdefle)
              (fun hw hf _ => hfl hw hf)
              (fun r p h hnd _ => by cases h; exact absurd hisdef hnd)
          · -- Non-deferred row with `hasDef = true`
            have hbitb : ((row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = false := by
              rw [← Bool.not_eq_true]; intro hb; exact hbit ((u8_and_ne_zero_iff _ _).1 hb)
            apply hnondef_branch (fun h => hbit h.2)
            unfold dwalk; rw [Tcp.earliest_deferred_loop]
            simp only [hlt', ↓reduceIte, hrow0, lift, bind_ok, hbitb, Bool.false_eq_true]
            cases howes : row.owes with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              unfold lessWake
              by_cases hw : row.incarnation.timers.wake.val < wake.val
              · have hw' : row.incarnation.timers.wake < wake := hw; simp [hw', hat1]
              · have hw' : ¬ (row.incarnation.timers.wake < wake) := hw; simp [hw', hat1]
            | true =>
              simp only [↓reduceIte]
              obtain ⟨p, hp⟩ := hplan at_ row (le_refl _) hlt hrow0
              have hp' : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p := hp
              rcases hr : row.reset with _ | ⟨e, sq, tos, hl, tp, tv, te⟩
              · have hwr : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
                  rw [← howes, ← hr]
                simp only [bind_ok, uncurry_apply_pair, hwr, hp', hp]
                cases p with
                | Segment _ => simp
                | Held => simp
                | Nothing =>
                  simp only [bind_ok, Bool.or_false, decide_eq_true_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
                  unfold lessWake
                  by_cases hw : row.incarnation.timers.wake.val < wake.val
                  · have hw' : row.incarnation.timers.wake < wake := hw; simp [hw', hat1]
                  · have hw' : ¬ (row.incarnation.timers.wake < wake) := hw; simp [hw', hat1]
              · have hwr : ({ row with owes := true, reset := conn.Reset.Owed e sq tos hl tp tv te } : conn.Conn Bf Rn) = row := by
                  rw [← howes, ← hr]
                simp only [bind_ok, uncurry_apply_pair, hwr, hp', hp]
                cases p <;> simp
    · have hge : ¬ (at_ < count) := hlt
      refine Or.inr ⟨?_, wake, ⟨le_refl _, fun _ _ h1 h2 _ _ => by omega⟩,
        (by intro j row h1 h2; omega), fun hw _ _ => hw, dwalk_end mem s far1 hasDef floor count at_ wake hge⟩
      rintro ⟨j, _, _, h1, h2, -⟩; omega

theorem earliest_deferred_loop_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool) (floor : U64) :
    ∀ (fuel : Nat) (count at_ : Usize) (wake : U64),
      count.val - at_.val ≤ fuel →
      (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
        ∃ p, planOf mem row = ok p) →
      (HotNonDefIn mem s hasDef count at_ ∧ dwalk mem s far1 hasDef floor count wake at_ = ok 0#u64) ∨
      (¬ HotNonDefIn mem s hasDef count at_ ∧ ∃ m,
        NonDefLeIn mem s hasDef count at_ wake m ∧
        (floor.val ≤ wake.val → floor.val ≤ far1.val →
          (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
            ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
          floor.val ≤ m.val) ∧
        dwalk mem s far1 hasDef floor count wake at_ = dwalkEnd mem s far1 m) := by
  intro fuel count at_ wake hfuel hplan
  rcases earliest_deferred_loop_with_bounds mem hRows s far1 hasDef floor fuel count at_ wake hfuel hplan with
    hot | ⟨cold, m, nondef, _, lower, run⟩
  · exact Or.inl hot
  · exact Or.inr ⟨cold, m, nondef, lower, run⟩

/-- Complete specification of `Tcp.earliest_deferred` (including the `clock != deferred_at → 0`
guard landed in `d2a2906a7c`). -/
theorem earliest_deferred_with_bounds
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hplan : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p) :
    let hasDef : Bool := ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8)
    ∃ w : U64, Tcp.earliest_deferred mem s = ok w ∧
      (w = 0#u64 ∨
        (s.clock = s.deferred_at ∧
          ¬ HotNonDefIn mem s hasDef count 0#usize ∧
          ∃ m, NonDefLeIn mem s hasDef count 0#usize seq.FAR m ∧
            (m ≠ seq.FAR → w = m) ∧
            (s.deferred_at.val < seq.FAR.val - 1 →
              (∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
                ¬ isDefRow hasDef row → s.deferred_at.val < row.incarnation.timers.wake.val) →
              s.deferred_at.val < w.val))) ∧
      (∀ j row, j.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
        isDefRow hasDef row → w.val < seq.FAR.val) := by
  intro hasDef
  unfold Tcp.earliest_deferred
  by_cases hclk_ne : (s.clock != s.deferred_at) = true
  · exact ⟨0#u64, by simp [hclk_ne], Or.inl rfl, by intro _ _ _ _ _; rw [far_val]; decide⟩
  · have hclk_eq : s.clock = s.deferred_at := by
      have hnb : ¬ (s.clock ≠ s.deferred_at) := fun h => hclk_ne (bne_iff_ne.mpr h)
      exact Classical.not_not.mp hnb
    have hclk_f : (s.clock != s.deferred_at) = false := Bool.eq_false_iff.mpr hclk_ne
    simp only [hclk_f, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨far1, hfar1, hfar1v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64)
      (by rw [far_val]; decide))
    have hfar1v' : far1.val = seq.FAR.val - 1 := by simp at hfar1v; exact hfar1v.1
    have hfl : ∃ floor : U64,
        (if s.deferred_at < far1 then s.deferred_at + 1#u64 else ok far1) = ok floor ∧
        floor.val = min (s.deferred_at.val + 1) far1.val := by
      by_cases hlt : s.deferred_at.val < far1.val
      · have hlt' : s.deferred_at < far1 := hlt
        obtain ⟨fl, hfl, hflv⟩ := ok_of_spec (UScalar.add_spec (x := s.deferred_at) (y := 1#u64)
          (by rw [far_val] at hfar1v'; scalar_tac))
        have hflv' : fl.val = s.deferred_at.val + 1 := by simpa using hflv
        exact ⟨fl, by simp [hlt', hfl], by omega⟩
      · have hlt' : ¬ (s.deferred_at < far1) := hlt
        exact ⟨far1, by simp [hlt'], by omega⟩
    obtain ⟨floor, hfloor, hfloorv⟩ := hfl
    have hspec := earliest_deferred_loop_with_bounds mem hRows s far1 hasDef floor count.val count 0#usize seq.FAR
      (by simp) (fun j row _ hj => hplan j row hj)
    simp only [lift, bind_ok, hfar1, hfloor, hcnt]
    change ∃ w : U64, dwalk mem s far1 hasDef floor count seq.FAR 0#usize = ok w ∧ _
    rcases hspec with ⟨_, h0⟩ | ⟨hno, m, hnd, hdef, hfl_ge, hend⟩
    · exact ⟨0#u64, h0, Or.inl rfl, by intro _ _ _ _ _; rw [far_val]; decide⟩
    · obtain ⟨w, hw, hwm⟩ := dwalkEnd_total mem hRows s count hcnt far1 m
      have finite : ∀ j row, j.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
          isDefRow hasDef row → w.val < seq.FAR.val := by
        intro j row hj hr hd
        have hm := hdef j row (Nat.zero_le _) hj hr hd
        have hb : defWake far1 floor row < seq.FAR.val := by
          unfold defWake
          split <;> rw [hfar1v', far_val] at * <;> omega
        have hmne : m ≠ seq.FAR := fun he => by rw [he] at hm; omega
        rw [hwm hmne]
        exact lt_of_le_of_lt hm hb
      refine ⟨w, hend.trans hw, Or.inr ⟨hclk_eq, hno, m, hnd, hwm, ?_⟩, finite⟩
      intro hlt_at hall
      have hfv : floor.val = s.deferred_at.val + 1 := by omega
      have hm_ge : floor.val ≤ m.val :=
        hfl_ge (by rw [far_val] at hfar1v' ⊢; omega) (by omega)
          (fun j row _ hj hr hnd' => by have := hall j row hj hr hnd'; omega)
      by_cases hmfar : m = seq.FAR
      · unfold dwalkEnd walkEnd at hw
        by_cases ho : ((s.owed_len > 0#usize) && (m = seq.FAR)) = true
        · simp only [ho, ↓reduceIte] at hw; obtain rfl := ok_inj hw; omega
        · simp only [ho, ↓reduceIte] at hw
          by_cases hclk : seq.FAR.val / 2 ≤ s.clock.val
          · simp only [hmfar, hclk, and_self, ↓reduceIte] at hw
            unfold Tcp.earliest_near_max at hw
            rw [hcnt, bind_ok] at hw
            obtain ⟨w1, hw1, h1, h2⟩ := near_max_loop_spec mem hRows s.rows count.val count 0#usize (by simp)
            rw [hw1] at hw; obtain rfl := ok_inj hw
            by_cases hex : ∃ (j : Usize) (row : conn.Conn Bf Rn), (0#usize).val ≤ j.val ∧ j.val < count.val ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) ∧
                TcpLayerTopTimersWake.NearWork row
            · have := h1 hex; omega
            · have := h2 hex; rw [this]; omega
          · simp only [hmfar, hclk, and_false, ↓reduceIte] at hw
            obtain rfl := ok_inj hw; omega
      · rw [hwm hmfar]; omega
theorem earliest_deferred_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hplan : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p) :
    let hasDef : Bool := ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8)
    ∃ w : U64, Tcp.earliest_deferred mem s = ok w ∧
      (w = 0#u64 ∨
        (s.clock = s.deferred_at ∧
          ¬ HotNonDefIn mem s hasDef count 0#usize ∧
          ∃ m, NonDefLeIn mem s hasDef count 0#usize seq.FAR m ∧
            (m ≠ seq.FAR → w = m) ∧
            (s.deferred_at.val < seq.FAR.val - 1 →
              (∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
                ¬ isDefRow hasDef row → s.deferred_at.val < row.incarnation.timers.wake.val) →
              s.deferred_at.val < w.val))) := by
  intro hasDef
  obtain ⟨w, run, facts, _⟩ := earliest_deferred_with_bounds mem hRows s count hcnt hplan
  exact ⟨w, run, facts⟩

/-- A host whose actual wake is FAR has no deferred row. -/
theorem wake_far_no_deferred
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key s cs l) (queue : HostQueueInv mem laws s l)
    (wake : (tcpTakes mem).LayerInst.wake s = ok seq.FAR) :
    ∀ i row, SlotSome mem s i row → (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  intro i row slot
  by_cases closed : row.incarnation.state = .Closed
  · exact ((rows.slot_wf i row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.1 closed).2.2
  · by_contra deferred
    have mask := queue.deferred_rows_sync ⟨i, row, slot, closed, deferred⟩
    have hasDef : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true := bne_iff_ne.mpr mask
    have maskNe : s.deferred_mask ≠ 0#u8 := by
      intro heq
      have hzero : (0#u8 &&& DEFERRED_ROWS) = 0#u8 := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and]
        simp
      exact mask (by rw [heq]; exact hzero)
    obtain ⟨count, counted, _⟩ := rows.count_ok
    have plan : ∀ j row, j.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
        ∃ p, planOf mem row = ok p :=
      fun j row hj hr => planOf_total mem laws config key rows ⟨count, counted, hj, hr⟩
    obtain ⟨w, run, _, finite⟩ := earliest_deferred_with_bounds mem laws.rows s count counted plan
    change Tcp.earliest mem s = ok seq.FAR at wake
    have hmask : (s.deferred_mask != 0#u8) = true := bne_iff_ne.mpr maskNe
    unfold Tcp.earliest at wake
    simp only [hmask, ↓reduceIte, lift, bind_ok] at wake
    split at wake
    · have eq := ok_inj wake
      have := congrArg UScalar.val eq
      rw [far_val] at this
      contradiction
    · rw [run] at wake
      obtain rfl := ok_inj wake
      obtain ⟨n, hn, hi, hr⟩ := slot
      rw [counted] at hn
      obtain rfl := ok_inj hn
      exact (Nat.lt_irrefl _) (finite i row hi hr ⟨hasDef, deferred⟩)

#print axioms earliest_deferred_loop_with_bounds
#print axioms earliest_deferred_with_bounds
#print axioms wake_far_no_deferred

end DeferredWalk

/-! ## `DueInv`-powered `Recoverable` helper for `wake_step` -/

/-- `Recoverable l t` from `TcpTopRel` + `Recoverable l (latest l)` when every active row
either is already deferred at `s.clock` (giving `AckDeferredBelow`) or is quiet for ACKs
with `t ≤ timers.ack`. -/
theorem recoverable_of_rel_due_at_sync
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hQ : HostQueueInv mem laws s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hDue : DueInv mem laws s cs l)
    (ht : s.clock.val ≤ t)
    (hrec_lat : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).latest l))
    (hrows_ok : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
      (CallsEv.deferred s.clock.val (slotRecordId i row) ∈ l) ∨
      ((row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen → row.incarnation.state ≠ .SynSent →
          ¬ (row.incarnation.ack_owed = true ∧ row.owes = true)) ∧
       (row.incarnation.timers.ack ≠ seq.FAR → t ≤ row.incarnation.timers.ack.val))) :
    (tcpHostForm config.receive_bytes key).Recoverable l t := by
  have hrec_clk : (tcpHostForm config.receive_bytes key).Recoverable l s.clock.val := by
    rw [hClk.clock_eq]; exact hrec_lat
  obtain ⟨hack_all, hfin_closed, hlive_clk⟩ :=
    ackDeadlines_and_live_of_rel_recoverable hClk hR hRows (Nat.le_refl _) hrec_clk
  refine recoverable_of_rel_at hClk hQ hR hRows ht hack_all hfin_closed ?_
    (TcpLayerTopRecoverable.unmatchedIcmpOk_of_recoverable hrec_lat)
  intro i row inc hact idx r hi hna
  by_cases hex : ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
      acksRx inc.agreed (inc.proto.take idx) r tx = true
  · obtain ⟨k, tx, hik, hk, hacks⟩ := hex
    by_cases hlt : tx.t < r.t + ackDelayMs
    · exact Or.inl ⟨k, tx, hik, hk, Or.inl hlt, hacks⟩
    · rcases hack_all _ hact.2.2.2.in_names inc (List.mem_of_getLast? hact.2.2.1)
          idx k r hik hi hna ⟨.sent tx, hk, by simp [Event.time]; omega⟩ with
        ⟨k', tx', hik', _, hk', hkt', hacks'⟩ | hdef
      · exact Or.inl ⟨k', tx', hik', hk', Or.inl hkt', hacks'⟩
      · exact Or.inr (Or.inr hdef)
  · have hunacked : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        acksRx inc.agreed (inc.proto.take idx) r tx = false := by
      intro k tx hik hk
      cases ha : acksRx inc.agreed (inc.proto.take idx) r tx with
      | false => rfl
      | true => exact False.elim (hex ⟨k, tx, hik, hk, ha⟩)
    rcases hrows_ok i row inc hact with hdef_clk | ⟨hno_owes, hack_ge⟩
    · -- Row was deferred at `s.clock`: since `Recoverable l s.clock` holds, `s.clock < r.t + 500`
      -- (or already `AckDeferredBelow`), and `r.t ≤ s.clock`, yielding `AckDeferredBelow`!
      rcases hlive_clk i row inc hact idx r hi hna with ⟨k, tx, hik, hk, _, hacks⟩ | hlt_clk | hdb
      · exact False.elim (hex ⟨k, tx, hik, hk, hacks⟩)
      · have hrt_le : r.t ≤ s.clock.val :=
          Uniq.proto_event_time_le hR hClk.host_time_le hact.2.2.2.in_names
            (List.mem_of_getLast? hact.2.2.1) (List.mem_of_getElem? hi)
        exact Or.inr (Or.inr ⟨s.clock.val, hdef_clk, hrt_le, hlt_clk⟩)
      · exact Or.inr (Or.inr hdb)
    · obtain ⟨h1, h2, h3, hcases⟩ := hDue.ack_deadline_armed i row inc idx r hact hi hna hunacked
      rcases hcases with h1' | ⟨_, _, hdef | hclk_ge⟩ | ⟨hne_far, hlt_ack⟩
      · exact False.elim (hno_owes h1 h2 h3 h1')
      · exact Or.inr (Or.inr hdef)
      · rcases hlive_clk i row inc hact idx r hi hna with ⟨k, tx, hik, hk, _, hacks⟩ | hlt_clk | hdb
        · exact False.elim (hex ⟨k, tx, hik, hk, hacks⟩)
        · omega
        · exact Or.inr (Or.inr hdb)
      · have bound := hack_ge hne_far
        change row.incarnation.timers.ack.val < r.t + ackDelayMs at hlt_ack
        exact Or.inr (Or.inl (by omega))

/-! ## `wake_step` theorem -/

/-- Complete unconditional proof of `Phase4Timers.wake_step`. -/
theorem wake_step {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key s l h) :
    let r := tcpHostForm config.receive_bytes key
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  intro r
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hplan_all : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p :=
    fun j row hj hrow =>
      planOf_total mem laws config key hRows ⟨count, hcnt, hj, hrow⟩
  have hzero_ok : ∀ (t : Nat), r.Recoverable l (r.latest l) → ¬ r.Recoverable l t →
      (0#u64).val ≠ U64.max ∧ (0#u64).val < t := by
    intro t hrec hnot
    have hlt : s.clock.val < t := by
      by_contra hle
      have hle' : t ≤ r.latest l := by rw [← hRel.clock_inv.clock_eq]; omega
      exact hnot (recoverable_mono_le hle' hrec)
    exact ⟨by simp [U64.max, UScalar.max, U64.numBits], by change 0 < t; omega⟩
  change ∃ w : U64, Tcp.earliest mem s = ok w ∧ _
  unfold Tcp.earliest
  simp only [lift, bind_ok]
  by_cases h1 : ((s.owed_len > 0#usize) && ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = true
  · exact ⟨0#u64, by simp only [h1, ↓reduceIte], fun hrec t hnot => hzero_ok t hrec hnot⟩
  · simp only [h1, ↓reduceIte]
    by_cases hdef : (s.deferred_mask != 0#u8) = true
    · -- Deferred path: `Tcp.earliest_deferred`
      simp only [hdef, ↓reduceIte]
      obtain ⟨w, hw, hw_spec⟩ := earliest_deferred_spec mem laws.rows s count hcnt hplan_all
      refine ⟨w, hw, fun hrec t hnot => ?_⟩
      have hlt_clk : s.clock.val < t := by
        by_contra hle
        have hle' : t ≤ r.latest l := by rw [← hRel.clock_inv.clock_eq]; omega
        exact hnot (recoverable_mono_le hle' hrec)
      rcases hw_spec with rfl | ⟨hclk_eq, hnohot, m, hnd, hwm, _⟩
      · exact hzero_ok t hrec hnot
      · -- Show `m ≠ FAR` and `m.val < t`; then `w = m` gives `w.val ≠ U64.max ∧ w.val < t`!
        have hm_ne_far : m ≠ seq.FAR := by
          intro hmfar
          apply hnot
          apply recoverable_of_rel_due_at_sync hRel.clock_inv hRel.host_queue hR hRows hDue
            (Nat.le_of_lt hlt_clk) hrec
          intro i row inc hact
          by_cases hbit : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
          · left
            rw [hclk_eq]
            exact hRel.host_queue.deferred_row_logged i row hact.1 hact.2.1 hbit
          · right
            have hnd_row : ¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row :=
              fun hd => hbit hd.2
            obtain ⟨n, hn, hilt, hrow⟩ := hact.1
            rw [hcnt] at hn; obtain rfl := ok_inj hn
            refine ⟨?_, ?_⟩
            · intro hs1 hs2 hs3 ⟨hao, how⟩
              obtain ⟨p, hp⟩ := hplan_all i row hilt hrow
              have hpn := ack_owed_plan_not_nothing mem row p hp hao hs1 hs2 hs3
              exact hnohot ⟨i, row, p, Nat.zero_le _, hilt, hrow, hnd_row, hp, ⟨how, Or.inr hpn⟩⟩
            · intro hack_ne
              have hmle := hnd.2 i row (Nat.zero_le _) hilt hrow hnd_row
              have hweq := hNB.timers_wake_eq i row ⟨count, hcnt, hilt, hrow⟩
              simp only [conn.Conn.timers] at hweq
              rw [hmfar, far_val] at hmle
              have hwfar : row.incarnation.timers.ack.val = seq.FAR.val := by
                have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
                have hfv := far_val
                omega
              exact absurd (UScalar.eq_of_val_eq hwfar) hack_ne
        have hw_eq_m : w = m := hwm hm_ne_far
        have hw_ne_max : w.val ≠ U64.max := by
          intro hmax; apply hm_ne_far
          apply UScalar.eq_of_val_eq
          rw [← hw_eq_m, hmax, far_val]; scalar_tac
        have hw_lt_t : w.val < t := by
          by_contra hge
          apply hnot
          apply recoverable_of_rel_due_at_sync hRel.clock_inv hRel.host_queue hR hRows hDue
            (Nat.le_of_lt hlt_clk) hrec
          intro i row inc hact
          by_cases hbit : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
          · left
            rw [hclk_eq]
            exact hRel.host_queue.deferred_row_logged i row hact.1 hact.2.1 hbit
          · right
            have hnd_row : ¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row :=
              fun hd => hbit hd.2
            obtain ⟨n, hn, hilt, hrow⟩ := hact.1
            rw [hcnt] at hn; obtain rfl := ok_inj hn
            refine ⟨?_, ?_⟩
            · intro hs1 hs2 hs3 ⟨hao, how⟩
              obtain ⟨p, hp⟩ := hplan_all i row hilt hrow
              have hpn := ack_owed_plan_not_nothing mem row p hp hao hs1 hs2 hs3
              exact hnohot ⟨i, row, p, Nat.zero_le _, hilt, hrow, hnd_row, hp, ⟨how, Or.inr hpn⟩⟩
            · intro _
              have hmle := hnd.2 i row (Nat.zero_le _) hilt hrow hnd_row
              have hweq := hNB.timers_wake_eq i row ⟨count, hcnt, hilt, hrow⟩
              simp only [conn.Conn.timers] at hweq
              rw [← hw_eq_m] at hmle
              omega
        exact ⟨hw_ne_max, hw_lt_t⟩
    · -- Non-deferred path: `Tcp.earliest_loop`
      have hdef_f : (s.deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdef
      simp only [hdef_f, Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok]
      change ∃ w : U64, walk mem s count seq.FAR 0#usize = ok w ∧ _
      rcases earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
          (fun j row _ hj hr _ => hplan_all j row hj hr) with ⟨_, h0⟩ | ⟨hnohot, m, hmin, hend⟩
      · exact ⟨0#u64, h0, fun hrec t hnot => hzero_ok t hrec hnot⟩
      · have hwe : ∃ w, walkEnd mem s m = ok w ∧ (m ≠ seq.FAR → w = m) := by
          unfold walkEnd
          by_cases hc : m = seq.FAR ∧ seq.FAR.val / 2 ≤ s.clock.val
          · simp only [hc.1, hc.2, and_self, ↓reduceIte]
            unfold Tcp.earliest_near_max
            rw [hcnt, bind_ok]
            obtain ⟨w, hw, _, _⟩ := near_max_loop_spec mem laws.rows s.rows count.val count 0#usize (by simp)
            exact ⟨w, hw, fun h => absurd rfl h⟩
          · exact ⟨m, by simp [hc], fun _ => rfl⟩
        obtain ⟨w, hw, hwm⟩ := hwe
        refine ⟨w, hend.trans hw, fun hrec t hnot => ?_⟩
        have hlt_clk : s.clock.val < t := by
          by_contra hle
          have hle' : t ≤ r.latest l := by rw [← hRel.clock_inv.clock_eq]; omega
          exact hnot (recoverable_mono_le hle' hrec)
        have hm_ne_far : m ≠ seq.FAR := by
          intro hmfar
          apply hnot
          apply recoverable_of_rel_due_at_sync hRel.clock_inv hRel.host_queue hR hRows hDue
            (Nat.le_of_lt hlt_clk) hrec
          intro i row inc hact
          right
          obtain ⟨n, hn, hilt, hrow⟩ := hact.1
          rw [hcnt] at hn; obtain rfl := ok_inj hn
          refine ⟨?_, ?_⟩
          · intro hs1 hs2 hs3 ⟨hao, how⟩
            obtain ⟨p, hp⟩ := hplan_all i row hilt hrow
            have hpn := ack_owed_plan_not_nothing mem row p hp hao hs1 hs2 hs3
            exact hnohot ⟨i, row, p, Nat.zero_le _, hilt, hrow, hp, ⟨how, Or.inr hpn⟩⟩
          · intro hack_ne
            have hmle := hmin.2.1 i row (Nat.zero_le _) hilt hrow
            have hweq := hNB.timers_wake_eq i row ⟨count, hcnt, hilt, hrow⟩
            simp only [conn.Conn.timers] at hweq
            rw [hmfar, far_val] at hmle
            have hwfar : row.incarnation.timers.ack.val = seq.FAR.val := by
              have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
              have hfv := far_val
              omega
            exact absurd (UScalar.eq_of_val_eq hwfar) hack_ne
        have hw_eq_m : w = m := hwm hm_ne_far
        have hw_ne_max : w.val ≠ U64.max := by
          intro hmax; apply hm_ne_far
          apply UScalar.eq_of_val_eq
          rw [← hw_eq_m, hmax, far_val]; scalar_tac
        have hw_lt_t : w.val < t := by
          by_contra hge
          apply hnot
          apply recoverable_of_rel_due_at_sync hRel.clock_inv hRel.host_queue hR hRows hDue
            (Nat.le_of_lt hlt_clk) hrec
          intro i row inc hact
          right
          obtain ⟨n, hn, hilt, hrow⟩ := hact.1
          rw [hcnt] at hn; obtain rfl := ok_inj hn
          refine ⟨?_, ?_⟩
          · intro hs1 hs2 hs3 ⟨hao, how⟩
            obtain ⟨p, hp⟩ := hplan_all i row hilt hrow
            have hpn := ack_owed_plan_not_nothing mem row p hp hao hs1 hs2 hs3
            exact hnohot ⟨i, row, p, Nat.zero_le _, hilt, hrow, hp, ⟨how, Or.inr hpn⟩⟩
          · intro _
            have hmle := hmin.2.1 i row (Nat.zero_le _) hilt hrow
            have hweq := hNB.timers_wake_eq i row ⟨count, hcnt, hilt, hrow⟩
            simp only [conn.Conn.timers] at hweq
            rw [← hw_eq_m] at hmle
            omega
        exact ⟨hw_ne_max, hw_lt_t⟩

#print axioms wake_step

end TcpLayerTopTimersWakeStep
