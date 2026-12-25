import RfcFormTcpCalls.PathAndReceive
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestDeferredLoop
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerHostWalks (walk dwalk dwalkAdvanced)
open TcpLayerTopTimersWake (Hot planOf lessWake HotIn MinIn walkEnd earliest_loop_spec near_max_loop_spec)
open TcpLayerTopTimersPlan (planOf_total ack_owed_plan_not_nothing)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersWakeStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section DeferredWalk

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! # Phase 4: `Tcp::earliest_deferred` walk and `wake_step`

Proves:
* `earliest_deferred_loop_spec` and `earliest_deferred_spec`: complete walk
  specification of `Tcp::earliest_deferred` over all rows.
* `recoverable_of_rel_due_at_sync`: `DueInv`-powered `Recoverable` theorem
  allowing `COLD_DEFERRED` rows to be discharged via `AckDeferredBelow` (from
  `deferred_row_logged` when `s.clock = s.deferred_at`).
* `wake_step_core`: proves `MeetsRfc.wake` (given the `clock != deferred_at`
  and `deferred_row_logged` conditions, plus `plan_lost` `h_cwnd`).
-/

/-- Whether a row is marked `COLD_DEFERRED` when deferred rows exist. -/
def isDefRow {Bf Rn : Type} (hasDef : Bool) (row : conn.Conn Bf Rn) : Prop :=
  hasDef = true ∧ (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

/-- What a row asks of the deferred walk: work now when it owes and its plan
is not `Nothing`, or it owes a reset and the owed ring has a free place
(`ringFree`) to take it. -/
def HotD {Bf Rn : Type} (ringFree : Bool) (row : conn.Conn Bf Rn) (p : output.Planned) : Prop :=
  row.owes = true ∧ ((row.reset ≠ conn.Reset.None ∧ ringFree = true) ∨ p ≠ output.Planned.Nothing)

theorem HotD.hot {Bf Rn : Type} {ringFree : Bool} {row : conn.Conn Bf Rn} {p : output.Planned}
    (h : HotD ringFree row p) : Hot row p :=
  ⟨h.1, h.2.imp And.left id⟩

theorem HotD.of_hot {Bf Rn : Type} {row : conn.Conn Bf Rn} {p : output.Planned}
    (h : Hot row p) : HotD true row p :=
  ⟨h.1, h.2.imp (fun r => ⟨r, rfl⟩) id⟩

theorem HotD.of_hot_free {Bf Rn : Type} {ringFree : Bool} {row : conn.Conn Bf Rn}
    {p : output.Planned} (h : Hot row p) (free : ringFree = true) : HotD ringFree row p :=
  ⟨h.1, h.2.imp (fun r => ⟨r, free⟩) id⟩

/-- The deferred walk answers that the row is due now: it is not put off and hot, or it is put off and its
user timeout is reached, so the next `prepare` ticks it. -/
def RowDue (hasDef ringFree : Bool) (clock : U64) (row : conn.Conn Bf Rn) : Prop :=
  (¬ isDefRow hasDef row ∧ ∃ p, planOf mem row = ok p ∧ HotD ringFree row p) ∨
    (isDefRow hasDef row ∧ row.incarnation.user_timeout_at.val ≤ clock.val)

/-- Some row in `at_..count` is due now. -/
def DueIn (s : Tcp M Bf Rn Rw Ow) (hasDef ringFree : Bool) (count at_ : Usize) : Prop :=
  ∃ (j : Usize) (row : conn.Conn Bf Rn),
    at_.val ≤ j.val ∧ j.val < count.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) ∧
    RowDue mem hasDef ringFree s.clock row

/-- The wake contribution of a single row in `earliest_deferred_loop`, bounded
above by `row.incarnation.timers.wake` for non-deferred rows. -/
def NonDefLeIn (s : Tcp M Bf Rn Rw Ow) (hasDef : Bool) (count at_ : Usize) (wake m : U64) : Prop :=
  m.val ≤ wake.val ∧
  (∀ (j : Usize) (row : conn.Conn Bf Rn),
    at_.val ≤ j.val → j.val < count.val →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
    ¬ isDefRow hasDef row →
    m.val ≤ row.incarnation.timers.wake.val)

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
    (floor : U64) (ringFree : Bool) (count at_ : Usize) (wake : U64) (hge : ¬ at_ < count) :
    dwalk mem s far1 hasDef floor ringFree count wake at_ = dwalkEnd mem s far1 wake := by
  unfold dwalk dwalkEnd walkEnd
  rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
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
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (far1 m : U64) :
    ∃ w, dwalkEnd mem s far1 m = ok w ∧ (m ≠ seq.FAR → w = m) := by
  unfold dwalkEnd walkEnd
  by_cases hm : m = seq.FAR
  · by_cases ho : ((s.owed_len > 0#usize) && (m = seq.FAR)) = true
    · exact ⟨far1, by simp only [ho, ↓reduceIte], fun h => absurd hm h⟩
    · simp only [ho, ↓reduceIte]
      by_cases hclk : seq.FAR.val / 2 ≤ s.clock.val
      · simp only [hm, hclk, and_self, ↓reduceIte]
        simp only [TcpEffect.Tcp.earliest_near_max_eq]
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
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
    isDefRow hasDef row → m.val ≤ defWake far1 floor row

/-- Complete walk specification for `Tcp.earliest_deferred_loop`:
* Either some row in `at_..count` is due now and the loop answers `ok 0`,
* Or no row is due now and the loop ends at `dwalkEnd mem s far1 m` for some
  `m` with `NonDefLeIn mem s hasDef count at_ wake m` (and when `m` is clamped by `floor`,
  `m.val ≥ min wake.val floor.val` whenever all non-deferred rows have `wake ≥ floor`). -/
theorem earliest_deferred_loop_with_bounds
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool) :
    ∀ (fuel : Nat) (count at_ : Usize) (wake : U64),
      count.val - at_.val ≤ fuel →
      (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        ∃ p, planOf mem row = ok p) →
      (DueIn mem s hasDef ringFree count at_ ∧ dwalk mem s far1 hasDef floor ringFree count wake at_ = ok 0#u64) ∨
      (¬ DueIn mem s hasDef ringFree count at_ ∧ ∃ m,
        NonDefLeIn mem s hasDef count at_ wake m ∧
        DefLeIn mem s far1 hasDef floor count at_ m ∧
        (floor.val ≤ wake.val → floor.val ≤ far1.val →
          (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
            ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
          floor.val ≤ m.val) ∧
        dwalk mem s far1 hasDef floor ringFree count wake at_ = dwalkEnd mem s far1 m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro count at_ wake hfuel _
    have hge : ¬ (at_ < count) := fun h => by have : at_.val < count.val := h; omega
    refine Or.inr ⟨?_, wake, ⟨le_refl _, fun _ _ h1 h2 _ _ => by omega⟩,
      (by intro j row h1 h2; omega), fun hw _ _ => hw, dwalk_end mem s far1 hasDef floor ringFree count at_ wake hge⟩
    rintro ⟨j, _, h1, h2, -⟩; omega
  | succ fuel ih =>
    intro count at_ wake hfuel hplan
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      obtain ⟨at1, hat1, hat1v⟩ :=
        ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hat1v' : at1.val = at_.val + 1 := by simpa using hat1v
      have hplan' : ∀ (j : Usize) (row : conn.Conn Bf Rn), at1.val ≤ j.val → j.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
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
          dwalk mem s far1 hasDef floor ringFree count wake at_ =
            dwalk mem s far1 hasDef floor ringFree count w' at1 →
          w'.val ≤ wake.val →
          (∀ row, o0 = some row → ¬ isDefRow hasDef row → w'.val ≤ row.incarnation.timers.wake.val) →
          (∀ row, o0 = some row → isDefRow hasDef row → w'.val ≤ defWake far1 floor row) →
          (floor.val ≤ wake.val → floor.val ≤ far1.val →
            (∀ row, o0 = some row → ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
            floor.val ≤ w'.val) →
          (∀ row, o0 = some row → ¬ RowDue mem hasDef ringFree s.clock row) →
          (DueIn mem s hasDef ringFree count at_ ∧ dwalk mem s far1 hasDef floor ringFree count wake at_ = ok 0#u64) ∨
          (¬ DueIn mem s hasDef ringFree count at_ ∧ ∃ m,
            NonDefLeIn mem s hasDef count at_ wake m ∧
            DefLeIn mem s far1 hasDef floor count at_ m ∧
            (floor.val ≤ wake.val → floor.val ≤ far1.val →
              (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
                ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
              floor.val ≤ m.val) ∧
            dwalk mem s far1 hasDef floor ringFree count wake at_ = dwalkEnd mem s far1 m) := by
        intro w' heq hle hrowle hdefle hfl hcold
        have hback : DueIn mem s hasDef ringFree count at_ → DueIn mem s hasDef ringFree count at1 := by
          rintro ⟨j, row, h1, h2, hr, due⟩
          rcases hsplit j h1 h2 with rfl | hj
          · rw [hrow0] at hr
            exact absurd due (hcold row (ok_inj hr))
          · exact ⟨j, row, hj.1, hj.2, hr, due⟩
        rcases ih count at1 w' (by omega) hplan' with ⟨hh, hw⟩ | ⟨hno, m, ⟨hm1, hm2⟩, hmdef, hmfl, hw⟩
        · obtain ⟨j, row, h1, h2, hr, due⟩ := hh
          exact Or.inl ⟨⟨j, row, by omega, h2, hr, due⟩, heq.trans hw⟩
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
        refine hcont wake ?_ (le_refl _) (fun _ h => by cases h) (fun _ h => by cases h) (fun hw _ _ => hw) (fun _ h => by cases h)
        unfold dwalk; rw [TcpEffect.Tcp.earliest_deferred_loop_eq]; simp [hlt', hrow0, hat1]
      | some row =>
        have hnondef_branch : ¬ isDefRow hasDef row →
            (dwalk mem s far1 hasDef floor ringFree count wake at_ =
              if row.owes then
                do let (r, b2) ← match row.reset with
                    | conn.Reset.None => ok (conn.Reset.None, false)
                    | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, true)
                   let p1 ← planOf mem { row with reset := r }
                   let b3 ← match p1 with
                    | output.Planned.Segment _ => ok false
                    | output.Planned.Held => ok false
                    | output.Planned.Nothing => ok true
                   if (b2 && ringFree) || (¬ b3) then ok 0#u64
                   else dwalk mem s far1 hasDef floor ringFree count (lessWake row wake) at1
              else dwalk mem s far1 hasDef floor ringFree count (lessWake row wake) at1) →
            (DueIn mem s hasDef ringFree count at_ ∧ dwalk mem s far1 hasDef floor ringFree count wake at_ = ok 0#u64) ∨
            (¬ DueIn mem s hasDef ringFree count at_ ∧ ∃ m,
              NonDefLeIn mem s hasDef count at_ wake m ∧
              DefLeIn mem s far1 hasDef floor count at_ m ∧
              (floor.val ≤ wake.val → floor.val ≤ far1.val →
                (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
                  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
                  ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
                floor.val ≤ m.val) ∧
              dwalk mem s far1 hasDef floor ringFree count wake at_ = dwalkEnd mem s far1 m) := by
          intro hnd hstep
          have cold (calm : ∀ p, planOf mem row = ok p → ¬ HotD ringFree row p) :
              ∀ r, some row = some r → ¬ RowDue mem hasDef ringFree s.clock r := by
            rintro _ ⟨⟩ (⟨_, p, hp, hh⟩ | ⟨hd, _⟩)
            · exact calm p hp hh
            · exact hnd hd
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
              (cold fun p _ hh => by have := hh.1; rw [howes] at this; cases this)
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
                  (cold fun p' hp' hh => by
                    rw [hp] at hp'; obtain rfl := ok_inj hp'
                    rcases hh.2 with h1 | h2
                    · exact absurd hr h1.1
                    · exact absurd rfl h2)
              | Segment sg =>
                simp only [bind_ok, Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at hstep
                exact Or.inl ⟨⟨at_, row, le_refl _, hlt, hrow0, .inl ⟨hnd, .Segment sg, hp,
                  ⟨howes, Or.inr (by intro hc; cases hc)⟩⟩⟩, hstep⟩
              | Held =>
                simp only [bind_ok, Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at hstep
                exact Or.inl ⟨⟨at_, row, le_refl _, hlt, hrow0, .inl ⟨hnd, .Held, hp,
                  ⟨howes, Or.inr (by intro hc; cases hc)⟩⟩⟩, hstep⟩
            · have hwr : ({ row with owes := true, reset := conn.Reset.Owed e sq tos hl tp tv te } : conn.Conn Bf Rn) = row := by
                rw [← howes, ← hr]
              simp only [hr, bind_ok, uncurry_apply_pair, hwr, hp] at hstep
              have hrne : row.reset ≠ conn.Reset.None := by rw [hr]; intro hc; cases hc
              cases ringFree with
              | true =>
                have hstep0 : dwalk mem s far1 hasDef floor true count wake at_ = ok 0#u64 := by
                  cases p <;> simp only [bind_ok, Bool.true_and, Bool.true_or, ↓reduceIte] at hstep <;>
                    exact hstep
                exact Or.inl ⟨⟨at_, row, le_refl _, hlt, hrow0, .inl ⟨hnd, p, hp,
                  ⟨howes, Or.inl ⟨hrne, rfl⟩⟩⟩⟩, hstep0⟩
              | false =>
                cases p with
                | Nothing =>
                  simp only [bind_ok, Bool.and_false, Bool.false_or, decide_eq_true_eq,
                    not_true_eq_false, ↓reduceIte] at hstep
                  refine hcont (lessWake row wake) hstep hlw.1
                    (fun r h _ => by cases h; exact hlw.2.1)
                    (fun r h hd => by cases h; exact False.elim (hnd hd))
                    (fun hw _ hall => hfl_lw hw (hall row rfl hnd))
                    (cold fun p' hp' hh => by
                      rw [hp] at hp'; obtain rfl := ok_inj hp'
                      rcases hh.2 with h1 | h2
                      · exact Bool.false_ne_true h1.2
                      · exact absurd rfl h2)
                | Segment sg =>
                  simp only [bind_ok, Bool.and_false, Bool.false_or, decide_eq_true_eq,
                    Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at hstep
                  exact Or.inl ⟨⟨at_, row, le_refl _, hlt, hrow0, .inl ⟨hnd, .Segment sg, hp,
                    ⟨howes, Or.inr (by intro hc; cases hc)⟩⟩⟩, hstep⟩
                | Held =>
                  simp only [bind_ok, Bool.and_false, Bool.false_or, decide_eq_true_eq,
                    Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at hstep
                  exact Or.inl ⟨⟨at_, row, le_refl _, hlt, hrow0, .inl ⟨hnd, .Held, hp,
                    ⟨howes, Or.inr (by intro hc; cases hc)⟩⟩⟩, hstep⟩
        cases hasDef with
        | false =>
          apply hnondef_branch (fun h => by cases h.1)
          unfold dwalk; rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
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
              cases p with
              | Segment _ => simp
              | Held => simp
              | Nothing =>
                cases ringFree with
                | true => simp
                | false =>
                  simp only [bind_ok, Bool.and_false, Bool.or_false, decide_eq_true_eq, not_true_eq_false,
                    ↓reduceIte, Bool.false_eq_true]
                  unfold lessWake
                  by_cases hw : row.incarnation.timers.wake.val < wake.val
                  · have hw' : row.incarnation.timers.wake < wake := hw; simp [hw', hat1]
                  · have hw' : ¬ (row.incarnation.timers.wake < wake) := hw; simp [hw', hat1]
        | true =>
          by_cases hbit : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
          · -- Deferred row: due when its user timeout is reached, and else updates `wake` to `w' ≤ wake` with `w' ≥ min wake floor` (and `≥ min wake far1`).
            have hbitb : ((row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true :=
              (u8_and_ne_zero_iff _ _).2 hbit
            have hisdef : isDefRow true row := ⟨rfl, hbit⟩
            by_cases late : row.incarnation.user_timeout_at ≤ s.clock
            · refine Or.inl ⟨⟨at_, row, le_refl _, hlt, hrow0, .inr ⟨hisdef, late⟩⟩, ?_⟩
              unfold dwalk; rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
              simp only [hlt', ↓reduceIte, hrow0, lift, bind_ok, hbitb, late]
            have hstep : ∃ w' : U64,
                dwalk mem s far1 true floor ringFree count wake at_ = dwalk mem s far1 true floor ringFree count w' at1 ∧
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
                · unfold dwalk; rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
                  simp only [hlt', ↓reduceIte, hrow0, lift, bind_ok, hbitb, late, hwf']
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
                · unfold dwalk; rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
                  simp only [hlt', ↓reduceIte, hrow0, lift, bind_ok, hbitb, late, hwf', hwfar_eq, hat1]
                · simp only [defWake, hwf, ↓reduceIte]
                  dsimp [wfar]; split <;> scalar_tac
            obtain ⟨w', heq, hle, hdefle, hfl⟩ := hstep
            exact hcont w' heq hle
              (fun r h hnd => by cases h; exact absurd hisdef hnd)
              (fun r h _ => by cases h; exact hdefle)
              (fun hw hf _ => hfl hw hf)
              (fun r h due => by cases h; exact due.elim (fun hot => hot.1 hisdef) fun over => late over.2)
          · -- Non-deferred row with `hasDef = true`
            have hbitb : ((row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = false := by
              rw [← Bool.not_eq_true]; intro hb; exact hbit ((u8_and_ne_zero_iff _ _).1 hb)
            apply hnondef_branch (fun h => hbit h.2)
            unfold dwalk; rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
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
                cases p with
                | Segment _ => simp
                | Held => simp
                | Nothing =>
                  cases ringFree with
                  | true => simp
                  | false =>
                    simp only [bind_ok, Bool.and_false, Bool.or_false, decide_eq_true_eq, not_true_eq_false,
                      ↓reduceIte, Bool.false_eq_true]
                    unfold lessWake
                    by_cases hw : row.incarnation.timers.wake.val < wake.val
                    · have hw' : row.incarnation.timers.wake < wake := hw; simp [hw', hat1]
                    · have hw' : ¬ (row.incarnation.timers.wake < wake) := hw; simp [hw', hat1]
    · have hge : ¬ (at_ < count) := hlt
      refine Or.inr ⟨?_, wake, ⟨le_refl _, fun _ _ h1 h2 _ _ => by omega⟩,
        (by intro j row h1 h2; omega), fun hw _ _ => hw, dwalk_end mem s far1 hasDef floor ringFree count at_ wake hge⟩
      rintro ⟨j, _, h1, h2, -⟩; omega

theorem earliest_deferred_loop_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool) :
    ∀ (fuel : Nat) (count at_ : Usize) (wake : U64),
      count.val - at_.val ≤ fuel →
      (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        ∃ p, planOf mem row = ok p) →
      (DueIn mem s hasDef ringFree count at_ ∧ dwalk mem s far1 hasDef floor ringFree count wake at_ = ok 0#u64) ∨
      (¬ DueIn mem s hasDef ringFree count at_ ∧ ∃ m,
        NonDefLeIn mem s hasDef count at_ wake m ∧
        (floor.val ≤ wake.val → floor.val ≤ far1.val →
          (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
            ¬ isDefRow hasDef row → floor.val ≤ row.incarnation.timers.wake.val) →
          floor.val ≤ m.val) ∧
        dwalk mem s far1 hasDef floor ringFree count wake at_ = dwalkEnd mem s far1 m) := by
  intro fuel count at_ wake hfuel hplan
  rcases earliest_deferred_loop_with_bounds mem hRows s far1 hasDef floor ringFree fuel count at_ wake hfuel hplan with
    hot | ⟨cold, m, nondef, _, lower, run⟩
  · exact Or.inl hot
  · exact Or.inr ⟨cold, m, nondef, lower, run⟩

/-- Once the clock moves, a real deferred row makes the host due. In its
absence the same scan computes the ordinary wake, which the clock ceiling
may advance to zero to settle remaining work. -/
private theorem dwalk_advanced
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool) :
    ∀ (fuel : Nat) (count at_ : Usize) (wake : U64),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      count.val - at_.val ≤ fuel →
      (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        ∃ p, planOf mem row = ok p) →
      dwalkAdvanced mem s far1 hasDef floor ringFree count wake at_ = ok 0#u64 ∨
        (dwalkAdvanced mem s far1 hasDef floor ringFree count wake at_ =
          dwalk mem s far1 hasDef floor ringFree count wake at_ ∧
          ∀ j row, at_.val ≤ j.val → j.val < count.val →
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
            ¬ isDefRow hasDef row) := by
  intro fuel
  induction fuel with
  | zero =>
    intro count at_ wake hcnt hfuel _
    have hend : ¬ (at_ < count) := fun h => by have : at_.val < count.val := h; omega
    have vacuous : ∀ j row, at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        ¬ isDefRow hasDef row := by
      intro j row h1 h2
      omega
    unfold dwalkAdvanced dwalk
    rw [Tcp.earliest_deferred_loop0.eq_def, TcpEffect.Tcp.earliest_deferred_loop_eq]
    simp only [hend, ↓reduceIte, Bool.true_eq]
    by_cases howed : ((s.owed_len > 0#usize) && (wake = seq.FAR)) = true
    · exact Or.inr ⟨by simp only [howed, ↓reduceIte], vacuous⟩
    · simp only [Bool.eq_false_iff.mpr howed, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨half, hhalf, _⟩ := TcpLayerTopTimersWake.far_half
      simp only [hhalf, bind_ok]
      by_cases hnear : ((wake = seq.FAR) && (s.clock >= half)) = true
      · simp only [hnear, ↓reduceIte]
        obtain ⟨terminal, htRun, _, _⟩ := near_max_loop_spec mem hRows s.rows count.val count 0#usize
          (by simp)
        have hWake : Tcp.earliest_near_max mem s = ok terminal := by
          simp [TcpEffect.Tcp.earliest_near_max_eq, hcnt, htRun]
        by_cases ht : terminal < seq.FAR
        · exact Or.inl (by simp only [hWake, bind_ok, ht, ↓reduceIte])
        · exact Or.inr ⟨by simp only [hWake, bind_ok, ht, ↓reduceIte], vacuous⟩
      · exact Or.inr ⟨by simp only [hnear, Bool.false_eq_true, ↓reduceIte], vacuous⟩
  | succ fuel ih =>
    intro count at_ wake hcnt hfuel hplan
    by_cases hlt : at_ < count
    · have hva : at_.val < count.val := hlt
      obtain ⟨next, hnext, hnextv⟩ := ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = at_.val + 1 := by simpa using hnextv
      obtain ⟨slot, -, read, -⟩ := hRows.1 s.rows at_
      have step (w : U64) :
          dwalkAdvanced mem s far1 hasDef floor ringFree count w next = ok 0#u64 ∨
            (dwalkAdvanced mem s far1 hasDef floor ringFree count w next =
              dwalk mem s far1 hasDef floor ringFree count w next ∧
              ∀ j row, next.val ≤ j.val → j.val < count.val →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
                ¬ isDefRow hasDef row) :=
        ih count next w hcnt (by omega) (fun j row hj hk hr => hplan j row (by omega) hk hr)
      have join (w : U64)
          (ha : dwalkAdvanced mem s far1 hasDef floor ringFree count wake at_ =
            dwalkAdvanced mem s far1 hasDef floor ringFree count w next)
          (hs : dwalk mem s far1 hasDef floor ringFree count wake at_ =
            dwalk mem s far1 hasDef floor ringFree count w next)
          (hn : ∀ row, slot = some row → ¬ isDefRow hasDef row) :
          dwalkAdvanced mem s far1 hasDef floor ringFree count wake at_ = ok 0#u64 ∨
            (dwalkAdvanced mem s far1 hasDef floor ringFree count wake at_ =
              dwalk mem s far1 hasDef floor ringFree count wake at_ ∧
              ∀ j row, at_.val ≤ j.val → j.val < count.val →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
                ¬ isDefRow hasDef row) := by
        rcases step w with h0 | ⟨heq, hall⟩
        · exact Or.inl (ha.trans h0)
        · refine Or.inr ⟨ha.trans (heq.trans hs.symm), ?_⟩
          intro j row h1 h2 hrow
          by_cases hj : j = at_
          · subst j
            rw [read] at hrow
            exact hn row (ok_inj hrow)
          · apply hall j row _ h2 hrow
            have hne : j.val ≠ at_.val := fun v => hj (UScalar.eq_of_val_eq v)
            omega
      cases slot with
      | none =>
        apply join wake
        · unfold dwalkAdvanced
          rw [Tcp.earliest_deferred_loop0.eq_def]
          simp [hlt, read, hnext]
        · unfold dwalk
          rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
          simp [hlt, read, hnext]
        · intro row hrow
          cases hrow
      | some row =>
        by_cases hdef : isDefRow hasDef row
        · left
          have hbit : ((row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true :=
            (u8_and_ne_zero_iff _ _).2 hdef.2
          unfold dwalkAdvanced
          rw [Tcp.earliest_deferred_loop0.eq_def]
          simp only [hlt, ↓reduceIte, read, bind_ok, lift, hdef.1, hbit]
        · have hskip : (hasDef && ((row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8)) = false := by
            rw [← Bool.not_eq_true, Bool.and_eq_true]
            exact fun h => hdef ⟨h.1, (u8_and_ne_zero_iff _ _).1 h.2⟩
          obtain ⟨plan, hplan⟩ := hplan at_ row (le_refl _) hva read
          have ha : dwalkAdvanced mem s far1 hasDef floor ringFree count wake at_ = _ :=
            Tcp.earliest_deferred_loop0.eq_def ..
          have hs : dwalk mem s far1 hasDef floor ringFree count wake at_ = _ :=
            TcpEffect.Tcp.earliest_deferred_loop_eq ..
          have hn : ∀ r, some row = some r → ¬ isDefRow hasDef r := by
            intro r hr
            cases hr
            exact hdef
          have hlw : (if row.incarnation.timers.wake < wake then ok row.incarnation.timers.wake
              else ok wake) = ok (lessWake row wake) := by
            unfold lessWake
            split <;> rfl
          have hplan' := hplan
          unfold planOf at hplan'
          cases hasDef <;>
            simp only [Bool.false_and, Bool.true_and] at hskip <;>
            simp only [hlt, ↓reduceIte, read, bind_ok, lift, hskip, Bool.true_eq,
              Bool.false_eq_true, hlw, hnext] at ha hs
          all_goals
            cases howes : row.owes
            · simp only [howes, Bool.false_eq_true, ↓reduceIte, hlw, bind_ok, hnext] at ha hs
              exact join (lessWake row wake) ha hs hn
            · simp only [howes, ↓reduceIte] at ha hs
              cases hr : row.reset <;> (
                have hframe : ({row with owes := true, reset := row.reset} : conn.Conn Bf Rn) = row := by
                  rw [← howes]
                rw [hr] at hframe
                simp only [hr, bind_ok, uncurry_apply_pair, hframe, hplan'] at ha hs)
              all_goals
                cases plan <;> cases ringFree <;>
                  simp only [bind_ok, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
                    Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true, decide_not,
                    Bool.decide_eq_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                    ↓reduceIte, hlw, hnext] at ha hs <;>
                  first
                  | exact Or.inl ha
                  | exact join (lessWake row wake) ha hs hn

    · have hzero : count.val - at_.val ≤ 0 := by
        have : ¬ (at_.val < count.val) := hlt
        omega
      exact ih count at_ wake hcnt (by omega) hplan

/-- Wake readback for both the current clock and the clock after a deferral. -/
theorem earliest_deferred_with_bounds
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hplan : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p)
    (sl : Slice Owed) (hsl : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl) :
    let hasDef : Bool := ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8)
    let ringFree : Bool := s.owed_len < Slice.len sl
    ∃ w : U64, Tcp.earliest_deferred mem s = ok w ∧
      (w = 0#u64 ∨
        ((∀ j row, j.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
          isDefRow hasDef row → s.clock = s.deferred_at) ∧
          ¬ DueIn mem s hasDef ringFree count 0#usize ∧
          ∃ m, NonDefLeIn mem s hasDef count 0#usize seq.FAR m ∧
            (m ≠ seq.FAR → w = m) ∧
            (s.deferred_at.val < seq.FAR.val - 1 →
              (∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
                ¬ isDefRow hasDef row → s.deferred_at.val < row.incarnation.timers.wake.val) →
              s.deferred_at.val < w.val))) ∧
      (∀ j row, j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        isDefRow hasDef row → w.val < seq.FAR.val ∧
          w.val ≤ max (s.deferred_at.val + 1) row.incarnation.timers.wake.val) := by
  intro hasDef ringFree
  simp only [TcpEffect.Tcp.earliest_deferred_eq]
  by_cases hreset : ((s.clock != s.deferred_at) && (s.owed_len != 0#usize)) = true
  · exact ⟨0#u64, by simp [hreset], Or.inl rfl, fun _ _ _ _ _ => ⟨by rw [seq.FAR_val]; decide, Nat.zero_le _⟩⟩
  · simp only [hreset, ↓reduceIte]
    obtain ⟨far1, hfar1, hfar1v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64)
      (by rw [seq.FAR_val]; decide))
    have hfar1v' : far1.val = seq.FAR.val - 1 := by simp at hfar1v; exact hfar1v.1
    have hfl : ∃ floor : U64,
        (if s.deferred_at < far1 then s.deferred_at + 1#u64 else ok far1) = ok floor ∧
        floor.val = min (s.deferred_at.val + 1) far1.val := by
      by_cases hlt : s.deferred_at.val < far1.val
      · have hlt' : s.deferred_at < far1 := hlt
        obtain ⟨fl, hfl, hflv⟩ := ok_of_spec (UScalar.add_spec (x := s.deferred_at) (y := 1#u64)
          (by rw [seq.FAR_val] at hfar1v'; scalar_tac))
        have hflv' : fl.val = s.deferred_at.val + 1 := by simpa using hflv
        exact ⟨fl, by simp [hlt', hfl], by omega⟩
      · have hlt' : ¬ (s.deferred_at < far1) := hlt
        exact ⟨far1, by simp [hlt'], by omega⟩
    obtain ⟨floor, hfloor, hfloorv⟩ := hfl
    have hspec := earliest_deferred_loop_with_bounds mem hRows s far1 hasDef floor ringFree count.val count 0#usize seq.FAR
      (by simp) (fun j row _ hj => hplan j row hj)
    simp only [lift, bind_ok, hfar1, hfloor, hcnt]
    rw [hsl, bind_ok]
    let ready := dwalk mem s far1 hasDef floor ringFree count seq.FAR 0#usize
    let scan := if s.clock != s.deferred_at then
      dwalkAdvanced mem s far1 hasDef floor ringFree count seq.FAR 0#usize
      else ready
    change ∃ w : U64, scan = ok w ∧ _
    have hscan : scan = ok 0#u64 ∨ (scan = ready ∧
        ∀ j row, j.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
          isDefRow hasDef row → s.clock = s.deferred_at) := by
      by_cases hclock : s.clock = s.deferred_at
      · exact Or.inr ⟨by simp [scan, hclock], fun _ _ _ _ _ => hclock⟩
      · have hb : (s.clock != s.deferred_at) = true := bne_iff_ne.mpr hclock
        simp only [scan, hb, ↓reduceIte]
        rcases dwalk_advanced mem hRows s far1 hasDef floor ringFree count.val count 0#usize
            seq.FAR hcnt (by simp) (fun j row _ hj => hplan j row hj) with h0 | ⟨heq, hnone⟩
        · exact Or.inl h0
        · exact Or.inr ⟨heq, fun j row hj hr hd => (hnone j row (Nat.zero_le _) hj hr hd).elim⟩
    rcases hscan with h0 | ⟨hscan, hclock⟩
    · exact ⟨0#u64, h0, Or.inl rfl, fun _ _ _ _ _ => ⟨by rw [seq.FAR_val]; decide, Nat.zero_le _⟩⟩
    rw [hscan]
    rcases hspec with ⟨_, h0⟩ | ⟨hno, m, hnd, hdef, hfl_ge, hend⟩
    · exact ⟨0#u64, h0, Or.inl rfl, fun _ _ _ _ _ => ⟨by rw [seq.FAR_val]; decide, Nat.zero_le _⟩⟩
    · obtain ⟨w, hw, hwm⟩ := dwalkEnd_total mem hRows s count hcnt far1 m
      have finite : ∀ j row, j.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
          isDefRow hasDef row → w.val < seq.FAR.val ∧
            w.val ≤ max (s.deferred_at.val + 1) row.incarnation.timers.wake.val := by
        intro j row hj hr hd
        have hm := hdef j row (Nat.zero_le _) hj hr hd
        have hb : defWake far1 floor row < seq.FAR.val := by
          unfold defWake
          split <;> rw [hfar1v', seq.FAR_val] at * <;> omega
        have late : defWake far1 floor row ≤
            max (s.deferred_at.val + 1) row.incarnation.timers.wake.val := by
          unfold defWake
          split <;> omega
        have hmne : m ≠ seq.FAR := fun he => by rw [he] at hm; omega
        rw [hwm hmne]
        exact ⟨lt_of_le_of_lt hm hb, le_trans hm late⟩
      refine ⟨w, hend.trans hw, Or.inr ⟨hclock, hno, m, hnd, hwm, ?_⟩, finite⟩
      intro hlt_at hall
      have hfv : floor.val = s.deferred_at.val + 1 := by omega
      have hm_ge : floor.val ≤ m.val :=
        hfl_ge (by rw [seq.FAR_val] at hfar1v' ⊢; omega) (by omega)
          (fun j row _ hj hr hnd' => by have := hall j row hj hr hnd'; omega)
      by_cases hmfar : m = seq.FAR
      · unfold dwalkEnd walkEnd at hw
        by_cases ho : ((s.owed_len > 0#usize) && (m = seq.FAR)) = true
        · simp only [ho, ↓reduceIte] at hw; obtain rfl := ok_inj hw; omega
        · simp only [ho, ↓reduceIte] at hw
          by_cases hclk : seq.FAR.val / 2 ≤ s.clock.val
          · simp only [hmfar, hclk, and_self, ↓reduceIte] at hw
            simp only [TcpEffect.Tcp.earliest_near_max_eq] at hw
            rw [hcnt, bind_ok] at hw
            obtain ⟨w1, hw1, h1, h2⟩ := near_max_loop_spec mem hRows s.rows count.val count 0#usize (by simp)
            rw [hw1] at hw; obtain rfl := ok_inj hw
            by_cases hex : ∃ (j : Usize) (row : conn.Conn Bf Rn), (0#usize).val ≤ j.val ∧ j.val < count.val ∧
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) ∧
                TcpLayerTopTimersWake.NearWork row
            · have := h1 hex; omega
            · have := h2 hex; rw [this]; omega
          · simp only [hmfar, hclk, and_false, ↓reduceIte] at hw
            obtain rfl := ok_inj hw; omega
      · rw [hwm hmfar]; omega
theorem earliest_deferred_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hplan : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p)
    (sl : Slice Owed) (hsl : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl) :
    let hasDef : Bool := ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8)
    let ringFree : Bool := s.owed_len < Slice.len sl
    ∃ w : U64, Tcp.earliest_deferred mem s = ok w ∧
      (w = 0#u64 ∨
        ((∀ j row, j.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
          isDefRow hasDef row → s.clock = s.deferred_at) ∧
          ¬ DueIn mem s hasDef ringFree count 0#usize ∧
          ∃ m, NonDefLeIn mem s hasDef count 0#usize seq.FAR m ∧
            (m ≠ seq.FAR → w = m) ∧
            (s.deferred_at.val < seq.FAR.val - 1 →
              (∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
                ¬ isDefRow hasDef row → s.deferred_at.val < row.incarnation.timers.wake.val) →
              s.deferred_at.val < w.val))) := by
  intro hasDef ringFree
  obtain ⟨w, run, facts, _⟩ := earliest_deferred_with_bounds mem hRows s count hcnt hplan sl hsl
  exact ⟨w, run, facts⟩

/-- A host whose actual wake is FAR has no deferred row. -/
theorem wake_far_no_deferred
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (queue : HostQueueInv mem laws s l)
    (wake : (tcpTakes mem).LayerInst.wake s = ok seq.FAR) :
    ∀ i row, SlotSome mem s i row → (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  intro i row slot
  by_cases closed : row.incarnation.state = .Closed
  · exact ((rows.slot_wf i row slot).closed closed).2.2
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
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        ∃ p, planOf mem row = ok p :=
      fun j row hj hr => planOf_total mem laws config key rows ⟨count, counted, hj, hr⟩
    obtain ⟨w, run, _, finite⟩ := earliest_deferred_with_bounds mem laws.rows s count counted plan
      _ ((owedLaw laws).as_ref s.owed)
    change Tcp.earliest mem s = ok seq.FAR at wake
    have hmask : (s.deferred_mask != 0#u8) = true := bne_iff_ne.mpr maskNe
    simp only [TcpEffect.Tcp.earliest_eq] at wake
    simp only [hmask, ↓reduceIte, lift, bind_ok] at wake
    split at wake
    · have eq := ok_inj wake
      have := congrArg UScalar.val eq
      rw [seq.FAR_val] at this
      contradiction
    · rw [run] at wake
      obtain rfl := ok_inj wake
      obtain ⟨n, hn, hi, hr⟩ := slot
      rw [counted] at hn
      obtain rfl := ok_inj hn
      exact (Nat.lt_irrefl _) (finite i row hi hr ⟨hasDef, deferred⟩).1

#print axioms earliest_deferred_loop_with_bounds
#print axioms earliest_deferred_with_bounds
#print axioms wake_far_no_deferred

end DeferredWalk

/-! ## `DueInv`-powered `Recoverable` helper for `wake_step` -/

variable {M Bf Rn Rw Ow : Type}

/-- `Recoverable l t` from `TcpTopRel` + `Recoverable l (latest l)` when every active row
either is already deferred at `s.clock` (giving `AckDeferredBelow`) or is quiet for ACKs
with `t ≤ timers.ack`. -/
theorem recoverable_of_rel_due_at_sync {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hQ : HostQueueInv mem laws s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (ht : s.clock.val ≤ t)
    (hrec_lat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l))
    (hrows_ok : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
      (CallsEv.deferred s.clock.val (slotRecordId i row) ∈ l) ∨
      ((row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen → row.incarnation.state ≠ .SynSent →
          ¬ (row.incarnation.ack_owed = true ∧ row.owes = true)) ∧
       (row.incarnation.timers.ack ≠ seq.FAR → t ≤ row.incarnation.timers.ack.val))) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t := by
  have hrec_clk : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l s.clock.val := by
    rw [hClk.clock_eq]; exact hrec_lat
  obtain ⟨hack_all, hfin_closed, hlive_clk⟩ :=
    ackDeadlines_and_live_of_rel_recoverable hClk hR hRows (Nat.le_refl _) hrec_clk
  refine recoverable_of_rel_at hClk hQ hR hRows ht hack_all hfin_closed ?_
    (TcpLayerTopRecoverable.unmatchedIcmpOk_of_recoverable hrec_lat)
    (TcpLayerTopRecoverable.pathAndReceiveOk_of_recoverable hrec_lat)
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

end TcpLayerTopTimersWakeStep
