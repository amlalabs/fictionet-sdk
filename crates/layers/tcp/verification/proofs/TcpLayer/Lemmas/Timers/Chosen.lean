import TcpLayer.Inv.TopInv.SynExpiry
import TcpLayer.Effect.Output.ArmDeferredFirst
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Lemmas.Queue.TakeOwedRows
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Conn.SetRetransmit

/-! # Phase 4: what `deferred` does to the chosen segment, and the wake

* `deferred_chosen_reset`: `Tcp::deferred_chosen` after a reset was chosen,
  below the clock's ceiling, marks the owed resets deferred at `now`.
* `deferred_chosen_reset_ceiling`: at the clock's ceiling it drops the head
  owed reset, as `Tcp::unsent_chosen` does.
* `deferred_chosen_row`: after a row's segment was chosen, the row is marked
  `COLD_DEFERRED` and owes nothing until cleared, the host marks rows
  deferred at `now`, and the walk starts after the row next time.
* `earliest_spec`: `Tcp::earliest` with nothing deferred and no reset owed
  is the walk over all rows from `FAR`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersChosen

open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A segment put off anew waits one RTO from `now`, unless a hold has the timer. -/
theorem armDeferredDeadline_first {B E : Type} {row : conn.Conn B E} (now : U64)
    (first : row.incarnation.retrans.first_handoff = .None) : (TcpEffect.armDeferredDeadline row now).val =
      if row.incarnation.ecn.timer_hold then row.incarnation.timers.retransmit.val
      else min (now.val + row.incarnation.rtt.rto.val) seq.FAR.val := by
  unfold TcpEffect.armDeferredDeadline
  rw [first]
  dsimp only
  split
  · rfl
  · rw [TcpLayerTopTimersTickRow.u64_sat_add_val, TcpEffect.rtoMs_val]
    omega

/-- The row `deferred` leaves of the timer-armed row `c`: its wait started (`start_wait`), marked as put off, and
owing nothing. -/
def deferRow (c : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  { c with
    owes := false
    incarnation := { c.incarnation with
      timers := { c.incarnation.timers with
        persist := (TcpEffect.waitTimers c).persist
        idle := (TcpEffect.putOffParts true c).idle
        wake := (TcpEffect.putOffParts true (TcpEffect.waitedRow c)).wake }
      keep_alive_at := (TcpEffect.putOffParts true c).keepAlive
      user_timeout_at := (TcpEffect.putOffParts true c).userTimeout
      cold_mask := c.incarnation.cold_mask ||| conn.COLD_DEFERRED } }

/-- `deferRow` is `start_wait`, then `put_off`, with nothing owed. -/
theorem deferRow_eq (c : conn.Conn Bf Rn) :
    deferRow c = { TcpEffect.putOff true (TcpEffect.waitedRow c) with owes := false } := by
  unfold deferRow TcpEffect.waitedRow
  rcases TcpEffect.waitTimers_cases c with same | ⟨-, -, -, moved⟩
  · rw [same]; rfl
  · rw [moved]; rfl

/-- Marking a row deferred keeps its `COLD_LIMITED` bit. -/
theorem deferRow_lim (c : conn.Conn Bf Rn) :
    ((deferRow c).cold_mask.val &&& conn.COLD_LIMITED.val) =
      (c.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  have h : conn.COLD_DEFERRED.val &&& conn.COLD_LIMITED.val = 0 := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_LIMITED_eq]; decide
  change ((c.incarnation.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_LIMITED.val) =
    c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val
  rw [UScalar.val_or, Nat.and_or_distrib_right, h, Nat.or_zero]

/-- Marking a row deferred preserves the initial-window flag. -/
theorem deferRow_iw (c : conn.Conn Bf Rn) :
    ((deferRow c).cold_mask.val &&& conn.COLD_IW.val) =
      (c.cold_mask.val &&& conn.COLD_IW.val) := by
  have separate : conn.COLD_DEFERRED.val &&& conn.COLD_IW.val = 0 := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq]; decide
  change ((c.incarnation.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_IW.val) =
    c.incarnation.cold_mask.val &&& conn.COLD_IW.val
  rw [UScalar.val_or, Nat.and_or_distrib_right, separate, Nat.or_zero]

section DeferredLog

open TcpLayerTopInv TcpProtoSpec.HostCalls

/-- The endpoint history of the first segment or probe put off: it waits at SND.UNA. -/
def firstDeferredEvent (at_ : Usize) (row : conn.Conn Bf Rn) (now : U64) : CallsEv Msg :=
  .host (.conn (slotRecordId at_ row) ⟨some (endsToPair row.ends), none,
    .entry (.lowerDeferred now.val (UInt32.ofNat row.send.una.val)
      (decide (row.incarnation.send.una = row.incarnation.send.iss)))⟩)

end DeferredLog

private theorem far_sub_one_eq : seq.FAR - 1#u64 = ok 18446744073709551614#u64 := by
  rw [Library.sub_iff, seq.FAR_val]
  rfl

theorem deferred_chosen_reset (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (hp : s.prepared = Prepared.Reset) (hbelow : (effNow s now).val < seq.FAR.val - 1) :
    Tcp.deferred_chosen mem s now =
      ok { (stepped s now) with
             owed_behind := TcpEffect.chosenOwed s,
             prepared := Prepared.Nothing,
             deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
             deferred_at := effNow s now } := by
  have below : effNow s now < 18446744073709551614#u64 := by
    have := seq.FAR_val
    scalar_tac
  rw [TcpEffect.Tcp.deferred_chosen_eq, step_clock_eq, TcpLayerStepClock.stepped_eq]
  simp only [bind_ok, uncurry_apply_pair, hp, far_sub_one_eq, below, ↓reduceIte,
    TcpEffect.Tcp.chosen_owed_eq, lift]
  rfl

/-- At the clock's ceiling a deferred reset is dropped as one the layer below
refused: `Tcp::deferred_chosen` is `Tcp::unsent_chosen`. -/
theorem deferred_chosen_reset_ceiling (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (hp : s.prepared = Prepared.Reset) (hceil : seq.FAR.val - 1 ≤ (effNow s now).val) :
    Tcp.deferred_chosen mem s now = Tcp.unsent_chosen mem s now := by
  simp only [TcpEffect.Tcp.deferred_chosen_eq, TcpEffect.Tcp.unsent_chosen_eq]
  rw [step_clock_eq, bind_ok, bind_ok]
  have hp' : (stepped s now).prepared = Prepared.Reset := by
    unfold stepped; split <;> exact hp
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have hgev : ¬ (effNow s now).val < 18446744073709551614 := by omega
  have hge : ¬ effNow s now < 18446744073709551614#u64 := hgev
  simp only [uncurry_apply_pair, hp', far_sub_one_eq, bind_ok, hge, ↓reduceIte]

/-- `Tcp::deferred_chosen` after a reset was chosen keeps the row table and
the generation, and leaves the clock stepped, below the ceiling or at it. -/
theorem deferred_chosen_reset_frame (s : Tcp M Bf Rn Rw Ow) (now : U64) {after : Tcp M Bf Rn Rw Ow}
    (hp : s.prepared = Prepared.Reset) (hdef : Tcp.deferred_chosen mem s now = ok after) :
    after.rows = s.rows ∧ after.generation = s.generation ∧ after.clock = effNow s now := by
  have hr : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  by_cases hbelow : (effNow s now).val < seq.FAR.val - 1
  · rw [deferred_chosen_reset mem s now hp hbelow] at hdef
    obtain rfl := ok_inj hdef
    exact ⟨hr, TcpLayerStepClock.stepped_generation s now, stepped_clock s now⟩
  · rw [deferred_chosen_reset_ceiling mem s now hp (by omega), TcpEffect.Tcp.unsent_chosen_eq,
      step_clock_eq, bind_ok] at hdef
    have hp' : (stepped s now).prepared = Prepared.Reset := by
      unfold stepped; split <;> exact hp
    simp only [uncurry_apply_pair, hp'] at hdef
    obtain ⟨⟨_, s2⟩, take, finish⟩ := bind_ok_inv hdef
    obtain rfl := ok_inj finish
    obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape take
    exact ⟨hr, TcpLayerStepClock.stepped_generation s now, stepped_clock s now⟩

theorem deferred_chosen_row
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (at_ : Usize) (c armed : conn.Conn Bf Rn) (n : Usize)
    (hp : s.prepared = Prepared.Row at_)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hlt : at_.val < n.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
    (arm : output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.built.plan (effNow s now) = ok armed) :
    ∃ t' turn', Tcp.deferred_chosen mem s now =
        ok { (stepped s now) with
               rows := t', turn := turn', prepared := Prepared.Nothing,
               deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
               deferred_at := effNow s now } ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' = ok n ∧
      turn'.val < n.val ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
        if j = at_ then ok (some (deferRow armed))
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  have hrs : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  have hp' : (stepped s now).prepared = Prepared.Row at_ := by
    unfold stepped; split <;> exact hp
  have hm : (stepped s now).deferred_mask = s.deferred_mask := by
    unfold stepped; split <;> rfl
  have hb : (stepped s now).built = s.built := by unfold stepped; split <;> rfl
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0
  obtain rfl := (ok_inj hrow0).symm
  obtain ⟨hc1, hread⟩ := hRows.2.1 s.rows at_ c back0 hmut0 (deferRow armed)
  rw [hcnt] at hc1
  obtain ⟨nx, hnx, hnxv⟩ :=
    ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  have hnxv' : nx.val = at_.val + 1 := by simpa using hnxv
  have hc1' := hc1
  simp only [deferRow_eq] at hc1'
  simp only [TcpEffect.Tcp.deferred_chosen_eq]
  rw [step_clock_eq]
  by_cases hlt2 : nx.val < n.val
  · have hlt2' : nx < n := hlt2
    refine ⟨back0 (some (deferRow armed)), nx, ?_, hc1, hlt2, hread⟩
    simp [hp', hrs, hm, hb, hmut0, arm, lift, hnx, hc1', hlt2', hlt2, TcpEffect.start_wait_eq, TcpEffect.put_off_eq, deferRow_eq]
  · have hlt2' : ¬ nx < n := hlt2
    refine ⟨back0 (some (deferRow armed)), 0#usize, ?_, hc1, by simp; omega, hread⟩
    simp [hp', hrs, hm, hb, hmut0, arm, lift, hnx, hc1', hlt2', hlt2, TcpEffect.start_wait_eq, TcpEffect.put_off_eq, deferRow_eq]

/-- `Tcp::earliest` with no reset owed and nothing deferred: the walk over
every row from `FAR`. -/
theorem earliest_spec (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (howed : s.owed_len = 0#usize) (hdef : s.deferred_mask = 0#u8)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    Tcp.earliest mem s = TcpLayerHostWalks.walk mem s n seq.FAR 0#usize := by
  simp only [TcpEffect.Tcp.earliest_eq, TcpLayerHostWalks.walk]
  simp only [howed, hdef, hcnt, lift, bind_ok]
  simp

end TcpLayerTopTimersChosen
