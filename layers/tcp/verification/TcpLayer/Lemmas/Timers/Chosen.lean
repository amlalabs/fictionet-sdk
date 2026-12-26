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

section FirstDeferred

variable {B E : Type}

/-- The native armer accepts an occupying offer for the current first
sequence only while that row has no outstanding flight, RTO, or retained handoff. -/
def canArmDeferredFirst (row : conn.Conn B E) (plan : output.Plan) : Bool :=
  decide (row.incarnation.send.max = row.incarnation.send.una) && decide (row.incarnation.timers.retransmit = seq.FAR) &&
  (match row.incarnation.retrans.first_handoff with | .None => true | .Deferred => false) &&
  decide (plan.seq = row.incarnation.send.una) &&
  (match row.incarnation.state with | .Closed | .Listen | .TimeWait => false | _ => true) &&
  ((plan.text != 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8))

/-- A native first-handoff candidate has an empty flight and no retained
handoff, including when a previous deadline could have saturated. -/
theorem canArmDeferredFirst_origin
    (row : conn.Conn B E) (plan : output.Plan)
    (ready : canArmDeferredFirst row plan = true) :
    row.incarnation.send.una = row.incarnation.send.max ∧
    row.incarnation.retrans.first_handoff = .None := by
  simp only [canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at ready
  have empty : row.incarnation.send.max = row.incarnation.send.una := by tauto
  have fresh : (match row.incarnation.retrans.first_handoff with
      | .None => true | .Deferred => false) = true := by tauto
  refine ⟨empty.symm, ?_⟩
  cases marker : row.incarnation.retrans.first_handoff <;> simp [marker] at fresh ⊢

/-- Arming the put-off first segment keeps the persist timer or stops it. -/
theorem armDeferredPersist_or (row : conn.Conn B E) (now : U64) :
    TcpEffect.armDeferredPersist row now = row.incarnation.timers.persist ∨
      TcpEffect.armDeferredPersist row now = seq.FAR := by
  unfold TcpEffect.armDeferredPersist
  split
  · exact .inl rfl
  · exact .inr rfl

/-- The selected first segment arms the retransmission timer, stops the persist timer
unless that has run out (`TcpEffect.armDeferredPersist`), and starts its stall clocks. An ACKed or cancelled offer leaves the row alone. -/
theorem arm_deferred_first_spec
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (now : U64) :
    output.Conn.arm_deferred_first iR iM eR eM row plan now =
      if canArmDeferredFirst row plan then do
        let armed : conn.Conn B E := { row with
          incarnation.retrans := { row.incarnation.retrans with
            retry_since := now
            r1_advised := false
            retransmissions := 0#u8
            first_handoff := .Deferred
            probe_since := if row.incarnation.send.una != row.incarnation.send.iss then
              if row.incarnation.send.window = 0#u64 then now else row.incarnation.retrans.probe_since
              else row.incarnation.retrans.probe_since }
          incarnation.timers := { row.incarnation.timers with persist := TcpEffect.armDeferredPersist row now } }
        let rto ← conn.Conn.rto_ms iR iM eR eM armed
        let deadline := if row.incarnation.ecn.timer_hold then row.incarnation.timers.retransmit
          else core.num.U64.saturating_add now rto
        let set ← conn.Conn.set_retransmit iR iM eR eM armed deadline
        ok (TcpEffect.rearmed set)
      else ok row := by
  have helig : canArmDeferredFirst row plan = TcpEffect.armDeferredEligible row plan := by
    unfold canArmDeferredFirst TcpEffect.armDeferredEligible TcpEffect.armDeferredActiveState
    cases row.incarnation.state <;> rfl
  have harm_eq : ({ row with
      incarnation.retrans := { row.incarnation.retrans with
        retry_since := now
        r1_advised := false
        retransmissions := 0#u8
        first_handoff := .Deferred
        probe_since := if row.incarnation.send.una != row.incarnation.send.iss then
          if row.incarnation.send.window = 0#u64 then now else row.incarnation.retrans.probe_since
          else row.incarnation.retrans.probe_since }
      incarnation.timers := { row.incarnation.timers with persist := TcpEffect.armDeferredPersist row now } } : conn.Conn B E) =
      TcpEffect.armDeferredMarked row now := by
    unfold TcpEffect.armDeferredMarked TcpEffect.armDeferredProbeSince
    by_cases h1 : row.incarnation.send.una != row.incarnation.send.iss
    · by_cases h2 : row.incarnation.send.window = 0#u64 <;> simp [h1, h2]
    · simp [h1]
  cases he : canArmDeferredFirst row plan with
  | false =>
    rw [ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true)]
    exact TcpEffect.arm_deferred_first_of_run iR iM eR eM (.unchanged (helig.symm.trans he))
  | true =>
    rw [ite_eq_left_of_eq_true (h := eq_true rfl), harm_eq]
    obtain ⟨rto, hrto, -⟩ := TcpEffect.rto_ms_exists iR iM eR eM (TcpEffect.armDeferredMarked row now)
    let dl := if row.incarnation.ecn.timer_hold then row.incarnation.timers.retransmit
      else core.num.U64.saturating_add now rto
    let w := TcpEffect.wakeOf
      { row.incarnation.timers with persist := TcpEffect.armDeferredPersist row now, retransmit := dl }
    have hset : conn.Conn.set_retransmit iR iM eR eM (TcpEffect.armDeferredMarked row now) dl =
        ok { TcpEffect.armDeferredMarked row now with
          incarnation.timers := { row.incarnation.timers with
            persist := TcpEffect.armDeferredPersist row now, retransmit := dl, wake := w } } :=
      conn.Conn.set_retransmit_eq iR iM eR eM _ _
    have hrun := TcpEffect.arm_deferred_first_of_run iR iM eR eM
      (.armed (helig.symm.trans he) hrto hset)
    rw [hrun]
    change _ = (Aeneas.Std.bind (conn.Conn.rto_ms iR iM eR eM (TcpEffect.armDeferredMarked row now)) _)
    rw [hrto, bind_ok]
    dsimp only
    rw [hset, bind_ok]

/-- A repeated callback keeps the original handoff even if its deadline
saturated at FAR. -/
theorem arm_deferred_first_pending
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (now : U64)
    (pending : row.incarnation.retrans.first_handoff = .Deferred) :
    output.Conn.arm_deferred_first iR iM eR eM row plan now = ok row := by
  simp [arm_deferred_first_spec, canArmDeferredFirst, pending]

/-- First-send deferral changes only retransmission accounting and timers. -/
theorem arm_deferred_first_storage_frame
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row armed : conn.Conn B E) (plan : output.Plan) (now : U64)
    (run : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) :
    armed.incarnation.send = row.incarnation.send ∧ armed.incarnation.send_cold = row.incarnation.send_cold ∧
      armed.incarnation.congestion = row.incarnation.congestion ∧ armed.incarnation.resend = row.incarnation.resend ∧
      armed.send_buffer = row.send_buffer ∧ armed.flight = row.flight := by
  rw [arm_deferred_first_spec] at run
  split at run
  · obtain ⟨_, _, arm⟩ := bind_ok_inv run
    obtain ⟨set, hset, arm⟩ := bind_ok_inv arm
    rewrite [conn.Conn.set_retransmit_eq] at hset
    cases ok_inj hset
    cases ok_inj arm
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases ok_inj run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- First-send deferral changes only retransmission accounting and timers. -/
theorem arm_deferred_first_send_frame
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row armed : conn.Conn B E) (plan : output.Plan) (now : U64)
    (run : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) :
    armed.incarnation.send = row.incarnation.send ∧ armed.incarnation.send_cold = row.incarnation.send_cold ∧
      armed.incarnation.congestion = row.incarnation.congestion ∧ armed.incarnation.resend = row.incarnation.resend ∧
      armed.send_buffer = row.send_buffer := by
  obtain ⟨send, cold, congestion, resend, buffer, _⟩ :=
    arm_deferred_first_storage_frame iR iM eR eM row armed plan now run
  exact ⟨send, cold, congestion, resend, buffer⟩

/-- The first accepted deferral starts the stall before counting any expiry. -/
theorem arm_deferred_first_count_readback
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row armed : conn.Conn B E) (plan : output.Plan) (now : U64)
    (ready : canArmDeferredFirst row plan = true)
    (run : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) :
    plan.seq = armed.incarnation.send.una ∧
      armed.incarnation.send.una = armed.incarnation.send.max ∧
      armed.incarnation.retrans.retry_since = now ∧
      armed.incarnation.retrans.retransmissions = 0#u8 ∧
      armed.incarnation.retrans.r1_advised = false ∧
      armed.incarnation.retrans.first_handoff = .Deferred := by
  have guards := ready
  simp only [canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at guards
  have same : row.incarnation.send.una = row.incarnation.send.max := by symm; tauto
  have position : plan.seq = row.incarnation.send.una := by tauto
  rw [arm_deferred_first_spec, ite_eq_left ready] at run
  obtain ⟨_, _, setTimer⟩ := bind_ok_inv run
  obtain ⟨set, hset, finish⟩ := bind_ok_inv setTimer
  rewrite [conn.Conn.set_retransmit_eq] at hset
  cases ok_inj hset
  cases ok_inj finish
  exact ⟨position, same, rfl, rfl, rfl, rfl⟩

/-- Acknowledgments without sequence space do not start the timer. -/
theorem arm_deferred_first_unoccupied
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (now : U64)
    (empty : plan.text = 0#u64)
    (control : (plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    output.Conn.arm_deferred_first iR iM eR eM row plan now = ok row := by
  simp [arm_deferred_first_spec, canArmDeferredFirst, empty, control]

end FirstDeferred

/-- The first lower deferral arms its retry and stall clocks without changing the send range. -/
theorem arm_deferred_first_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (now : U64) :
    ∃ armed, output.Conn.arm_deferred_first bR bM eR eM row plan now = ok armed ∧
      (armed = row ∨
        row.incarnation.send.una = row.incarnation.send.max ∧ row.incarnation.timers.retransmit = seq.FAR ∧
        ∃ deadline wake,
          armed = TcpEffect.rearmed { row with
            incarnation.retrans := { row.incarnation.retrans with
              retry_since := now
              r1_advised := false
              retransmissions := 0#u8
              first_handoff := .Deferred
              probe_since := if row.incarnation.send.una != row.incarnation.send.iss then
                if row.incarnation.send.window = 0#u64 then now else row.incarnation.retrans.probe_since
                else row.incarnation.retrans.probe_since }
            incarnation.timers := { row.incarnation.timers with
              persist := TcpEffect.armDeferredPersist row now, retransmit := deadline, wake := wake } } ∧
          deadline.val = (if row.incarnation.ecn.timer_hold then row.incarnation.timers.retransmit.val
            else min (now.val + row.incarnation.rtt.rto.val) seq.FAR.val) ∧
          wake.val = min deadline.val
            (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val
              (min (TcpEffect.armDeferredPersist row now).val row.incarnation.timers.idle.val)))) := by
  rw [arm_deferred_first_spec]
  by_cases ready : canArmDeferredFirst row plan = true
  · simp only [ready, ↓reduceIte]
    have guards := ready
    simp only [canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at guards
    have noFlight : row.incarnation.send.una = row.incarnation.send.max := by symm; tauto
    have noTimer : row.incarnation.timers.retransmit = seq.FAR := by tauto
    let retrans : conn.RetransLimits := { row.incarnation.retrans with
      retry_since := now
      r1_advised := false
      retransmissions := 0#u8
      first_handoff := .Deferred
      probe_since := if row.incarnation.send.una != row.incarnation.send.iss then
        if row.incarnation.send.window = 0#u64 then now else row.incarnation.retrans.probe_since
        else row.incarnation.retrans.probe_since }
    let stopped : conn.Timers := { row.incarnation.timers with persist := TcpEffect.armDeferredPersist row now }
    let arming : conn.Conn B E := { row with incarnation.retrans := retrans, incarnation.timers := stopped }
    obtain ⟨rto, call, val⟩ := TcpEffect.rto_ms_exists bR bM eR eM arming
    let deadline := if row.incarnation.ecn.timer_hold then row.incarnation.timers.retransmit
      else core.num.U64.saturating_add now rto
    let wake := TcpEffect.wakeOf { stopped with retransmit := deadline }
    have wakeEq := TcpEffect.wakeOf_val { stopped with retransmit := deadline }
    have deadlineEq : deadline.val = (if row.incarnation.ecn.timer_hold then
        row.incarnation.timers.retransmit.val else min (now.val + row.incarnation.rtt.rto.val) seq.FAR.val) := by
      unfold deadline
      cases held : row.incarnation.ecn.timer_hold
      · simp only [held, Bool.false_eq_true, ↓reduceIte, TcpLayerTopTimersTickRow.u64_sat_add_val, val]
        change min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val =
          min (now.val + row.incarnation.rtt.rto.val) seq.FAR.val
        omega
      · simp only [held, ↓reduceIte]
    have done : conn.Conn.set_retransmit bR bM eR eM arming deadline =
        ok { arming with incarnation.timers := { stopped with retransmit := deadline, wake := wake } } :=
      conn.Conn.set_retransmit_eq bR bM eR eM _ _
    refine ⟨_, ?_, Or.inr ⟨noFlight, noTimer, deadline, wake, rfl, deadlineEq, wakeEq⟩⟩
    change (Aeneas.Std.bind (conn.Conn.rto_ms bR bM eR eM arming) _) = _
    rw [call, bind_ok, done, bind_ok]
  · simp only [ready, ↓reduceIte]
    exact ⟨row, rfl, Or.inl rfl⟩

open TcpProtoSpec in
/-- The selected first SYN's deferral starts its deadline at the recorded clock. -/
theorem deferred_syn_deadline {B E Message : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row armed : conn.Conn B E} {plan : output.Plan} {now : U64}
    {p : RtoProfile} {a : Agreed} {tr : List (Entry Message)} {seqNo : UInt32}
    (ready : canArmDeferredFirst row plan = true)
    (run : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed)
    (unheld : row.incarnation.ecn.timer_hold = false) (empty : earliestRtoPosition a tr = none)
    (rto : (rtoAfter p a (tr ++ [.lowerDeferred now.val seqNo true])).rto ≤ row.incarnation.rtt.rto.val)
    (before : TcpLayerSynExpiry.Expiries p a tr) :
    TcpLayerSynExpiry.Expiries p a (tr ++ [.lowerDeferred now.val seqNo true]) ∧
      TcpLayerSynExpiry.Deadline p a (tr ++ [.lowerDeferred now.val seqNo true])
        armed.incarnation.timers.retransmit := by
  have anchor : TcpLayerSynExpiry.Arm a tr (.lowerDeferred now.val seqNo true) := ⟨rfl, empty⟩
  apply TcpLayerSynExpiry.arm before anchor (by intro _ h; cases h) rto
  obtain ⟨other, sameRun, fields⟩ := arm_deferred_first_fields iR iM eR eM row plan now
  have same : armed = other := ok_inj (run.symm.trans sameRun)
  subst other
  rcases fields with sameRow | ⟨_, _, deadline, _, fields, deadlineVal, _⟩
  · have pending := (arm_deferred_first_count_readback iR iM eR eM row armed plan now ready run).2.2.2.2.2
    have fresh := (canArmDeferredFirst_origin row plan ready).2
    rw [sameRow, fresh] at pending
    cases pending
  · exact .inr (by
      rw [fields]
      change _ ≤ deadline.val
      simpa only [Entry.time, unheld, Bool.false_eq_true, ↓reduceIte] using deadlineVal.ge)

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

/-- Deferring a prepared segment preserves the clock that selected its ISS.
The retry clock starts at the lower-layer callback instead. -/
theorem deferRow_keeps_isn_selection {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row armed : conn.Conn B E) (plan : output.Plan) (now : U64)
    (arm : output.Conn.arm_deferred_first bR bM eR eM row plan now = ok armed) :
    (deferRow armed).incarnation.isn = row.incarnation.isn ∧
      (deferRow armed).incarnation.ends = row.incarnation.ends ∧
      (deferRow armed).incarnation.send.iss = row.incarnation.send.iss ∧
      (deferRow armed).incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
  obtain ⟨after, step, fields⟩ := arm_deferred_first_fields bR bM eR eM row plan now
  rw [step] at arm
  have afterEq := ok_inj arm
  rw [← afterEq]
  rcases fields with same | ⟨_, _, _, _, armedFields, _, _⟩
  · rw [same]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [armedFields]; exact ⟨rfl, rfl, rfl, rfl⟩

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

/-- The endpoint history of the chosen segment's first deferred handoff. -/
def firstDeferredEvent (at_ : Usize) (row : conn.Conn Bf Rn) (plan : output.Plan)
    (now : U64) : CallsEv Msg :=
  .host (.conn (slotRecordId at_ row) ⟨some (endsToPair row.ends), none,
    .entry (.lowerDeferred now.val (UInt32.ofNat plan.seq.val)
      (decide (row.incarnation.send.una = row.incarnation.send.iss)))⟩)

/-- The lower callback and the first handoff have one endpoint observation and
carry no application call or segment on either boundary. -/
theorem first_deferred_event_readback (at_ : Usize) (row : conn.Conn Bf Rn)
    (plan : output.Plan) (now : U64) :
    let event := firstDeferredEvent at_ row plan now
    toHostLog ([.deferred now.val (slotRecordId at_ row), event] : List (CallsEv Msg)) =
      [.conn (slotRecordId at_ row) ⟨some (endsToPair row.ends), none,
        .entry (.lowerDeferred now.val (UInt32.ofNat plan.seq.val)
          (decide (row.incarnation.send.una = row.incarnation.send.iss)))⟩] ∧
    event.time = some now.val ∧ event.below = [] ∧ event.above = [] ∧
      event.up = [] ∧ event.down = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end DeferredLog

/-- The first handoff preserves an existing saturated pacing deadline. -/
theorem first_deferred_ecn_frame {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row armed : conn.Conn B E) (plan : output.Plan) (now : U64)
    (ready : canArmDeferredFirst row plan = true)
    (run : output.Conn.arm_deferred_first bR bM eR eM row plan now = ok armed) :
    (deferRow armed).incarnation.ecn = row.incarnation.ecn ∧
      (row.incarnation.ecn.timer_hold = true →
        (deferRow armed).incarnation.timers.retransmit = seq.FAR) := by
  have guards := ready
  simp only [canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at guards
  have noTimer : row.incarnation.timers.retransmit = seq.FAR := by tauto
  obtain ⟨actual, result, casesOfArm⟩ := arm_deferred_first_fields bR bM eR eM row plan now
  have eq : actual = armed := ok_inj (result.symm.trans run)
  rw [eq] at casesOfArm
  rcases casesOfArm with same | ⟨_, _, deadline, wake, fields, timer, _⟩
  · rw [same]
    exact ⟨rfl, fun _ => noTimer⟩
  · rw [fields]
    refine ⟨rfl, fun held => ?_⟩
    change deadline = seq.FAR
    apply UScalar.eq_of_val_eq
    simp only [timer, held, ↓reduceIte, noTimer]

private theorem far_sub_one_eq : seq.FAR - 1#u64 = ok 18446744073709551614#u64 := by
  rw [Library.sub_iff, seq.FAR_val]
  rfl

theorem deferred_chosen_reset (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (hp : s.prepared = Prepared.Reset) (hbelow : (effNow s now).val < seq.FAR.val - 1) :
    Tcp.deferred_chosen mem s now =
      ok { (stepped s now) with
             prepared := Prepared.Nothing,
             deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
             deferred_at := effNow s now } := by
  simp only [TcpEffect.Tcp.deferred_chosen_eq]
  rw [step_clock_eq]
  have hp' : (stepped s now).prepared = Prepared.Reset := by
    unfold stepped; split <;> exact hp
  have hm : (stepped s now).deferred_mask = s.deferred_mask := by
    unfold stepped; split <;> rfl
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have hltv : (effNow s now).val < 18446744073709551614 := by omega
  have hlt : effNow s now < 18446744073709551614#u64 := hltv
  simp [hp', hm, lift, far_sub_one_eq, hlt, hltv]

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
    obtain ⟨a, d, m, t, rfl⟩ := TcpLayerTopTimersBurst.take_owed_shape mem _ take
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

/-- Deferring the actual prepared output keeps the planning flight facts in every slot. -/
theorem deferred_chosen_preserves_planning_flight
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {s after : Tcp M Bf Rn Rw Ow} (now : U64)
    (ready : s.prepared = .Reset ∨ ∃ i row, s.prepared = .Row i ∧ TcpLayerTopInv.SlotSome mem s i row)
    (flight : TcpLayerTopInv.RowsPlanningFlightWf laws s)
    (done : Tcp.deferred_chosen mem s now = ok after) :
    TcpLayerTopInv.RowsPlanningFlightWf laws after := by
  rcases ready with reset | ⟨i, row, selected, present⟩
  · obtain ⟨rows, -, -⟩ := deferred_chosen_reset_frame mem s now reset done
    exact TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq flight rows
  · have before := flight i row present
    obtain ⟨count, counted, bound, observed⟩ := present
    obtain ⟨armed, arm, _⟩ := arm_deferred_first_fields _ _ _ _ row s.built.plan (effNow s now)
    obtain ⟨rows, turn, deferred, countAfter, _, readback⟩ :=
      deferred_chosen_row mem laws.rows s now i row armed count selected counted bound observed arm
    rw [deferred] at done
    obtain rfl := ok_inj done
    obtain ⟨send, _, _, _, buffer, tracked⟩ :=
      arm_deferred_first_storage_frame _ _ _ _ row armed s.built.plan (effNow s now) arm
    apply TcpLayerTopFrameRows.RowsPlanningFlightWf.of_row_update flight
      (countAfter.trans counted.symm) readback
    intro _
    exact before.kept tracked send buffer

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
