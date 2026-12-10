import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickEcnShape

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A reached retained deadline goes through the ordinary retransmission
handler in the same row tick, before the delayed ACK, persist and wake tail. -/
theorem tick_ecn_deferred_due
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cookieKey cs l clk ro ao i row)
    (hnow : now = clk) (release : TickEcnRelease row now)
    (pending : row.retrans.first_handoff = .Deferred)
    (due : row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
      row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val)
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    ∃ (rowI rowRto : conn.Conn Bf Rn) (mask : U8) (deadline : U64)
      (ack : Bool) (ackAt persist wake : U64),
      let ready : conn.Conn Bf Rn := { rowI with
        incarnation.ecn := TcpLayerTier1.releasedEcn rowI,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask }
      IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now ∧
      deadline.val = row.retrans.retry_since.val + row.rtt.rto.val ∧
      ready.send = row.send ∧
      ready.retrans = row.retrans ∧
      output.Conn.retransmit_timeout bR bM eR eM ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (persist = seq.FAR ∨ persist = rowRto.timers.persist) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨_, rowI, rowRto, ack, ackAt, persist, wake, kept, released, tail⟩ :=
    tick_ecn_shape_native bR bM eR eM h hnow release run
  have keptIdleFields := idleKept_fields kept
  have retrans := keptIdleFields.retrans
  have send := keptIdleFields.send
  have rtt := keptIdleFields.rtt
  change rowI.retrans = row.retrans at retrans
  change rowI.send = row.send at send
  change rowI.rtt = row.rtt at rtt
  have pending' : rowI.retrans.first_handoff = .Deferred := by rw [retrans, pending]
  obtain ⟨mask, deadline, exactAt, observed⟩ :=
    TcpLayerTopTimersTickRto.tickEcnRelease_deferred bR bM eR eM rowI now pending'
  dsimp only at exactAt observed
  rw [retrans, rtt, Nat.min_eq_left (Nat.le_of_lt due.2)] at exactAt
  have reached : deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val := by
    rw [exactAt]
    exact due
  rw [ite_eq_left reached, released] at observed
  simp only [TcpLayerTopTimersTickRto.deferredReleaseEcn, reached] at observed
  exact ⟨rowI, rowRto, mask, deadline, ack, ackAt, persist, wake,
    kept, exactAt, send, retrans, observed.symm, tail⟩

/-- A retained handoff with its own deadline still pending releases ECN pacing
and keeps its original retry history. The rest of the tick settles the actual
ACK, persist, and wake timers. -/
theorem tick_ecn_deferred_not_due
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey cs l clk ro ao i row)
    (clock : now = clk) (release : TickEcnRelease row now)
    (pending : row.retrans.first_handoff = .Deferred)
    (notDue : ¬ (row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
      row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val))
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    ∃ (idleRow : conn.Conn Bf Rn) (mask : U8) (deadline : U64)
      (ack : Bool) (ackAt persist wake : U64),
      let ready : conn.Conn Bf Rn := { idleRow with
        incarnation.ecn.timer_hold := false,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask }
      IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) idleRow now ∧
      deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val ∧
      ready.send = row.send ∧ ready.retrans = row.retrans ∧
      (if ready.timers.ack.val ≤ now.val ∧ ready.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = ready.ack_owed ∧ ackAt = ready.timers.ack) ∧
      (persist = seq.FAR ∨ persist = ready.timers.persist) ∧
      wake.val = min ready.timers.retransmit.val
        (min ackAt.val (min ready.timers.time_wait.val (min persist.val ready.timers.idle.val))) ∧
      after = { ready with
        incarnation.ack_owed := ack,
        incarnation.timers := { ready.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨_, idleRow, ready, ack, ackAt, persist, wake, kept, released, tail⟩ :=
    tick_ecn_shape_native bR bM eR eM inv clock release run
  have keptIdleFields := idleKept_fields kept
  have retrans := keptIdleFields.retrans
  have send := keptIdleFields.send
  have rtt := keptIdleFields.rtt
  change idleRow.retrans = row.retrans at retrans
  change idleRow.send = row.send at send
  change idleRow.rtt = row.rtt at rtt
  have pending' : idleRow.retrans.first_handoff = .Deferred := by rw [retrans, pending]
  obtain ⟨mask, deadline, exactAt, observed⟩ :=
    TcpLayerTopTimersTickRto.tickEcnRelease_deferred bR bM eR eM idleRow now pending'
  dsimp only at exactAt observed
  rw [retrans, rtt] at exactAt
  have notReached : ¬ (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val) := by
    rw [exactAt]
    by_cases finite : row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val
    · rwa [Nat.min_eq_left (Nat.le_of_lt finite)]
    · rw [Nat.min_eq_right (Nat.le_of_not_gt finite)]
      exact fun h => (Nat.lt_irrefl _) h.2
  rw [ite_eq_right notReached, released] at observed
  simp only [TcpLayerTopTimersTickRto.deferredReleaseEcn, notReached, ↓reduceIte] at observed
  obtain rfl := ok_inj observed
  exact ⟨idleRow, mask, deadline, ack, ackAt, persist, wake, kept, exactAt, send, retrans, tail⟩

/-- Releasing ECN pacing before the retained deadline keeps the ordinary
retry history, estimator, retransmit cursor, and report flags. -/
theorem tick_ecn_pacing_only_fields
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey cs l clk ro ao i row)
    (clock : now = clk) (release : TickEcnRelease row now)
    (pending : row.retrans.first_handoff = .Deferred)
    (notDue : ¬ (row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
      row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val))
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    after.state = row.state ∧ after.send = row.send ∧ after.retrans = row.retrans ∧
    after.rtt = row.rtt ∧ after.karn = row.karn ∧ after.resend = row.resend ∧
    after.send_cold = row.send_cold ∧ after.reports = row.reports ∧
    after.ecn = { row.ecn with timer_hold := false } ∧
    after.timers.retransmit.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val := by
  obtain ⟨idleRow, mask, deadline, ack, ackAt, persist, wake, kept, exactAt, send,
    retrans, _, _, _, tail⟩ :=
    tick_ecn_deferred_not_due bR bM eR eM inv clock release pending notDue run
  have keptIdleFields := idleKept_fields kept
  have state := keptIdleFields.state
  have reports := keptIdleFields.reports
  have ecn := keptIdleFields.ecn
  have rtt := keptIdleFields.rtt
  have sendCold := keptIdleFields.send_cold
  have karn := keptIdleFields.karn
  have resend := keptIdleFields.resend
  rw [tail]
  exact ⟨state, send, retrans, rtt, karn, resend, sendCold, reports,
    congrArg (fun state : conn.EcnState => { state with timer_hold := false }) ecn, exactAt⟩

end

#print axioms tick_ecn_deferred_due
#print axioms tick_ecn_deferred_not_due
#print axioms tick_ecn_pacing_only_fields

end TcpLayerTopTimersTickEcnShape
