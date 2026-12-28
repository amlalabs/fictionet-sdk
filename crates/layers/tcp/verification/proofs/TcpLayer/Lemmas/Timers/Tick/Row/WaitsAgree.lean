import RfcFormTcpReading
import TcpLayer.Effect.Alive.Undelivered
import TcpLayer.Effect.Alive.UndeliveredSince
import TcpLayer.Effect.Output.Probing
import TcpLayer.Lemmas.Scoreboard.LostEdge
import TcpLayer.Lemmas.Timers.ExpiryInTime

/-! # The row waits for the peer when its log does

A row waits for its first segment when the peer has not acknowledged it, or when the layer below has
put it off (`SegmentWaits`), and it waits for the window while it probes one. The user timeout reads the start of
the first wait from the row's `TcpEffect.undeliveredSince` and from the log's `rtoStallSince`; here they are the
same. At `FAR` the row has none: no probe went since the peer's last answer. When the row's timer runs out, the log
may take the timeout: it is not too early. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopTimersTickRow

/-- A segment waits for its acknowledgment, or for the layer below to take it the first time. -/
def SegmentWaits {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred

theorem undelivered_iff_waits {Bf Rn : Type} {row : conn.Conn Bf Rn} :
    TcpEffect.undelivered row = true ↔ SegmentWaits row ∨ row.retrans.probe_ms ≠ 0#u64 :=
  TcpEffect.undelivered_iff.trans or_assoc.symm

/-- The row and its log agree on the first segment waiting, on since when, on how often its timer ran out, on
whether something waits for a closed window, and on when the timer may run out again. -/
structure WaitsAgree {Bf Rn Msg : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  waiting : SegmentWaits row →
    earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) ∧
    (rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        some (TcpEffect.undeliveredSince row).val ∨
      TcpEffect.undeliveredSince row = seq.FAR ∧
        rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = none) ∧
    row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)) U8.max
  idle : ¬ SegmentWaits row → earliestRtoPosition inc.agreed (entries inc.log) = none
  window : row.state ≠ .TimeWait → windowWaits inc.agreed (entries inc.log) = TcpEffect.probing row
  expiry : row.timers.retransmit ≠ seq.FAR → ∀ now, (∀ e ∈ entries inc.log, e.time ≤ now) →
    row.timers.retransmit.val ≤ now →
      TcpLayerExpiryInTime.ExpiryInTime tcpEndpointConfig.rto inc.agreed (entries inc.log) now

namespace WaitsAgree

variable {Bf Rn Msg : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The row counts no expiry just when the log has none. -/
theorem counted (waits : WaitsAgree row inc) (waiting : SegmentWaits row) :
    row.retrans.retransmissions = 0#u8 ↔
      retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = 0 := by
  have same := (waits.waiting waiting).2.2
  have most : U8.max = 255 := by norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
  rw [UScalar.eq_equiv]
  change row.retrans.retransmissions.val = 0 ↔ _
  omega

end WaitsAgree

end TcpLayerTopTimersTickRow
