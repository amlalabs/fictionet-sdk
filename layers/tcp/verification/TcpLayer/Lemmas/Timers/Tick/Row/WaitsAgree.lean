import RfcFormTcpReading
import TcpLayer.Effect.Alive.Undelivered
import TcpLayer.Lemmas.Scoreboard.LostEdge

/-! # The segment that the row waits for is the one that the log waits for

A row waits for its first segment when the peer has not acknowledged it, or when the layer below has
put it off (`TcpEffect.undelivered`). The user timeout reads the wait from the row's `retry_since` and
from the log's `ordinaryRtoStallSince`; here they are the same. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopTimersTickRow

/-- The row and its log agree on the first segment waiting, on since when, and on how often its timer ran out. -/
structure WaitsAgree {Bf Rn Msg : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  waiting : TcpEffect.undelivered row = true →
    earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) ∧
    ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val ∧
    row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)) U8.max
  idle : TcpEffect.undelivered row = false → earliestRtoPosition inc.agreed (entries inc.log) = none

namespace WaitsAgree

variable {Bf Rn Msg : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem of_outstanding (sent : row.send.una.val < row.send.max.val)
    (position : earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val))
    (since : ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)) U8.max) :
    WaitsAgree row inc :=
  ⟨fun _ => ⟨position, since, count⟩, fun idle =>
    absurd (TcpEffect.undelivered_of_outstanding sent) (Bool.eq_false_iff.mp idle)⟩

/-- The row counts no expiry just when the log has none. -/
theorem counted (waits : WaitsAgree row inc) (waiting : TcpEffect.undelivered row = true) :
    row.retrans.retransmissions = 0#u8 ↔
      retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = 0 := by
  have same := (waits.waiting waiting).2.2
  have most : U8.max = 255 := by norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
  rw [UScalar.eq_equiv]
  change row.retrans.retransmissions.val = 0 ↔ _
  omega

end WaitsAgree

end TcpLayerTopTimersTickRow
