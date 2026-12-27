import TcpLayer.Lemmas.PathRetry.Unacked
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Fields.FSndSync
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

/-! # The path retry over the SYN-RECEIVED crossing `<SYN,ACK>`

The peer's `<SYN,ACK>` that crosses ours in SYN-RECEIVED is not processed
(the row answers it with an ACK, RFC 9293 section 3.10.7.4) and may change
the agreed options. The row it leaves (`finalRow`) keeps the flight table
and every send variable. Our SYN is not acknowledged and a SYN-RECEIVED row
has sent at most its SYN (`SynRecvMaxLe`), so the table is empty and idle
(`RowPathRetry.bare_of_unacked`), and the unprocessed arrival keeps every
outstanding position (`outstanding_snoc_received_nonProcess`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerPathRetry

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvCrossingRetry

open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries)
open TcpLayerTopHandshakeSynRecvCrossingRowFields (Took finalRow)

/-- `RowRetry` over the crossing `<SYN,ACK>` in SYN-RECEIVED. -/
theorem crossing_retry {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {eff : U64} {k : Took}
    {init : List (Inc Msg)} {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    (wf : FlightSlotWf lwE row.flight row.send.iss row.send.una row.send.max row.send_buffer.len)
    (four : HasFourTuple row.state)
    (una : row.send.una = row.send.iss) (synMax : row.send.max.val ≤ row.send.iss.val + 1)
    (unsent : row.send.fin = .None ∨ row.send.fin = .Queued)
    (unprocessed : x.d.action ≠ .process) :
    RowRetry lwE row (init ++ [inc]) →
      RowRetry lwE (finalRow row eff k) (init ++ [crossingInc inc a' x m]) :=
  RowRetry.of_unacked wf four (le_of_eq (congrArg UScalar.val una)) synMax rfl
    (fun _ at_ sent _ => by
      have recorded : row.send.fin = .Sent at_ := sent
      rcases unsent with none | queued
      · rw [none] at recorded; cases recorded
      · rw [queued] at recorded; cases recorded)
    (fun _ old pos low high => by
      rw [crossingInc_entries, TcpLayerTopDataRfcRx.proj_snoc_received,
        outstanding_snoc_received_nonProcess _ _ _ unprocessed,
        TcpLayerTopDataAgreedIndep.outstanding_agreed _ inc.agreed]
      exact old pos low high)

end TcpLayerTopHandshakeSynRecvCrossingRetry
