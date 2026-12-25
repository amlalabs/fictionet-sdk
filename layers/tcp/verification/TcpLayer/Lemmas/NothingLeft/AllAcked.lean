import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.NothingLeft.RowAcked

/-! # The row of a connection with nothing in flight

The log says that all sent is acknowledged. Then so does the row, and what the log has queued is what the row's
buffer holds. With text queued, or with its FIN unsent, the row is not in TIME-WAIT. After CLOSE, a FIN not sent is
queued (`fin_queued`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {own : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem all_acked (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (acked : (sndState inc.agreed inc.proto).synAcked = true)
    (idle : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt) :
    row.send.iss.val < row.send.una.val ∧ row.send.una = row.send.max ∧
      queued inc.agreed (entries inc.log) = row.send_buffer.len.val :=
  row_acked active.2.2.2 four ((rows.slot_wf i row active.1).connected four) acked idle

theorem fin_queued (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (asked : (entries inc.log).any Entry.closeCall = true) (noFin : ourFinSeq inc.proto = none) :
    row.send.fin = .Queued :=
  row_fin_queued active.2.2.2 four asked noFin

theorem not_timeWait_of_text (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) (notBefore : NotBeforeInv deviceMtu mem laws s own l)
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (some_ : 0 < row.send_buffer.len.val) :
    row.state ≠ .TimeWait := fun waits => by
  rw [(TcpLayerTopCloseArriveCommon.timeWait_send_clean reads rows notBefore active waits).2.2.1] at some_
  exact absurd some_ (by decide)

theorem not_timeWait_of_no_fin (active : ActiveRowInc deviceMtu mem laws s own l i row inc)
    (four : HasFourTuple row.state) (noFin : ourFinSeq inc.proto = none) : row.state ≠ .TimeWait :=
  not_timeWait active.2.2.2 four noFin

end TcpLayerNothingLeft
