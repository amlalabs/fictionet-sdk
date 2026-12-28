import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc

/-! # A LAST-ACK row waits for the acknowledgment of its FIN

The FIN of a LAST-ACK row has gone and is not acknowledged yet, so SND.UNA is below SND.MAX. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCloseArriveFinAckRfc

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {M Bf Rn Rw Ow : Type}

theorem lastAck_unacked
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (slot : SlotSome mem s i row) (state : row.state = .LastAck) :
    row.send.una.val < row.send.max.val := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have wf := (rows.slot_wf i row slot).connected four
  obtain ⟨inc, last, matched, _⟩ := wf.matched
  obtain ⟨_, -, -, trace⟩ :=
    (reads.1 (slotRecordId i row) matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
  obtain ⟨_, _, before, past, _⟩ := lastAck_fin_position matched state trace wf.iss_le_una
    (wf.una_le_next.trans wf.next_le_max) wf.fin_sent (rows.send_max_le_buf i row slot four)
  omega

#print axioms lastAck_unacked

end TcpLayerTopCloseArriveFinAckRfc
