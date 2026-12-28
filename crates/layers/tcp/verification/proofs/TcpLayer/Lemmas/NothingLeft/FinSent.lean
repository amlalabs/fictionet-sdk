import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax

/-! # A FIN that went lies below SND.MAX -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn}

theorem fin_sent_lt_max
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ row)
    (four : HasFourTuple row.state) (at' : U64) (finSent : row.send.fin = .Sent at') : at'.val < row.send.max.val := by
  have wf := (hRows.slot_wf at_ row hslot).connected four
  have unaMax := wf.una_le_next.trans wf.next_le_max
  obtain ⟨inc, last, matched, -⟩ := wf.matched
  have trace := (hR.1 (slotRecordId at_ row) matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
  have ⟨_, _, _, valid⟩ := trace
  by_cases acknowledged : at'.val < row.send.una.val
  · exact acknowledged.trans_le unaMax
  cases finAcked : ourFinAcked inc.agreed inc.proto
  · obtain ⟨_, maxRead, _⟩ := TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position_of_log
      matched four finAcked at' finSent valid wf.iss_le_una unaMax wf.fin_sent
      (hRows.send_max_le_buf at_ row hslot four)
    omega
  · have stateRead := (matched.state_sync four).2.2.2
    rw [finAcked] at stateRead
    have state : row.state = .FinWait2 ∨ row.state = .TimeWait := by
      cases state : row.state <;> rw [state] at stateRead <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases stateRead
    obtain ⟨_, _, other, otherSent, below⟩ :=
      TcpLayerTopDataGeneralGoTakesText.finAcked_una_eq_max_of_wf trace
        (hRows.slot_wf at_ row hslot) (hRows.rows at_ row hslot) matched state
    rw [finSent] at otherSent
    cases otherSent
    exact (acknowledged below).elim

end TcpLayerNothingLeft
