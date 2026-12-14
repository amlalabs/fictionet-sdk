import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Data.Send.AckedStreamOffsetEqUna
import TcpLayer.Lemmas.Cookie.Tag

/-! # The acknowledged count of an open row's log

`acked_of_slot`: on an open row (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2,
CLOSE-WAIT, CLOSING or LAST-ACK), once our SYN is acknowledged the record's
last log counts SND.UNA - ISS - 1 octets acknowledged after it
(`TcpLayerTopDataSend.ackedStreamOffset_eq_una`). The one fact that lemma
takes beyond the row's well-formedness is that a FIN at or past SND.UNA lies
below SND.MAX (`acked_of_match`). With our FIN unacknowledged in the log,
SND.MAX is right after it (`fin_unacked_position_of_log`); with it acknowledged
(FIN-WAIT-2, TIME-WAIT) a FIN at or past SND.UNA would sit at the end of the
text, within 2^31 of SND.UNA, where the log's SND.UNA has not passed it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralEnvTrace

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- **Once our SYN is acknowledged, the log counts SND.UNA - ISS - 1 octets
acknowledged**, from the row's match with its log and its send bounds. -/
theorem acked_of_match {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handedOff cookie)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (huna_max : row.send.una.val ≤ row.send.max.val)
    (hroom : row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826)
    (hsmb : row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
      (at'.val < row.send.una.val → row.send_buffer.len.val = 0)) :
    row.send.iss.val < row.send.una.val →
      ackedStreamOffset inc.agreed inc.proto = row.send.una.val - (row.send.iss.val + 1) := by
  intro hiu
  refine TcpLayerTopDataSend.ackedStreamOffset_eq_una lwB lwE htr hm hft (by omega) hiss_una
    huna_max (by omega) hsmb hfinpos ?_
  intro at' hsent hua
  have hof : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) := (hm.fin_sent_iff hft).1 at' hsent
  cases hofa : ourFinAcked inc.agreed inc.proto with
  | false =>
    obtain ⟨-, hmax, -⟩ := TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position_of_log hm hft hofa
      at' hsent htr hiss_una huna_max hfinpos hsmb
    omega
  | true =>
    exfalso
    have hsnd_una : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val :=
      (hm.snd_sync hft (by omega)).2.1
    have hwr_le := TcpLayerTopCloseArriveCommon.written_le_sentNew_of_endpoint htr hof
    have hwr_eq := hm.written_eq hft
    have htext_le : textStart row + row.send_buffer.len.val ≤
        max row.send.max.val (textStart row) := by omega
    have hat_eq : at'.val = textStart row + row.send_buffer.len.val := (hfinpos at' hsent).1 hua
    have hroom' : row.send.max.val - row.send.una.val ≤ 1073741826 := by omega
    have hdiff_lt : at'.val - row.send.una.val < 2 ^ 31 := by
      unfold textStart at htext_le hat_eq; omega
    have hlt_false : lt32 (UInt32.ofNat at'.val) (UInt32.ofNat row.send.una.val) = false := by
      simp only [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, decide_eq_false_iff_not]; omega
    unfold ourFinAcked at hofa
    rw [hof, hsnd_una] at hofa; dsimp only at hofa; rw [hlt_false] at hofa; cases hofa

/-- **Once our SYN is acknowledged, the log counts SND.UNA - ISS - 1 octets acknowledged.** -/
theorem acked_of_slot
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hslot : SlotSome mem s i row)
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
    row.send.iss.val < row.send.una.val →
      ackedStreamOffset inc.agreed inc.proto = row.send.una.val - (row.send.iss.val + 1) := by
  have hft : HasFourTuple row.state := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hinc_mem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? hlast
  obtain ⟨_, -, -, htr⟩ := (hR.1 (slotRecordId i row) hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have w := (hRows.slot_wf i row hslot).connected hft
  have w_una_next := w.una_le_next
  have w_next_max := w.next_le_max
  exact acked_of_match (bufLaw laws) (runsLaw laws) htr hm hft w.iss_le_una (by omega) w.send_room.1
    (hRows.send_max_le_buf i row hslot hft) w.fin_sent

end TcpLayerTopDataGeneralEnvTrace
