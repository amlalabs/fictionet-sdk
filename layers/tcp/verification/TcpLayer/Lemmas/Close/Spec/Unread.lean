import TcpLayer.Lemmas.Close.Spec.RowEndReset
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Est.PreLog
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Inv.TopInv.RowsInv

/-! # What an open row holds unread, from its slot

`unread_of_slot` reads `Unread` of an open row in any state off `RowsInv` and the record:
nothing in LISTEN and SYN-SENT, and from SYN-RECEIVED on the octets acknowledged and not yet
given (`held_of_match`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersTickCloseEnd

set_option autoImplicit false

namespace TcpLayerTopCloseRowEnd

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {slot : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem unread_of_slot
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (open_ : row.state ≠ .Closed)
    (member : inc ∈ cs (slotRecordId slot row))
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc) :
    Unread (bufLaw laws) row inc := by
  obtain ⟨net, _, _, trace⟩ := (reads.1 _ hm.in_names).2.2.2.2.2.2.2.2 inc member
  have received : ReceiveDataOk inc.agreed (entries inc.log) := trace.receive_data
  have clean := rows.pre_sync_clean slot row present
  have silent (early : phase inc.agreed inc.proto = .synSent ∨
      phase inc.agreed inc.proto = .start) (len : row.recv_buffer.len = 0#usize)
      (fin : row.recv.fin = false) : Unread (bufLaw laws) row inc := by
    have noSyn := TcpLayerTopRowRecoveryKarnOnce.peerSyn_none_of_phase early.symm
    have noProc := TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none trace.events_ok noSyn
    refine unread_none received
      (TcpLayerTopHandshakeSynSentEstPreLog.rcvdData_zero_of_noProc _ noProc) ?_ len fin
    have state : receiveState inc.agreed inc.proto = none :=
      TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc _ _ noProc
    unfold peerFinSeq
    rw [state]
    rfl
  by_cases listening : row.state = .Listen
  · obtain ⟨_, fin, len, _⟩ := clean.2.1 listening
    refine silent (.inr ?_) len fin
    rw [hm.phase_eq, rowPhase, listening]
  by_cases sent : row.state = .SynSent
  · obtain ⟨fin, len, _⟩ := clean.2.2 sent
    refine silent ?_ len fin
    rw [hm.phase_eq]
    unfold rowPhase
    rw [sent]
    dsimp only
    split <;> simp
  · refine held_of_match hm ?_ sent
    cases state : row.state <;>
      first | exact absurd state open_ | exact absurd state listening | trivial

#print axioms unread_of_slot
end TcpLayerTopCloseRowEnd
