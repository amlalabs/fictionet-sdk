import RfcFormTcpHeldSettings
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.RowAsLog.PeerOctets

/-! # A connection that is not synchronized has no octet for RECEIVE

RFC 9293 3.10.7.4 puts text in the user's buffers only "once in the ESTABLISHED STATE".

* `peerOctets_of_unsynchronized`: before that state the peer's stream is empty.
* `peerOctets_of_listens`: a connection that goes back to LISTEN (`Start.listen`) never was in that state: a
  reset (3.10.7.4, second check), the end of the retries (3.8.3) and a hard ICMP error (RFC 1122 4.2.3.9)
  put it back from SYN-SENT and SYN-RECEIVED only. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

theorem peerOctets_of_unsynchronized {a : Agreed} {p : List Event} (waits : phase a p ≠ .synchronized) :
    peerOctets a p = [] :=
  List.eq_nil_of_length_eq_zero ((TcpLayerTopDataProcRfc.peerOctets_length_eq_rcvdData a p).trans
    (TcpLayerTopHandshakeSynRecv.rcvdData_zero_of_unsynchronized waits))

theorem peerOctets_of_listens {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {z : Conn M} (valid : ValidTraceUntimed cfgOf secret net tolPpm z.agreed z.proto)
    {before : Option (Conn M)} (next : nextStart z before = .listen) : peerOctets z.agreed z.proto = [] := by
  refine List.eq_nil_of_length_eq_zero ((TcpLayerTopDataProcRfc.peerOctets_length_eq_rcvdData _ _).trans ?_)
  unfold nextStart at next
  cases last : z.proto.getLast? with
  | none => rw [last] at next; cases next
  | some e =>
    obtain ⟨q, split⟩ := List.getLast?_eq_some_iff.mp last
    rw [last] at next
    have rule := valid.2.2.2.2.2.2.2.2.2.2 (q, e) (by rw [split]; exact mem_withPrefix_split q e [])
    rw [split]
    cases e with
    | received x =>
      have back : x.d.action = .toListen := by
        by_contra other
        by_cases reopen : x.d.action = .reopen <;> simp [other, reopen] at next
      have fields : RecvOk net (cfgOf secret) z.agreed q x := rule.2.2.2.2.2.2
      have act := fields.2.2.2.2.2.2.2.1
      have ok : ActionOk net (cfgOf secret) z.agreed q x := by
        split at act
        · rw [back] at act; cases act
        · exact act
      have waits := TcpLayerTopHandshakeSynRecv.rcvdData_zero_of_synReceived (actionOk_toListen _ _ _ _ ok back).1
      have untaken : x.taken = false := by unfold Rx.taken; rw [back, Bool.and_eq_false_iff]; exact .inr rfl
      rw [rcvdData_snoc, waits, receiveState_snoc, Nat.zero_add]
      cases receiveState z.agreed q <;> simp [addedOctets, receiveStep, receiveArrival, untaken]
    | closed t cause =>
      have close : CloseOk z.agreed q t cause := rule.2.2.2.2.2.2
      have waits : phase z.agreed q ≠ .synchronized := by
        cases cause with
        | toListenTimeout => rw [(relistens_phase_passive close).1]; nofun
        | hardIcmp passive => rcases close with h | h <;> (rw [h]; nofun)
        | _ => cases next
      rw [rcvdData_snoc, TcpLayerTopHandshakeSynRecv.rcvdData_zero_of_unsynchronized waits]
      rfl
    | _ => cases next

end TcpLayerReceiveGives
