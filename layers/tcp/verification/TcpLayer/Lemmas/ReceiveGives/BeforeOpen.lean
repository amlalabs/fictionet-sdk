import RfcFormTcpHeldSettings
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.HandshakeStays.Checked
import TcpLayer.Lemmas.RowAsLog.PeerOctets
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads

/-! # A connection that is not synchronized has no octet for RECEIVE

RFC 9293 3.10.7.4 puts text in the user's buffers only "once in the ESTABLISHED STATE".

* `peerOctets_of_unsynchronized`: before that state the peer's stream is empty.
* `listens_end`: what ends a connection that goes back to LISTEN (`Start.listen`).
* `unsynchronized_of_listens`: it never was in that state. A reset (3.10.7.4, second check), the end of the
  retries (3.8.3) and a hard ICMP error (RFC 1122 4.2.3.9) put it back from SYN-SENT and SYN-RECEIVED only. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

theorem peerOctets_of_unsynchronized {a : Agreed} {p : List Event} (waits : phase a p ≠ .synchronized) :
    peerOctets a p = [] :=
  List.eq_nil_of_length_eq_zero ((TcpLayerTopDataProcRfc.peerOctets_length_eq_rcvdData a p).trans
    (TcpLayerTopHandshakeSynRecv.rcvdData_zero_of_unsynchronized waits))

/-- A connection returns to LISTEN on an arrival only where `relistens` lets it. -/
private theorem relistens_of_toListen {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (ok : RecvOk net cfg a p x) (back : x.d.action = .toListen) : relistens a p = true := by
  have action := ok.action
  split at action
  · rw [back] at action; cases action
  have synced := TcpLayerHandshakeStays.synced_of_actionOk action
    (.inl (actionOk_toListen _ _ _ _ action back).1) (.inr back)
  unfold SyncedActionOk ChallengeOk ackAction at synced
  simp only [back] at synced
  grind

/-- The end of a log that goes back to LISTEN: nothing was processed, and either `relistens` let it or a hard ICMP
error ended it before it was synchronized. -/
theorem listens_end {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {z : Conn M} (valid : ValidTraceUntimed cfgOf secret net tolPpm z.agreed z.proto)
    {before : Option (Conn M)} (next : nextStart z before = .listen) :
    ∃ q e, z.proto = q ++ [e] ∧ phase z.agreed z.proto = phase z.agreed q ∧
      closeRequestedIn z.proto = closeRequestedIn q ∧ (relistens z.agreed q = true ∨
      (∃ t, e = .closed t (.hardIcmp true)) ∧ phase z.agreed q ≠ .synchronized) := by
  unfold nextStart at next
  cases last : z.proto.getLast? with
  | none => rw [last] at next; cases next
  | some e =>
    obtain ⟨q, split⟩ := List.getLast?_eq_some_iff.mp last
    rw [last] at next
    have rule := valid.event_ok (split ▸ mem_withPrefix_split q e [])
    refine ⟨q, e, split, ?_⟩
    rw [split]
    cases e with
    | received x =>
      have back : x.d.action = .toListen := by
        by_contra other
        by_cases reopen : x.d.action = .reopen <;> simp [other, reopen] at next
      exact ⟨TcpLayerTopDataArriveRfcCore.phase_snoc_nonProcess _ q x (by simp [back]),
        by simp [closeRequestedIn], .inl (relistens_of_toListen rule.recv_ok back)⟩
    | closed t cause =>
      have close : CloseOk z.agreed q t cause := rule.2.2.2.2.2.2
      refine ⟨TcpLayerTopTimersTickShared.phase_snoc_nonTxRx _ q _ (by simp), by simp [closeRequestedIn], ?_⟩
      cases cause with
      | toListenTimeout => exact .inl close
      | hardIcmp passive =>
        cases passive with
        | true => exact .inr ⟨⟨t, rfl⟩, by rcases close with h | h <;> (rw [h]; nofun)⟩
        | false => cases next
      | _ => cases next
    | _ => cases next

theorem unsynchronized_of_listens {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {z : Conn M} (valid : ValidTraceUntimed cfgOf secret net tolPpm z.agreed z.proto)
    {before : Option (Conn M)} (next : nextStart z before = .listen) : phase z.agreed z.proto ≠ .synchronized := by
  obtain ⟨q, _, -, same, -, back | ⟨-, waits⟩⟩ := listens_end valid next
  · rw [same, (relistens_phase_passive back).1]; nofun
  · rwa [same]

end TcpLayerReceiveGives
