import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry

open TcpProtoSpec TcpProtoSpec.HostCalls

namespace TcpLayerTopHandshakeSynRecv

/-- While the handshake is pending, receive positions can be queued, but
no arrival advances the contiguous data cursor. -/
theorem rcvdData_zero_of_synReceived {a : Agreed} {p : List Event}
    (phaseRead : phase a p = .synReceived) : rcvdData a p = 0 := by
  unfold rcvdData
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨⟨q, e⟩, member, rfl⟩ := List.mem_map.mp hn
  obtain ⟨rest, split⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split member
  cases e with
  | received r =>
    change p = q ++ .received r :: rest at split
    have full : (q ++ [.received r]) ++ rest = p := by simp [split]
    have notEstablished : established a (q ++ [.received r]) = false := by
      cases est : established a (q ++ [.received r]) with
      | false => rfl
      | true =>
        have clash := phase_synchronized_of_established
          (TcpLayerTopStreamClosed.established_append a _ rest est)
        rw [full, phaseRead] at clash
        contradiction
    have notFin : ((peerSyn q).isSome && (ourFinSeq q).isSome) = false := by
      cases hp : (peerSyn q).isSome <;> cases hf : (ourFinSeq q).isSome <;> try rfl
      have clash := Uniq.phase_synchronized_append a hp hf (.received r :: rest)
      rw [← split, phaseRead] at clash
      contradiction
    dsimp only
    rw [Uniq.receiveState_snoc]
    cases state : receiveState a q with
    | none =>
      cases taken : r.taken <;> simp [receiveStep, receiveArrival, taken, notEstablished, notFin]
    | some old =>
      cases taken : r.taken <;> cases done : old.finDone <;>
        simp [receiveStep, receiveArrival, taken, done, notEstablished, notFin]
  | _ => rfl

/-- Before synchronization, only SYN and possibly FIN can contribute to the
native receive cursor's distance from IRS. -/
theorem recv_cursor_near_irs {a : Agreed} {p : List Event} {next irs : Nat} {fin : Bool}
    (phaseRead : phase a p = .synReceived)
    (cursor : next - (if fin then 1 else 0) = irs + 1 + rcvdData a p) :
    next - irs ≤ 2147483648 := by
  rw [rcvdData_zero_of_synReceived phaseRead] at cursor
  cases fin <;> simp at cursor <;> omega

end TcpLayerTopHandshakeSynRecv
