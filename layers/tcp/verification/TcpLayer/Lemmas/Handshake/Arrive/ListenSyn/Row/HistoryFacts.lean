import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Timers.Tick.LogParts

open TcpProtoSpec TcpProtoSpec.HostForm TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickFrameRe

/-- Accepting the initial SYN preserves the carried log and leaves a single
peer SYN in the new incarnation's protocol history. -/
theorem IncFacts.of_listener_receive {inc : Inc Msg} {rx : Rx}
    (proto : inc.proto = [.received rx]) (initial : rx.seg.isInitialSyn = true)
    (process : rx.d.action = .process)
    (carried : ∀ y m, (inc.start = .reopened ∧
      inc.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false) : IncFacts inc := by
  have live : ended inc.proto = false := by
    rw [proto]
    simp [ended, withPrefix, withPrefixAux, process]
  have emptySent : ourSyns inc.proto = [] := by rw [proto]; rfl
  have noAck : rx.seg.header.flags.ack = false := by
    have synFlags := initial
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_true'] at synFlags
    exact synFlags.2
  have notSynAck : rx.seg.isSynAck = false := by simp [Segment.isSynAck, noAck]
  have peer : peerSyns inc.proto = [rx.seg] := by
    rw [proto]
    simp [peerSyns, withPrefix, withPrefixAux, rxs, Event.rx?, initial, notSynAck, process]
  refine ⟨carried, fun next => (TcpLayerTopFrameHostRows.nextStart_ne_listen inc live next).elim, fun _ => ⟨?_, ?_⟩⟩
  · intro sent member
    rw [emptySent] at member
    cases member
  · intro first firstMember second secondMember
    rw [peer, List.mem_singleton] at firstMember secondMember
    rw [firstMember, secondMember]

end TcpLayerTopTimersTickFrameRe
