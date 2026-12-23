import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Timers.Tick.LogParts

open TcpProtoSpec TcpProtoSpec.HostForm TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickFrameRe

/-- Accepting the initial SYN preserves the carried log and leaves no SYN of ours in the new
incarnation's protocol history. -/
theorem IncFacts.of_listener_receive {inc : Inc Msg} {rx : Rx}
    (proto : inc.proto = [.received rx]) (process : rx.d.action = .process)
    (carried : ∀ y m, (inc.start = .reopened ∧
      inc.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false) : IncFacts inc := by
  have live : ended inc.proto = false := by
    rw [proto]
    simp [ended, withPrefix, withPrefixAux, process]
  have emptySent : ourSyns inc.proto = [] := by rw [proto]; rfl
  refine ⟨carried, fun next =>
    (TcpLayerTopFrameHostRows.nextStart_ne_listen inc live next).elim, fun _ => ?_⟩
  intro sent member
  rw [emptySent] at member
  cases member

end TcpLayerTopTimersTickFrameRe
