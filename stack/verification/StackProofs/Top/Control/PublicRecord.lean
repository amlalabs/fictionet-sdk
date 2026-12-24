import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollNetTraceLinkIpv6

/-! # The record of IP behind any public calls

`public_calls_controlled`: after any sequence of public calls from the state the constructors made, every
event of IP's record is explained, its message goes by its own path, and what is said of an arrival holds of
it. One event is not covered, and one of it in the record leaves the whole record without the conclusion:
silence about a packet that a reassembly makes, whose own headers lead to a Fragment header with an offset or
more fragments to come. One with an atomic Fragment header is covered.

The other clause of `CoveredEvent` holds of every record of public calls: IP has an event about an IPv6 packet
only on a link with an MTU of 1280 or more (`ipv6_events_only_from_1280`). -/

open FictionetSpec.Ip.Host IpLayerHost IpLayerAcceptance.Runs
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

/-- **The record of IP is explained after any public calls**, when no packet that a reassembly made and that
ended in silence is a fragment again. The record is the one `public_net_trace_correspondence` gives. -/
theorem public_calls_controlled (p : PublicProfile) {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final) :
    ∃ initialModel finalModel events,
      p.InitialModel start initialModel ∧ PublicReplay p calls initialModel finalModel events ∧
      PublicReached p final finalModel ∧
      ((∀ e ∈ finalModel.ipLog, ∀ k full group, wholeEvent e = some (.completeReasm6 k full group .none) →
          ∀ position field, walked (hostOf finalModel.base.ipCfg [] [] [] []) full ≠ .fragment position field) → ∃ st,
        ControlRun finalModel.base.ipCfg
          (ipEvolvedStart finalModel.base.ipCfg [] [] [] publicInitialSix finalModel.base.ipStart)
          finalModel.ipLog st) := by
  obtain ⟨initialModel, finalModel, events, _, _, made, -, replay, reached, -⟩ :=
    public_net_trace_correspondence p start calls
  exact ⟨initialModel, finalModel, events, made, replay, reached,
    fun whole => (reached.ipRel.1.controlled fun e logged ev p known _ =>
      { room := by
          rintro group rfl small
          exact absurd (ipv6_events_only_from_1280 reached logged known rfl) (Nat.not_le.mpr small)
        whole := by
          rintro k group rfl
          exact whole e logged k p group known }).imp fun _ => And.left⟩

#print axioms public_calls_controlled

end StackGlue.Poll
