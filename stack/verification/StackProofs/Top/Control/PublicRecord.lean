import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTrace

/-! # The record of IP behind any public calls

`public_calls_controlled`: after any sequence of public calls from the state the constructors made, every
event of IP's record is explained, its message goes by its own path, and what is said of an arrival holds of
it, when the events that judge an IPv6 packet are covered (`CoveredEvent`). These are not covered, and one of
them in the record leaves the whole record without the conclusion:

* Silence about a packet with an AH or ESP header that ends the reading of its headers, or with an error in it, when
  the options of the packet break no limit (RFC 8504 5.3).
* On a link with an MTU below 1280, silence about a fragment to a group, whatever the reason, when it has data
  that a packet of 1500 octets has room for and its Fragment header begins in the first 128 octets. On a link
  with an MTU of 1280 or more no fragment is left out for its room.
* Silence about a packet that a reassembly makes, whose own headers lead to a Fragment header with an offset or
  more fragments to come. One with an atomic Fragment header is covered. -/

open FictionetSpec.Ip.Host
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

/-- **The record of IP is explained after any public calls, when its events are covered.** The record is the
one `public_net_trace_correspondence` gives. -/
theorem public_calls_controlled (p : PublicProfile) {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final) :
    ∃ initialModel finalModel events,
      p.InitialModel start initialModel ∧ PublicReplay p calls initialModel finalModel events ∧
      PublicReached p final finalModel ∧
      ((∀ e ∈ finalModel.ipLog, CoveredEvent finalModel.base.ipCfg e) → ∃ st,
        ControlRun finalModel.base.ipCfg
          (ipEvolvedStart finalModel.base.ipCfg [] [] [] publicInitialSix finalModel.base.ipStart)
          finalModel.ipLog st) := by
  obtain ⟨initialModel, finalModel, events, _, _, made, -, replay, reached, -⟩ :=
    public_net_trace_correspondence p start calls
  exact ⟨initialModel, finalModel, events, made, replay, reached, reached.ipRel.1.controlled⟩

#print axioms public_calls_controlled

end StackGlue.Poll
