import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower
import StackProofs.Top.Glue.PollPublicConfigureReachedFields
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureStack
import StackProofs.Top.Glue.PollNativeIpAdmissionBook
import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.PollUdpAnyIpCopied
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # What one native configuration adds to the model of a reached state

The call of `configure` and the one a poll owes are one native run
(`NativeInterfaceConfigureRun`). Accepted, it adds the events of Link and of IP to their
logs; refused, it adds nothing. No device call is made, nothing passes between two
layers, and no message goes out. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The model after a configuration that left `applied` in force. -/
def PublicModel.configured (m : PublicModel p) (applied : iface.Addressing) (target : U64)
    (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) (owed : IpOwedPoint p.R p.MB) : PublicModel p :=
  { m with applied, linkTarget := target, linkLog := m.linkLog ++ link, ipLog := m.ipLog ++ ip, owed }

/-- What a configuration shows: the events of Link, then those of IP. -/
def configurationSeen (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) : List (PublicObservation p) :=
  link.map .linkStep ++ ip.map .ipStep

open PublicObservation in
theorem configurationSeen_reads (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) :
    linkSteps (configurationSeen (p := p) link ip) = link ∧ ipSteps (configurationSeen (p := p) link ip) = ip ∧
      links (configurationSeen (p := p) link ip) = [] ∧ ips (configurationSeen (p := p) link ip) = [] ∧
      tcpSteps (configurationSeen (p := p) link ip) = [] ∧ tcps (configurationSeen (p := p) link ip) = [] ∧
      udpSteps (configurationSeen (p := p) link ip) = [] ∧ udps (configurationSeen (p := p) link ip) = [] ∧
      udpEnds (configurationSeen (p := p) link ip) = [] ∧
      deviceLinkFrames (configurationSeen (p := p) link ip) = [] := by
  simp [configurationSeen, linkSteps, ipSteps, links, ips, tcpSteps, tcps, udpSteps, udps, udpEnds,
    deviceLinkFrames, List.filterMap_append, List.filterMap_map]

theorem PublicModel.configured_follows (m : PublicModel p) (applied : iface.Addressing) (target : U64)
    (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) {owed : IpOwedPoint p.R p.MB} :
    m.Follows (configurationSeen link ip) (m.configured applied target link ip owed) := by
  obtain ⟨linkSteps, ipSteps, links, ips, tcpSteps, tcps, udpSteps, udps, ends, _⟩ :=
    configurationSeen_reads (p := p) link ip
  constructor <;>
    simp only [PublicModel.configured, linkSteps, ipSteps, links, ips, tcpSteps, tcps, udpSteps, udps, ends,
      List.append_nil, UdpLedgerKept.refl, UdpRowsMade.same]

/-- The crossings below TCP and UDP are the ones there were. -/
theorem PublicLowerReached.joined {s : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p s m)
    (linked : LinkedRecords m.linkEvents m.ipEvents) :
    Machines.Calls.Joined m.base.link.r₁ _root_.Link.Calls.linkReading
      (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading
      m.linkLog m.linkEvents m.ipLog m.ipEvents :=
  ⟨at_.lower.kept.1, at_.lower.kept.2, linked⟩

#print axioms PublicModel.configured_follows
#print axioms PublicLowerReached.joined

end StackGlue.Poll
