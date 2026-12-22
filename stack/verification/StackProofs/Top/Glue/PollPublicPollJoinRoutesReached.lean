import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower
import StackProofs.Top.Glue.PollPublicConfigureReachedFields
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureStack
import StackProofs.Top.Glue.PollNativeIpAdmissionBoth
import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.PollUdpAnyIpCopied

/-! # What one native configuration adds to the model of a reached state

The call of `configure` and the one a poll owes are one native run
(`NativeInterfaceConfigureRun`). Accepted, it adds the events of Link and of IP to their
logs; refused, it adds nothing. No device call is made, nothing passes between two
layers, and no message goes out: the ones IP owes are rechecked, and the book of them goes on
by this very call. -/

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
    (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) {owed : IpOwedPoint p.R p.MB}
    (goesOn : m.owed.GoesOn owed) :
    m.Follows (configurationSeen link ip) (m.configured applied target link ip owed) := by
  obtain ⟨linkSteps, ipSteps, links, ips, tcpSteps, tcps, udpSteps, udps, ends, _⟩ :=
    configurationSeen_reads (p := p) link ip
  constructor <;>
    simp only [PublicModel.configured, linkSteps, ipSteps, links, ips, tcpSteps, tcps, udpSteps, udps, ends,
      List.append_nil]
  exact goesOn

/-- The book of the owed messages goes on by exactly this one call of `Stack.configure`,
accepted or refused, which sends none of them. -/
theorem PublicOwedAt.configured {before out : Stack p.R p.MB} {l more : List IpNativeRoutedEv}
    {point : IpOwedPoint p.R p.MB} (owed : PublicOwedAt before.ip l point)
    {v4 : Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize} {v6 : Array fictionet_layer_ip.Cidr6 8#usize}
    {n6 : Usize} {routing : fictionet_layer_ip.given.Routing} {accepted : Bool}
    (ran : Stack.configure before v4 n4 v6 n6 routing = ok (accepted, out)) (silent : ipOwedOutputs more = []) :
    ∃ next, IpOwedCalls [⟨.configure v4 n4 v6 n6 routing accepted, before.last_now, before.ip, out.ip⟩] point.ip point.book next.ip next.book ∧
      PublicOwedAt out.ip (l ++ more) next := by
  obtain ⟨at_, book⟩ := point
  obtain ⟨rfl, here, sent⟩ := owed
  obtain ⟨next, steps, there, _, none⟩ := IpCallKeeps.configure ran book here (.inr (.inl rfl))
  refine ⟨⟨out.ip, next⟩, .call (call := ⟨.configure v4 n4 v6 n6 routing accepted, _, _, _⟩)
    ⟨.configure ran, steps, there⟩ (.none _ _), rfl, there, ?_⟩
  change next.sent = (l ++ more).flatMap ipOwedOutputsOf
  rw [List.flatMap_append, show more.flatMap ipOwedOutputsOf = [] from silent, List.append_nil, none]
  exact sent

/-- Link and IP after the run, with the routes asked for in force when it was accepted. -/
theorem PublicLowerReached.configured {before next : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p before m) {requested : iface.Addressing} {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before next requested deferred accepted) :
    ∃ target link ip owed, IpOwedCalls [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.stack.last_now, before.stack.ip, next.stack.ip⟩]
        m.owed.ip m.owed.book owed.ip owed.book ∧ PublicLowerReached p next
      (m.configured (if accepted then requested else m.applied) target link ip owed) := by
  have fields := ran.reached_fields at_.ready
    ⟨at_.maxTime, at_.timeRead, at_.ready.linkDue⟩ at_.installed
  have sources : StackUdpSourcesValid next.stack :=
    (IpNativeUnifiedRel.stack_configure_sources (before := before.stack) at_.lower.ip at_.sourcesValid ran.native).1
  have rest : ∀ target link ip,
      ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack next.stack) target (m.linkLog ++ link) m.linkEvents (m.ipLog ++ ip) m.ipEvents →
      ipOwedOutputs ip = [] →
      ∃ target link ip owed, IpOwedCalls [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.stack.last_now, before.stack.ip, next.stack.ip⟩]
          m.owed.ip m.owed.book owed.ip owed.book ∧
        PublicLowerReached p next (m.configured (if accepted then requested else m.applied) target link ip owed) := by
    intro target link ip lower silent
    obtain ⟨owed, calls, owed_⟩ := at_.owed.configured ran.native silent
    exact ⟨target, link, ip, owed, calls, {
      lower, marked := stack_configure_preserves_config_gen_marked at_.marked ran.native, ready := fields.ready
      sources := sources
      anyIpCopied := stack_configure_any_ip at_.anyIpCopied ran.native
      medium := fields.lower.1.trans at_.medium
      deviceMtu := fields.deviceMtu.trans at_.deviceMtu
      maxTime := by rw [fields.clock]; exact at_.maxTime
      timeRead := by rw [fields.ifaceTime, fields.clock]; exact at_.timeRead
      installed := fields.installed
      owed := owed_ }⟩
  cases accepted with
  | false =>
    have same := stack_configure_native_refused ran.native
    refine rest m.linkTarget [] [] ?_ rfl
    rw [same]; simpa using at_.lower
  | true =>
    have unbounded := (stack_configure_unbounded ran.native).1
    have ready : LowerStackReady (unlimitedStack before.stack) :=
      ⟨at_.ready.linkDue, at_.ready.linkClock, at_.ready.ipClock⟩
    obtain ⟨target, link, ip, lower, silent⟩ := at_.lower.configured ready at_.maxTime unbounded
    exact rest target link ip lower silent

/-- The crossings below TCP and UDP are the ones there were. -/
theorem PublicLowerReached.joined {s : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p s m)
    (linked : LinkedRecords m.linkEvents m.ipEvents) :
    Machines.Calls.Joined m.base.link.r₁ _root_.Link.Calls.linkReading
      (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading
      m.linkLog m.linkEvents m.ipLog m.ipEvents :=
  ⟨at_.lower.kept.1, at_.lower.kept.2, linked⟩

open PublicObservation in
/-- One native configuration, explicit or owed by a poll, accepted or refused, takes a
reached state to a reached state. TCP and UDP are as they were. -/
theorem PublicReached.configured {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {next : p.Iface} {requested : iface.Addressing} {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before.ifaceState next requested deferred accepted) :
    ∃ target link ip owed,
      IpOwedCalls [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.ifaceState.stack.last_now, before.ifaceState.stack.ip, next.stack.ip⟩]
        m.owed.ip m.owed.book owed.ip owed.book ∧ PublicReached p (before.withIface next)
      (m.configured (if accepted then requested else m.applied) target link ip owed) := by
  obtain ⟨target, link, ip, owed, calls, lower⟩ := reached.lower.configured ran
  have joined := lower.joined reached.crossed.lower.linked
  exact ⟨target, link, ip, owed, calls, {
    lower, tcp := reached.tcp
    udp := ⟨reached.udp.carrier, reached.udp.aligned, reached.udp.ledger, reached.udp.rooms⟩
    crossed := { lower := joined, ip := joined.upper, tcp := reached.crossed.tcp, udp := reached.crossed.udp
                 upper := reached.crossed.upper }
    synced := reached.synced }⟩

#print axioms PublicReached.configured
#print axioms PublicModel.configured_follows
#print axioms PublicOwedAt.configured
#print axioms PublicLowerReached.configured
#print axioms PublicLowerReached.joined

end StackGlue.Poll
