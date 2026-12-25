import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower
import StackProofs.Top.Glue.PollConfigureLinkEvents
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
      List.append_nil, UdpBootstrapsKept.refl]

/-- Link and IP after the run, with the routes asked for in force when it was accepted. -/
theorem PublicLowerReached.configured {before next : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p before m) {requested : iface.Addressing} {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before next requested deferred accepted) :
    ∃ target link ip owed, IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.stack.last_now, before.stack.ip, next.stack.ip⟩]
        m.owed.ip owed.ip ∧ PublicLowerReached p next
      (m.configured (if accepted then requested else m.applied) target link ip owed) := by
  have fields := ran.reached_fields at_.ready
    ⟨at_.maxTime, at_.timeRead, at_.ready.linkDue⟩ at_.installed
  have sources : StackUdpSourcesValid next.stack :=
    (IpNativeUnifiedRel.stack_configure_sources (before := before.stack) at_.lower.ip at_.sourcesValid ran.native).1
  have rest : ∀ target link ip,
      ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack next.stack) target (m.linkLog ++ link) m.linkEvents (m.ipLog ++ ip) m.ipEvents →
      ∃ target link ip owed, IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.stack.last_now, before.stack.ip, next.stack.ip⟩]
          m.owed.ip owed.ip ∧
        PublicLowerReached p next (m.configured (if accepted then requested else m.applied) target link ip owed) := by
    intro target link ip lower
    exact ⟨target, link, ip, ⟨next.stack.ip⟩, by rw [at_.owed.layer]; exact .one (.configure ran.native), {
      lower, marked := stack_configure_preserves_config_gen_marked at_.marked ran.native, ready := fields.ready
      sources := sources
      anyIpCopied := stack_configure_any_ip at_.anyIpCopied ran.native
      sizesCopied := stack_configure_sizes at_.sizesCopied ran.native
        (m.base.device_mtus lower).1 (m.base.device_mtus lower).2
      medium := fields.lower.1.trans at_.medium
      deviceMtu := fields.deviceMtu.trans at_.deviceMtu
      maxTime := by rw [fields.clock]; exact at_.maxTime
      timeRead := by rw [fields.ifaceTime, fields.clock]; exact at_.timeRead
      installed := fields.installed
      owed := ⟨rfl⟩ }⟩
  cases accepted with
  | false =>
    have same := (stack_configure_native_refused ran.native).1
    refine rest m.linkTarget [] [] ?_
    rw [same]; simpa using at_.lower
  | true =>
    have unbounded := (stack_configure_unbounded ran.native).1
    have ready : LowerStackReady (unlimitedStack before.stack) :=
      ⟨at_.ready.linkDue, at_.ready.linkClock, at_.ready.ipClock⟩
    obtain ⟨target, staged⟩ := at_.lower.staged ready at_.maxTime
    obtain ⟨_, _, ipKept, _, clock⟩ := stack_configure_factor unbounded
    have whole := callNow_eq_of_le_max_instant_ms at_.maxTime
    have targetLe : target.val ≤ before.stack.last_now.val := by
      have le := staged.targetTime
      rwa [whole.2] at le
    obtain ⟨stages⟩ := Stack_configure_native_stages ran.native
    obtain ⟨_, _, made⟩ := stages.linkCalls
    obtain ⟨_, _, course, _, _⟩ := stages.linkCourse made
    obtain ⟨link, stage, _⟩ := link_configured (before := unlimitedStack before.stack)
      (out := unlimitedStack next.stack) staged.link at_.medium targetLe whole.1 course.unbounded.1
    obtain ⟨_, _, _, _, _, _, atSt⟩ := staged.ip
    have ip := (atSt.commit_step unbounded).1
    have commitEq : commitOf (unlimitedStack before.stack) (unboundedStack next.stack) =
        commitOf before.stack next.stack := rfl
    rw [commitEq] at ip
    refine rest (linkCallClock before.stack) link [.evolved (.commit (commitOf before.stack next.stack))]
      (.inl ⟨stage, ?_, ⟨_, _, _, _, _, _, ip⟩, ?_⟩)
    · change (linkCallClock before.stack).val ≤ (Machines.callNow (unboundedStack next.stack).last_now).val
      rw [clock]
      change (linkCallClock before.stack).val ≤ (Machines.callNow before.stack.last_now).val
      rw [whole.2]
      exact linkCallClock_le at_.ready.linkClock
    · change (unboundedStack next.stack).ip.host.now.val ≤ Machines.callTime (unboundedStack next.stack).last_now
      rw [ipKept.2.2.2.2.1, clock]
      exact staged.clock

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
      IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.ifaceState.stack.last_now, before.ifaceState.stack.ip, next.stack.ip⟩]
        m.owed.ip owed.ip ∧ PublicReached p (before.withIface next)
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
#print axioms PublicLowerReached.configured
#print axioms PublicLowerReached.joined

end StackGlue.Poll
