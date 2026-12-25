import LinkLayer.Top.Form.DeviceMtu
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower
import StackProofs.Top.Glue.PollWakeLinkBehind

/-! # The Link log of a reached state is one a link holds

After a settings call the stack's Link is behind the clock its log has come to. Moving that clock gives a link that
stands at the log, no later than the stack's clock. -/

open Aeneas Aeneas.Std Result fictionet_stack LinkLayerForm IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- Read a staged Link at the target clock without changing its stored settings. -/
theorem PublicBase.link_log_at {p : PublicProfile} (base : PublicBase p)
    {link : StackDriven.LinkState} {target : U64} {log : List LinkConfigEv} {events : List PollLinkEv}
    (stage : base.linkClock.Stage link target log events) :
    configuredLinkLogRelForMedium base.linkCfg base.mtu base.medium True
      { link with now := target } log events := by
  by_cases already : link.now = target
  · rw [← already]
    exact base.linkRel ▸ base.linkClock.to_rel stage already
  · change ((configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium True).cast
      base.linkRel.symm).Stage _ _ _ _ at stage
    rw [LinkStagedClockLaws.cast_stage] at stage
    exact (configuredLinkStage_behind stage already).2

/-- The MTU Link holds for the device is the one the interface was made with. -/
theorem PublicBase.link_mtu {p : PublicProfile} (base : PublicBase p) {link : StackDriven.LinkState}
    {log : List LinkConfigEv} {events : List PollLinkEv} (held : base.link.Rel₁ link log events) :
    link.device_mtu.val = base.mtu.val := by
  refine Eq.trans ?_ base.linkMtu
  rw [base.linkRel] at held
  generalize base.medium = medium at held
  unfold configuredLinkLogRelForMedium at held
  split at held
  · exact held.1.device_mtu
  · split at held <;> exact held.1.device_mtu

/-- IP and Link hold the MTU of the interface, whether or not Link's clock is behind. -/
theorem PublicBase.device_mtus {p : PublicProfile} (base : PublicBase p) {stack : Stack p.R p.MB} {target : U64}
    {linkLog : List LinkConfigEv} {linkEvents : List PollLinkEv} {ipLog : List IpNativeRoutedEv} {ipEvents : List IpEv}
    (lower : ColdWildcardLowerAt base.link base.linkClock base.ipCfg [] [] [] publicInitialSix base.ipStart
      stack target linkLog linkEvents ipLog ipEvents) :
    stack.ip.host.config.mtu.val = base.mtu.val ∧ stack.link.device_mtu.val = base.mtu.val := by
  have ip := (congrArg UScalar.val lower.ip.egressMtu.device).trans base.ipMtu
  rcases lower with staged | aligned
  · exact ⟨ip, base.link_mtu (link := { stack.link with now := target }) (base.linkRel ▸ base.link_log_at staged.link)⟩
  · exact ⟨ip, base.link_mtu aligned.link⟩

/-- The complete lower frame, staged or aligned, gives the same clock-independent Link data. -/
theorem PublicBase.link_log_stands {p : PublicProfile} (base : PublicBase p)
    {ipCfg e4 g4 g6 six ctor} {stack : Stack p.R p.MB} {target l h il ih}
    (lower : ColdWildcardLowerAt base.link base.linkClock ipCfg e4 g4 g6 six ctor stack target l h il ih) :
    ∃ now, configuredLinkLogRelForMedium base.linkCfg base.mtu base.medium True { stack.link with now } l h := by
  rcases lower with staged | aligned
  · exact ⟨target, base.link_log_at staged.link⟩
  · exact ⟨stack.link.now, base.linkRel ▸ aligned.link⟩

/-- A reached Link has no more than four IPv4 addresses, on either medium. -/
theorem PublicLowerReached.link_addresses_few {p : PublicProfile} {s : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p s m) : s.stack.link.addresses_len.val ≤ 4 := by
  obtain ⟨_, related⟩ := m.base.link_log_stands at_.lower
  generalize m.base.medium = medium at related
  unfold configuredLinkLogRelForMedium at related
  split at related
  · exact related.1.addresses_few
  · split at related <;> exact related.1.addresses_few

theorem PublicReached.link_log_held {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    ∃ now, now.val ≤ state.ifaceState.stack.last_now.val ∧
      configuredLinkLogRelForMedium m.base.linkCfg m.base.mtu m.base.medium True
        { (unlimitedStack state.ifaceState.stack).link with now } m.linkLog m.linkEvents := by
  obtain ⟨linkDue, linkClock, ipClock⟩ := reached.lower.ready
  obtain ⟨target, staged⟩ := reached.lower.lower.staged ⟨linkDue, linkClock, ipClock⟩ reached.lower.maxTime
  have early := staged.targetTime
  rw [(callNow_eq_of_le_max_instant_ms reached.lower.maxTime).2] at early
  exact ⟨target, early, m.base.link_log_at staged.link⟩

theorem PublicReached.link_device_mtu {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) : state.ifaceState.stack.link.device_mtu = m.base.mtu :=
  UScalar.eq_of_val_eq (m.base.device_mtus reached.lower.lower).2

#print axioms PublicReached.link_log_held
#print axioms PublicBase.device_mtus

end StackGlue.Poll
