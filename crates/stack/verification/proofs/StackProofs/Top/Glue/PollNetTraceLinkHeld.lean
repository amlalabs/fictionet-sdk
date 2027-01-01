import LinkLayer.Top.Form.PacketsUp
import StackProofs.Top.Glue.PollLinkSettingsStamped
import LinkLayer.Top.StateReads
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
    {link : p.link.State} {target : U64} {log : List LinkConfigEv} {events : List PollLinkEv}
    (stage : base.linkClock.Stage link target log events) :
    configuredLinkLogRelForMedium base.linkCfg base.mtu base.medium True
      { link with now := target } log events := by
  by_cases already : link.now = target
  · rw [← already]
    exact base.linkRel ▸ base.linkClock.to_rel stage already
  · change ((configuredLinkStagedClockLaws p.link p.ip base.linkCfg base.mtu base.medium True).cast
      base.linkRel.symm).Stage _ _ _ _ at stage
    rw [LinkStagedClockLaws.cast_stage] at stage
    exact (configuredLinkStage_behind stage already).2

/-- The exact stage target is the clock at which its Ethernet history reads. -/
theorem PublicBase.ethernet_stage_latest {p : PublicProfile} (base : PublicBase p)
    {link : p.link.State} {target : U64} {log : List LinkConfigEv} {events : List PollLinkEv}
    (eth : base.medium = .Ethernet) (stage : base.linkClock.Stage link target log events) :
    (linkConfigRfc base.linkCfg).latest log = target.val := by
  have at_ := base.link_log_at stage
  rw [eth] at at_
  exact configuredLinkRel_latest at_

/-- The staged Ethernet view moves only the clock. -/
theorem PublicBase.ethernet_atTarget {p : PublicProfile} (base : PublicBase p)
    (ethernet : base.medium = .Ethernet) (link : p.link.State) (target : U64) :
    base.linkClock.atTarget link target = { link with now := target } := by
  have project {rel rel' : p.link.State → List LinkConfigEv → List PollLinkEv → Prop}
      (same : rel = rel') (laws : LinkStagedClockLaws p.link p.ip rel) :
      (same ▸ laws : LinkStagedClockLaws p.link p.ip rel').atTarget = laws.atTarget := by
    cases same
    rfl
  unfold PublicBase.linkClock
  rw [project]
  rw [ethernet]
  simp only [configuredLinkStagedClockLaws]
  split <;> erw [show (LinkStagedClockLaws.cast _ _).atTarget = _ from project _ _] <;> rfl

/-- Convert the Ethernet record at a returned Link relation into the public invariant. -/
theorem PublicArpRecorded.of_aligned {p : PublicProfile} {s : p.Iface} {m : PublicModel p}
    (rel : m.base.link.Rel₁ (unlimitedStack s.stack).link m.linkLog m.linkEvents)
    (record : m.base.medium = .Ethernet →
      LinkArpRecord m.base.linkCfg (unlimitedStack s.stack).link m.linkLog) :
    PublicArpRecorded p s m := by
  intro eth now time
  rw [m.base.linkRel, eth] at rel
  have current := configuredLinkRel_latest rel
  have exactTime := UScalar.eq_of_val_eq (time.symm.trans current)
  cases exactTime
  exact record eth

/-- Read the record at the very clock of the returned Ethernet relation. -/
theorem PublicArpRecorded.at_link {p : PublicProfile} {s : p.Iface} {m : PublicModel p}
    (record : PublicArpRecorded p s m) {link : p.link.State}
    (ethernet : m.base.medium = .Ethernet)
    (same : link = { (unlimitedStack s.stack).link with now := link.now })
    (held : m.base.link.Rel₁ link m.linkLog m.linkEvents) :
    LinkArpRecord m.base.linkCfg link m.linkLog := by
  have shape := m.base.linkRel
  rw [ethernet] at shape
  exact same.symm ▸ record ethernet _ (configuredLinkRel_latest (shape ▸ held))

/-- A call that keeps the rows and their recorded log keeps the public ARP
record. The native Link clock may lag because the record is read at its own clock. -/
theorem PublicArpRecorded.frame {p : PublicProfile} {before after : p.Iface} {m next : PublicModel p}
    (record : PublicArpRecorded p before m)
    (base : next.base = m.base) (log : next.linkLog = m.linkLog)
    (rows : after.stack.link.neighbours = before.stack.link.neighbours) :
    PublicArpRecorded p after next := by
  intro eth clock last
  rw [base] at eth last ⊢
  rw [log] at last ⊢
  exact (record eth clock last).of_rows (by simpa only [LinkReceiveLimit.limited_neighbours] using rows) rfl

/-- The MTU Link holds for the device is the one the interface was made with. -/
theorem PublicBase.link_mtu {p : PublicProfile} (base : PublicBase p) {link : p.link.State}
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
theorem PublicBase.device_mtus {p : PublicProfile} (base : PublicBase p) {stack : stackOn! p.link p.ip} {target : U64}
    {linkLog : List LinkConfigEv} {linkEvents : List PollLinkEv} {ipLog : List IpNativeRoutedEv} {ipEvents : List IpEv}
    (lower : ColdWildcardLowerAt base.link base.linkClock base.ipCfg [] [] [] publicInitialSix base.ipStart
      (unlimitedStack stack) target linkLog linkEvents ipLog ipEvents) :
    stack.ip.host.config.mtu.val = base.mtu.val ∧ stack.link.device_mtu.val = base.mtu.val := by
  have ip := (congrArg UScalar.val lower.ip.egressMtu.device).trans base.ipMtu
  rw [← LinkReceiveLimit.limited_device_mtu core.num.Usize.MAX]
  rcases lower with staged | aligned
  · exact ⟨ip, base.link_mtu (link := { (unlimitedStack stack).link with now := target })
      (base.linkRel ▸ base.link_log_at staged.link)⟩
  · exact ⟨ip, base.link_mtu aligned.link⟩

/-- The complete lower frame, staged or aligned, gives the same clock-independent Link data. -/
theorem PublicBase.link_log_stands {p : PublicProfile} (base : PublicBase p)
    {ipCfg e4 g4 g6 six ctor} {stack : stackOn! p.link p.ip} {target l h il ih}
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
  · simpa using related.1.addresses_few
  · split at related <;> simpa using related.1.addresses_few

/-- Link is related to its log at a clock between its own and the stack's. -/
theorem PublicReached.link_log_held {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    ∃ now, (state.ifaceState.stack.link.now.val ≤ now.val ∧ now.val ≤ state.ifaceState.stack.last_now.val) ∧
      configuredLinkLogRelForMedium m.base.linkCfg m.base.mtu m.base.medium True
        { (unlimitedStack state.ifaceState.stack).link with now } m.linkLog m.linkEvents := by
  obtain ⟨target, staged⟩ := reached.lower.lower.staged reached.lower.ready.any_limit reached.lower.maxTime
  have early := staged.targetTime
  rw [(callNow_eq_of_le_max_instant_ms reached.lower.maxTime).2] at early
  have clock := m.base.linkClock.clock_le staged.link
  exact ⟨target, ⟨by simpa only [LinkReceiveLimit.limited_now] using clock, early⟩, m.base.link_log_at staged.link⟩

theorem PublicReached.link_device_mtu {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) : state.ifaceState.stack.link.device_mtu = m.base.mtu :=
  UScalar.eq_of_val_eq (m.base.device_mtus reached.lower.lower).2

/-- On Ethernet the fields of Link read a state its rules reach over the whole log. -/
theorem PublicReached.link_reads {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (ethernet : state.ifaceState.stack.link.medium = .Ethernet) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs ∧
      ∃ now, EthernetReads { state.ifaceState.stack.link with now } cs := by
  obtain ⟨now, -, held⟩ := reached.link_log_held
  rw [reached.lower.medium.symm.trans ethernet] at held
  by_cases six : 1280 ≤ m.base.mtu.val <;> simp only [configuredLinkLogRelForMedium, six, ↓reduceIte] at held
  · obtain ⟨cs, runs, reads⟩ := LinkConfigRel.reads held.1
    exact ⟨cs, runs, now, reads.of_limited⟩
  · obtain ⟨cs, runs, reads, -⟩ := DisabledV6EthConfigRel.reads held.1
    exact ⟨cs, runs, now, reads.of_limited⟩

#print axioms PublicReached.link_log_held
#print axioms PublicBase.device_mtus
#print axioms PublicReached.link_device_mtu
#print axioms PublicReached.link_reads

end StackGlue.Poll
