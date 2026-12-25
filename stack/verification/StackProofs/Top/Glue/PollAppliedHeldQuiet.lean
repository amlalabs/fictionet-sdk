import IpLayer.Top.Runs.Addresses
import LinkLayer.Top.Form.DeviceMtu
import LinkLayer.Top.HeldKept
import StackProofs.Top.Glue.PollLinkUncalled
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower
import StackProofs.Top.Glue.PollWakeLinkBehind

/-! # A step that sets nothing keeps what the layers were given

Link's addresses change by a setting, and a setting among Link's own events is a call from IP. IP makes none
(`link_uncalled`). IP's change by a commit. So a step that logs Link's own events, and no commit, leaves both
(`AppliedHeld.quiet`). The logs give Link's IPv4 addresses in no order; that the list itself stays is read off the calls
(`held4_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop LinkLayerForm Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section Ip

variable {R MB : Usize} {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List U32}
  {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop} {ip ip' : StackDriven.IpState R MB}
  {l more : List IpNativeRoutedEv} {h h' : List IpEv}

private theorem ip_given {c e4 e6 r4 r6 st} (at_ : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 ip l h st) :
    liveAddrs4 ip = st.addrs4 ∧ liveGateway4 ip = st.gateway4 :=
  ⟨at_.inv.toRoutedInv.live.1.trans at_.addrs4Eq.symm,
    (congrArg (·.gateway4) at_.inv.toRoutedInv.cfgEq).trans (congrArg (·.gateway4) at_.cfgBase)⟩

/-- IP keeps its IPv4 addresses and its gateway while no configuration is logged. -/
theorem IpNativeUnifiedRel.given_kept (before : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h)
    (after : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip' (l ++ more) h')
    (none_ : ∀ change, .evolved (.commit change) ∉ more) :
    liveAddrs4 ip' = liveAddrs4 ip ∧ liveGateway4 ip' = liveGateway4 ip := by
  obtain ⟨_, _, _, _, _, _, first⟩ := before
  obtain ⟨_, _, _, _, _, _, last⟩ := after
  have ⟨addrs4, gateway4⟩ := ipNativeRoutedRuns_unconfigured first.runsInit last.runsInit none_
  exact ⟨(ip_given last).1.trans (addrs4.trans (ip_given first).1.symm),
    (ip_given last).2.trans (gateway4.trans (ip_given first).2.symm)⟩

end Ip

section Link

variable {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : fictionet_layer_link.Medium}
  {s s' : StackDriven.LinkState} {l more : List LinkConfigEv} {h h' : List PollLinkEv}

/-- Link keeps its addresses and its device's MTU while no setting is logged. -/
private theorem link_given_kept (before : configuredLinkRelForMedium cfg mtu medium s l h)
    (after : configuredLinkRelForMedium cfg mtu medium s' (l ++ more) h') (plain : ∀ e ∈ more, ¬ e.IsSetting) :
    SameGiven s s' ∧ s'.device_mtu = s.device_mtu := by
  have same {a b : U32} {n : Nat} (first : a.val = n) (last : b.val = n) : b = a :=
    UScalar.eq_of_val_eq (last.trans first.symm)
  cases medium with
  | Ip => exact ⟨before.1.same_given after.1 plain, same before.1.device_mtu after.1.device_mtu⟩
  | Ethernet =>
    unfold configuredLinkRelForMedium at before after
    by_cases six : 1280 ≤ mtu.val <;> simp only [six, ↓reduceIte] at before after
    · exact ⟨(LinkClockRel.of_linkConfigRel before.1).same_given (.of_linkConfigRel after.1) plain,
        same before.1.device_mtu after.1.device_mtu⟩
    · exact ⟨(DisabledV6EthClockRel.of_configRel before.1).same_given (.of_configRel after.1) plain,
        same before.1.device_mtu after.1.device_mtu⟩

private theorem link_few (rel : configuredLinkRelForMedium cfg mtu medium s l h) : s.addresses_len.val ≤ 4 := by
  cases medium with
  | Ip => exact rel.1.addresses_few
  | Ethernet =>
    unfold configuredLinkRelForMedium at rel
    by_cases six : 1280 ≤ mtu.val <;> simp only [six, ↓reduceIte] at rel <;> exact rel.1.addresses_few

variable {p : PublicProfile}

/-- Link stands at its log, at a clock of its own. -/
private theorem link_stands {b : PublicBase p} {ipCfg e4 g4 g6 six ctor} {stack : Stack p.R p.MB} {target il ih}
    (lower : ColdWildcardLowerAt b.link b.linkClock ipCfg e4 g4 g6 six ctor stack target l h il ih) :
    ∃ now, configuredLinkRelForMedium b.linkCfg b.mtu b.medium { stack.link with now } l h := by
  rcases lower with staged | aligned
  · have stage := staged.link
    rw [b.linkClock_stage] at stage
    by_cases there : stack.link.now = target
    · exact ⟨stack.link.now, (configuredLinkStagedClockLaws p.R p.MB _ _ _).to_rel stage there⟩
    · exact ⟨target, (configuredLinkStage_behind stage there).2⟩
  · exact ⟨stack.link.now, b.linkRel ▸ aligned.link⟩

end Link

/-- Link holds four IPv4 addresses or fewer. -/
theorem PublicLowerReached.link_addresses_few {p : PublicProfile} {s : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p s m) : s.stack.link.addresses_len.val ≤ 4 :=
  have ⟨_, stands⟩ := link_stands at_.lower
  have few := link_few stands
  few

/-- **A step that sets nothing** and shows the same keeps the addressing last applied in the layers. -/
theorem AppliedHeld.quiet {p : PublicProfile} {before after : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p before m) {target : U64} {le : List LinkConfigEv} {lhe : List PollLinkEv}
    {ie : List IpNativeRoutedEv} {ihe : List IpEv}
    (lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      (unlimitedStack after.stack) target (m.linkLog ++ le) (m.linkEvents ++ lhe) (m.ipLog ++ ie) (m.ipEvents ++ ihe))
    (addrs4 : LinkAddress4.held4 after.stack.link = LinkAddress4.held4 before.stack.link)
    (normal : ∀ e ∈ le, LinkEvNormal e) (linked : LinkedRecords lhe ihe) (quiet : ∀ e ∈ ie, IpEvQuiet e)
    (context : after.cx = before.cx := by rfl) (changed : after.changed = before.changed := by rfl) :
    AppliedHeld after m.applied := by
  obtain ⟨_, first⟩ := link_stands at_.lower
  obtain ⟨_, last⟩ := link_stands lower
  have plain := linkConfigKept_logs_no_setting (m.base.linkRfc ▸ at_.lower.kept.1) (m.base.linkRfc ▸ lower.kept.1)
    normal (link_uncalled linked)
  have ⟨given, mtu⟩ := link_given_kept first last plain
  have ⟨ip4, gateway4⟩ := at_.lower.ip.given_kept lower.ip fun _ here => (quiet _ here).2 _ rfl
  exact at_.held.of_same addrs4 given.broadcasts given.addrs6 mtu ip4 gateway4 (by rw [context]) changed

#print axioms IpNativeUnifiedRel.given_kept
#print axioms PublicLowerReached.link_addresses_few
#print axioms AppliedHeld.quiet

end StackGlue.Poll
