import IpLayer.Top.Runs.Addresses
import LinkLayer.Top.Form.DeviceMtu
import LinkLayer.Top.HeldKept
import StackProofs.Top.Glue.PollLinkUncalled
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower

/-! # A step that sets nothing keeps what the layers were given

Link's addresses change by a setting, and a setting among Link's own events is a call from IP. IP makes none
(`link_uncalled`). IP's change by a commit. So a step that logs Link's own events, and no commit, leaves both
(`AppliedHeld.quiet`). The logs give Link's IPv4 addresses in no order; that the list itself stays is read off the calls
(`held4_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip.Host IpLayerTop LinkLayerForm Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Ip

variable {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List U32}
  {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop} {ip ip' : StackDriven.IpState im}
  {l more : List IpNativeRoutedEv} {h h' : List IpEv}

private theorem ip_given {c e4 e6 r4 r6 st} (at_ : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 ip l h st) :
    liveAddrs4 ip = st.addrs4 ∧ ip.host.config.gateway4 = st.gateway4 :=
  ⟨at_.inv.live.1.trans at_.addrs4Eq.symm,
    (congrArg (·.gateway4) at_.inv.cfgEq).trans (congrArg (·.gateway4) at_.cfgBase)⟩

private theorem ip_configured6 {c e4 e6 r4 r6 st}
    (at_ : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 ip l h st) :
    (ip.host.six.addresses.val.take ip.host.six.len.val).map IpLayerSend.cidr6Of =
      st.q.six.configured.map (·.cidr) := by
  rw [at_.inv.six.configured, configuredOf_cidrs]

/-- Without a commit, IP keeps its IPv4 addresses, configured IPv6 CIDRs and gateways. -/
theorem IpNativeUnifiedRel.given_settings_kept (before : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h)
    (after : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip' (l ++ more) h')
    (none_ : ∀ change, .evolved (.commit change) ∉ more) :
    liveAddrs4 ip' = liveAddrs4 ip ∧
      (ip'.host.six.addresses.val.take ip'.host.six.len.val).map IpLayerSend.cidr6Of =
        (ip.host.six.addresses.val.take ip.host.six.len.val).map IpLayerSend.cidr6Of ∧
      givenGateways ip' = givenGateways ip := by
  obtain ⟨_, _, _, _, _, _, first⟩ := before
  obtain ⟨_, _, _, _, _, _, last⟩ := after
  have ⟨addrs4, addrs6, gateways⟩ := ipNativeRoutedRuns_unconfigured_settings first.runsInit last.runsInit none_
  exact ⟨(ip_given last).1.trans (addrs4.trans (ip_given first).1.symm),
    (ip_configured6 last).trans (addrs6.trans (ip_configured6 first).symm),
    Prod.ext ((ip_given last).2.trans ((congrArg Prod.fst gateways).trans (ip_given first).2.symm))
      (routerOf_inj (last.inv.six.gateway.symm.trans ((congrArg Prod.snd gateways).trans first.inv.six.gateway)))⟩

/-- IP keeps its IPv4 addresses and its gateway while no configuration is logged. -/
theorem IpNativeUnifiedRel.given_kept (before : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h)
    (after : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip' (l ++ more) h')
    (none_ : ∀ change, .evolved (.commit change) ∉ more) :
    liveAddrs4 ip' = liveAddrs4 ip ∧ givenGateways ip' = givenGateways ip := by
  obtain ⟨four, _, gateways⟩ := before.given_settings_kept after none_
  exact ⟨four, gateways⟩

end Ip

section Link

variable {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : fictionet_layer_link.Medium}
  {s s' : lm.State} {l more : List LinkConfigEv} {h h' : List PollLinkEv}

/-- Link keeps its addresses and its device's MTU while no setting is logged. -/
private theorem link_given_kept (before : configuredLinkLogRelForMedium cfg mtu medium True s l h)
    (after : configuredLinkLogRelForMedium cfg mtu medium True s' (l ++ more) h') (plain : ∀ e ∈ more, ¬ e.IsSetting) :
    SameGiven s s' ∧ s'.device_mtu = s.device_mtu := by
  have same {a b : U32} {n : Nat} (first : a.val = n) (last : b.val = n) : b = a :=
    UScalar.eq_of_val_eq (last.trans first.symm)
  cases medium with
  | Ip => exact ⟨before.1.same_given after.1 plain, same before.1.device_mtu after.1.device_mtu⟩
  | Ethernet =>
    unfold configuredLinkLogRelForMedium at before after
    by_cases six : 1280 ≤ mtu.val <;> simp only [six, ↓reduceIte] at before after
    · exact ⟨(LinkClockRel.of_linkConfigRel before.1).same_given (.of_linkConfigRel after.1) plain,
        same before.1.device_mtu after.1.device_mtu⟩
    · exact ⟨(DisabledV6EthClockRel.of_configRel before.1).same_given (.of_configRel after.1) plain,
        same before.1.device_mtu after.1.device_mtu⟩

end Link

/-- **A step that sets nothing** and shows the same keeps the addressing last applied in the layers. -/
theorem AppliedHeld.quiet {p : PublicProfile} {before after : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p before m) {target : U64} {le : List LinkConfigEv} {lhe : List PollLinkEv}
    {ie : List IpNativeRoutedEv} {ihe : List IpEv}
    (lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      (unlimitedStack after.stack) target (m.linkLog ++ le) (m.linkEvents ++ lhe) (m.ipLog ++ ie) (m.ipEvents ++ ihe))
    (addrs4 : LinkAddress4.held4 after.stack.link = LinkAddress4.held4 before.stack.link)
    (normal : ∀ e ∈ le, LinkEvNormal e) (linked : LinkedRecords lhe ihe) (quiet : ∀ e ∈ ie, IpEvSetsNothing e)
    (context : after.cx = before.cx := by rfl) (changed : after.changed = before.changed := by rfl) :
    AppliedHeld after m.applied := by
  obtain ⟨_, first⟩ := m.base.link_log_stands at_.lower
  obtain ⟨_, last⟩ := m.base.link_log_stands lower
  have plain := linkConfigKept_logs_no_setting (m.base.linkRfc ▸ at_.lower.kept.1) (m.base.linkRfc ▸ lower.kept.1)
    normal (link_uncalled linked)
  have ⟨given, mtu⟩ := link_given_kept first last plain
  have broadcasts := given.broadcasts
  have addrs6 := given.addrs6
  simp only [givenBroadcasts, givenOwn, LinkReceiveLimit.limited_ipv4_broadcasts, LinkReceiveLimit.limited_broadcasts_len,
    LinkReceiveLimit.limited_device_mtu, LinkLayerTop.limited_nd] at broadcasts addrs6 mtu
  have ⟨ip4, ip6, gateways⟩ := at_.lower.ip.given_settings_kept lower.ip fun _ here => (quiet _ here).2 _ rfl
  exact at_.held.of_same addrs4 broadcasts addrs6 mtu ip4 gateways (by rw [context]) changed ip6

#print axioms IpNativeUnifiedRel.given_kept
#print axioms PublicLowerReached.link_addresses_few
#print axioms AppliedHeld.quiet

end StackGlue.Poll
