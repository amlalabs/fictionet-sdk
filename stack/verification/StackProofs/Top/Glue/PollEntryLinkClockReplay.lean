import StackProofs.Top.Glue.PollConfigureLinkClockRel
import StackProofs.Top.Glue.PollEntryCombinedRoutesReplay
import StackProofs.Top.Glue.PollEntryLinkClockSpec

/-! # Two-clock Link configuration replay and native recovery into `CombinedRoutesRel` (Lane 16b)

Builds on `PollEntryLinkClockSpec` (Lane 16a) and `PollEntryCombinedRoutesReplay` (Lane 14) to:
1. Replay all four `Stack.configure` Link loops and the full 5-stage Link half under
   `LinkClockRel`, removing `self.last_now = self.link.now` equality in favor of the
   monotonic bound `addrs6Len = 0#usize ∨ self.link.now.val ≤ self.last_now.val` (zero
   dummy Link clock advancement; native `out.link.now = self.link.now` untouched).
2. Lift the joint `LinkClockRel` + `IpConfigRel` relation (`CombinedClockRoutesRel`)
   across `Stack.configure` (`true` and `false` branches) and `openPollAddressedConfigApi`
   while keeping `CombinedIpScope6Guard` as an independent existing guard.
3. Lift next native recovery receipts (`Link.advance`, `linkTakes.pull` including
   tentative IPv6 install forced recovery, `linkTakes.arrive`, and `linkLayer.prepare`)
   back into original `CombinedRoutesRel` / `LinkConfigRel` / `StateInv`, using
   `facade.MAX_INSTANT_MS` (`callNow_eq_of_le_max_instant_ms`) on bounded poll clocks.

Scope note: `LinkConfigRel` / `LinkClockRel` target IPv6-capable Ethernet (`TopRel` / `StateInv`);
`request6_bareIp_ignores_now` and `request6_disabledV6_ignores_now` document that `BareIp` and
`DisabledV6Eth` never depend on `now`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls Machines.Storage

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

section CombinedClockModel

variable {R MB : Usize}

/-- Joint guard replacing Link clock equality with monotonic `link.now ≤ last_now`,
keeping `CombinedIpScope6Guard` as an independent existing guard. -/
def CombinedClockRoutesGuard (self : Stack R MB) (addrs6Len : Usize) (routing : fictionet_layer_ip.given.Routing) : Prop :=
  CombinedLinkMonotonicGuard self addrs6Len ∧ CombinedIpScope6Guard self routing

/-- Joint two-clock evolving Link + IP configuration relation on the same stack. -/
structure CombinedClockRoutesRel
    (c₀ : _root_.Link.Calls.Config) (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (link : StackDriven.LinkState) (targetClock : U64) (ip : StackDriven.IpState R MB)
    (g₁ : List LinkConfigEv) (h₁ : LinkCrossed) (g₂ : List IpConfigEv) (h₂ : List IpControlEv) : Prop where
  linkRel : LinkClockRel c₀ link targetClock g₁ h₁
  ipRel : IpConfigRel hosts ctor ip g₂ h₂

theorem CombinedClockRoutesRel.of_combinedRoutesRel
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : CombinedRoutesRel c₀ hosts ctor link ip g₁ h₁ g₂ h₂) :
    CombinedClockRoutesRel c₀ hosts ctor link link.now ip g₁ h₁ g₂ h₂ :=
  ⟨LinkClockRel.of_linkConfigRel rel.linkRel, rel.ipRel⟩

theorem CombinedClockRoutesRel.to_combinedRoutesRel
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {link : StackDriven.LinkState} {targetClock : U64} {ip : StackDriven.IpState R MB}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : CombinedClockRoutesRel c₀ hosts ctor link targetClock ip g₁ h₁ g₂ h₂)
    (heq : link.now = targetClock) :
    CombinedRoutesRel c₀ hosts ctor link ip g₁ h₁ g₂ h₂ :=
  ⟨rel.linkRel.to_linkConfigRel heq, rel.ipRel⟩

theorem CombinedClockRoutesRel.pending_reports_agree
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {link : StackDriven.LinkState} {targetClock : U64} {ip : StackDriven.IpState R MB}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : CombinedClockRoutesRel c₀ hosts ctor link targetClock ip g₁ h₁ g₂ h₂) :
    (∃ cs, LinkClockRelBody c₀ link targetClock g₁ h₁ cs ∧
      cs.state.nd.owedUp = (linkPendingReports link).map readOwedUp) ∧
    (∃ liveOwed, Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp liveOwed) := by
  obtain ⟨cs, bodyL⟩ := rel.linkRel
  obtain ⟨_, liveOwed, bodyI⟩ := rel.ipRel
  exact ⟨⟨cs, bodyL, LinkClockRel.pending_reports_eq bodyL⟩, ⟨liveOwed, bodyI.live_owed⟩⟩

/-- Joint single-run `Stack.configure ... = ok (true, out)` theorem under
`CombinedClockRoutesGuard` (removing Link clock equality while keeping
`CombinedIpScope6Guard` separate). -/
theorem stack_configure_preserves_combinedClockRoutesRel
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hGuard : CombinedClockRoutesGuard self addrs6Len routing)
    (rel : CombinedRoutesRel c₀ hosts ctor self.link self.ip g₁ h₁ g₂ h₂) :
    let targetClock : U64 := if addrs6Len = 0#usize then self.link.now else self.last_now
    ∃ es₁ es₂,
      CombinedClockRoutesRel c₀ hosts ctor out.link targetClock out.ip (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      LinkConfigStable self.link out.link ∧ IpConfigStable self.ip out.ip ∧
      out.turn = self.turn ∧ out.last_now = self.last_now ∧
      CombinedEffectiveRoutes self.ip out.ip routing ∧
      (addrs6Len = 0#usize → CombinedRoutesRel c₀ hosts ctor out.link out.ip (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂) ∧
      (∃ cs', LinkClockRelBody c₀ out.link targetClock (g₁ ++ es₁) h₁ cs' ∧
        cs'.state.nd.owedUp = (linkPendingReports out.link).map readOwedUp) ∧
      (∃ liveOwed', Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp liveOwed') := by
  intro targetClock
  obtain ⟨-, hLinkStable, hIpStable, hTurn, hLastNow⟩ := stack_configure_factor hcfg
  obtain ⟨es₁, hLinkRel', -, -, hLinkRec0⟩ :=
    stack_configure_link_preserves_linkClockRel hcfg hGuard.1 rel.linkRel
  obtain ⟨es₂, hIpRel', -, hGw4, hR4, hR6, hV6, hGw6⟩ :=
    stack_configure_ip_preserves_ipConfigRel hcfg rel.ipRel
  have hComb : CombinedClockRoutesRel c₀ hosts ctor out.link targetClock out.ip (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ :=
    ⟨hLinkRel', hIpRel'⟩
  obtain ⟨hLinkRep, hIpRep⟩ := hComb.pending_reports_agree
  exact ⟨es₁, es₂, hComb, hLinkStable, hIpStable, hTurn, hLastNow,
    ⟨hGw4, hR4, hR6, hV6, hGw6⟩, fun hz => ⟨hLinkRec0 hz, hIpRel'⟩, hLinkRep, hIpRep⟩

end CombinedClockModel

section RecoveryReceipts

variable {R MB : Usize}
  {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {link : StackDriven.LinkState} {targetClock pollNow : U64} {ip : StackDriven.IpState R MB}
  {g₁ : List LinkConfigEv} {h₁ : LinkCrossed} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}

/-- Idle/no-frame `Link.advance` recovers original `CombinedRoutesRel`. -/
theorem combinedClockRoutesRel_recover_by_advance
    (rel : CombinedClockRoutesRel c₀ hosts ctor link targetClock ip g₁ h₁ g₂ h₂)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ (link' : StackDriven.LinkState) (es : List _root_.Link.Calls.Ev),
      Link.advance StackEffect.Tx.linkMem link pollNow = ok link' ∧
      link'.now = Machines.callNow pollNow ∧
      CombinedRoutesRel c₀ hosts ctor link' ip (g₁ ++ es.map LinkConfigEv.normal) h₁ g₂ h₂ := by
  obtain ⟨link', es, hadv, hnow, -, hrel'⟩ := rel.linkRel.recover_by_advance hreach
  exact ⟨link', es, hadv, hnow, ⟨hrel', rel.ipRel⟩⟩

/-- Next native `linkTakes.pull`: slow path recovers original `CombinedRoutesRel`
(lowering `pullsLeft`); fast path returns `(.Nothing, link)` keeping `CombinedClockRoutesRel`. -/
theorem combinedClockRoutesRel_pull_step
    (rel : CombinedClockRoutesRel c₀ hosts ctor link targetClock ip g₁ h₁ g₂ h₂)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ p link' es, StackDriven.Prepare.linkTakes.pull link pollNow = ok (p, link') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      ((link.owed_up_len = 0#usize ∧ pollNow < link.due ∧ pollNow < link.arp_due ∧
          p = .Nothing ∧ link' = link ∧ es = [] ∧
          CombinedClockRoutesRel c₀ hosts ctor link targetClock ip g₁ h₁ g₂ h₂) ∨
       (¬ (link.owed_up_len = 0#usize ∧ pollNow < link.due ∧ pollNow < link.arp_due) ∧
          CombinedRoutesRel c₀ hosts ctor link' ip (g₁ ++ es) (h₁ ++ Machines.Calls.pulled p) g₂ h₂ ∧
          (∀ x, p = .Up x → pullsLeft pollNow link' < pullsLeft pollNow link))) := by
  obtain ⟨p, link', es, hpull, hcases, hbr⟩ := rel.linkRel.pull_step hreach
  refine ⟨p, link', es, hpull, hcases, ?_⟩
  rcases hbr with ⟨h1, h2, h3, h4, h5, h6, hrel'⟩ | ⟨hns, hrel', hrank⟩
  · exact Or.inl ⟨h1, h2, h3, h4, h5, h6, ⟨hrel', rel.ipRel⟩⟩
  · exact Or.inr ⟨hns, ⟨hrel', rel.ipRel⟩, hrank⟩

/-- Valid fitting Ethernet unicast IPv6 install forces immediate recovery into
original `CombinedRoutesRel` on the very first `linkTakes.pull` at `pollNow ≥ reqNow`. -/
theorem combinedClockRoutesRel_tentative_install_recovers_on_first_pull
    {link' : StackDriven.LinkState} {reqNow : U64} {addr : U128}
    (rel : CombinedClockRoutesRel c₀ hosts ctor link targetClock ip g₁ h₁ g₂ h₂)
    (hle : targetClock.val ≤ reqNow.val) (hltMax : reqNow.val < U64.max)
    (hpoll : reqNow.val ≤ pollNow.val)
    (hNz : addr ≠ 0#u128) (hLb : addr ≠ 1#u128) (hMc : addr.val / 2 ^ 120 ≠ 0xff)
    (hFit : (∃ i < link.nd.own_len.val, (link.nd.own.val[i]?).map nd.Own.address = some addr) ∨
      link.nd.own_len.val < 4)
    (hreq : discovery.Link.request StackEffect.Tx.linkMem link reqNow (.Install addr false none none) = ok link') :
    link'.due.val ≤ reqNow.val ∧
    ∃ es_req p link'' es_pull,
      StackDriven.Prepare.linkTakes.pull link' pollNow = ok (p, link'') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      CombinedRoutesRel c₀ hosts ctor link'' ip (g₁ ++ es_req ++ es_pull)
        (h₁ ++ Machines.Calls.pulled p) g₂ h₂ := by
  obtain ⟨hdue, es_req, p, link'', es_pull, hpull, hcases, hrel''⟩ :=
    rel.linkRel.tentative_install_forces_pull_recovery hle hltMax hpoll hNz hLb hMc hFit hreq
  exact ⟨hdue, es_req, p, link'', es_pull, hpull, hcases, ⟨hrel'', rel.ipRel⟩⟩

/-- Next native Ethernet frame arrival recovers original `CombinedRoutesRel`. -/
theorem combinedClockRoutesRel_arrive_recovers
    (rel : CombinedClockRoutesRel c₀ hosts ctor link targetClock ip g₁ h₁ g₂ h₂)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (fits : below.bytes.length ≤ link.receive_limit.val) :
    ∃ (a : _) (link' : _) (es : List _root_.Link.Calls.Ev),
      StackDriven.Prepare.linkTakes.arrive link pollNow below = ok (a, link') ∧
      (a = .Done ∨ ∃ x, a = .Up x) ∧
      (CombinedRoutesRel c₀ hosts ctor link' ip (g₁ ++ es.map LinkConfigEv.normal)
          (h₁ ++ .below below :: Machines.Calls.answer a) g₂ h₂ ∨
       (a = .Done ∧
          (Machines.Calls.OwesPrepare StackDriven.Prepare.linkTakes link pollNow ∨
            Machines.Calls.HeldBack StackDriven.Prepare.linkTakes link pollNow) ∧
          CombinedRoutesRel c₀ hosts ctor link' ip (g₁ ++ es.map LinkConfigEv.normal)
            (h₁ ++ [.offered below]) g₂ h₂)) := by
  obtain ⟨a, link', es, harr, hcases, hbr⟩ := rel.linkRel.arrive_recovers hreach below fits
  refine ⟨a, link', es, harr, hcases, ?_⟩
  rcases hbr with hnorm | ⟨ha, hdrop, hrel'⟩
  · exact Or.inl ⟨hnorm, rel.ipRel⟩
  · exact Or.inr ⟨ha, hdrop, ⟨hrel', rel.ipRel⟩⟩

/-- Idle/no-frame `linkLayer.prepare` recovers original `StateInv` on `link'`. -/
theorem combinedClockRoutesRel_prepare_recovers_stateInv
    {link' : StackDriven.LinkState} {cs : LinkConfigState}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (body : LinkClockRelBody c₀ link targetClock g₁ h₁ cs)
    (ipRel : IpConfigRel hosts ctor ip g₂ h₂)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (hprep : linkLayer.prepare link pollNow = ok (o, link')) :
    linkLayer.prepare { link with now := targetClock } pollNow = ok (o, link') ∧
    link'.now = Machines.callNow pollNow ∧
    (∃ q', StateInv (effectiveConfig c₀ cs) link' q') ∧
    IpConfigRel hosts ctor ip g₂ h₂ := by
  obtain ⟨hprep_t, hnow, hinv⟩ := LinkClockRel.prepare_recovers_stateInv body hreach hprep
  exact ⟨hprep_t, hnow, hinv, ipRel⟩

end RecoveryReceipts

section AddressedConfigClock

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {initial joined : Joined R MB TM UM B G C O U P Rows Addr} {deviceMtu : U32}
  {s : iface.InterfaceOf R MB} {next : Stack R MB}
  {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {control : Control}
  {g₁ : List LinkConfigEv} {h₁ : LinkCrossed} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}

local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "AddrApi" => openPollAddressedConfigApi tcp udp deviceMtu

/-- Joint addressed-config `Stack.configure ... = ok (true, next)` receipt under
`CombinedClockRoutesGuard`. -/
theorem routes_applied_clock_combined_in_addressed_config_by_rows
    (prior : PollReach tcp udp AddrApi initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hGuard : CombinedClockRoutesGuard s.stack s.cx.addressing.n6 s.cx.addressing.routing)
    (rel : CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂) :
    let targetClock : U64 := if s.cx.addressing.n6 = 0#usize then s.stack.link.now else s.stack.last_now
    ∃ final es₁ es₂,
      PollReach tcp udp AddrApi initial final ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control final ∧
      final.upper = joined.upper ∧ next.link.medium = s.stack.link.medium ∧
      next.link.now = s.stack.link.now ∧ next.turn = s.stack.turn ∧ next.last_now = s.stack.last_now ∧
      CombinedClockRoutesRel c₀ hosts ctor final.lower.lower targetClock final.lower.upper
        (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      LinkConfigStable s.stack.link next.link ∧ IpConfigStable s.stack.ip next.ip ∧
      CombinedEffectiveRoutes s.stack.ip final.lower.upper s.cx.addressing.routing ∧
      (s.cx.addressing.n6 = 0#usize →
        CombinedRoutesRel c₀ hosts ctor final.lower.lower final.lower.upper (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂) ∧
      (∃ cs', LinkClockRelBody c₀ final.lower.lower targetClock (g₁ ++ es₁) h₁ cs' ∧
        cs'.state.nd.owedUp = (linkPendingReports final.lower.lower).map readOwedUp) ∧
      (∃ liveOwed', Owes (StackEffect.Tx.ipMem R MB) final.lower.upper.host.icmp liveOwed') := by
  intro targetClock
  obtain ⟨final, hReach, hRelRows, hUpper, hMed⟩ :=
    routes_applied_reaches_in_addressed_config_by_rows prior related hcfg
  have hLink0 : joined.lower.lower = s.stack.link := by rw [related.2]; rfl
  have hIp0 : joined.lower.upper = s.stack.ip := by rw [related.2]; rfl
  have hLinkF : final.lower.lower = next.link := by rw [hRelRows.2]; rfl
  have hIpF : final.lower.upper = next.ip := by rw [hRelRows.2]; rfl
  rw [hLink0, hIp0] at rel
  obtain ⟨es₁, es₂, hComb, hLSt, hISt, hTurn, hLastNow, hEff, hRec0, hLinkRep, hIpRep⟩ :=
    stack_configure_preserves_combinedClockRoutesRel hcfg hGuard rel
  rw [← hLinkF, ← hIpF] at hComb hRec0; rw [← hLinkF] at hLinkRep; rw [← hIpF] at hEff hIpRep
  exact ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, hLSt.2.1, hTurn, hLastNow,
    hComb, hLSt, hISt, hEff, hRec0, hLinkRep, hIpRep⟩

/-- Distinct `applied = false` addressed-config rejection receipt with zero guard. -/
theorem routes_applied_false_clock_combined_in_addressed_config_by_rows
    {targetClock : U64}
    (prior : PollReach tcp udp AddrApi initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (false, next))
    (rel : CombinedClockRoutesRel c₀ hosts ctor joined.lower.lower targetClock joined.lower.upper g₁ h₁ g₂ h₂) :
    next = s.stack ∧ next.link.medium = s.stack.link.medium ∧
      PollReach tcp udp AddrApi initial joined ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control joined ∧
      CombinedClockRoutesRel c₀ hosts ctor joined.lower.lower targetClock joined.lower.upper g₁ h₁ g₂ h₂ ∧
      (∃ cs, LinkClockRelBody c₀ joined.lower.lower targetClock g₁ h₁ cs ∧
        cs.state.nd.owedUp = (linkPendingReports joined.lower.lower).map readOwedUp) ∧
      (∃ liveOwed, Owes (StackEffect.Tx.ipMem R MB) joined.lower.upper.host.icmp liveOwed) := by
  let view : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr :=
    { ss with tcp := { ss.tcp with host := { ss.tcp.host with rows := joined.upper.first.rows } } }
  have hRelView : Related s view control joined := related.2
  obtain ⟨hSame, _⟩ := routes_due_applied_false_reaches prior hRelView hcfg
  obtain ⟨hLinkRep, hIpRep⟩ := rel.pending_reports_agree
  refine ⟨hSame, by rw [hSame], prior, ⟨related.1, by rw [hSame]; exact related.2⟩, rel, hLinkRep, hIpRep⟩

/-- End-to-end bounded-poll future-clock `Stack.configure` + native recovery witness,
using `facade.MAX_INSTANT_MS` (`callNow_eq_of_le_max_instant_ms`) to discharge the
`U64.max` exclusion and proving recovery via `Link.advance`, `linkTakes.pull`, and
`linkTakes.arrive` alongside IP `take_failed_v6`, quiet `ipTakes.pull`, and live lookups. -/
theorem stack_configure_future_clock_and_recover_witness
    (prior : PollReach tcp udp AddrApi initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hLinkLe : s.stack.link.now.val ≤ s.stack.last_now.val)
    (hLastMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hIpScope : CombinedIpScope6Guard s.stack s.cx.addressing.routing)
    (rel : CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂)
    {pollNow : U64} (hPollGe : s.stack.last_now.val ≤ pollNow.val)
    (hPollMax : pollNow ≤ facade.MAX_INSTANT_MS) :
    let targetClock : U64 := if s.cx.addressing.n6 = 0#usize then s.stack.link.now else s.stack.last_now
    ∃ final es₁ es₂,
      PollReach tcp udp AddrApi initial final ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control final ∧
      final.upper = joined.upper ∧ next.link.medium = s.stack.link.medium ∧
      next.link.now = s.stack.link.now ∧ next.last_now = s.stack.last_now ∧
      CombinedClockRoutesRel c₀ hosts ctor final.lower.lower targetClock final.lower.upper
        (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      CombinedEffectiveRoutes s.stack.ip final.lower.upper s.cx.addressing.routing ∧
      (∃ (linkAdv : StackDriven.LinkState) (esAdv : List _root_.Link.Calls.Ev),
        Link.advance StackEffect.Tx.linkMem final.lower.lower pollNow = ok linkAdv ∧
        linkAdv.now = pollNow ∧
        CombinedRoutesRel c₀ hosts ctor linkAdv final.lower.upper
          (g₁ ++ es₁ ++ esAdv.map LinkConfigEv.normal) h₁ (g₂ ++ es₂) h₂) ∧
      (∃ p linkP esP, StackDriven.Prepare.linkTakes.pull final.lower.lower pollNow = ok (p, linkP) ∧
        (p = .Nothing ∨ ∃ x, p = .Up x) ∧
        ((final.lower.lower.owed_up_len = 0#usize ∧ pollNow < final.lower.lower.due ∧
            pollNow < final.lower.lower.arp_due ∧ p = .Nothing ∧ linkP = final.lower.lower ∧ esP = [] ∧
            CombinedClockRoutesRel c₀ hosts ctor final.lower.lower targetClock final.lower.upper
              (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂) ∨
         (¬ (final.lower.lower.owed_up_len = 0#usize ∧ pollNow < final.lower.lower.due ∧
            pollNow < final.lower.lower.arp_due) ∧
            CombinedRoutesRel c₀ hosts ctor linkP final.lower.upper
              (g₁ ++ es₁ ++ esP) (h₁ ++ Machines.Calls.pulled p) (g₂ ++ es₂) h₂ ∧
            (∀ x, p = .Up x → pullsLeft pollNow linkP < pullsLeft pollNow final.lower.lower)))) ∧
      (∀ below : fictionet_interface_frames.Wire (Slice U8),
        below.bytes.length ≤ final.lower.lower.receive_limit.val → ∃ a linkA, ∃ (esA : List _root_.Link.Calls.Ev),
        StackDriven.Prepare.linkTakes.arrive final.lower.lower pollNow below = ok (a, linkA) ∧
        (a = .Done ∨ ∃ x, a = .Up x) ∧
        (CombinedRoutesRel c₀ hosts ctor linkA final.lower.upper
            (g₁ ++ es₁ ++ esA.map LinkConfigEv.normal) (h₁ ++ .below below :: Machines.Calls.answer a) (g₂ ++ es₂) h₂ ∨
         (a = .Done ∧
            (Machines.Calls.OwesPrepare StackDriven.Prepare.linkTakes final.lower.lower pollNow ∨
              Machines.Calls.HeldBack StackDriven.Prepare.linkTakes final.lower.lower pollNow) ∧
            CombinedRoutesRel c₀ hosts ctor linkA final.lower.upper
              (g₁ ++ es₁ ++ esA.map LinkConfigEv.normal) (h₁ ++ [.offered below]) (g₂ ++ es₂) h₂))) ∧
      (let token := if final.lower.upper.failed_v6 = 0#u64 then none else some final.lower.upper.failed_v6
       Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
         (StackEffect.Tx.ipMem R MB) final.lower.upper =
         ok (token, { final.lower.upper with failed_v6 := 0#u64 }) ∧
       CombinedClockRoutesRel c₀ hosts ctor final.lower.lower targetClock
         { final.lower.upper with failed_v6 := 0#u64 } (g₁ ++ es₁) h₁ (g₂ ++ es₂)
         (h₂ ++ token.toList.map fun t => .failedUp t.val)) ∧
      ((StackDriven.Prepare.ipTakes R MB).pull final.lower.upper pollNow = ok (.Nothing, final.lower.upper) ∧
        ∃ liveOwed, Owes (StackEffect.Tx.ipMem R MB) final.lower.upper.host.icmp liveOwed) ∧
      CombinedLiveLookups final.lower.upper pollNow := by
  intro targetClock
  have hGuard : CombinedClockRoutesGuard s.stack s.cx.addressing.n6 s.cx.addressing.routing :=
    ⟨Or.inr hLinkLe, hIpScope⟩
  obtain ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, hNowEq, -, hLastEq, hComb, -, -, hEff, -, -, -⟩ :=
    routes_applied_clock_combined_in_addressed_config_by_rows prior related hcfg hGuard rel
  have hCallPoll : Machines.callNow pollNow = pollNow := (callNow_eq_of_le_max_instant_ms hPollMax).2
  have _ : s.stack.last_now.val < U64.max := (callNow_eq_of_le_max_instant_ms hLastMax).1
  have hReachPoll : targetClock.val ≤ (Machines.callNow pollNow).val := by
    rw [hCallPoll]
    by_cases hz : s.cx.addressing.n6 = 0#usize
    · simp only [targetClock, hz, ↓reduceIte]; omega
    · simp only [targetClock, hz, ↓reduceIte]; exact hPollGe
  obtain ⟨linkAdv, esAdv, hadv, hAdvNow, hRecAdv⟩ := combinedClockRoutesRel_recover_by_advance hComb hReachPoll
  have hAdvNow' : linkAdv.now = pollNow := hAdvNow.trans hCallPoll
  have hPull := combinedClockRoutesRel_pull_step hComb hReachPoll
  have hArr := fun below fits => combinedClockRoutesRel_arrive_recovers hComb hReachPoll below fits
  have hTakeV6 := hComb.ipRel.take_failed_v6_step
  have hIpPull := hComb.ipRel.pull_step pollNow
  exact ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, hNowEq, hLastEq, hComb, hEff,
    ⟨linkAdv, esAdv, hadv, hAdvNow', hRecAdv⟩, hPull, hArr,
    ⟨hTakeV6.1, ⟨hComb.linkRel, hTakeV6.2⟩⟩, ⟨hIpPull.1, hIpPull.2.2⟩,
    fun src dst tos => hComb.ipRel.next_hop4_lookup src dst tos pollNow,
    fun dst6 => hComb.ipRel.next_hop6_lookup dst6 pollNow⟩

end AddressedConfigClock

#print axioms CombinedClockRoutesRel.of_combinedRoutesRel
#print axioms CombinedClockRoutesRel.to_combinedRoutesRel
#print axioms CombinedClockRoutesRel.pending_reports_agree
#print axioms stack_configure_preserves_combinedClockRoutesRel
#print axioms combinedClockRoutesRel_recover_by_advance
#print axioms combinedClockRoutesRel_pull_step
#print axioms combinedClockRoutesRel_tentative_install_recovers_on_first_pull
#print axioms combinedClockRoutesRel_arrive_recovers
#print axioms combinedClockRoutesRel_prepare_recovers_stateInv
#print axioms routes_applied_clock_combined_in_addressed_config_by_rows
#print axioms routes_applied_false_clock_combined_in_addressed_config_by_rows
#print axioms stack_configure_future_clock_and_recover_witness

end StackGlue.Poll
