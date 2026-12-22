import StackProofs.Top.Glue.PollEntryLinkClockReplay
import StackProofs.Top.Glue.PollEntryIpConfigure6StaticOwed

/-! Joint Link and IP configuration replay with the monotonic Link clock bound. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open LinkLayerNdBridge LinkDriven IpLayerQueue FictionetSpec.Ip.Host
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A single native configuration run carries the two-clock Link model and
the IP model together, including their pending reports and the installed routes. -/
theorem stack_configure_preserves_combinedClockRoutesRel_monotonic
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hMono : CombinedLinkMonotonicGuard self addrs6Len)
    (rel : CombinedRoutesRel c₀ hosts ctor self.link self.ip g₁ h₁ g₂ h₂) :
    let targetClock : U64 := if addrs6Len = 0#usize then self.link.now else self.last_now
    ∃ es₁ es₂,
      CombinedClockRoutesRel c₀ hosts ctor out.link targetClock out.ip (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      LinkConfigStable self.link out.link ∧ IpConfigStable self.ip out.ip ∧
      out.turn = self.turn ∧ out.last_now = self.last_now ∧
      CombinedEffectiveRoutes self.ip out.ip routing ∧
      (addrs6Len = 0#usize → CombinedRoutesRel c₀ hosts ctor out.link out.ip (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂) ∧
      (∃ cs', LinkClockRelBody c₀ out.link targetClock (g₁ ++ es₁) h₁ cs' ∧
        cs'.state.nd.owedUp = (linkPendingReports out.link).map LinkLayerState.readOwedUp) ∧
      (∃ liveOwed', Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp liveOwed') := by
  intro targetClock
  obtain ⟨-, hLinkStable, hIpStable, hTurn, hLastNow⟩ := stack_configure_factor hcfg
  obtain ⟨es₁, hLinkRel', -, -, hLinkRec0⟩ :=
    stack_configure_link_preserves_linkClockRel hcfg hMono rel.linkRel
  obtain ⟨es₂, hIpRel', -, hGw4, hR4, hR6, hV6, hGw6⟩ :=
    stack_configure_ip_preserves_ipConfigRel hcfg rel.ipRel
  have hComb : CombinedClockRoutesRel c₀ hosts ctor out.link targetClock out.ip (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ :=
    ⟨hLinkRel', hIpRel'⟩
  obtain ⟨hLinkRep, hIpRep⟩ := hComb.pending_reports_agree
  exact ⟨es₁, es₂, hComb, hLinkStable, hIpStable, hTurn, hLastNow,
    ⟨hGw4, hR4, hR6, hV6, hGw6⟩, fun hz => ⟨hLinkRec0 hz, hIpRel'⟩, hLinkRep, hIpRep⟩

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

/-- Replay the same native configuration in the addressed poll history,
with the exact returned rows, clocks, routes, and pending reports. -/
theorem routes_applied_monotonic_combined_in_addressed_config_by_rows
    (prior : PollReach tcp udp AddrApi initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hMono : CombinedLinkMonotonicGuard s.stack s.cx.addressing.n6)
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
        cs'.state.nd.owedUp = (linkPendingReports final.lower.lower).map LinkLayerState.readOwedUp) ∧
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
    stack_configure_preserves_combinedClockRoutesRel_monotonic hcfg hMono rel
  rw [← hLinkF, ← hIpF] at hComb hRec0; rw [← hLinkF] at hLinkRep; rw [← hIpF] at hEff hIpRep
  exact ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, hLSt.2.1, hTurn, hLastNow,
    hComb, hLSt, hISt, hEff, hRec0, hLinkRep, hIpRep⟩

#print axioms stack_configure_preserves_combinedClockRoutesRel_monotonic
#print axioms routes_applied_monotonic_combined_in_addressed_config_by_rows

end StackGlue.Poll
