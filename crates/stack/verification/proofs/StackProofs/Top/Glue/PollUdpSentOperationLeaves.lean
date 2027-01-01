import IpLayer.Top.HeaderForm
import LinkLayer.Effect.WrapResolved
import StackProofs.Effect.Iface.Stayed
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Top.Glue.IpWrapReading
import LinkLayer.Top.NextHop
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollTcpSentIpWrapFields
import IpLayer.Lemmas.Wire

/-! Native operation decomposition, field-framing, and active zero-source
IPv4-broadcast bootstrap leaves for every `.Sent` `InterfaceOf.udp_step` on
Ethernet and Bare IP.

This module is independent of TCP `.Sent` lower-quiet lemmas. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section OperationLeaves

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem if_ok_cases {α : Type _} {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = ok r) : t = ok r ∨ e = ok r := by
  by_cases hc : c
  · left; simp only [hc, ↓reduceIte] at h; exact h
  · right; simp only [hc, ↓reduceIte] at h; exact h

/-- `Ip.Layer.header` is read-only on IP state. -/
theorem ip_header_eq_self {ip ip' : StackDriven.IpState im}
    {req : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {ans}
    (h : (ipLayer im).header ip req = ok (ans, ip')) : ip' = ip := by
  dsimp only [ipLayer] at h
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  exact (Library.ok_pair_inj h).2.symm

/-- `Link.wrap_resolved` leaves the link state completely unchanged on any IPv4
next hop. -/
theorem link_wrap_resolved_v4_eq_self {l l' : lm.State} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {a : Std.Array U8 4#usize}
    {mac : Std.Array U8 6#usize} {sIn sOut : Slice U8} (hHop : req.next_hop = .V4 a)
    (hw : fictionet_layer_link.Link.wrap_resolved lm.mem l now req mac sIn = ok (l', sOut)) :
    l' = l := by
  cases LinkEffect.wrap_resolved_to_run lm.mem hw with
  | bare _ | v4 _ _ _ _ => rfl
  | v6 _ hop _ _ _ => rw [hHop] at hop; cases hop

/-- Any successful IPv4 `Host.header_for` returns an IPv4 source and an IPv4 next hop. -/
theorem header_for_v4_next_hop_v4 {h : StackIpHost im}
    {req : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {d : Std.Array U8 4#usize}
    {hdr : layer.Header (fictionet_interface_packets.Frame U32)} (hDst : req.destination = .V4 d)
    (hh : fictionet_layer_ip.Host.header_for (ipMem im) h req = ok (.Now hdr)) :
    (∃ s, req.source = .V4 s) ∧ (∃ nh, hdr.requested.next_hop = .V4 nh) := by
  have form := IpLayerTop.header_form hh
  rw [IpLayerTop.FormOf, hDst] at form
  exact ⟨form.1, form.2.1⟩

/-! ## Section 2: Exact native `.Sent` UDP operation decomposition -/

/-- Exact lower-layer operation trace of a native `InterfaceOf.udp_step` returning
`.Sent`, indexed by the emitted IP request and preserving Link requests, resolved
MACs, slices, and intermediate Link state across Bare IP and Ethernet media. -/
inductive UdpSentLowerOps (isIp : Bool) (before after : stackOn! lm im) :
    fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading → Prop where
  | bareIpShort (hIsIp : isIp = true) (plan : tx.IpPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (hHeader : tx.Stack.tx_ip_header lm.mem im.mem { before with turn := .Second } plan.request = ok (.Now ipHdr))
      (hLink : after.link = before.link) (hIp : after.ip = before.ip)
      (hDue : after.link_due = before.link_due) (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.request
  | bareIpWrap (hIsIp : isIp = true) (plan : tx.IpPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (hHeader : tx.Stack.tx_ip_header lm.mem im.mem { before with turn := .Second } plan.request = ok (.Now ipHdr))
      (sIn sOut : Slice U8)
      (hWrap : (ipLayer im).wrap before.ip before.last_now plan.request sIn = ok (after.ip, sOut))
      (hLink : after.link = before.link) (hDue : after.link_due = before.link_due)
      (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.request
  | ethShort (hIsIp : isIp = false) (plan : tx.EthPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (hHeader : fictionet_layer_ip.Host.header_for (ipMem im) before.ip.host plan.ip_request =
        ok (.Now ipHdr))
      (hReq : plan.link_request = ipHdr.requested)
      (hSendTo : fictionet_layer_link.Link.send_to lm.mem before.link plan.link_request =
        ok (.Now plan.mac, after.link))
      (hIp : after.ip = before.ip) (hDue : after.link_due = before.link_due)
      (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.ip_request
  | ethV4 (hIsIp : isIp = false) (plan : tx.EthPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (nh : Std.Array U8 4#usize)
      (hHeader : fictionet_layer_ip.Host.header_for (ipMem im) before.ip.host plan.ip_request =
        ok (.Now ipHdr))
      (hReq : plan.link_request = ipHdr.requested) (hHop : plan.link_request.next_hop = .V4 nh)
      (hSendTo : fictionet_layer_link.Link.send_to lm.mem before.link plan.link_request =
        ok (.Now plan.mac, after.link))
      (sIpIn sIpOut : Slice U8)
      (hWrap : (ipLayer im).wrap before.ip before.last_now plan.ip_request sIpIn =
        ok (after.ip, sIpOut))
      (sLinkIn sLinkOut : Slice U8)
      (hLinkWrap : fictionet_layer_link.Link.wrap_resolved lm.mem after.link before.last_now
        plan.link_request plan.mac sLinkIn = ok (after.link, sLinkOut))
      (hDue : after.link_due = before.link_due) (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.ip_request
  | ethV6 (hIsIp : isIp = false) (plan : tx.EthPlan)
      (ipHdr : layer.Header (fictionet_interface_packets.Frame U32))
      (nh : Std.Array U8 16#usize) (linkMid linkWrap : lm.State) (stSync : stackOn! lm im)
      (hHeader : fictionet_layer_ip.Host.header_for (ipMem im) before.ip.host plan.ip_request =
        ok (.Now ipHdr))
      (hReq : plan.link_request = ipHdr.requested) (hHop : plan.link_request.next_hop = .V6 nh)
      (hSendTo : fictionet_layer_link.Link.send_to lm.mem before.link plan.link_request =
        ok (.Now plan.mac, linkMid))
      (sIpIn sIpOut : Slice U8)
      (hWrap : (ipLayer im).wrap before.ip before.last_now plan.ip_request sIpIn =
        ok (after.ip, sIpOut))
      (sLinkIn sLinkOut : Slice U8)
      (hLinkWrap : fictionet_layer_link.Link.wrap_resolved lm.mem linkMid before.last_now
        plan.link_request plan.mac sLinkIn = ok (linkWrap, sLinkOut))
      (hSync : Stack.sync_link_due lm.mem im.mem { before with turn := .Second, link := linkWrap, ip := after.ip } =
        ok stSync)
      (hLink : after.link = linkWrap) (hDue : after.link_due = stSync.link_due)
      (hNow : after.last_now = before.last_now) :
      UdpSentLowerOps isIp before after plan.ip_request

/-- A successful bare UDP step keeps its datagram inside the host, or supplies its actual transport offer, header,
grant, emitted frame, and device writeback. -/
theorem udp_ip_step_sent_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    StackEffect.Iface.UdpStayed tcp udp s set .Sent s' set' ∧ dev' = dev ∨
    ∃ (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
      (header : layer.Header (fictionet_interface_packets.Frame U32))
      (total : Usize) (prepared : fictionet_layer_udp.Udp UM U P Rows Addr)
      (grant frame : Slice U8) (back : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.Second }
      let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header lm.mem im.mem staged unit.requested = ok (.Now header) ∧
      header.len + unit.len = ok total ∧
      iface.egress.lent driver dev ts total = ok (some grant, back) ∧
      tx.Stack.emit_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst staged prepared plan grant =
        ok (s'.stack, set'.udp.udp, frame) ∧
      driver.send (back (some frame)) = ok dev' ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with udp := { set.udp with udp := set'.udp.udp } } := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨offer, _, _⟩, ran, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Local plan =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    exact .inl ⟨.of_prepare_ip ran turned, rfl⟩
  | Emit plan =>
    obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
    cases StackEffect.Tx.SendUdpIp.of_run sent with
    | refused => cases (Prod.mk.inj (Library.ok_inj step)).1
    | sent lent emitted sends =>
      cases Library.ok_inj step
      cases StackEffect.Tx.PrepareUdpIp.of_run ran with
      | emit offered headed size =>
        exact .inr ⟨_, _, _, _, _, _, _, offered, headed, size, lent, emitted, sends, rfl, rfl⟩

/-- A successful Ethernet UDP step keeps its datagram inside the host, or exposes the prepared neighbour, lengths
including the padding minimum, exact device grant and emitted frame. -/
theorem udp_eth_step_sent_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step false lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    StackEffect.Iface.UdpStayed tcp udp s set .Sent s' set' ∧ dev' = dev ∨
    ∃ (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
      (header : layer.Header (fictionet_interface_packets.Frame U32))
      (link : lm.State) (mac : Std.Array U8 6#usize) (offset total : Usize)
      (prepared : fictionet_layer_udp.Udp UM U P Rows Addr)
      (grant frame : Slice U8) (back : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.Second, link }
      let plan : tx.EthPlan := ⟨offset, total, if total < fictionet_layer_link.MIN_FRAME
        then fictionet_layer_link.MIN_FRAME else total, mac, unit.requested, header.requested⟩
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (some unit, prepared) ∧
      (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip) ∧
      fictionet_layer_link.Link.send_to lm.mem s.stack.link header.requested = ok (.Now mac, link) ∧
      fictionet_layer_link.HEADER + header.len = ok offset ∧ offset + unit.len = ok total ∧
      iface.egress.lent driver dev ts plan.frame_len = ok (some grant, back) ∧
      tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst staged prepared plan grant =
        ok (s'.stack, set'.udp.udp, frame) ∧
      driver.send (back (some frame)) = ok dev' ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with udp := { set.udp with udp := set'.udp.udp } } := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨offer, _, _⟩, ran, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Local plan =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    exact .inl ⟨.of_prepare_eth ran turned, rfl⟩
  | Emit plan =>
    obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
    cases StackEffect.Tx.SendUdpEth.of_run sent with
    | refused => cases (Prod.mk.inj (Library.ok_inj step)).1
    | sent lent emitted sends =>
      cases Library.ok_inj step
      cases StackEffect.Tx.PrepareUdpEth.of_run ran with
      | emit offered headed hop headers size =>
        obtain rfl := ip_header_eq_self headed
        exact .inr ⟨_, _, _, _, _, _, _, _, _, _, offered, headed, hop, headers, size, lent, emitted, sends, rfl, rfl⟩

/-- Every native `InterfaceOf.udp_step` returning `.Sent` keeps its datagram inside the host and leaves the device alone,
or decomposes into `UdpSentLowerOps` for an emitted IP request and preserves `now`, `stack.last_now`,
and `ip.host.acquiring4`. -/
theorem udp_step_sent_lower_ops (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    StackEffect.Iface.UdpStayed tcp udp s set .Sent s' set' ∧ dev' = dev ∨
    (∃ req, UdpSentLowerOps isIp s.stack s'.stack req) ∧
    s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now ∧
    s'.stack.ip.host.acquiring4 = s.stack.ip.host.acquiring4 := by
  cases isIp with
  | true =>
    obtain stayed | ⟨unit, ipHdr, total, _, _, _, _, _, header, _, _, emitted, _, state, _⟩ :=
      udp_ip_step_sent_operations driver tcp udp step
    · exact .inl stayed
    refine .inr ?_
    have clock := congrArg (fun point : ifaceOn! lm im => point.now) state
    let plan : tx.IpPlan := ⟨ipHdr.len, total, unit.requested⟩
    unfold tx.Stack.emit_udp_ip at emitted
    dsimp only at emitted
    rcases if_ok_cases emitted with emitted | emitted
    · iterate 2 obtain ⟨⟨_, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
      obtain ⟨⟨input, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
      obtain ⟨⟨_, frame⟩, wrapped, emitted⟩ := Library.bind_ok_inv emitted
      have stack := (Prod.mk.inj (Library.ok_inj emitted)).1
      refine ⟨?_, clock, ?_, ?_⟩
      · rw [← stack]
        exact ⟨plan.request, .bareIpWrap rfl plan ipHdr header input frame wrapped rfl rfl rfl⟩
      · rw [← stack]
      · rw [← stack]
        exact ip_wrap_preserves_acquiring4 wrapped
    · have stack := (Prod.mk.inj (Library.ok_inj emitted)).1
      refine ⟨?_, clock, ?_, ?_⟩
      · rw [← stack]
        exact ⟨plan.request, .bareIpShort rfl plan ipHdr header rfl rfl rfl rfl⟩
      · rw [← stack]
      · rw [← stack]
  | false =>
    obtain stayed | ⟨unit, ipHdr, linkMid, mac, offset, total, _, grant, frame, _, _, ipHeader, hSendTo,
      _, _, _, hemit, _, state, _⟩ := udp_eth_step_sent_operations driver tcp udp step
    · exact .inl stayed
    refine .inr ?_
    have clock := congrArg (fun point : ifaceOn! lm im => point.now) state
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
      (ipMem im) s.stack.ip unit.requested = _ at ipHeader
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
      at ipHeader
    obtain ⟨answer, hhdr, ipHeader⟩ := Library.bind_ok_inv ipHeader
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj ipHeader
    let plan : tx.EthPlan := ⟨offset, total, if total < fictionet_layer_link.MIN_FRAME
      then fictionet_layer_link.MIN_FRAME else total, mac, unit.requested, ipHdr.requested⟩
    change tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst
      { s.stack with turn := .Second, link := linkMid } _ plan grant = ok (s'.stack, set'.udp.udp, frame) at hemit
    generalize s'.stack = st3 at hemit ⊢
    unfold tx.Stack.emit_udp_eth at hemit; dsimp only at hemit
    rcases if_ok_cases hemit with hemit | hemit
    · iterate 2 (obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit)
      obtain ⟨⟨sIpIn, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨⟨ip1, sIpOut⟩, hwrap, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨⟨sLinkIn, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨⟨linkWrap, sLinkOut⟩, hLinkWrap, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨⟨_, bV6⟩, hMatch, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
      obtain ⟨stSync, hSyncBranch, hemit⟩ := Library.bind_ok_inv hemit
      have hFinal : st3 = { stSync with turn := .First } := by
        rcases if_ok_cases hemit with hemit | hemit
        · obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit; simp only [ok.injEq, Prod.mk.injEq] at hemit
          exact hemit.1.symm
        · simp only [ok.injEq, Prod.mk.injEq] at hemit; exact hemit.1.symm
      subst hFinal
      cases hHop : plan.link_request.next_hop with
      | V4 nh =>
        simp only [hHop, ok.injEq, Prod.mk.injEq] at hMatch; obtain ⟨-, rfl⟩ := hMatch
        simp only [Bool.false_eq_true, ↓reduceIte] at hSyncBranch
        have hLwEq : linkWrap = linkMid := link_wrap_resolved_v4_eq_self hHop hLinkWrap
        subst hLwEq; cases Library.ok_inj hSyncBranch
        exact ⟨⟨plan.ip_request, .ethV4 rfl plan ipHdr nh hhdr rfl hHop hSendTo
          sIpIn sIpOut hwrap sLinkIn sLinkOut hLinkWrap rfl rfl⟩, clock, rfl,
          ip_wrap_preserves_acquiring4 hwrap⟩
      | V6 nh =>
        simp only [hHop, ok.injEq, Prod.mk.injEq] at hMatch; obtain ⟨-, rfl⟩ := hMatch
        simp only [↓reduceIte] at hSyncBranch
        have hSyncFields : stSync.link = linkWrap ∧ stSync.ip = ip1 ∧
            stSync.last_now = s.stack.last_now := by
          rw [StackEffect.sync_link_due_eq] at hSyncBranch
          rcases if_ok_cases hSyncBranch with hS | hS <;>
          · cases Library.ok_inj hS; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hSL, hSI, hSN⟩ := hSyncFields
        refine ⟨⟨plan.ip_request, .ethV6 rfl plan ipHdr nh linkMid linkWrap stSync hhdr
          rfl hHop hSendTo sIpIn sIpOut ?_ sLinkIn sLinkOut hLinkWrap ?_ hSL rfl hSN⟩,
          clock, hSN, ?_⟩
        · simpa only [hSI] using hwrap
        · simpa only [hSI] using hSyncBranch
        · rw [hSI]; exact ip_wrap_preserves_acquiring4 hwrap
    · simp only [ok.injEq, Prod.mk.injEq] at hemit; obtain ⟨rfl, -, -⟩ := hemit
      exact ⟨⟨plan.ip_request, .ethShort rfl plan ipHdr hhdr rfl hSendTo rfl rfl rfl⟩,
        clock, rfl, rfl⟩

/-- Any `.Sent` UDP step whose emitted IP request has an IPv4 destination never
enters the Ethernet IPv6 branch, preserving `link_due` unconditionally. -/
theorem udp_sent_v4_never_ethV6 {isIp : Bool} {before after : stackOn! lm im}
    {req : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {d : Std.Array U8 4#usize}
    (ops : UdpSentLowerOps isIp before after req) (hDst : req.destination = .V4 d) :
    after.link_due = before.link_due ∧
    (after.link = before.link ∨
      ∃ (lReq : fictionet_interface_packets.Frame U32) (mac : Std.Array U8 6#usize)
        (nh : Std.Array U8 4#usize),
        lReq.next_hop = .V4 nh ∧
        fictionet_layer_link.Link.send_to lm.mem before.link lReq = ok (.Now mac, after.link)) ∧
    (after.ip = before.ip ∨
      ∃ sIn sOut, (ipLayer im).wrap before.ip before.last_now req sIn = ok (after.ip, sOut)) := by
  cases ops with
  | bareIpShort _ _ _ _ hLink hIp hDue _ => exact ⟨hDue, Or.inl hLink, Or.inl hIp⟩
  | bareIpWrap _ _ _ _ sIn sOut hWrap hLink hDue _ => exact ⟨hDue, Or.inl hLink, Or.inr ⟨sIn, sOut, hWrap⟩⟩
  | ethShort _ plan _ hHeader hLinkReq hSendTo hIp hDue _ =>
    obtain ⟨-, ⟨nh, hNh⟩⟩ := header_for_v4_next_hop_v4 hDst hHeader
    rw [← hLinkReq] at hNh
    exact ⟨hDue, Or.inr ⟨plan.link_request, plan.mac, nh, hNh, hSendTo⟩, Or.inl hIp⟩
  | ethV4 _ plan _ nh _ _ hHop hSendTo sIpIn sIpOut hWrap _ _ _ hDue _ =>
    exact ⟨hDue, Or.inr ⟨plan.link_request, plan.mac, nh, hHop, hSendTo⟩, Or.inr ⟨sIpIn, sIpOut, hWrap⟩⟩
  | ethV6 _ _ _ _ _ _ _ hHeader hLinkReq hHop _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨-, ⟨nh4, hNh4⟩⟩ := header_for_v4_next_hop_v4 hDst hHeader
    rw [← hLinkReq, hHop] at hNh4; cases hNh4

#print axioms udp_ip_step_sent_operations
#print axioms udp_eth_step_sent_operations

end OperationLeaves

end StackGlue.Poll
