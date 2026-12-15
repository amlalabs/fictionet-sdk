import StackProofs.Top.Driven.Own
import StackProofs.Top.Glue.TcpBareRetry
import IpLayer.Inv.IpInv
import StackProofs.Top.Driven.Call
import StackProofs.Top.Driven.IfaceChain
import IpLayer.Top.Pads
import LayerRfc.Form

/-! The IP header and wrap receipts used by a prepared transport send. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ipLayer ipTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An IP offer supplies the same header before wrapping and requires no
extra padding on either medium. -/
theorem ip_ready_header_state {ip next : StackDriven.IpState R MB}
    {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (ready : (ipLayer R MB).header ip request = ok (.Now header, next)) :
    next = ip ∧ header.least = 0#usize := by
  obtain ⟨unchanged, zero⟩ := IpLayerPads.ready_header_state (ipMem R MB) ip next request header ready
  exact ⟨unchanged, UScalar.eq_of_val_eq zero⟩

private theorem ip_header4_has_v4_hop
    {host : (StackDriven.IpState R MB)} {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    {src dst : U32} {hop : Option U32} {addr : Option addresses.Address}
    (made : IpEffect.Address4 hop addr)
    (ready : fictionet_layer_ip.Host.header4 (ipMem R MB) host.host request src dst addr =
      ok (.Now header)) :
    ∃ a, header.requested.next_hop = .V4 a := by
  have run := ready
  unfold fictionet_layer_ip.Host.header4 at run
  obtain ⟨_, cap, run⟩ := Library.bind_ok_inv run
  obtain ⟨answer, read, run⟩ := Library.bind_ok_inv run
  cases answer with
  | Later | Never _ => simp [Std.bind_ok] at run
  | Now actual =>
    have wrote := IpEffect.header4_now (ipMem R MB) cap read (IpEffect.header4_ready (ipMem R MB) ready)
    cases layer.Sending.Now.inj (Library.ok_inj (wrote.symm.trans ready))
    cases IpEffect.header_to_to_run read
    cases made with
    | some address =>
      unfold addresses.Address.v4 at address
      simp only [lift, Std.bind_ok] at address
      cases Library.ok_inj address
      exact ⟨_, rfl⟩

/-- A ready IP header cannot change a supported IPv4 destination into
an IPv6 next hop. A supported IPv6 destination already enables IPv6. -/
theorem ip_ready_next_hop_enabled
    {s : fictionet_stack.Stack R MB} {ip : StackDriven.IpState R MB}
    {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (carried : fictionet_layer_link.Link.supports_family linkMem s.link request.destination = ok true)
    (ready : (ipLayer R MB).header s.ip request = ok (.Now header, ip)) :
    ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) s.ip request = _ at ready
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at ready
  obtain ⟨answer, read, returned⟩ := Library.bind_ok_inv ready
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj returned
  cases (IpEffect.header_for_effect (ipMem R MB) _ _ _).mp read with
  | unspecified _ _ _ _ _ _ route | held _ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ _ made ran =>
      obtain ⟨_, hop⟩ := ip_header4_has_v4_hop made ran
      simp [LinkEffect.v6DisabledHop, hop]
  | anyIp _ _ _ _ _ _ _ ran =>
    cases (IpEffect.header_any_ip4_effect (ipMem R MB) _ _ _ _ _).mp ran with
    | routed _ _ _ _ made ran =>
      obtain ⟨_, hop⟩ := ip_header4_has_v4_hop made ran
      simp [LinkEffect.v6DisabledHop, hop]
  | v6 destination _ _ =>
    intro disabled
    have refused := LinkEffect.unsupported_family linkMem s.link request.destination
      ⟨⟨_, destination⟩, disabled.2⟩
    cases Library.ok_inj (carried.symm.trans refused)
  | v6Refused _ found =>
    cases (IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mp found with
    | refused route =>
      cases (IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ lookup => cases lookup

/-- On bare IP, the native IP payload cap and the maintained Link MTUs
bound each ready datagram by the MTU of its next hop. -/
theorem bare_ip_offer_fits_link
    {T B G C O X U P Rows Addr : Type}
    {s : StackDriven.State R MB T B G C O X U P Rows Addr}
    {cfg e4 e6 g4 g6 q} {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (own : StackDriven.Own s) (medium : s.stack.link.medium = .Ip)
    (ip : IpLayerSend.IpInv (ipMem R MB) cfg e4 e6 g4 g6 s.stack.ip q)
    (ready : (ipLayer R MB).header s.stack.ip request = ok (.Now header, s.stack.ip)) :
    ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop := by
  obtain ⟨mtu4, mtu6⟩ := own.ip_fits_link medium
  have mtu : (LinkEffect.sendMtu s.stack.link header.requested.next_hop).val = cfg.mtu.val := by
    rw [← ip.cfgEq]
    cases hop : header.requested.next_hop with
    | V4 _ => exact mtu4
    | V6 _ => exact mtu6
  apply not_lt.mpr
  refine Nat.le_trans (StackGlue.ip_ready_bytes_le s.stack request header ready) ?_
  rw [mtu]
  have configFloor := ip.cfgOk.mtu_ge
  have floor : 576 ≤ cfg.mtu.val := by split at configFloor <;> omega
  cases destination : request.destination with
  | V4 _ =>
    simp only [ip.pmax.payload4]
    omega
  | V6 _ =>
    simp only [ip.pmax.payload6]
    have low := ip.pmax.mtu6_floor
    have high := ip.pmax.mtu6_le
    omega

/-- The live IP header law supplies the length of the wrap returned on
the transport's borrowed packet. -/
theorem ip_live_wrap_length
    {ip prepared next : StackDriven.IpState R MB} {tick : U64}
    {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    {packet wire : Slice U8}
    {IE IF IU IW IN IQ IA : Type} {api : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {rfc : Machines.Rfc IE IF IU IW IN}
    {reading bound back backUp rel sized sizedDown waits arrival logs history}
    (spec : Machines.Calls.MeetsRfc (ipTakes R MB) api rfc
      reading bound back backUp rel sized sizedDown waits arrival)
    (live : rel ip logs history)
    (preparedHeader : (ipLayer R MB).header ip request = ok (.Now header, prepared))
    (fits : header.len.val ≤ packet.length)
    (size : sized request (packet.length - header.len.val))
    (wrapped : (ipLayer R MB).wrap prepared tick request packet = ok (next, wire)) :
    wire.length = packet.length := by
  obtain ⟨answer, staged, actual, _, _, ready, _⟩ := spec.header request live
  obtain ⟨rfl, sameState⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans preparedHeader))
  subst staged
  obtain ⟨_, bytes, _, wrote, len, _⟩ := (ready header rfl).2.2.1 tick packet fits size
  obtain ⟨_, sameBytes⟩ := Prod.mk.inj (Library.ok_inj (wrote.symm.trans wrapped))
  exact sameBytes ▸ len

#print axioms ip_ready_header_state
#print axioms ip_ready_next_hop_enabled
#print axioms bare_ip_offer_fits_link
#print axioms ip_live_wrap_length

end StackGlue.Poll
