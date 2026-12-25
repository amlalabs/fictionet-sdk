import CoreProofs.Lemmas.Loop.Admissible
import StackProofs.Top.Driven.Own
import StackProofs.Top.Glue.TcpBareRetry
import IpLayer.Inv.IpInv
import StackProofs.Top.Driven.Call
import StackProofs.Top.Driven.IfaceChain
import IpLayer.Top.Pads
import LayerRfc.Form
import IpLayer.Top.NotOwnAnswer6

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
        | lookup _ _ lookup => cases lookup with | later _ _ turned => exact absurd turned IpLayerTop.notOwnAnswer6_ne_now

private theorem ipv6_address_some {value : U128} {address : addresses.Address}
    (run : (do
      let a ← addresses.Address.v6 value
      ok (some a)) = ok (some address)) :
    ∃ octets, address = .V6 octets := by
  unfold addresses.Address.v6 at run
  simp only [lift, bind_ok] at run
  exact ⟨_, (Option.some.inj (Library.ok_inj run)).symm⟩

private theorem ipv6_route_loop_returns_v6
    (cfg : fictionet_layer_ip.Config) (count routeCount : Usize)
    (routes : Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (destination : U128) (now : U64)
    (rows : Slice fictionet_layer_ip.Cidr6) :
    ∀ (index : Usize) (address : addresses.Address),
      fictionet_layer_ip.Host.next_hop6_at_loop (ipMem R MB) cfg count routeCount routes
        destination now rows index = ok (some address) → ∃ octets, address = .V6 octets := by
  suffices ∀ (index : Usize) (result : Option addresses.Address),
      fictionet_layer_ip.Host.next_hop6_at_loop (ipMem R MB) cfg count routeCount routes
        destination now rows index = ok result →
      ∀ address, result = some address → ∃ octets, address = .V6 octets by
    intro index address run
    exact this index (some address) run address rfl
  apply fictionet_layer_ip.Host.next_hop6_at_loop.fixpoint_induct (ipMem R MB)
    cfg count routeCount routes destination now rows
    (motive := fun loop => ∀ index result, loop index = ok result →
      ∀ address, result = some address → ∃ octets, address = .V6 octets)
  · exact Loop.answers_admissible1 _
  · intro loop ih index result run address isSome
    subst result
    dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      simp only [lift, bind_ok] at run
      split at run
      · exact ipv6_address_some run
      · obtain ⟨next, _, rest⟩ := Library.bind_ok_inv run
        exact ih next (some address) rest address rfl
    · split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨route, _, run⟩ := Library.bind_ok_inv run
        cases route with
        | none =>
          by_cases noGateway : cfg.gateway6 = 0#u128
          · simp [noGateway] at run
          · simp only [noGateway, ↓reduceIte] at run
            exact ipv6_address_some run
        | some gateway => exact ipv6_address_some run
      · split at run
        · cases Library.ok_inj run
        · exact ipv6_address_some run

private theorem ipv6_route_returns_v6 {ip : StackDriven.IpState R MB} {destination : U128}
    {address : addresses.Address}
    (run : fictionet_layer_ip.Host.next_hop6 (ipMem R MB) ip.host destination =
      ok (some address)) : ∃ octets, address = .V6 octets := by
  unfold fictionet_layer_ip.Host.next_hop6 fictionet_layer_ip.Host.next_hop6_at at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · exact ipv6_address_some run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact ipv6_address_some run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact ipv6_address_some run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact ipv6_route_loop_returns_v6 _ _ _ _ _ _ _ _ _ run

/-- A ready IPv6 header keeps the destination's address family at its
next hop, including a selected static route or a cached gateway. -/
theorem ip_ready_v6_next_hop
    {ip next : StackDriven.IpState R MB} {request : IpSend U32 Unit}
    {header : layer.Header (Frame U32)} {destination : Std.Array U8 16#usize}
    (family : request.destination = .V6 destination)
    (ready : (ipLayer R MB).header ip request = ok (.Now header, next)) :
    ∃ octets, header.requested.next_hop = .V6 octets := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) ip request = _ at ready
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at ready
  obtain ⟨answer, read, returned⟩ := Library.bind_ok_inv ready
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj returned
  cases (IpEffect.header_for_effect (ipMem R MB) _ _ _).mp read with
  | unspecified v4 _ _ _ _ _ | held v4 _ _ _ _ _ | anyIp v4 _ _ _ _ _ _ =>
    rw [family] at v4
    cases v4
  | v6 _ hop prepared =>
    cases IpEffect.header_to_to_run prepared
    cases (IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mp hop with
    | fits route _ _ =>
      cases (IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | unspecified _ _ read => exact ipv6_route_returns_v6 read
        | cached _ _ made => exact ipv6_address_some (by rw [made, bind_ok])
        | lookup _ _ found =>
          cases found with
          | held _ read | anyIp _ _ read => exact ipv6_route_returns_v6 read
  | v6Refused _ hop =>
    cases (IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mp hop with
    | refused route =>
      cases (IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ found => cases found with | later _ _ turned => exact absurd turned IpLayerTop.notOwnAnswer6_ne_now

theorem ip_ready_next_hop_disabled
    {s : fictionet_stack.Stack R MB} {ip : StackDriven.IpState R MB}
    {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (disabled : LinkEffect.v6DisabledHop s.link request.destination)
    (ready : (ipLayer R MB).header s.ip request = ok (.Now header, ip)) :
    LinkEffect.v6DisabledHop s.link header.requested.next_hop := by
  obtain ⟨⟨_, family⟩, small⟩ := disabled
  exact ⟨ip_ready_v6_next_hop family ready, small⟩

/-- The native payload limits include enough room for a header of either
IP family within the device MTU. -/
def IpPayloadFitsMtu (ip : StackDriven.IpState R MB) : Prop :=
  20 + ip.host.payload_max.1.val ≤ ip.host.config.mtu.val ∧
  40 + ip.host.payload_max.2.val ≤ ip.host.config.mtu.val

theorem IpPayloadFitsMtu.of_payloadMax
    {ip : StackDriven.IpState R MB} {cfg e4 e6 g4 g6 q}
    (cfgEq : ip.host.config = cfg) (floor : 576 ≤ cfg.mtu.val)
    (pmax : IpLayerSend.PayloadMax cfg e4 e6 g4 g6 ip q) :
    IpPayloadFitsMtu ip := by
  unfold IpPayloadFitsMtu
  rw [cfgEq, pmax.payload4, pmax.payload6]
  have low := pmax.mtu6_floor
  have high := pmax.mtu6_le
  omega

theorem IpPayloadFitsMtu.of_ipInv
    {ip : StackDriven.IpState R MB} {cfg e4 e6 g4 g6 q}
    (live : IpLayerSend.IpInv (ipMem R MB) cfg e4 e6 g4 g6 ip q) :
    IpPayloadFitsMtu ip := by
  refine IpPayloadFitsMtu.of_payloadMax live.cfgEq ?_ live.pmax
  have configFloor := live.cfgOk.mtu_ge
  split at configFloor <;> omega

/-- The outgoing payload and the native header fit the Link MTU on bare IP. -/
theorem bare_ip_offer_fits_link_of_payload_bounds
    {T B G C O X U P Rows Addr : Type}
    {s : StackDriven.State R MB T B G C O X U P Rows Addr}
    {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (own : StackDriven.Own s) (medium : s.stack.link.medium = .Ip)
    (payload : IpPayloadFitsMtu s.stack.ip)
    (ready : (ipLayer R MB).header s.stack.ip request = ok (.Now header, s.stack.ip)) :
    ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop := by
  obtain ⟨mtu4, mtu6⟩ := own.ip_fits_link medium
  have mtu : (LinkEffect.sendMtu s.stack.link header.requested.next_hop).val = s.stack.ip.host.config.mtu.val := by
    cases header.requested.next_hop
    · exact mtu4
    · exact mtu6
  apply not_lt.mpr
  refine Nat.le_trans (StackGlue.ip_ready_bytes_le s.stack request header ready) ?_
  rw [mtu]
  cases request.destination
  · exact payload.1
  · exact payload.2

/-- A full static IP relation supplies the payload bounds for a bare-IP offer. -/
theorem bare_ip_offer_fits_link
    {T B G C O X U P Rows Addr : Type}
    {s : StackDriven.State R MB T B G C O X U P Rows Addr}
    {cfg e4 e6 g4 g6 q} {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (own : StackDriven.Own s) (medium : s.stack.link.medium = .Ip)
    (ip : IpLayerSend.IpInv (ipMem R MB) cfg e4 e6 g4 g6 s.stack.ip q)
    (ready : (ipLayer R MB).header s.stack.ip request = ok (.Now header, s.stack.ip)) :
    ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop :=
  bare_ip_offer_fits_link_of_payload_bounds own medium (IpPayloadFitsMtu.of_ipInv ip) ready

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
#print axioms ip_ready_v6_next_hop
#print axioms ip_ready_next_hop_disabled
#print axioms ip_ready_next_hop_enabled
#print axioms IpPayloadFitsMtu.of_ipInv
#print axioms bare_ip_offer_fits_link_of_payload_bounds
#print axioms bare_ip_offer_fits_link
#print axioms ip_live_wrap_length

end StackGlue.Poll
