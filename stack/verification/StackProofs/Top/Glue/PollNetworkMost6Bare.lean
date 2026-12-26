import LinkLayer.Top.Constants
import IpLayer.Top.HeaderMost6
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollNetworkMost4
import StackProofs.Top.Glue.PollNetTraceLinkBareIp
import StackProofs.Top.Glue.PollSegmentsPlaced

/-! # IPv6 refusals on bare IP when the link supports IPv6 -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- On bare IP at the IPv6 minimum MTU or above, size and local network refusals can only come from IP. -/
private theorem PublicReached.bare_ipv6_refusal (reached : PublicReached p state m)
    (own : StackDriven.Own
      (⟨unlimitedStack state.ifaceState.stack, ⟨state.sockets.tcp.host, state.sockets.udp.udp⟩⟩ :
        StackDriven.State p.R p.MB p.TM p.B p.G p.C p.O p.UM p.U p.P p.Rows p.Addr))
    (bare : state.ifaceState.stack.link.medium = .Ip) (device : 1280 ≤ m.base.mtu.val)
    {pending} {next : Network p.R p.MB}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {why : fictionet_interface_datagrams.SendRefusal}
    {d : Std.Array U8 16#usize} (six : request.destination = .V6 d)
    (run : (networkStill p.R p.MB).LayerInst.header
      ⟨(unlimitedStack state.ifaceState.stack).link, state.ifaceState.stack.ip, pending⟩ request = ok (.Never why, next)) :
    (why ≠ .LocalNetwork) ∧
      ∀ most, why = .TooLarge most → most.val < request.payload.val ∧ 1280 ≤ most.val + 40 := by
  have ipRel : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      state.ifaceState.stack.ip m.ipLog m.ipEvents := by
    rcases reached.lower.lower with staged | still
    · exact staged.ip
    · exact still.ip
  have payload := ipRel.egressMtu.payload
  obtain ⟨_, _, _, _, _, st, at_⟩ := ipRel
  have normal := run
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipStill p.R p.MB) (ipStill p.R p.MB).LayerInst
    StackDriven.Prepare.linkTakes StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns p.R p.MB)
    ⟨(unlimitedStack state.ifaceState.stack).link, state.ifaceState.stack.ip, pending⟩ request = _ at run
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through at run
  obtain ⟨⟨_, _, _⟩, run, same⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, _⟩ := same
  obtain ⟨⟨answer, _⟩, header, made⟩ := Library.bind_ok_inv run
  obtain rfl := ip_header_keeps_ip header
  have ready : fictionet_layer_ip.Host.header_for (ipMem p.R p.MB) state.ifaceState.stack.ip.host request = ok answer := by
    obtain ⟨_, read, same⟩ := Library.bind_ok_inv header
    rw [read, (Library.ok_pair_inj same).1]
  cases answer with
  | Later => cases (Prod.mk.inj (Library.ok_inj made)).1
  | Never refused =>
    cases (Prod.mk.inj (Library.ok_inj made)).1
    refine ⟨fun is => IpLayerTop.header_not_local6 six (is ▸ ready), fun most is => ?_⟩
    have bound := at_.inv.routed.header_most6 at_.aged six (is ▸ ready)
    rw [at_.mtu_eq_base, m.base.ipMtu, Nat.min_eq_right device] at bound
    exact bound
  | Now head =>
    have enabled : ¬ LinkEffect.v6DisabledHop (unlimitedStack state.ifaceState.stack).link head.requested.next_hop := by
      rintro ⟨_, off⟩
      change state.ifaceState.stack.link.device_mtu.val < _ at off
      rw [reached.link_device_mtu] at off
      have off : m.base.mtu.val < 1280 := by
        change m.base.mtu.val < fictionet_layer_link.nd.MIN_LINK_MTU.val at off
        rwa [LinkConstants.min_link_mtu_val] at off
      exact (Nat.not_lt_of_ge device) off
    have fits := bare_ip_offer_fits_link_of_payload_bounds own bare payload header
    have joined := StackGlue.bare_network_header (unlimitedStack state.ifaceState.stack) pending request head bare header enabled fits
    change (networkStill p.R p.MB).LayerInst.header
      ⟨(unlimitedStack state.ifaceState.stack).link, state.ifaceState.stack.ip, pending⟩ request = _ at joined
    cases (Library.ok_pair_inj (joined.symm.trans normal)).1

/-- The native bare-IP refusal bound in the form used by the transport turn. -/
private theorem PublicReached.turn_bare_ipv6_refusal (reached : PublicReached p state m)
    {isIp : Bool} (medium : isIp = isIpMediumBool state.ifaceState.stack.link.medium)
    (own : isIp = true → StackDriven.Own
      (⟨unlimitedStack state.ifaceState.stack, ⟨state.sockets.tcp.host, state.sockets.udp.udp⟩⟩ :
        StackDriven.State p.R p.MB p.TM p.B p.G p.C p.O p.UM p.U p.P p.Rows p.Addr))
    {pending} {next : Network p.R p.MB}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {why : fictionet_interface_datagrams.SendRefusal}
    (run : (networkStill p.R p.MB).LayerInst.header
      ⟨(unlimitedStack state.ifaceState.stack).link, state.ifaceState.stack.ip, pending⟩ request = ok (.Never why, next)) :
    BareIpv6Refusal m.base.ipCfg.mtu.val m.base.linkCfg.bareIp request why := by
  rintro bare large ⟨_, six⟩
  have native : state.ifaceState.stack.link.medium = .Ip := by
    rw [reached.lower.medium]
    rw [reached.bareIp] at bare
    cases is : m.base.medium <;> simp [is] at bare ⊢
  have bareTurn : isIp = true := medium.trans (native.symm ▸ (rfl : isIpMediumBool .Ip = true))
  exact reached.bare_ipv6_refusal (own bareTurn) native (m.base.ipMtu ▸ large) six run

/-- Join the refused request to the transport step that offered it. -/
theorem PublicReached.turn_one_send (reached : PublicReached p state m)
    {isIp : Bool} (medium : isIp = isIpMediumBool state.ifaceState.stack.link.medium)
    (own : isIp = true → StackDriven.Own
      (⟨unlimitedStack state.ifaceState.stack, ⟨state.sockets.tcp.host, state.sockets.udp.udp⟩⟩ :
        StackDriven.State p.R p.MB p.TM p.B p.G p.C p.O p.UM p.U p.P p.Rows p.Addr))
    {pending} {Bl Ab Rq Ur Rf Q A : Type}
    {H : List (Machines.Calls.Ev Bl Ab Rq Ur
      (fictionet_interface_datagrams.IpSend U32 Unit) Rf Q A fictionet_interface_datagrams.SendRefusal)}
    (one : (Machines.Calls.downs H).length ≤ 1)
    (named : ∀ why, .unsent why ∈ H → ∃ rq next, .down (.request rq) ∈ H ∧
      (networkStill p.R p.MB).LayerInst.header
        ⟨(unlimitedStack state.ifaceState.stack).link, state.ifaceState.stack.ip, pending⟩ rq = ok (.Never why, next)) :
    OneSend m.base.ipCfg.mtu.val m.base.linkCfg.bareIp H := by
  refine ⟨one, fun why here => ?_⟩
  obtain ⟨rq, _, there, header⟩ := named why here
  exact ⟨rq, there, fun most same => reached.network_most4 rfl rfl (same ▸ header),
    reached.turn_bare_ipv6_refusal medium own header⟩

end StackGlue.Poll
