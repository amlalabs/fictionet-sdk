import LinkLayer.Top.Constants
import IpLayer.Top.HeaderMost
import IpLayer.Top.Pads
import IpLayer.Top.Rfc.PreparedRefusal
import LinkLayer.Top.HeaderMost
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollNetTraceWrapBehind
import StackProofs.Top.Glue.PollPublicPollJoinStill

/-! # The size that Link and IP name when they refuse a packet of a transport

IP names what the path carries (`RoutedInv.header_most`), and Link its MTU for the next hop, of which IP takes its header off.
So either way the packet is longer, and the size is no less than the floor of a path (`network_most`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- What Link takes for a hop is no less than the device takes, or than every IPv6 link must take. -/
private theorem PublicReached.send_mtu (reached : PublicReached p state m) {hop : fictionet_core.addresses.Address}
    (on : ¬ LinkEffect.v6DisabledHop state.ifaceState.stack.link hop) :
    min m.base.mtu.val 1280 ≤ (LinkEffect.sendMtu state.ifaceState.stack.link hop).val := by
  have mtu := reached.link_device_mtu
  cases hop with
  | V4 => exact (Nat.min_le_left ..).trans_eq (congrArg UScalar.val mtu).symm
  | V6 a =>
    have six : 1280 ≤ m.base.mtu.val := by
      by_contra small
      exact on ⟨⟨a, rfl⟩, by rw [mtu, UScalar.lt_equiv, LinkConstants.min_link_mtu_val]; omega⟩
    refine (Nat.min_le_right ..).trans ?_
    obtain ⟨_, -, held⟩ := reached.link_log_held
    cases medium : m.base.medium with
    | Ip =>
      simp only [medium, configuredLinkLogRelForMedium] at held
      have same := (LinkLayerForm.BareIpLogRel.outgoing_mtus held.1).2.2.2.1
      exact (mtu ▸ six).trans_eq (congrArg UScalar.val same).symm
    | Ethernet =>
      simp only [medium, configuredLinkLogRelForMedium, six, ↓reduceIte] at held
      exact (LinkLayerTop.mtu6_least held.1 :)

theorem PublicReached.network_most (reached : PublicReached p state m) {lower next : Network p.link p.ip}
    (ip : lower.upper = state.ifaceState.stack.ip)
    (link : lower.lower.device_mtu = state.ifaceState.stack.link.device_mtu)
    (six : lower.lower.nd.link_mtu = state.ifaceState.stack.link.nd.link_mtu)
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {most : U32}
    (run : (networkStill p.link p.ip).LayerInst.header lower request = ok (.Never (.TooLarge most), next)) :
    IpLayerTop.OverMost m.base.ipCfg.mtu.val request most := by
  obtain ⟨_, _, _, _, _, st, at_⟩ : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      state.ifaceState.stack.ip m.ipLog m.ipEvents := by
    rcases reached.lower.lower with staged | still
    · exact staged.ip
    · exact still.ip
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipStill p.ip) (ipStill p.ip).LayerInst
    p.link.takes StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns p.ip) lower request =
      _ at run
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through at run
  obtain ⟨⟨_, _, _⟩, run, same⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, _⟩ := same
  obtain ⟨⟨answer, _⟩, header, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain rfl := ip_header_keeps_ip header
  have ready : fictionet_layer_ip.Host.header_for (ipMem p.ip) lower.upper.host request = ok answer := by
    obtain ⟨_, read, same⟩ := Library.bind_ok_inv header
    rw [read, (Library.ok_pair_inj same).1]
  rw [ip] at ready
  cases answer with
  | Later => cases (Prod.mk.inj (Library.ok_inj run)).1
  | Never =>
    cases (Prod.mk.inj (Library.ok_inj run)).1
    rw [← at_.mtu_eq_base]
    exact at_.inv.routed.header_most at_.aged
      (at_.mtu_eq_base ▸ IpLayerTop.ipNativeRoutedRuns_floor4 at_.runsInit) ready
  | Now head =>
    obtain ⟨⟨answer, _⟩, linked, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases answer with
    | Later => cases (Prod.mk.inj (Library.ok_inj run)).1
    | Now =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run <;> cases (Prod.mk.inj (Library.ok_inj run)).1
    | Never why =>
      obtain ⟨told, forward, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_inj run)).1
      change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.forward_prepared_refusal
        (ipMem p.ip) _ why head.len = _ at forward
      cases why with
      | TooLarge limit =>
        obtain ⟨_, again, less⟩ := IpLayerTop.prepared_size_refusal_rfc (ipMem p.ip) lower.upper limit head.len
        cases Library.ok_inj (again.symm.trans forward)
        obtain ⟨on, rfl, over⟩ := LinkLayerTop.header_most linked
        have same : LinkEffect.sendMtu lower.lower = LinkEffect.sendMtu state.ifaceState.stack.link := by
          funext hop; cases hop <;> assumption
        have least := reached.send_mtu (hop := head.requested.next_hop) (by rwa [LinkEffect.v6DisabledHop, ← link])
        rw [same] at less over
        have bytes := (IpLayerPads.header_shape _ state.ifaceState.stack.ip request head ready).2.2
        have ip := m.base.ipMtu
        have mtu := (congrArg UScalar.val at_.mtu_eq_base).trans ip
        have floor := (nativeConfigOk_mtu4_ge_68 at_.inv.cfgOk).1
        unfold FictionetSpec.Ip.Host.RefusedPayloadLimit at less
        unfold IpLayerTop.OverMost
        cases to_ : request.destination with
        | V4 => have len := IpLayerTop.header_len4 ⟨_, to_⟩ ready; dsimp only; omega
        | V6 => have len := IpLayerTop.header_len6 to_ ready; dsimp only; omega
      | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => cases Library.ok_inj forward

end StackGlue.Poll
