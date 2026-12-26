import IpLayer.Top.HeaderMost4
import IpLayer.Top.Pads
import IpLayer.Top.Rfc.PreparedRefusal
import LinkLayer.Top.HeaderMost4
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollNetTraceWrapBehind
import StackProofs.Top.Glue.PollPublicPollJoinStill

/-! # The size that Link and IP name when they refuse an IPv4 packet of a transport

IP names what the path carries (`RoutedInv.header_most4`), and Link the MTU of the device, of which IP takes its header off.
So either way the packet is longer, and the size is no less than the floor of a path (`network_most4`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

theorem PublicReached.network_most4 (reached : PublicReached p state m) {lower next : Network p.R p.MB}
    (ip : lower.upper = state.ifaceState.stack.ip)
    (link : lower.lower.device_mtu = state.ifaceState.stack.link.device_mtu)
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {most : U32}
    (run : (networkStill p.R p.MB).LayerInst.header lower request = ok (.Never (.TooLarge most), next)) :
    IpLayerTop.Over4 m.base.ipCfg.mtu.val request most := by
  intro four
  obtain ⟨_, _, _, _, _, st, at_⟩ : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      state.ifaceState.stack.ip m.ipLog m.ipEvents := by
    rcases reached.lower.lower with staged | still
    · exact staged.ip
    · exact still.ip
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipStill p.R p.MB) (ipStill p.R p.MB).LayerInst
    StackDriven.Prepare.linkTakes StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns p.R p.MB) lower request =
      _ at run
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through at run
  obtain ⟨⟨_, _, _⟩, run, same⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, _⟩ := same
  obtain ⟨⟨answer, _⟩, header, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain rfl := ip_header_keeps_ip header
  have ready : fictionet_layer_ip.Host.header_for (ipMem p.R p.MB) lower.upper.host request = ok answer := by
    obtain ⟨_, read, same⟩ := Library.bind_ok_inv header
    rw [read, (Library.ok_pair_inj same).1]
  rw [ip] at ready
  cases answer with
  | Later => cases (Prod.mk.inj (Library.ok_inj run)).1
  | Never =>
    cases (Prod.mk.inj (Library.ok_inj run)).1
    rw [← at_.mtu_eq_base]
    exact at_.inv.routed.header_most4 at_.aged
      (at_.mtu_eq_base ▸ IpLayerTop.ipNativeRoutedRuns_floor4 at_.runsInit) ready four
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
        (ipMem p.R p.MB) _ why head.len = _ at forward
      cases why with
      | TooLarge limit =>
        obtain ⟨_, again, less⟩ := IpLayerTop.prepared_size_refusal_rfc (ipMem p.R p.MB) lower.upper limit head.len
        cases Library.ok_inj (again.symm.trans forward)
        obtain ⟨to_, four⟩ := four
        obtain ⟨rfl, over⟩ := LinkLayerTop.header_most4
          (IpLayerPads.header_for_ipv4_hop _ state.ifaceState.stack.ip request head four ready) linked
        have bytes := (IpLayerPads.header_shape _ state.ifaceState.stack.ip request head ready).2.2
        have len := IpLayerTop.header_len4 ⟨to_, four⟩ ready
        have mtu := reached.link_device_mtu
        have least := (nativeConfigOk_mtu4_ge_68 at_.inv.cfgOk).1
        have := m.base.ipMtu
        have := congrArg UScalar.val at_.mtu_eq_base
        unfold FictionetSpec.Ip.Host.RefusedPayloadLimit at less
        rw [link, mtu] at less over
        omega
      | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => cases Library.ok_inj forward

end StackGlue.Poll
