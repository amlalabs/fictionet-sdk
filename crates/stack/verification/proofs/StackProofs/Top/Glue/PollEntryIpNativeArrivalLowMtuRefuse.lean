import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Lemmas.IpLessons

/-! The room for a reassembly at any MTU, and what a host is addressed by, which does not read its MTU. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuRefuse

variable {im : IpMemory}

/-- Unconditional RFC 1122 reassembly buffer payload capacity `556 ≤ data_max`
across the entire native `68..65535` range. -/
theorem IpNativeEvolvedInv.data_max_ge_556
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    556 ≤ s.reasm.data_max.val := by
  have := h.data_room_576; omega

theorem hostOf_with_mtu_addressed4 (c : Config) (m : Usize) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (p : List UInt8) (lc : StackBoundary.LinkCast) :
    Addressed4 (hostOf { c with mtu := m } e4 e6 g4 g6) p lc ↔
      Addressed4 (hostOf c e4 e6 g4 g6) p lc := by
  rfl

end NativeArrivalLowMtuRefuse

#print axioms IpNativeEvolvedInv.data_max_ge_556
#print axioms hostOf_with_mtu_addressed4

end StackGlue.Poll
