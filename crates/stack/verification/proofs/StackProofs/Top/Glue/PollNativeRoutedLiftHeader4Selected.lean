import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4HeaderReplay
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsAux
import StackProofs.Top.Glue.PollAnyIpSendEvent

/-! Native readback of an IPv4 header the host refuses for its route or its
size, on the routed IP invariant with any installed static routes: the earliest
longest-prefix row, the hop it gives, and the datagram the request describes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- On the reached cache, which holds no IPv4 route but the active Redirect, the
first hops of an IPv4 request are exactly the native hop of the selected row. -/
theorem ipNativeRouted_firstHop4_selected
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State} {rq : IpSend U32 Unit}
    {sa da : Array U8 4#usize} {selected : Option U32} {clock : U64}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (ordered : OrderedRoute4Match r4 (core.num.U32.from_be_bytes da).bv clock.val selected)
    (pay hop : List UInt8) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
        (senderOf c e4 e6 r4 r6 clock rq)) q.paths (sendKey (sendOf rq pay)) hop ↔
      ∃ y, senderHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) clock selected (core.num.U32.from_be_bytes sa)
        (core.num.U32.from_be_bytes da) rq.tos = some y ∧ hop = natBytes 4 y.val := by
  have noRow : r4 = [] → selected = none := by
    intro empty
    cases selected with
    | none => rfl
    | some gateway =>
      have row := ordered.toLongestPrefixRoute4
      rw [empty] at row
      obtain ⟨_, member, _⟩ := row
      cases member
  have key : sendKey (sendOf rq pay) = ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val,
      natBytes 4 (core.num.U32.from_be_bytes da).val, rq.tos.val⟩ := by
    simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, source, destination,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, ← u32_from_be_bytes_wire]
  rw [key, senderOf_v4 source destination]
  exact firstHop4_sender (firstHop_hostConfigWithStatic_iff_hop4Routed inv.paths
    (redirUnicast_of_host inv.redirGateway) noStale selected noRow _ _ _ hop)

#print axioms ipNativeRouted_firstHop4_selected

end StackGlue.Poll
