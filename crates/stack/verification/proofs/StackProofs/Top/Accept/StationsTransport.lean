import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4HeaderReplay
import StackProofs.Top.Accept.StationsNextHop
import StackProofs.Top.Glue.PollNativeTransportRouteHistory

/-! # The hop of a TCP segment or a UDP datagram

For each, IP chooses the hop in the call that writes the frame (`NativeWrap4Selected`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost IpLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

open Classical in
/-- With no Redirect, the hop of a packet from an address held is the one the routes give at the time of the
choice. Without a row the time does not matter. -/
theorem nativeWrap4_right {c : Config} {e4 : List Cidr4} {own : List fictionet_core.addresses.Cidr}
    {rs : List given.GivenRoute} {rows : List routes.Route4} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {lookup : U64} {selected : Option U32} {clock : Int} {sa da : Std.Array U8 4#usize} {hop router : U32}
    (few : rs.length ≤ 8) (sizes : ∀ e ∈ e4, e.«prefix».val ≤ 32) (soon : clock.toNat / 1000 < U64.max)
    (gateway : c.gateway4 = (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE).gateway4)
    (now : rowsOf (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE) ≠ [] → lookup.val = clock.toNat / 1000)
    (same : ∀ row, row ∈ rows ↔ row ∈ rowsOf (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE))
    (chosen : NativeWrap4Selected c e4 rows router none rq hd lookup selected)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (goes : hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes hop))
    (held : e4.any (fun e => e.address == core.num.U32.from_be_bytes sa) = true) :
    let src := core.num.U32.from_be_bytes sa
    let dst := core.num.U32.from_be_bytes da
    if GoesDirect (netsOf e4) src.val dst.val then
      hop = dst
    else NextHop (netsOf e4) rs clock src.val dst.val hop.val ∧ bcastHop4 e4 hop = false := by
  obtain ⟨sa', da', hop', source', destination', row, ran, goes'⟩ := chosen
  cases source.symm.trans source'
  cases destination.symm.trans destination'
  have is : hop = hop' := by
    have octets := addresses.Address.V4.inj (goes.symm.trans goes')
    rw [← AddressOctets.u32_from_to hop, octets, AddressOctets.u32_from_to]
  subst is
  rw [senderHop4, takenSender4_of_held held, Bool.false_and, ite_eq_right Bool.false_ne_true,
    hop4Routed_of_routed (.inl rfl)] at ran
  refine hop4_right few sizes soon gateway (longest4_same_rows same (OrderedRoute4Match.toLongestPrefixRoute4 ?_)) ran
  by_cases none : rowsOf (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE) = []
  · obtain rfl : rows = [] := List.eq_nil_iff_forall_not_mem.mpr fun r inside => by simp [same, none] at inside
    cases selected with
    | none => exact fun _ no => nomatch no
    | some => obtain ⟨_, _, ⟨there, -⟩, -⟩ := row; cases there
  · exact now none ▸ row

#print axioms nativeWrap4_right

end StackAccept
