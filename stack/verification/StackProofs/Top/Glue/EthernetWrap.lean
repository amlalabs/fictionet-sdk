import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.tx_Stack_emit_udp_eth
import LinkLayer.Inv.State.Memory
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.StationSend.Lookup

/-! # Reusing the prepared Ethernet destination when wrapping -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link fictionet_stack

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTakes linkTold networkTakes)
open StackEffect.Tx (linkMem)

private theorem wrap_resolved_eq (s : LinkLayerState.ArrayLink) (now : U64)
    (request : fictionet_interface_packets.Frame U32) (mac : Std.Array U8 6#usize) (out : Slice U8)
    (medium : s.medium = .Ethernet)
    (chosen : Link.destination_for_send linkMem s request.next_hop = ok (some mac, s)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap linkMem s now request out =
      Link.wrap_resolved linkMem s now request mac out := by
  have same : { s with medium := .Ethernet } = s := by rw [← medium]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  simp only [medium, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, same, chosen]

/-- The joined wrapper writes the same IP slice and uses the prepared MAC
when Link still resolves the request to that MAC without updating its state. -/
theorem ethernet_network_wrap_eq {R MB : Usize} (s : Stack R MB)
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (header : layer.Header (fictionet_interface_packets.Frame U32))
    (mac : Std.Array U8 6#usize) (input packet wire : Slice U8) (ip : _)
    (put : Slice U8 → Slice U8)
    (medium : s.link.medium = .Ethernet)
    (ipHeader : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip))
    (linkHeader : linkTakes.LayerInst.header s.link header.requested =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, s.link))
    (chosen : Link.destination_for_send linkMem s.link header.requested.next_hop = ok (some mac, s.link))
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      input { start := HEADER } = ok (packet, put))
    (ipWrap : (ipLayer R MB).wrap s.ip s.last_now request packet = ok (ip, wire)) :
    (networkTakes R MB).LayerInst.wrap ⟨s.link, s.ip, pending⟩ s.last_now request input =
      (do
        let (link, bytes) ← Link.wrap_resolved linkMem s.link s.last_now header.requested mac (put wire)
        ok (⟨link, ip, pending⟩, bytes)) := by
  change layer.Chain.Insts.Fictionet_coreLayerLayer.wrap (ipTakes R MB) (ipLayer R MB)
    linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, pending⟩ s.last_now request input = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.wrap layer.wrap_through
  rw [ipHeader, bind_ok]
  simp only [uncurry_apply_pair]
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    linkMem s.link header.requested = _ at linkHeader
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    (StackEffect.Tx.ipMem R MB) s.ip s.last_now request packet = _ at ipWrap
  simp only [linkHeader, bind_ok, uncurry_apply_pair, part, ipWrap]
  rw [wrap_resolved_eq s.link s.last_now header.requested mac (put wire) medium chosen]
  rw [Std.bind_assoc]
  congr 1
  funext ⟨link, bytes⟩
  change (do
    let (linkState, ipState, output) ← (ok (link, ip, bytes) : Result _)
    ok (layer.Chain.mk linkState ipState pending, output)) = ok (layer.Chain.mk link ip pending, bytes)
  simp only [bind_ok, uncurry_apply_pair]

private theorem written_header_length {packet frame : Slice U8}
    {dst src : Std.Array U8 6#usize} {kind : U16}
    (room : 14 ≤ packet.length)
    (run : write_header packet dst src kind = ok frame) :
    frame.length = packet.length := by
  obtain ⟨out, wrote, bytes⟩ := Library.ok_of_spec (LinkStationSend.write_header_spec packet dst src kind room)
  rw [run] at wrote
  cases Library.ok_inj wrote
  have kindLen : (core.num.U16.to_be_bytes kind).val.length = 2 := (core.num.U16.to_be_bytes kind).property
  have dstLen : dst.val.length = 6 := dst.property
  have srcLen : src.val.length = 6 := src.property
  change frame.val.length = packet.val.length
  rw [bytes]
  simp only [List.length_append, List.length_drop, dstLen, srcLen, kindLen]
  exact Nat.add_sub_of_le room

/-- A resolved Link wrap preserves the length of the borrowed frame. -/
theorem resolved_frame_length
    {link next : LinkLayerState.ArrayLink} {tick : U64}
    {request : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {packet frame : Slice U8} (room : 14 ≤ packet.length)
    (run : Link.wrap_resolved linkMem link tick request mac packet = ok (next, frame)) :
    frame.length = packet.length := by
  cases LinkEffect.wrap_resolved_to_run linkMem run with
  | bare => rfl
  | v4 _ _ _ write => exact written_header_length room write
  | v6 _ _ _ _ write => exact written_header_length room write

#print axioms ethernet_network_wrap_eq
#print axioms resolved_frame_length

end StackGlue
