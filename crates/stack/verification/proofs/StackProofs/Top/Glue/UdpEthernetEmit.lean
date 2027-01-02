import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Driven.EmitLower
import StackProofs.Top.Glue.EthernetWrap
import StackProofs.Top.Glue.EthernetSlices
import CoreProofs.Lemmas.CountedLength

/-! # Emitting a prepared UDP packet on Ethernet -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_layer_link fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

open StackDriven.Prepare (ifaceEmit ipLayer ipTakes ipLearns linkTold networkTakes)
open StackEffect.Tx (ipMem)

variable {im : IpMemory} {T B G C O X U P D A : Type}

/-- The two emitters write the same Ethernet frame, including padding, and
advance the turn to TCP. The IPv6 path also reads back the Link deadline. -/
theorem emit_udp_eth_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : stackOn! lm im) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u next : fictionet_layer_udp.Udp X U P D A) (turn offered holder : layer.Turn)
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (plan : tx.EthPlan) (headerLen least : Usize)
    (input payload udpBytes ipPacket ipWire packet frame output : Slice U8)
    (putUdp putIp putFrame : Slice U8 → Slice U8) (ip link : _)
    (medium : s.link.medium = .Ethernet)
    (selected : offered = .Second)
    (roomLink : HEADER ≤ plan.hdr_len) (roomIp : plan.hdr_len ≤ plan.total)
    (frameFits : plan.total ≤ plan.frame_len) (grant : plan.frame_len = input.len)
    (payloadPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) input { start := plan.hdr_len, «end» := plan.total } =
      ok (payload, putUdp))
    (emit : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
      udp u s.last_now payload = ok (next, udpBytes))
    (ipPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) (putUdp udpBytes)
      { start := HEADER, «end» := plan.total } = ok (ipPacket, putIp))
    (ipHeader : (ipLayer im).header s.ip plan.ip_request =
      ok (.Now ⟨headerLen, plan.link_request, least⟩, s.ip))
    (linkHeader : lm.takes.LayerInst.header s.link plan.link_request =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, s.link))
    (chosen : Link.destination_for_send lm.mem s.link plan.link_request.next_hop = ok (some plan.mac, s.link))
    (ipWrap : (ipLayer im).wrap s.ip s.last_now plan.ip_request ipPacket = ok (ip, ipWire))
    (ipWireLen : ipWire.length = ipPacket.length)
    (packetPrefix : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (putIp ipWire) { «end» := plan.total } = ok (packet, putFrame))
    (linkWrap : Link.wrap_resolved lm.mem s.link s.last_now plan.link_request plan.mac packet = ok (link, frame))
    (frameLen : frame.length = plan.total.val)
    (pad : (if plan.total < plan.frame_len then do
        let (tail, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
          (putFrame frame) { start := plan.total }
        let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (back zeros)
      else ok (putFrame frame)) = ok output) :
    let linkDue :=
      match plan.link_request.next_hop with
      | .V4 _ => s.link_due
      | .V6 _ => if link.due < link.arp_due then link.due else link.arp_due
    tx.Stack.emit_udp_eth lm.mem im.mem udp s u plan input =
      ok ({ s with link, ip, link_due := linkDue, turn := .First }, next, output) ∧
    ifaceEmit tcp udp lm im
      ⟨⟨s.link, s.ip, pending⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, offered, holder⟩,
        .Upper plan.hdr_len plan.ip_request plan.total⟩ s.last_now input =
      ok (⟨⟨link, ip, pending⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .First, offered, holder⟩,
        .Nothing⟩, output) := by
  subst selected
  have udpLen := (Counted.len_index_mut_range payloadPart).2.2 udpBytes
  have ipLen := (Counted.len_index_mut_range ipPart).2.2 ipWire
  have wireLen := (Counted.len_index_mut_range_to packetPrefix).2.2 frame
  have fullLen : (putFrame frame).len = plan.frame_len := by
    apply UScalar.eq_of_val_eq
    simpa only [Slice.len_val, grant] using wireLen.trans (ipLen.trans udpLen)
  have room : plan.total.val ≤ (putUdp udpBytes).length := by
    rw [udpLen, ← Slice.len_val, ← grant]
    exact frameFits
  obtain ⟨prefixPacket, inner, putPrefix, putInner, putRange, prefixRun, tailRun, rangeRun, edited⟩ :=
    edit_inside_prefix (putUdp udpBytes) HEADER plan.total (le_trans roomLink roomIp) room
  rw [ipPart, ok.injEq, Prod.mk.injEq] at rangeRun
  obtain ⟨rfl, rfl⟩ := rangeRun
  obtain ⟨back, editedRun, editedBack⟩ := edited ipWire ipWireLen
  rw [packetPrefix, ok.injEq, Prod.mk.injEq] at editedRun
  obtain ⟨rfl, rfl⟩ := editedRun
  have backEq := editedBack frame frameLen
  have networkWrap := ethernet_network_wrap_eq s pending plan.ip_request
    ⟨headerLen, plan.link_request, least⟩ plan.mac prefixPacket ipPacket ipWire ip putInner
    medium ipHeader linkHeader chosen tailRun ipWrap
  simp only [linkWrap, bind_ok, uncurry_apply_pair] at networkWrap
  have padRange := StackDriven.Prepare.tail_frame (putFrame frame) plan.total
  rw [fullLen] at padRange
  have grantFits : plan.frame_len ≤ input.len := le_of_eq grant
  have padWith {S : Type} (f : Slice U8 → S) :
      (if plan.total < plan.frame_len then do
          let (tail, back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (putFrame frame) { start := plan.total }
          let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
          ok (f (back zeros))
        else ok (f (putFrame frame))) = ok (f output) := by
    by_cases short : plan.total < plan.frame_len
    · simp only [short, ↓reduceIte] at pad ⊢
      obtain ⟨⟨tail, back⟩, sliced, filled⟩ := Library.bind_ok_inv pad
      simp only [uncurry_apply_pair] at filled
      obtain ⟨zeros, cleared, written⟩ := Library.bind_ok_inv filled
      rw [ok.injEq] at written
      simp only [sliced, bind_ok, uncurry_apply_pair, cleared, written]
    · simp only [short, ↓reduceIte, ok.injEq] at pad ⊢
      rw [pad]
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap
      (ipMem im) s.ip s.last_now plan.ip_request ipPacket = _ at ipWrap
    unfold ipMem at ipWrap
    unfold tx.Stack.emit_udp_eth
    cases plan.link_request.next_hop <;>
      simp only [roomLink, roomIp, frameFits, grantFits, decide_true, Bool.and_self, ↓reduceIte,
        payloadPart, emit, ipPart, ipWrap, packetPrefix, linkWrap, padRange, bind_ok,
        uncurry_apply_pair, Bool.false_eq_true, Stack.sync_link_due]
    · exact padWith (fun bytes => ({ s with link, ip, turn := .First }, next, bytes))
    · by_cases due : link.due < link.arp_due
      · simp only [due, ↓reduceIte, bind_ok]
        exact padWith (fun bytes => ({ s with link, ip, link_due := link.due, turn := .First }, next, bytes))
      · simp only [due, ↓reduceIte, bind_ok]
        exact padWith (fun bytes => ({ s with link, ip, link_due := link.arp_due, turn := .First }, next, bytes))
  · change layer.Chain.Insts.Fictionet_coreLayerLayer.wrap (ipTakes im) (ipLayer im)
      lm.takes linkTold (ipLearns im) ⟨s.link, s.ip, pending⟩ s.last_now plan.ip_request
        prefixPacket = _ at networkWrap
    unfold ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit layer.emit_through
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit
    simp only [payloadPart, emit, prefixRun, networkWrap, ← backEq, fullLen, bind_ok,
      uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [padWith (fun bytes => (layer.Chain.mk link ip pending,
      layer.Pair.mk t fictionet_layer_tcp.PROTOCOL next fictionet_layer_udp.PROTOCOL .First .Second holder,
      (layer.Pending.Nothing : layer.Pending (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)), bytes)), bind_ok]
    rfl

#print axioms emit_udp_eth_eq

end StackGlue
