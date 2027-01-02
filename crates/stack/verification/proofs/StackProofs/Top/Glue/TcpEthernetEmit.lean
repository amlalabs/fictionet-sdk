import IpLayer.Top.HostWrap
import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Driven.EmitLower
import StackProofs.Top.Glue.EthernetWrap
import StackProofs.Top.Glue.EthernetSlices
import CoreProofs.Lemmas.CountedLength
import LinkLayer.Top.Constants
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.StationSend
import FictionetStack.Groups.tx_EthPlan
import FictionetStack.Groups.tx_EthPlan_Insts_CoreCloneClone_clone

/-! # Emitting a prepared TCP packet on Ethernet -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_layer_link fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

open StackDriven.Prepare (ifaceEmit ipLayer ipTakes ipLearns linkTold networkTakes)
open StackEffect.Tx (ipMem)
open Machines.Calls (index_to_mut setSlice_eq)

private theorem whole_grant (input : Slice U8) :
    ∃ put, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      input { «end» := input.len } = ok (input, put) ∧
      ∀ bytes : Slice U8, bytes.length = input.length → put bytes = bytes := by
  obtain ⟨head, put, sliced, values, back⟩ := index_to_mut input input.len (by simp)
  have same : head = input := by
    apply Slice.ext
    simpa [List.slice, Slice.len_val, Slice.length] using values
  refine ⟨put, ?_, ?_⟩
  · rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, sliced, same]
  · intro bytes len
    apply Slice.ext
    rw [back, setSlice_eq (by simp [Slice.length, len])]
    simp [Slice.length, len]

/-- The IPv4 header write preserves the part of the grant beyond the IP packet. -/
private theorem ipv4_header_in_prefix
    (full packet frame : Slice U8) (stop : Usize) (put : Slice U8 → Slice U8)
    (dst src : Std.Array U8 6#usize)
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      full { «end» := stop } = ok (packet, put))
    (room : 14 ≤ stop.val) (fits : stop.val ≤ full.length)
    (write : write_header packet dst src IPV4 = ok frame)
    (frameLen : frame.length = stop.val) :
    write_header full dst src IPV4 = ok (put frame) := by
  obtain ⟨head, back, sliced, prefixVal, backVal⟩ := index_to_mut full stop fits
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, sliced] at part
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj part
  have prefixLen : head.length = stop.val := by
    change head.val.length = _
    simp [prefixVal, List.slice, Nat.min_eq_left fits]
  obtain ⟨onPrefix, wrotePrefix, prefixBytes⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.write_header_spec head dst src IPV4 (by rwa [prefixLen]))
  rw [write] at wrotePrefix
  have same := Library.ok_inj wrotePrefix
  subst onPrefix
  obtain ⟨onFull, wroteFull, fullBytes⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.write_header_spec full dst src IPV4 (Nat.le_trans room fits))
  rw [wroteFull]
  congr 1
  apply Slice.ext
  have fullFit : 0 + frame.val.length ≤ full.val.length := by
    simpa [Slice.length, frameLen] using fits
  rw [fullBytes, backVal, setSlice_eq fullFit]
  simp only [List.take_zero, List.nil_append, Nat.zero_add, Slice.length] at frameLen ⊢
  rw [frameLen, prefixBytes, prefixVal]
  simp only [List.slice, List.drop_zero, Nat.sub_zero, List.append_assoc]
  rw [List.drop_take]
  have splitTail := List.take_append_drop (stop.val - 14) (full.val.drop 14)
  rw [List.drop_drop, Nat.add_sub_cancel' room] at splitTail
  rw [splitTail]

variable {im : IpMemory} {T B G C O X U P D A : Type}

/-- The two emitters write the same Ethernet frame, including padding, and
advance the turn to UDP. The IPv6 path also reads back the Link deadline. -/
theorem emit_tcp_eth_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : stackOn! lm im) (t next : fictionet_layer_tcp.Tcp T B G C O)
    (u : fictionet_layer_udp.Udp X U P D A) (turn offered holder : layer.Turn)
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (plan : tx.EthPlan) (headerLen least : Usize)
    (input payload tcpBytes ipPacket ipWire packet frame output : Slice U8)
    (putTcp putIp putFrame : Slice U8 → Slice U8) (ip link : _)
    (bare : plan.ip_request.options.len = 0#u8) (medium : s.link.medium = .Ethernet)
    (selected : offered = .First)
    (roomLink : HEADER ≤ plan.hdr_len) (roomIp : plan.hdr_len ≤ plan.total)
    (frameFits : plan.total ≤ plan.frame_len) (grant : plan.frame_len = input.len)
    (payloadPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) input { start := plan.hdr_len, «end» := plan.total } =
      ok (payload, putTcp))
    (emit : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
      tcp t s.last_now payload = ok (next, tcpBytes))
    (ipPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) (putTcp tcpBytes)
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
    tx.Stack.emit_tcp_eth lm.mem im.mem tcp s t plan input =
      ok ({ s with link, ip, link_due := linkDue, turn := .Second }, next, output) ∧
    ifaceEmit tcp udp lm im
      ⟨⟨s.link, s.ip, pending⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, offered, holder⟩,
        .Upper plan.hdr_len plan.ip_request plan.total⟩ s.last_now input =
      ok (⟨⟨link, ip, pending⟩,
        ⟨next, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, .Second, offered, holder⟩,
        .Nothing⟩, output) := by
  subst selected
  have tcpLen := (Counted.len_index_mut_range payloadPart).2.2 tcpBytes
  have ipLen := (Counted.len_index_mut_range ipPart).2.2 ipWire
  have wireLen := (Counted.len_index_mut_range_to packetPrefix).2.2 frame
  have fullLen : (putFrame frame).len = plan.frame_len := by
    apply UScalar.eq_of_val_eq
    simpa only [Slice.len_val, grant] using wireLen.trans (ipLen.trans tcpLen)
  have room : plan.total.val ≤ (putTcp tcpBytes).length := by
    rw [tcpLen, ← Slice.len_val, ← grant]
    exact frameFits
  obtain ⟨prefixPacket, inner, putPrefix, putInner, putRange, prefixRun, tailRun, rangeRun, edited⟩ :=
    edit_inside_prefix (putTcp tcpBytes) HEADER plan.total (le_trans roomLink roomIp) room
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
  obtain ⟨putGrant, grantPart, grantBack⟩ := whole_grant input
  rw [← grant] at grantPart
  have outLen : output.length = input.length := by
    by_cases short : plan.total < plan.frame_len
    · simp only [short, ↓reduceIte] at pad
      obtain ⟨⟨tail, back⟩, sliced, fill⟩ := Library.bind_ok_inv pad
      obtain ⟨zeros, _, done⟩ := Library.bind_ok_inv fill
      rw [← Library.ok_inj done]
      exact (Counted.len_index_mut_range_from sliced).2 zeros |>.trans (wireLen.trans (ipLen.trans tcpLen))
    · simp only [short, ↓reduceIte, ok.injEq] at pad
      rw [← pad]
      exact wireLen.trans (ipLen.trans tcpLen)
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap
      (ipMem im) s.ip s.last_now plan.ip_request ipPacket = _ at ipWrap
    obtain ⟨host, rfl, hostWrap⟩ := IpLayerTop.wrap_iff.mp ipWrap
    replace ipWrap := (IpLayerTop.host_wrap_bare_iff bare).mp hostWrap
    unfold ipMem at ipWrap
    have linkRun := linkWrap
    unfold tx.Stack.emit_tcp_eth
    simp only [roomLink, roomIp, frameFits, grantFits, decide_true, Bool.and_self, ↓reduceIte,
      grantPart, payloadPart, emit, ipPart, ipWrap, bind_ok, uncurry_apply_pair]
    cases hop : plan.link_request.next_hop with
    | V4 a =>
      have wrapped := LinkEffect.wrap_resolved_to_run lm.mem linkWrap
      cases wrapped with
      | bare bare => rw [medium] at bare; cases bare
      | v6 _ v6 _ _ => rw [hop] at v6; cases v6
      | v4 _ _ kind write =>
        rw [hop] at kind
        have sameKind := (Library.ok_inj kind).symm
        rw [sameKind] at write
        have fullWrite := ipv4_header_in_prefix (putIp ipWire) (putInner ipWire) frame plan.total putFrame
          plan.mac s.link.address packetPrefix (by
            have bound : HEADER.val ≤ plan.total.val := le_trans roomLink roomIp
            simpa only [LinkConstants.header_val] using bound) (by
            rw [ipLen, tcpLen, ← Slice.len_val, ← grant]
            exact frameFits) write frameLen
        have ipv4Bytes : core.num.U16.to_be_bytes IPV4 = Std.Array.make 2#usize [8#u8, 0#u8] := by
          apply Std.Array.ext
          simp [core.num.U16.to_be_bytes, Std.Array.from_val, Std.Array.make,
            BitVec.toBEBytes, LinkStationSend.le16, IPV4]
          decide
        unfold write_header at fullWrite
        simp only [ipv4Bytes, lift, bind_ok] at fullWrite
        obtain ⟨⟨_, _⟩, dstField, rest⟩ := Library.bind_ok_inv fullWrite
        obtain ⟨_, dstWrite, rest⟩ := Library.bind_ok_inv rest
        obtain ⟨⟨_, _⟩, srcField, rest⟩ := Library.bind_ok_inv rest
        obtain ⟨_, srcWrite, rest⟩ := Library.bind_ok_inv rest
        obtain ⟨⟨_, _⟩, typeField, rest⟩ := Library.bind_ok_inv rest
        obtain ⟨_, typeWrite, rest⟩ := Library.bind_ok_inv rest
        have written := Library.ok_inj rest
        simp only [dstField, dstWrite, srcField, srcWrite, typeField, typeWrite, written, lift,
          bind_ok, uncurry_apply_pair, fullLen]
        have fast := padWith (fun bytes => ({ s with ip := { s.ip with host }, turn := .Second }, next, putGrant bytes))
        rw [grantBack output outLen] at fast
        exact fast
    | V6 a =>
      simp only [packetPrefix, linkRun, bind_ok, uncurry_apply_pair, Stack.sync_link_due]
      by_cases due : link.due < link.arp_due
      · simp only [due, ↓reduceIte, bind_ok]
        change (if plan.total < (putFrame frame).len then _ else _) = _
        rw [fullLen]
        have fast := padWith (fun bytes => ({ s with link, ip := { s.ip with host }, link_due := link.due, turn := .Second }, next, putGrant bytes))
        rw [grantBack output outLen] at fast
        exact fast
      · simp only [due, ↓reduceIte, bind_ok]
        change (if plan.total < (putFrame frame).len then _ else _) = _
        rw [fullLen]
        have fast := padWith (fun bytes => ({ s with link, ip := { s.ip with host }, link_due := link.arp_due, turn := .Second }, next, putGrant bytes))
        rw [grantBack output outLen] at fast
        exact fast
  · change layer.Chain.Insts.Fictionet_coreLayerLayer.wrap (ipTakes im) (ipLayer im)
      lm.takes linkTold (ipLearns im) ⟨s.link, s.ip, pending⟩ s.last_now plan.ip_request
        prefixPacket = _ at networkWrap
    unfold ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit layer.emit_through
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit
    simp only [payloadPart, emit, prefixRun, networkWrap, ← backEq, fullLen, bind_ok,
      uncurry_apply_pair, ↓reduceIte]
    rw [padWith (fun bytes => (layer.Chain.mk link ip pending,
      layer.Pair.mk next fictionet_layer_tcp.PROTOCOL u fictionet_layer_udp.PROTOCOL .Second .First holder,
      (layer.Pending.Nothing : layer.Pending (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)), bytes)), bind_ok]
    rfl

#print axioms emit_tcp_eth_eq

end StackGlue
