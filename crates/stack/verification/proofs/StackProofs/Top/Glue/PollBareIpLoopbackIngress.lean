import IpLayer.Top.RouteEnds
import StackProofs.Top.Glue.PollBareIpLoopbackFirstPoll
import IpLayer.Lemmas.V4.Base.Taken
import Ip.Facts.EncodeUnique
import StackProofs.Effect.Time.TotalMicros

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem)
open IpLayerWire FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off

/-- Starting with one queued frame, the next public poll reads that exact frame,
runs the native bare-IP delivery, releases it, and enters maintenance. -/
theorem bare_ip_loopback_poll_after_send {im : IpMemory} (s : ifaceOn! lm im)
    (ss preSocks delivered : AppVecSockets) (after : stackOn! lm im) (stamp : time.Instant) (frame : Slice U8)
    (preQuiet : Bool)
    (clock : s.now = stamp) (unchanged : s.changed = false) (medium : s.stack.link.medium = .Ip)
    (generation : ss.config_gen = s.stack.config_gen)
    (prePull : iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpMemory s
      (clockedSockets ss s.stack.last_now s.clockMicros) = ok (preQuiet, s, preSocks))
    (arrival : Stack.deliver_frame_ip lm.mem im.mem (socketUpper vecTcpSocketsMemory udpMemory)
      s.stack preSocks frame = ok (after, delivered)) :
    iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[frame], none⟩ ss =
      (do
        let (quiet, next, sockets) ← iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpMemory
          { s with stack := after } delivered
        iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
          next stamp ⟨[], none⟩ sockets true quiet) := by
  have effective : iface.InterfaceOf.advance_time lm.mem im.mem s stamp = ok (stamp, s) := by
    simp [iface.InterfaceOf.advance_time, clock, StackTime.total_micros_eq]
  have received :
      iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        s stamp ⟨[frame], none⟩ preSocks = ok (true, { s with stack := after }, ⟨[], none⟩, delivered) := by
    unfold iface.ingress.InterfaceOf.receive_frames
    refine (receive_frames_loop_iff true false bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      stamp s ⟨[frame], none⟩ preSocks false _).mpr ?_
    exact .step rfl arrival rfl (.stop rfl)
  rw [poll_dispatch, medium]
  rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
    s s s stamp stamp ⟨[frame], none⟩ ss effective (by simp [unchanged])]
  simp only [generation, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    prePull, received, Std.bind_ok, Std.uncurry_apply_pair]

private theorem wire_ihl {b : Bytes} {packet : Ipv4Datagram}
    (meaning : ipv4Meaning b true = some packet) : packet.header.ihl.toNat = v4Ihl b := by
  unfold ipv4Meaning at meaning
  dsimp only at meaning
  split at meaning
  · split at meaning
    · cases meaning
      simp [v4Ihl]
    · contradiction
  · contradiction

private theorem wire_fields {b : Bytes} {packet : Ipv4Datagram}
    (meaning : ipv4Meaning b true = some packet) :
    packet.header.mf = v4MF b ∧ packet.header.fragmentOffset.toNat = v4FragmentOffset b ∧
      packet.header.protocol.toNat = v4Protocol b ∧ packet.header.src.toNat = v4Src b ∧
      packet.header.dst.toNat = v4Dst b := by
  unfold ipv4Meaning at meaning
  dsimp only at meaning
  split at meaning
  · split at meaning
    · cases meaning
      have src : be32 b 12 < 4294967296 := FictionetSpec.Ip.Witness.be32_lt b 12
      have dst : be32 b 16 < 4294967296 := FictionetSpec.Ip.Witness.be32_lt b 16
      simp [v4FragmentOffset, v4Protocol, v4Src, v4Dst, src, dst,
        Nat.mod_eq_of_lt (FictionetSpec.Ip.Witness.byteAt_lt b 9)]
    · contradiction
  · contradiction

/-- The native ingress decoder accepts the exact IPv4 encoding of a
20-byte-header datagram and reads back its transport fields. -/
theorem bare_ip_loopback_decode_ipv4 (frame : Slice U8) (packet : Ipv4Datagram)
    (encoded : Ipv4Encodes packet (wire frame.val)) (ihl : packet.header.ihl.toNat = 5) :
    ∃ h : fictionet_proto_ip.ipv4.Header,
      v4.taken_ingress frame = ok (some h) ∧ IpLayerV4.TakenPost frame h ∧
      h.header_len = 20#usize ∧ h.total_len = frame.len ∧ h.more_fragments = packet.header.mf ∧
      h.fragment_offset.val = packet.header.fragmentOffset.toNat ∧ h.protocol.val = packet.header.protocol.toNat ∧
      h.source.val = packet.header.src.toNat ∧ h.destination.val = packet.header.dst.toNat := by
  let b := wire frame.val
  have form : WellFormed4 b :=
    (wellFormed4_iff b).mpr
      ⟨encoded.1 .truncated, encoded.1 .badVersion, encoded.1 .badIhl,
        encoded.1 .badChecksum, encoded.1 .badTotalLength⟩
  have five : v4Ihl b = 5 := (wire_ihl encoded.2.2.2.2).symm.trans ihl
  have header : v4HeaderLen b = 20 := by simp [v4HeaderLen, five]
  have clean : Clean4 b := by
    apply (IpLayerV4.options_fault_none_iff b).2
    simp [header, slice, frameIpv4Options]
  have routes : (options4 b).any sourceRoute = false := by
    simp [options4, header4, five, optionList]
  obtain ⟨parsed, read, spec⟩ := Library.ok_of_spec (IpLayerV4.taken_ingress_spec frame)
  cases parsed with
  | none => exact (spec ⟨form, clean, routes⟩).elim
  | some h =>
    obtain ⟨post, _⟩ := spec
    have full : frame.length = v4TotalLength b := by
      simpa [b, wire, Slice.length] using encoded.2.1
    obtain ⟨mf, off, proto, src, dst⟩ := wire_fields encoded.2.2.2.2
    exact ⟨h, read, post, UScalar.eq_of_val_eq (post.header_len_eq.trans header),
      UScalar.eq_of_val_eq (post.total_len_eq.trans full.symm), post.more_fragments_eq.trans mf.symm,
      post.fragment_offset_eq.trans off.symm, post.protocol_eq.trans proto.symm, post.source_eq.trans src.symm,
      post.destination_eq.trans dst.symm⟩

private abbrev addr := bareIpLoopbackCidr.address

/-- Native IPv4 classification accepts the configured local address as both
source and destination on the loopback host. -/
theorem bare_ip_loopback_classify_ipv4 {im : IpMemory} (h : StackHost im)
    (count : h.v4_len = 1#usize) (head : h.v4.val[0]? = some bareIpLoopbackCidr)
    (loopback : h.config.loopback = true) :
    v4.Host.addressed4 (ipMem im) h addr addr .Unicast = ok .Ours := by
  have entry : Slice.index_usize h.v4.to_slice 0#usize = ok bareIpLoopbackCidr := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice]
    have first : h.v4.val[(0#usize : Usize).val]? = some bareIpLoopbackCidr := head
    rw [first]
  have top : addr >>> 28#i32 = ok 12#u32 := bare_ip_loopback_addr4_top_nibble
  have first := bare_ip_loopback_addr4_first_byte
  have allowed : v4.source_allowed_by_prefix4 bareIpLoopbackCidr addr true = ok true := by
    have broadcast : v4.broadcast_of bareIpLoopbackCidr = ok none := by
      unfold v4.broadcast_of bareIpLoopbackCidr
      rfl
    simp [v4.source_allowed_by_prefix4, broadcast]
  have ours : v4.classify4 .Not bareIpLoopbackCidr addr = ok .Ours := by
    simp [v4.classify4]
  unfold v4.Host.addressed4 v4.Host.addressed4_from
  simp [top, first, count, show addr ≠ core.num.U32.MAX by decide,
    show addr ≠ 0#u32 by decide, show addr ≠ 3758096385#u32 by decide]
  conv_lhs => rw [v4.Host.addressed4_from_loop.eq_def]
  simp [entry, loopback, allowed, ours, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl]
  rw [v4.Host.addressed4_from_loop.eq_def]
  simp

private theorem packet_prefix_all (frame : Slice U8) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := frame.len } frame = ok frame := by
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp only [show frame.len.val ≤ frame.val.length from le_rfl, ↓reduceIte, ok.injEq]
  apply Slice.ext
  simp [List.slice]

/-- IP passes a whole non-ICMP loopback frame to the selected transport with
the original packet slice and exact transport bounds. -/
theorem bare_ip_loopback_ipv4_transport_arrive {im : IpMemory} (ip : StackEffect.StackIp im)
    (now : U64) (frame : Slice U8) (packet : Ipv4Datagram)
    (count : ip.host.v4_len = 1#usize) (head : ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (loopback : ip.host.config.loopback = true)
    (encoded : Ipv4Encodes packet (wire frame.val)) (ihl : packet.header.ihl.toNat = 5)
    (mf : packet.header.mf = false) (offset : packet.header.fragmentOffset.toNat = 0)
    (proto : U8) (protocol : packet.header.protocol.toNat = proto.val) (transport : proto ≠ v4.ICMP)
    (source : packet.header.src.toNat = addr.val) (destination : packet.header.dst.toNat = addr.val) :
    ∃ d : fictionet_interface_datagrams.Datagram (Slice U8),
      v4.arrive (ipMem im) ip now .Unicast frame = ok (.Up (.Upward (.Transport proto d)), ip) ∧
      d.packet = frame ∧ d.start = 20#u32 ∧ d.end = UScalar.cast .U32 frame.len ∧
      d.endpoints = .V4 addr addr ∧ d.delivery = .Unicast ∧ d.source_class = .Unicast ∧
      d.specific = .Destination ∧ d.link = .Unicast ∧ d.reply_allowed = true := by
  obtain ⟨h, parse, _, header, size, more, offs, protocolField, src, dst⟩ :=
    bare_ip_loopback_decode_ipv4 frame packet encoded ihl
  have hs : h.source = addr := UScalar.eq_of_val_eq (src.trans source)
  have hd : h.destination = addr := UScalar.eq_of_val_eq (dst.trans destination)
  have pr : h.protocol = proto := UScalar.eq_of_val_eq (protocolField.trans protocol)
  have whole : v4.is_fragment h = ok false := by
    have zero : h.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (offs.trans offset)
    simp [v4.is_fragment, more, mf, zero]
  have classified := bare_ip_loopback_classify_ipv4 ip.host count head loopback
  let d : fictionet_interface_datagrams.Datagram (Slice U8) :=
    { packet := frame, endpoints := .V4 addr addr, traffic_class := h.tos
      delivery := .Unicast, source_class := .Unicast, start := 20#u32, «end» := UScalar.cast .U32 frame.len
      specific := .Destination, link := .Unicast, reply_allowed := true, directed_broadcast := false
      source_directed_broadcast := false, from_outside := true, source_anycast := false }
  have startCast : UScalar.cast .U32 (20#usize : Usize) = 20#u32 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have datagram : v4.datagram (ipMem im) ip.host h .Ours .Unicast frame = ok d := by
    simp [v4.datagram, hs, hd, header, size, v4.specific, v4.may_report4,
      bare_ip_loopback_addr4_first_byte, bare_ip_loopback_addr4_top_nibble, lift, d, startCast]
  refine ⟨d, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [v4.arrive, parse, hs, hd, classified, whole, v4.deliver, pr,
    transport, size, packet_prefix_all, datagram]

/-- IPv4 delivers the loopback UDP frame without changing the IP state. -/
theorem bare_ip_loopback_ipv4_arrive {im : IpMemory} (ip : StackEffect.StackIp im)
    (now : U64) (frame : Slice U8) (packet : Ipv4Datagram)
    (count : ip.host.v4_len = 1#usize) (head : ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (loopback : ip.host.config.loopback = true)
    (encoded : Ipv4Encodes packet (wire frame.val)) (ihl : packet.header.ihl.toNat = 5)
    (mf : packet.header.mf = false) (offset : packet.header.fragmentOffset.toNat = 0)
    (protocol : packet.header.protocol.toNat = 17)
    (source : packet.header.src.toNat = addr.val) (destination : packet.header.dst.toNat = addr.val) :
    ∃ d : fictionet_interface_datagrams.Datagram (Slice U8),
      v4.arrive (ipMem im) ip now .Unicast frame = ok (.Up (.Upward (.Transport 17#u8 d)), ip) ∧
      d.packet = frame ∧ d.start = 20#u32 ∧ d.end = UScalar.cast .U32 frame.len ∧
      d.endpoints = .V4 addr addr ∧ d.delivery = .Unicast ∧ d.source_class = .Unicast ∧
      d.specific = .Destination ∧ d.link = .Unicast ∧ d.reply_allowed = true :=
  bare_ip_loopback_ipv4_transport_arrive ip now frame packet count head loopback encoded ihl mf offset
    17#u8 protocol (by unfold v4.ICMP; decide) source destination

/-- The first octet of the emitted IPv4 header selects native IPv4 delivery. -/
theorem bare_ip_loopback_ipv4_first_byte (frame : Slice U8) (packet : Ipv4Datagram)
    (encoded : Ipv4Encodes packet (wire frame.val)) (ihl : packet.header.ihl.toNat = 5) :
    Slice.index_usize frame 0#usize = ok 69#u8 := by
  have form : WellFormed4 (wire frame.val) :=
    (wellFormed4_iff _).mpr
      ⟨encoded.1 .truncated, encoded.1 .badVersion, encoded.1 .badIhl,
        encoded.1 .badChecksum, encoded.1 .badTotalLength⟩
  have five : v4Ihl (wire frame.val) = 5 := (wire_ihl encoded.2.2.2.2).symm.trans ihl
  cases values : frame.val with
  | nil =>
    have len := form.1
    simp [wire, values] at len
  | cons first rest =>
    have version := form.2.1
    rw [values] at version five
    have high : first.val / 16 = 4 := by
      simpa [wire, FictionetSpec.Ip.byteAt] using version
    have low : first.val % 16 = 5 := by
      simpa [wire, v4Ihl, FictionetSpec.Ip.byteAt] using five
    have byte : first = 69#u8 := by
      apply UScalar.eq_of_val_eq
      change first.val = 69
      omega
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, values, byte]

/-- The native bare-IP frame entrance passes a whole local IPv4 datagram
through the selected transport callback and keeps the stack unchanged when
the callback accepts without a refusal. -/
theorem bare_ip_loopback_deliver_transport {im : IpMemory} {U : Type} (upper : Upper U)
    (s : stackOn! lm im) (u u' : U) (frame : Slice U8) (packet : Ipv4Datagram)
    (proto : U8) (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (encoded : Ipv4Encodes packet (wire frame.val)) (ihl : packet.header.ihl.toNat = 5)
    (fits : frame.len ≤ s.link.receive_limit) (due : Stack.sync_link_due lm.mem im.mem s = ok s)
    (routes4 : s.ip.host.routes4_len = 0#usize) (routes6 : s.ip.host.routes6_len = 0#usize)
    (ip : v4.arrive (ipMem im) s.ip (Machines.callNow s.last_now) .Unicast frame =
      ok (.Up (.Upward (.Transport proto d)), s.ip))
    (accepted : upper.arrive u s.last_now (.Upward (.Transport proto d)) = ok (none, u')) :
    Stack.deliver_frame_ip lm.mem im.mem upper s u frame = ok (s, u') := by
  have first := bare_ip_loopback_ipv4_first_byte frame packet encoded ihl
  have nonempty : core.slice.Slice.is_empty frame = ok false := by
    cases h : frame.val with
    | nil => simp [Slice.index_usize, Slice.getElem?_Usize_eq, h] at first
    | cons _ _ => simp [core.slice.Slice.is_empty, Slice.length, h]
  have limit : fictionet_layer_link.Link.impl.receive_limit lm.mem s.link = ok s.link.receive_limit := rfl
  have version : (69#u8 : U8) >>> 4#i32 = ok 4#u8 := by
    obtain ⟨v, run, value, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec 69#u8 4#i32 (by decide) (by decide))
    have eq : v = 4#u8 := UScalar.eq_of_val_eq (value.trans (by decide))
    rwa [eq] at run
  have ingress : deliver_ip_packet upper im.mem s.ip u s.last_now
      (.Packet (.Ipv4 frame .Unicast)) = ok (none, s.ip, u') := by
    simp [deliver_ip_packet, IpLayerTop.route_ends_none _ routes4 routes6,
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive,
      Machines.call_time_eq, routes4, ip, accepted, is_error, answer_ip_refusal]
  simp only [Stack.deliver_frame_ip, nonempty, limit, fits, first, version, ingress, due,
    Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

end StackGlue.Poll
