import AddressOctets
import StackProofs.Top.Accept.SynInFrame
import TcpLayer.Top.Calls.ReceiveAnswers

/-! # A segment that TCP gave IP, read off the frame of its unit

The other way round from `CarriesUnit.syn`: the octet readers of the text find the SYN of a unit in the unit's frame
(`CarriesUnit.shows_syn`), and over IPv4 the first text of a flow (`CarriesUnit.shows_first`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopJoin (header_of_encodes)

set_option autoImplicit false

namespace StackAccept

theorem tcpToAddr_inj {a b : addresses.Address} (same : tcpToAddr a = tcpToAddr b) : a = b := by
  cases a <;> cases b <;> simp only [tcpToAddr, reduceCtorEq, AddressesRoutes.Address.v4.injEq,
    AddressesRoutes.Address.v6.injEq] at same
  · rw [AddressOctets.u32_from_be_bytes_inj _ _ (UScalar.eq_of_val_eq (congrArg BitVec.toNat same))]
  · rw [AddressOctets.u128_from_be_bytes_inj _ _ (UScalar.eq_of_val_eq (congrArg BitVec.toNat same))]

/-- The unit is one of TCP between the two addresses of `pair`, with the octets `bytes`. -/
structure UnitOf (pair : Lookup.Pair AddressesRoutes.Address) (request : IpSend U32 fictionet_interface_datagrams.Leading) (octets : List U8)
    (bytes : Bytes) : Prop where
  protocol : request.protocol = 6#u8
  bare : request.options.len = 0#u8
  source : tcpToAddr request.source = pair.localSocket.address
  destination : tcpToAddr request.destination = pair.remoteSocket.address
  octets : tcpOcts octets = bytes

private theorem field_append {l : List U8} (more : List U8) {i n : Nat} (inside : i + n ≤ l.length) :
    ((l ++ more).drop i).take n = (l.drop i).take n := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem port_of_word {octets : List U8} {i : Nat} {b : U16} (same : UInt16.ofNat (word octets i) = .ofNat b.val) :
    word octets i = b.val := by
  have := octet_lt octets i; have := octet_lt octets (i + 1)
  have same := congrArg UInt16.toNat same
  rwa [UInt16.toNat_ofNat_of_lt' (by unfold word; change _ < 2 ^ 16; omega), UInt16.toNat_ofNat_of_lt' b.hBounds] at same

theorem CarriesUnit.shows_syn {medium : fictionet_layer_link.Medium} {request : IpSend U32 fictionet_interface_datagrams.Leading} {octets frame : List U8}
    {flow : Flow} {bytes : Bytes} {net : Network} {seg : Segment} (carried : CarriesUnit medium request octets frame)
    (unit : UnitOf flow.pair request octets bytes) (encodes : Encodes net seg bytes)
    (source : seg.header.srcPort = flow.pair.localSocket.port)
    (destination : seg.header.dstPort = flow.pair.remoteSocket.port) (syn : seg.header.flags.syn = true) :
    CarriesSyn medium frame flow seg.header.seq.toNat := by
  obtain ⟨typed, packet, n, is, holds⟩ := carried
  obtain ⟨protocol, bare, from_, to_, rfl⟩ := unit
  have inside := holds.segment bare
  obtain ⟨-, header⟩ := holds
  obtain ⟨sourcePort, destinationPort, number, flags, -⟩ := header_reads octets
  rw [header_of_encodes encodes] at sourcePort destinationPort number flags
  have flag : octet octets 13 / 2 % 2 = 1 := by
    rw [flags] at syn
    simpa [Flags.ofNat, Nat.testBit_eq_decide_div_mod_eq] using syn
  have ends := segment_octet (n := n) inside
  rw [protocol, tcpToAddr_inj from_, tcpToAddr_inj to_] at header
  rw [tcpToAddr_inj to_] at typed inside ends
  unfold CarriesSyn
  simp only [is, octet_zeros, word, long, ends]
  refine ⟨?_, port_of_word (sourcePort.symm.trans source), port_of_word (destinationPort.symm.trans destination),
    flag, number.symm⟩
  cases remote : flow.remote.address <;>
    simp only [remote, isV6, Bool.false_eq_true, ↓reduceIte, octetsOf] at header typed ⊢
  · obtain ⟨version, -, protocol, -, source, destination⟩ := header
    have := congrArg List.length destination
    simp at this
    rw [field_append _ (by omega), field_append _ (by omega)]
    exact ⟨typed, version, protocol, source, destination⟩
  · obtain ⟨version, protocol, source, destination⟩ := header
    have := congrArg List.length destination
    simp at this
    rw [field_append _ (by omega), field_append _ (by omega)]
    exact ⟨typed, version, protocol, source, destination⟩

/-- **The first text of a flow, in the frame of its unit over IPv4.** What follows the packet's own length is padding. -/
theorem CarriesUnit.shows_first {medium : fictionet_layer_link.Medium} {request : IpSend U32 fictionet_interface_datagrams.Leading}
    {octets frame data : List U8} {flow : Flow} {bytes : Bytes} {net : Network} {seg : Segment}
    (carried : CarriesUnit medium request octets frame) (unit : UnitOf flow.pair request octets bytes)
    (encodes : Encodes net seg bytes) (source : seg.header.srcPort = flow.pair.localSocket.port)
    (destination : seg.header.dstPort = flow.pair.remoteSocket.port) (four : isV6 flow.remote.address = false)
    (ack : seg.header.flags.ack = true) (rst : seg.header.flags.rst = false) (some_ : seg.data ≠ [])
    (first : seg.data <+: tcpOcts data) : CarriesFirst medium frame flow seg.header.seq.toNat data := by
  obtain ⟨typed, packet, n, is, holds⟩ := carried
  obtain ⟨protocol, bare, from_, to_, rfl⟩ := unit
  have inside := holds.segment bare
  obtain ⟨-, header⟩ := holds
  obtain ⟨sourcePort, destinationPort, number, flags, -⟩ := header_reads octets
  have text : seg.data = tcpOcts (octets.drop (octet octets 12 / 16 * 4)) := by
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (Wire.decode_ok_iff net _ seg).mp encodes.1
    rw [payload, headerLen, octet_reads, Nat.mul_comm]
    exact List.map_drop.symm
  rw [header_of_encodes encodes] at sourcePort destinationPort number flags
  rw [text] at some_ first
  rw [protocol, tcpToAddr_inj from_, tcpToAddr_inj to_, four] at header
  rw [tcpToAddr_inj to_, four] at typed inside
  obtain ⟨version, whole, protocol, -, source_, destination_⟩ := header
  have own : (packet ++ List.replicate n 0#u8).take (word (packet ++ List.replicate n 0#u8) 2) = packet := by
    rw [word, octet_zeros, octet_zeros, ← word, whole, List.take_left]
  unfold CarriesFirst
  simp only [is, own, inside]
  rw [flags] at ack rst
  refine ⟨typed, version, protocol, source_, destination_, port_of_word (sourcePort.symm.trans source),
    port_of_word (destinationPort.symm.trans destination), number.symm, ?_, ?_, fun none_ => some_ (by rw [none_]; rfl),
    TcpTop.tcpOcts_injective first⟩
  · simpa [Flags.ofNat, Nat.testBit_eq_decide_div_mod_eq] using ack
  · simpa [Flags.ofNat, Nat.testBit_eq_decide_div_mod_eq] using rst

#print axioms CarriesUnit.shows_syn
#print axioms CarriesUnit.shows_first

end StackAccept
