import AddressOctets
import StackProofs.Top.Accept.SynInFrame

/-! # A SYN that TCP gave IP, read off the frame of its unit

The other way round from `CarriesUnit.syn`: the octet readers of the text find the SYN of a unit in the unit's frame
(`CarriesUnit.shows_syn`). -/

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
structure UnitOf (pair : Lookup.Pair AddressesRoutes.Address) (request : IpSend U32 Unit) (octets : List U8)
    (bytes : Bytes) : Prop where
  protocol : request.protocol = 6#u8
  source : tcpToAddr request.source = pair.localSocket.address
  destination : tcpToAddr request.destination = pair.remoteSocket.address
  octets : tcpOcts octets = bytes

private theorem field_append {l : List U8} (more : List U8) {i n : Nat} (inside : i + n ≤ l.length) :
    ((l ++ more).drop i).take n = (l.drop i).take n := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem CarriesUnit.shows_syn {medium : fictionet_layer_link.Medium} {request : IpSend U32 Unit} {octets frame : List U8}
    {flow : Flow} {bytes : Bytes} {net : Network} {seg : Segment} (carried : CarriesUnit medium request octets frame)
    (unit : UnitOf flow.pair request octets bytes) (encodes : Encodes net seg bytes)
    (source : seg.header.srcPort = flow.pair.localSocket.port)
    (destination : seg.header.dstPort = flow.pair.remoteSocket.port) (syn : seg.header.flags.syn = true) :
    CarriesSyn medium frame flow seg.header.seq.toNat := by
  obtain ⟨typed, packet, n, is, inside, header⟩ := carried
  obtain ⟨protocol, from_, to_, rfl⟩ := unit
  obtain ⟨sourcePort, destinationPort, number, flags, -⟩ := header_reads octets
  rw [header_of_encodes encodes] at sourcePort destinationPort number flags
  have port {a : Nat} {b : U16} (small : a < 2 ^ 16) (same : UInt16.ofNat a = .ofNat b.val) : a = b.val := by
    have := congrArg UInt16.toNat same
    rwa [UInt16.toNat_ofNat_of_lt' small, UInt16.toNat_ofNat_of_lt' b.hBounds] at this
  have small (i : Nat) : word octets i < 2 ^ 16 := by
    have := octet_lt octets i; have := octet_lt octets (i + 1); unfold word; omega
  have flag : octet octets 13 / 2 % 2 = 1 := by
    rw [flags] at syn
    simpa [Flags.ofNat, Nat.testBit_eq_decide_div_mod_eq] using syn
  have ends := segment_octet (n := n) inside
  rw [protocol, tcpToAddr_inj from_, tcpToAddr_inj to_] at header
  rw [tcpToAddr_inj to_] at typed inside ends
  unfold CarriesSyn
  simp only [is, octet_zeros, word, long, ends]
  refine ⟨?_, port (small 0) (sourcePort.symm.trans source), port (small 2) (destinationPort.symm.trans destination), flag,
    number.symm⟩
  cases remote : flow.remote.address <;>
    simp only [remote, isV6, Bool.false_eq_true, ↓reduceIte, octetsOf] at header typed ⊢
  · obtain ⟨version, -, protocol, source, destination⟩ := header
    have := congrArg List.length destination
    simp at this
    rw [field_append _ (by omega), field_append _ (by omega)]
    exact ⟨typed, version, protocol, source, destination⟩
  · obtain ⟨version, protocol, source, destination⟩ := header
    have := congrArg List.length destination
    simp at this
    rw [field_append _ (by omega), field_append _ (by omega)]
    exact ⟨typed, version, protocol, source, destination⟩

#print axioms CarriesUnit.shows_syn

end StackAccept
