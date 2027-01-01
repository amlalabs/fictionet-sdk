import StackProofs.Top.Accept.UnitFrame
import TcpLayer.Top.Calls.DialSyn

/-! # A SYN in the frame of a unit is the unit's

The frame of a unit has the unit's octets behind the header of IP, and only zeros after them (`CarriesUnit`). So the
SYN of a flow that the octet readers of the text find there is a segment of the unit, from the flow's address to the
peer's (`CarriesUnit.syn`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopJoin (SynBetween)

set_option autoImplicit false

namespace StackAccept

/-- The ends of a flow, as TCP's record names them. -/
def Flow.pair (flow : Flow) : Lookup.Pair AddressesRoutes.Address :=
  TcpTop.askedPair flow.source flow.remote.address flow.port flow.remote.port

/-- The window of the TCP segment of a flow in a frame. -/
abbrev windowIn (medium : fictionet_layer_link.Medium) (frame : List U8) (flow : Flow) : Nat :=
  word (segmentIn (isV6 flow.remote.address) (packetIn medium frame)) 14

/-- Zeros behind some octets read as what is behind them. -/
theorem octet_zeros (l : List U8) (n i : Nat) : octet (l ++ List.replicate n 0#u8) i = octet l i := by
  rcases Nat.lt_or_ge i l.length with inside | past
  · exact octet_append _ inside
  · simp only [octet, List.getElem?_append_right past, List.getElem?_eq_none past, List.getElem?_replicate]
    split <;> rfl

private theorem octetsOf_inj {a b : addresses.Address} (same : octetsOf a = octetsOf b) : a = b := by
  cases a <;> cases b
  · exact congrArg addresses.Address.V4 (Std.Array.ext _ _ same)
  · exact absurd (congrArg List.length same) (by simp [octetsOf])
  · exact absurd (congrArg List.length same) (by simp [octetsOf])
  · exact congrArg addresses.Address.V6 (Std.Array.ext _ _ same)

/-- An address field of a packet is the same with zeros behind the packet. -/
private theorem field_zeros {packet : List U8} {n at_ long : Nat} {a b : addresses.Address}
    (inside : at_ + long ≤ packet.length) (is : (packet.drop at_).take long = octetsOf a)
    (reads : ((packet ++ List.replicate n 0#u8).drop at_).take long = octetsOf b) : a = b := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega), is] at reads
  exact octetsOf_inj reads

/-- TCP's rules read the octets as the readers of the text do. -/
theorem octet_reads (octets : List U8) (i : Nat) : TcpProtoSpec.byteAt (tcpOcts octets) i = octet octets i := by
  simp only [TcpProtoSpec.byteAt, octet, tcpOcts, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases octets[i]? <;> simp

/-- The header that TCP's rules read in the octets of a segment. -/
theorem header_reads (octets : List U8) :
    (parseHeader (tcpOcts octets)).srcPort = .ofNat (word octets 0) ∧
      (parseHeader (tcpOcts octets)).dstPort = .ofNat (word octets 2) ∧
      (parseHeader (tcpOcts octets)).seq.toNat = long octets 4 ∧
      (parseHeader (tcpOcts octets)).flags = Flags.ofNat (octet octets 13) ∧
      (parseHeader (tcpOcts octets)).window.toNat = word octets 14 := by
  have small (i : Nat) : octet octets i < 256 := octet_lt octets i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [parseHeader, be16At, be32At, octet_reads] <;> try rfl
  · have := small 4; have := small 5; have := small 6; have := small 7
    simp only [long, word, UInt32.toNat_ofNat', Nat.reduceAdd]
    omega
  · have := small 14; have := small 15
    simp only [word, UInt16.toNat_ofNat', Nat.reduceAdd]
    omega

/-- The octets of the segment in a packet are the same with zeros behind the packet. -/
theorem segment_octet {v6 : Bool} {packet octets : List U8} {n : Nat} (inside : segmentIn v6 packet = octets) (i : Nat) :
    octet (segmentIn v6 (packet ++ List.replicate n 0#u8)) i = octet octets i := by
  rw [← inside, segmentIn, segmentIn, octet_drop, octet_drop, octet_zeros, octet_zeros]

/-- **A SYN of a flow in the frame of a unit** is the unit's segment, and the unit is TCP's from the flow's address to
the peer's. -/
theorem CarriesUnit.syn {medium : fictionet_layer_link.Medium} {request : IpSend U32 fictionet_interface_datagrams.Leading} {octets frame : List U8}
    {flow : Flow} {seq : Nat} (carried : CarriesUnit medium request octets frame)
    (bare : request.protocol = 6#u8 → request.options.len = 0#u8) (syn : CarriesSyn medium frame flow seq) :
    request.protocol = 6#u8 ∧ request.destination = flow.remote.address ∧
      SynBetween flow.pair (tcpToAddr request.source, tcpToAddr request.destination, tcpOcts octets) ∧
      (parseHeader (tcpOcts octets)).seq.toNat = seq ∧
      (parseHeader (tcpOcts octets)).window.toNat = windowIn medium frame flow := by
  obtain ⟨-, packet, n, is, holds⟩ := carried
  obtain ⟨-, header⟩ := id holds
  unfold CarriesSyn at syn
  simp only [is, octet_zeros] at syn
  obtain ⟨names, ports⟩ := syn
  have family : isV6 request.destination = isV6 flow.remote.address := by
    cases six : isV6 request.destination <;> cases six' : isV6 flow.remote.address <;> try rfl
    all_goals simp only [six, six', Bool.false_eq_true, ↓reduceIte] at header names; omega
  rw [family] at header
  obtain ⟨protocol, from_, to_⟩ : request.protocol = 6#u8 ∧ request.source = flow.source ∧
      request.destination = flow.remote.address := by
    cases six : isV6 flow.remote.address <;>
      simp only [six, Bool.false_eq_true, ↓reduceIte] at header names family
    · obtain ⟨-, -, protocol, -, from_, to_⟩ := header
      obtain ⟨-, -, protocol', from', to'⟩ := names
      have far : 20 ≤ packet.length := by
        cases there : request.destination <;> rw [there] at family to_ <;> cases family
        have := congrArg List.length to_
        simp [octetsOf] at this; omega
      exact ⟨UScalar.eq_of_val_eq (protocol.symm.trans protocol'), field_zeros (by omega) from_ from',
        field_zeros (by omega) to_ to'⟩
    · obtain ⟨-, protocol, from_, to_⟩ := header
      obtain ⟨-, -, protocol', from', to'⟩ := names
      have far : 40 ≤ packet.length := by
        cases there : request.destination <;> rw [there] at family to_ <;> cases family
        have := congrArg List.length to_
        simp [octetsOf] at this; omega
      exact ⟨UScalar.eq_of_val_eq (protocol.symm.trans protocol'), field_zeros (by omega) from_ from',
        field_zeros (by omega) to_ to'⟩
  have inside := family ▸ holds.segment (bare protocol)
  have same := segment_octet (n := n) inside
  simp only [word, long, same] at ports
  obtain ⟨source, destination, flag, rfl⟩ := ports
  obtain ⟨sourcePort, destinationPort, number, flags, window⟩ := header_reads octets
  refine ⟨protocol, to_, ⟨by rw [from_]; rfl, by rw [to_]; rfl, sourcePort.trans (congrArg _ source),
    destinationPort.trans (congrArg _ destination), ?_⟩, number, ?_⟩
  · rw [flags]
    simpa [Flags.ofNat, Nat.testBit_eq_decide_div_mod_eq] using flag
  · rw [window, windowIn, is]
    simp only [word, same]

#print axioms CarriesUnit.syn

end StackAccept
