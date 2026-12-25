import StackProofs.Top.Accept.AtRestSynUnits
import TcpLayer.Top.Calls.ReceiveAnswers

/-! # A segment, read off the frame that carries it

The frame of a unit has the unit's octets behind the header of IP (`CarriesUnit`). When they encode a TCP segment, the
octet readers of the text find that segment's fields there: `CarriesUnit.syn` for a SYN, and `CarriesUnit.first` for a
segment with octets of a stream. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

theorem octet_append {l : List U8} (more : List U8) {i : Nat} (inside : i < l.length) :
    octet (l ++ more) i = octet l i := by
  simp [octet, List.getElem?_append_left inside]

theorem field_append {l : List U8} (more : List U8) {i n : Nat} (inside : i + n ≤ l.length) :
    ((l ++ more).drop i).take n = (l.drop i).take n := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem byteAt_tcpOcts (l : List U8) (i : Nat) : byteAt (tcpOcts l) i = octet l i := by
  unfold byteAt octet tcpOcts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some b => simp

/-- What the octets of a segment say, by the fields of the segment. -/
structure FieldsOf (seg : Segment) (octets : List U8) : Prop where
  long : 20 ≤ octets.length
  source : word octets 0 = seg.header.srcPort.toNat
  destination : word octets 2 = seg.header.dstPort.toNat
  seq : StackAccept.long octets 4 = seg.header.seq.toNat
  flags : seg.header.flags = Flags.ofNat (octet octets 13)
  data : seg.data = tcpOcts (octets.drop (octet octets 12 / 16 * 4))

theorem _root_.TcpProtoSpec.Encodes.fields {net : Network} {seg : Segment} {octets : List U8}
    (encodes : Encodes net seg (tcpOcts octets)) : FieldsOf seg octets := by
  obtain ⟨least, _, _, _, _, _, _, rfl⟩ := (Wire.decode_ok_iff net _ seg).mp encodes.1
  have small (i : Nat) : octet octets i < 256 := octet_lt octets i
  refine ⟨by simpa [fixedHeaderLen, tcpOcts] using least, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [parseHeader, payload, headerLen, be16At, be32At, byteAt_tcpOcts, word, StackAccept.long]
  · have := small 0; have := small 1
    simp; omega
  · have := small 2; have := small 3
    simp; omega
  · have := small 4; have := small 5; have := small 6; have := small 7
    simp; omega
  · simp [tcpOcts, Nat.mul_comm]

variable {medium : fictionet_layer_link.Medium} {request : IpSend U32 Unit} {octets frame : List U8} {flow : Flow}

/-- The unit goes from the flow's own address to the peer's, as TCP. -/
structure UnitOf (flow : Flow) (request : IpSend U32 Unit) : Prop where
  protocol : request.protocol = 6#u8
  source : request.source = flow.source
  destination : request.destination = flow.remote.address

/-- The segment `seg` is the flow's: from its port to the peer's. -/
structure SegmentOf (flow : Flow) (seg : Segment) : Prop where
  source : seg.header.srcPort.toNat = flow.port.val
  destination : seg.header.dstPort.toNat = flow.remote.port.val

theorem CarriesUnit.syn (carried : CarriesUnit medium request octets frame) (unit : UnitOf flow request)
    {net : Network} {seg : Segment} (encodes : Encodes net seg (tcpOcts octets)) (own : SegmentOf flow seg)
    (syn : seg.header.flags.syn = true) : CarriesSyn medium frame flow seg.header.seq.toNat := by
  have fields := encodes.fields
  obtain ⟨typed, packet, pad, is, inside, header⟩ := carried
  have long := fields.long
  have words {i : Nat} (at_ : i + 1 < octets.length) : word (octets ++ pad) i = word octets i := by
    unfold word; rw [octet_append pad (by omega), octet_append pad at_]
  have flag : octet octets 13 / 2 % 2 = 1 := by
    have bit := fields.flags ▸ syn
    simpa [Flags.ofNat, Nat.testBit_eq_decide_div_mod_eq] using bit
  have ends (behind : segmentIn (isV6 flow.remote.address) (packet ++ pad) = octets ++ pad) :
      word (segmentIn (isV6 flow.remote.address) (packet ++ pad)) 0 = flow.port.val ∧
      word (segmentIn (isV6 flow.remote.address) (packet ++ pad)) 2 = flow.remote.port.val ∧
      octet (segmentIn (isV6 flow.remote.address) (packet ++ pad)) 13 / 2 % 2 = 1 ∧
      StackAccept.long (segmentIn (isV6 flow.remote.address) (packet ++ pad)) 4 = seg.header.seq.toNat := by
    rw [behind, words (by omega), words (by omega), octet_append pad (by omega)]
    refine ⟨fields.source.trans own.source, fields.destination.trans own.destination, flag, ?_⟩
    rw [← fields.seq]
    unfold StackAccept.long
    rw [words (by omega), words (by omega)]
  rw [unit.source, unit.destination, unit.protocol] at header
  rw [unit.destination] at typed inside
  unfold CarriesSyn
  simp only [is]
  cases to_ : flow.remote.address with
  | V4 a =>
    simp only [to_, isV6, Bool.false_eq_true, ↓reduceIte, octetsOf] at header typed inside ends ⊢
    obtain ⟨version, -, protocol, source, destination⟩ := header
    have far : 20 ≤ packet.length := by
      have := congrArg List.length destination
      simp at this; omega
    have behind := congrArg List.length inside
    simp only [segmentIn, Bool.false_eq_true, ↓reduceIte, List.length_drop] at behind
    rw [octet_append pad (by omega), octet_append pad (by omega), field_append pad (by omega),
      field_append pad (by omega)]
    refine ⟨⟨typed, version, protocol, source, destination⟩, ends ?_⟩
    rw [segmentIn, ite_eq_right (by decide), octet_append pad (by omega), List.drop_append_of_le_length (by omega)]
    exact congrArg (· ++ pad) inside
  | V6 a =>
    simp only [to_, isV6, ↓reduceIte, octetsOf] at header typed inside ends ⊢
    obtain ⟨version, protocol, source, destination⟩ := header
    have far : 40 ≤ packet.length := by
      have := congrArg List.length destination
      simp at this; omega
    rw [octet_append pad (by omega), octet_append pad (by omega), field_append pad (by omega),
      field_append pad (by omega)]
    refine ⟨⟨typed, version, protocol, source, destination⟩, ends ?_⟩
    rw [segmentIn, ite_eq_left rfl, List.drop_append_of_le_length (by omega)]
    exact congrArg (· ++ pad) inside

theorem CarriesUnit.first (carried : CarriesUnit medium request octets frame) (unit : UnitOf flow request)
    {net : Network} {seg : Segment} (encodes : Encodes net seg (tcpOcts octets)) (own : SegmentOf flow seg)
    (four : isV6 flow.remote.address = false) (ack : seg.header.flags.ack = true) (kept : seg.header.flags.rst = false)
    {data : List U8} (some_ : seg.data ≠ []) (gave : seg.data <+: tcpOcts data) :
    CarriesFirst medium frame flow seg.header.seq.toNat data := by
  have fields := encodes.fields
  obtain ⟨typed, packet, pad, is, inside, header⟩ := carried
  rw [unit.destination, four] at typed inside header
  simp only [Bool.false_eq_true, ↓reduceIte] at typed inside header
  rw [unit.source, unit.protocol] at header
  obtain ⟨version, whole, protocol, source, destination⟩ := header
  have far : 4 ≤ packet.length := by
    have := congrArg List.length inside
    have := fields.long
    simp [segmentIn] at *; omega
  have cut : (packet ++ pad).take (word (packet ++ pad) 2) = packet := by
    unfold word at whole ⊢
    rw [octet_append pad (by omega), octet_append pad (by omega), whole, List.take_left']
    rfl
  have bits := fields.flags
  rw [fields.data] at some_ gave
  unfold CarriesFirst
  simp only [is, cut, inside]
  refine ⟨typed, version, protocol, source, destination, fields.source.trans own.source,
    fields.destination.trans own.destination, fields.seq, ?_, ?_, fun none_ => some_ (by rw [none_]; rfl),
    TcpTop.tcpOcts_prefix gave⟩
  · have := bits ▸ ack
    simpa [Flags.ofNat, Nat.testBit_eq_decide_div_mod_eq] using this
  · have := bits ▸ kept
    simpa [Flags.ofNat, Nat.testBit_eq_decide_div_mod_eq] using this

end StackAccept
