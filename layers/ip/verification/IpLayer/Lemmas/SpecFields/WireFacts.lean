import IpLayer.Lemmas.Wire
import IpLayer.Lemmas.SpecFields.HostRules
import DatagramsInterface.Effect.Octet
import FictionetInterfaceDatagrams.Groups.IcmpMessage_read_fields
import RfcFormIpReading

/-! # The typed facts of a record IP hands up, read off its octets

Small facts the producers of `RfcFormIpReading.ipDatagramWire` and
`RfcFormIpReading.ipErroredWire` share: an address read big-endian from a
header is the octets there (`source4_natBytes` and its kin), the ICMP fields
`IcmpMessage::read_fields` takes are the message's octets
(`icmp_read_fields_wire`), and the IPv4 classifiers of the datagrams
interface on a unicast source (`source_class4_unicast`) and on an address
below 224.0.0.0 (`delivery4_unicast_below`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerWireFacts

/-- `n` octets of `P` at `a` are the `n`-octet big-endian number they spell. -/
theorem slice_natBytes (P : List UInt8) (a n : Nat) (h : a + n ≤ P.length) :
    slice P a n = natBytes n (beNat P a n) := by
  have hl : (slice P a n).length = n := by simp [slice]; omega
  have hbe : beNat (slice P a n) 0 n = beNat P a n := by
    unfold beNat
    apply List.foldl_ext
    intro acc k hk
    have hk' := List.mem_range.mp hk
    have hb : byteAt (slice P a n) k = byteAt P (a + k) := by
      unfold byteAt slice
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [Nat.zero_add, hb]
  rw [← hbe]
  exact (beNat_of_wire_length (slice P a n) n hl).symm

theorem source4_natBytes (w : List UInt8) (h : 20 ≤ w.length) (x : U32) (hx : x.val = v4Src w) :
    natBytes 4 x.val = source4 w := by
  rw [hx, source4, slice_natBytes w 12 4 (by omega)]
  rfl

theorem destination4_natBytes (w : List UInt8) (h : 20 ≤ w.length) (x : U32)
    (hx : x.val = v4Dst w) : natBytes 4 x.val = destination4 w := by
  rw [hx, destination4, slice_natBytes w 16 4 (by omega)]
  rfl

theorem source6_natBytes (w : List UInt8) (h : 40 ≤ w.length) (x : U128) (hx : x.val = v6Src w) :
    natBytes 16 x.val = source6 w := by
  rw [hx, source6, slice_natBytes w 8 16 (by omega)]
  rfl

theorem destination6_natBytes (w : List UInt8) (h : 40 ≤ w.length) (x : U128)
    (hx : x.val = v6Dst w) : natBytes 16 x.val = destination6 w := by
  rw [hx, destination6, slice_natBytes w 24 16 (by omega)]
  rfl

/-- The octet `getD` reads is the one `byteAt` reads of the wire octets. -/
theorem getD_wire (l : List U8) (i : Nat) : (l.getD i 0#u8).val = byteAt (wire l) i := by
  by_cases h : i < l.length
  · rw [byteAt_wire l i h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  · rw [byteAt_wire_ge l i (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl

/-- Four octets at `o` of a list that holds them. -/
theorem take4_drop {α : Type} (l : List α) (o : Nat) (h : o + 4 ≤ l.length) :
    (l.drop o).take 4 = [l[o]'(by omega), l[o + 1]'(by omega), l[o + 2]'(by omega),
      l[o + 3]'(by omega)] := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  rfl

/-- `IcmpMessage::read_fields` at `position` of a packet that holds the
message's eight octets there takes its type, code and four type-specific
octets (RFC 792; RFC 4443 2.1). -/
theorem icmp_read_fields_wire (packet : Slice U8) (position : Usize)
    (message : fictionet_interface_datagrams.IcmpMessage)
    (read : fictionet_interface_datagrams.IcmpMessage.read_fields packet position = ok message)
    (fits : position.val + 8 ≤ packet.length) :
    message.kind.val = byteAt (wire packet.val) position.val ∧
    message.code.val = byteAt (wire packet.val) (position.val + 1) ∧
    wire message.rest.val = slice (wire packet.val) (position.val + 4) 4 := by
  have bound : packet.length ≤ Usize.max := packet.property
  have sat : ∀ k : Usize, k.val ≤ 7 →
      (core.num.Usize.saturating_add position k).val = position.val + k.val := by
    intro k hk
    rw [core.num.Usize.saturating_add_val_eq]
    have : position.val + k.val ≤ UScalar.max .Usize := by scalar_tac
    exact Nat.min_eq_right this
  unfold fictionet_interface_datagrams.IcmpMessage.read_fields at read
  simp only [DatagramsEffect.octet_eq, lift, bind_ok, Result.ok.injEq] at read
  subst read
  have s1 := sat 1#usize (by decide)
  have s4 := sat 4#usize (by decide)
  have s5 := sat 5#usize (by decide)
  have s6 := sat 6#usize (by decide)
  have s7 := sat 7#usize (by decide)
  refine ⟨getD_wire _ _, ?_, ?_⟩
  · rw [getD_wire, s1]
    rfl
  · have len : position.val + 4 + 4 ≤ (wire packet.val).length := by
      rw [wire_length]
      exact fits
    unfold slice
    rw [take4_drop (wire packet.val) (position.val + 4) len]
    change wire [_, _, _, _] = _
    have read (k : Nat) (hk : position.val + k < packet.val.length) :
        UInt8.ofBitVec (packet.val.getD (position.val + k) 0#u8).bv =
          (wire packet.val)[position.val + k]'(by rw [wire_length]; exact hk) := by
      simp [wire, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have l : packet.val.length = packet.length := rfl
    simp only [wire, List.map_cons, List.map_nil]
    rw [s4, s5, s6, s7]
    simp only [show (4#usize : Usize).val = 4 from rfl, show (5#usize : Usize).val = 5 from rfl,
      show (6#usize : Usize).val = 6 from rfl, show (7#usize : Usize).val = 7 from rfl]
    rw [read 4 (by omega), read 5 (by omega), read 6 (by omega), read 7 (by omega)]
    simp only [wire, Nat.add_assoc]

/-- The datagrams interface's source class of an IPv4 source that is neither
the limited broadcast nor a group, with no broadcast or anycast verdict:
unspecified in 0.0.0.0/8, else a unicast source (the class `v4.datagram`
records). -/
theorem source_class4_unicast (source destination : U32)
    (notLimited : source.val ≠ 2 ^ 32 - 1) (notMulticast : source.val / 2 ^ 28 ≠ 14) :
    (fictionet_interface_datagrams.DatagramEndpoints.V4 source destination).source_class
        false false =
      ok (if source.val / 2 ^ 24 = 0 then .Unspecified else .Unicast) := by
  unfold fictionet_interface_datagrams.DatagramEndpoints.source_class
  have notMax : source ≠ core.num.U32.MAX := by
    intro equal
    apply notLimited
    rw [equal]
    rfl
  obtain ⟨top, topRun, topVal, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := source) (y := 28#i32) (by decide) (by decide))
  obtain ⟨octet, octetRun, octetVal, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := source) (y := 24#i32) (by decide) (by decide))
  have topNot : top ≠ 14#u32 := by
    intro equal
    have : top.val = source.val / 2 ^ 28 := by rw [topVal, Nat.shiftRight_eq_div_pow]; rfl
    rw [equal] at this
    change 14 = source.val / 2 ^ 28 at this
    omega
  have octetIff : octet = 0#u32 ↔ source.val / 2 ^ 24 = 0 := by
    have : octet.val = source.val / 2 ^ 24 := by rw [octetVal, Nat.shiftRight_eq_div_pow]; rfl
    exact ⟨fun h => by rw [← this, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [this, h]; rfl)⟩
  simp only [Bool.false_eq_true, ↓reduceIte, notMax, topRun, bind_ok, topNot, octetRun]
  by_cases zero : source.val / 2 ^ 24 = 0
  · simp [octetIff.mpr zero]
    omega
  · have : octet ≠ 0#u32 := fun h => zero (octetIff.mp h)
    simp [this]
    omega

/-- The datagrams interface's delivery class of an IPv4 unicast frame to a
destination below 224.0.0.0 that is no directed broadcast: unicast. -/
theorem delivery4_unicast_below (source destination : U32)
    (below : destination.val / 2 ^ 28 < 14) :
    (fictionet_interface_datagrams.DatagramEndpoints.V4 source destination).delivery
        .Unicast false = ok .Unicast := by
  unfold fictionet_interface_datagrams.DatagramEndpoints.delivery
  have notMax : destination ≠ core.num.U32.MAX := by
    intro equal
    rw [equal] at below
    exact absurd below (by decide)
  obtain ⟨top, topRun, topVal, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := destination) (y := 28#i32) (by decide) (by decide))
  have topNot : top ≠ 14#u32 := by
    intro equal
    have : top.val = destination.val / 2 ^ 28 := by rw [topVal, Nat.shiftRight_eq_div_pow]; rfl
    rw [equal] at this
    change 14 = destination.val / 2 ^ 28 at this
    omega
  simp only [Bool.false_eq_true, ↓reduceIte, notMax, topRun, bind_ok, topNot]

end IpLayerWireFacts

namespace IpLayerWireFacts

/-- `v4.specific` names the header's destination, one of the host's
addresses, or none; never the acquiring case. -/
theorem specific4_not_acquiring {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ours : Bool)
    (sp : fictionet_interface_datagrams.Specific) (run : v4.specific mem host ours = ok sp) :
    sp ≠ .Acquiring := by
  intro acquiring
  subst acquiring
  unfold v4.specific at run
  split at run
  · simp at run
  · split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      simp at run
    · simp at run

/-- What a whole IPv4 datagram `w`, handed up in `packet` (its octets up to its
Total Length), carries in its header: its version, addresses and TOS, as the
header `h` decoded them. -/
theorem datagram4_header_wire (w : List UInt8) (hw : WellFormed4 w) (packet : Slice U8)
    (hpacket : wire packet.val = datagram4 w) (h : fictionet_proto_ip.ipv4.Header)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (htos : h.tos.val = v4Tos w) :
    byteAt (wire packet.val) 0 / 16 = 4 ∧ natBytes 4 h.source.val = source4 (wire packet.val) ∧
      natBytes 4 h.destination.val = destination4 (wire packet.val) ∧
      h.tos.val = v4Tos (wire packet.val) := by
  have len20 : 20 ≤ w.length := hw.fields.len_ge_20
  have total20 : 20 ≤ v4TotalLength w := by
    have := hw.fields.ihl_ge_5
    have := hw.fields.header_le_total
    omega
  have totalLe : v4TotalLength w ≤ w.length := hw.fields.total_le_len
  rw [hpacket]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold datagram4 byteAt
    rw [List.getElem?_take_of_lt (by omega)]
    exact hw.fields.version_4
  · rw [source4_natBytes w len20 h.source hsrc]
    unfold datagram4 source4 slice
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · rw [destination4_natBytes w len20 h.destination hdst]
    unfold datagram4 destination4 slice
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · rw [htos]
    unfold v4Tos datagram4
    simp [byteAt, show 1 < v4TotalLength w by omega]

end IpLayerWireFacts

namespace IpLayerWireFacts

/-- The reading's wire octets are `wire`. -/
theorem ipWire_eq (l : List U8) : RfcFormIpReading.ipWire l = wire l := rfl

theorem byteAt_take (l : List UInt8) (n i : Nat) (h : i < n) : byteAt (l.take n) i = byteAt l i := by
  unfold byteAt
  rw [List.getElem?_take_of_lt h]

theorem slice_take (l : List UInt8) (n a k : Nat) (h : a + k ≤ n) :
    slice (l.take n) a k = slice l a k := by
  unfold slice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- Two octets at `o` of a list that holds them. -/
theorem take2_drop {α : Type} (l : List α) (o : Nat) (h : o + 2 ≤ l.length) :
    (l.drop o).take 2 = [l[o]'(by omega), l[o + 1]'(by omega)] := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  rfl

/-- The IPv4 address `u32::from_be_bytes` makes of four octets at `o` of a
slice is those octets. -/
theorem u32_octets_natBytes (qs : Slice U8) (o : Nat) (fits : o + 4 ≤ qs.val.length) :
    natBytes 4 (core.num.U32.from_be_bytes (Array.make 4#usize
      [qs.val[o]'(by omega), qs.val[o + 1]'(by omega), qs.val[o + 2]'(by omega),
        qs.val[o + 3]'(by omega)])).val = slice (wire qs.val) o 4 := by
  rw [u32_from_be_bytes_wire]
  unfold slice
  rw [← wire_drop, ← wire_take, take4_drop qs.val o fits]
  rfl

/-- The number `u16::from_be_bytes` makes of two octets at `o` of a slice is
the big-endian 16-bit field there. -/
theorem u16_octets_val (qs : Slice U8) (o : Nat) (fits : o + 2 ≤ qs.val.length) :
    (core.num.U16.from_be_bytes (Array.make 2#usize
      [qs.val[o]'(by omega), qs.val[o + 1]'(by omega)])).val = be16 (wire qs.val) o := by
  rw [CodecMeaning.u16_from_be_bytes, wire_beNat_eq]
  have pair : wire [qs.val[o]'(by omega), qs.val[o + 1]'(by omega)] = slice (wire qs.val) o 2 := by
    unfold slice
    rw [← wire_drop, ← wire_take, take2_drop qs.val o fits]
  have bound : o + 2 ≤ (wire qs.val).length := by rw [wire_length]; exact fits
  change beNat (wire [qs.val[o]'(by omega), qs.val[o + 1]'(by omega)]) 0 2 = beNat (wire qs.val) o 2
  rw [pair]
  unfold beNat
  apply List.foldl_ext
  intro acc k hk
  have hk' := List.mem_range.mp hk
  unfold byteAt slice
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.zero_add]

end IpLayerWireFacts
