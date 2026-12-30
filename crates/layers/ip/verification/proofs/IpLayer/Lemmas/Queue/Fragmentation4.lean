import Ip.Facts.EncodeUnique
import Ip.Facts.Reassemble4
import IpLayer.Lemmas.Queue.FragmentRange
import IpLayer.Lemmas.SpecFields.ProtoFrag
import IpLayer.Lemmas.SpecFields.WireSpec

/-! # An IPv4 message that leaves in fragments is fragmented as RFC 791 section 3.2 says

`fragment4_encodes` reads one fragment as a datagram, `frames4_carry` all the frames of a message. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Witness IpLayerWire
open FictionetSpec.Ip.Host.Whole (Carries4 Carries4Reply)

set_option autoImplicit false

namespace IpLayerQueue.OwedMessage

/-- The fragment of the datagram `d`, whose octets are `b`, with `length` octets of its data from `offset` on. -/
def datagram4 (d : Ipv4Datagram) (b : List UInt8) (offset length : Nat) : Ipv4Datagram where
  header := { d.header with
    totalLength := BitVec.ofNat 16 (20 + length)
    mf := decide (20 + offset + length < b.length)
    fragmentOffset := BitVec.ofNat 13 (offset / 8)
    checksum := BitVec.ofNat 16 (v4Checksum (fragment4 b offset length)) }
  payload := slice b (20 + offset) length

/-- What a fragment says of its place in the datagram `b`, and what it keeps of `b`'s header besides `Fields4`. -/
structure Place4 (b f : List UInt8) (offset length : Nat) : Prop where
  identification : v4Identification f = v4Identification b
  reserved : v4ReservedFlag f = false
  df : v4DF f = false
  mf : v4MF f = decide (20 + offset + length < b.length)
  offset_eq : v4FragmentOffset f = offset / 8
  ttl : v4Ttl f = v4Ttl b
  protocol : v4Protocol f = v4Protocol b

theorem fragment4_place (b : List UInt8) {offset length : Nat} (low : offset < 65536) :
    Place4 b (fragment4 b offset length) offset length := by
  have ttl : v4Ttl b < 256 := Witness.byteAt_lt b 8
  have protocol : v4Protocol b < 256 := Witness.byteAt_lt b 9
  have identification : v4Identification b < 65536 := beNat_lt b 4 2
  by_cases more : 20 + offset + length < b.length <;> constructor <;>
    simp [fragment4, fragmentHeader4, v4Identification, v4ReservedFlag, v4DF, v4MF, v4FragmentOffset, v4Ttl, v4Protocol, be16,
        beNat,
      byteAt, natBytes, List.range_succ, more] at * <;> omega

variable {d : Ipv4Datagram} {b : List UInt8}

/-- A fragment without options is a datagram a host may send: one that is not the last has whole blocks of eight octets. -/
theorem fragment4_encodes (encodes : Ipv4Encodes d b) (first : byteAt b 0 = 69) {offset length : Nat}
    (df : d.header.df = false) (inside : 20 + offset + length ≤ b.length)
    (blocks : 20 + offset + length < b.length → length % 8 = 0) :
    Ipv4Encodes (datagram4 d b offset length) (fragment4 b offset length) := by
  have encoded := encodes.fields
  have size : b.length < 65536 := by rw [encoded.length_eq]; exact beNat_lt b 2 2
  have long := fragment4_length inside
  have same := fragment4_fields b offset length (by omega)
  have place := fragment4_place b (length := length) (show offset < 65536 by omega)
  have ihl : v4Ihl b = 5 := by unfold v4Ihl; rw [first]
  have ihl' : v4Ihl (fragment4 b offset length) = 5 := by unfold v4Ihl; rw [same.first]
  have formed := (fragment4_formed b offset length (by omega) inside).1
  have sum := formed.2.2.2.2.2
  rw [header4, ihl'] at sum
  have valid : plainValid (fragment4 b offset length) = true := by
    simp only [plainValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', v4Version, same.first,
      ihl', same.total, long, place.reserved, place.mf, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        bne_eq_false_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨by omega, trivial⟩, trivial⟩, sum⟩, by omega⟩, le_rfl⟩, trivial⟩, by
      by_cases more : 20 + offset + length < b.length
      · exact .inr (by have := blocks more; omega)
      · exact .inl more⟩
  obtain ⟨_, _, _, _, _, options, read, rfl⟩ := meaning_parts encoded.meaning
  have none_ : options = [] := by
    simpa [v4HeaderLen, ihl, slice, frameIpv4Options, interpretAll, eq_comm] using read
  subst none_
  have kept : v4DF b = false := df
  have clear : v4ReservedFlag b = false :=
    Bool.eq_false_iff.mpr fun set_ => encoded.valid .reservedFlag ⟨valid_trusted encoded.valid, set_⟩
  refine Ipv4EncodesFields.spec {
    valid := plainValid_valid valid true
    length_eq := long.trans same.total.symm
    checksummed := by rw [v4HeaderLen, ihl']; exact fragment4_checksummed b offset length
    options_allowed := by simp [datagram4]
    meaning := ?_ }
  have data : slice (fragment4 b offset length) 20 (20 + length - 20) = slice b (20 + offset) length := by
    rw [slice, fragment4, List.drop_left' (fragmentHeader4_length _ _ _ _), List.take_of_length_le]
    simp only [slice, List.length_take]; omega
  unfold ipv4Meaning
  simp only [v4HeaderLen, ihl', same.total, long, Nat.reduceMul, Nat.sub_self, data, ge_iff_le, Nat.le_add_right,
      le_refl,
    show slice (fragment4 b offset length) 20 0 = [] from rfl, frameIpv4Options, interpretAll, and_self, ↓reduceIte,
    List.map_nil, same.tos, same.protocol, same.source, same.destination, place.identification, place.reserved,
    place.df, place.mf, place.offset_eq, place.ttl]
  simp only [datagram4, ihl, kept, clear]

/-- The octets of an IPv4 message once `i` of its fragments left. -/
theorem later_octets {m : OwedMessage} (start : m.gone = 0) (four : m.nextHop.length = 4) (i : Nat) :
    (m.later i).fragment.bytes = fragment4 m.bytes (i * m.piece) (min (m.left - i * m.piece) m.piece) := by
  simp only [fragment, later, OwedMessage.left, header, four, start, ↓reduceIte, Nat.zero_add, Nat.sub_zero]

/-- Each fragment of an IPv4 message is a datagram a host may send. -/
theorem Fragmented.read {m : OwedMessage} (cut : m.Fragmented) (some_ : m.piece ≠ 0) (start : m.gone = 0)
    (four : m.nextHop.length = 4) (encodes : Ipv4Encodes d m.bytes) (first : byteAt m.bytes 0 = 69)
    (df : d.header.df = false) {i : Nat} (before : i < count m.left m.piece) :
    Ipv4Encodes (datagram4 d m.bytes (i * m.piece) (min (m.left - i * m.piece) m.piece))
        (m.later i).fragment.bytes := by
  have inside := (lt_count some_).mp before
  have left : m.left = m.bytes.length - 20 := by simp [OwedMessage.left, header, four, start]
  rw [later_octets start four]
  refine fragment4_encodes encodes first df (by omega) fun more => ?_
  rw [Nat.min_eq_right (by omega)]
  exact cut.piece8

/-- A message whose data leave in pieces that fit `limit`, none of them sent yet, is fragmented as RFC 791 section 3.2
says. -/
theorem Fragmented.carries4 {m : OwedMessage} (cut : m.Fragmented) (some_ : m.piece ≠ 0) (start : m.gone = 0)
    (four : m.nextHop.length = 4) (encodes : Ipv4Encodes d m.bytes) (first : byteAt m.bytes 0 = 69)
    (df : d.header.df = false) (whole : Ipv4Whole d) (tos : d.header.tos = 0) {limit : Nat} (least : 68 ≤ limit)
    (fits : 20 + m.piece ≤ limit) (long : limit < m.bytes.length) : Carries4Reply limit d m.frames := by
  have encoded := encodes.fields
  have size : m.bytes.length < 65536 := by rw [encoded.length_eq]; exact beNat_lt m.bytes 2 2
  have eight := cut.piece8
  have left : m.left = m.bytes.length - 20 := by simp [OwedMessage.left, header, four, start]
  let n := count m.left m.piece
  let data := fun i => min (m.left - i * m.piece) m.piece
  let part := fun i => datagram4 d m.bytes (i * m.piece) (data i)
  have inside {i : Nat} (before : i < n) : i * m.piece < m.left := (lt_count some_).mp before
  have full {i : Nat} (before : i + 1 < n) : data i = m.piece := by
    have := inside before
    rw [Nat.succ_mul] at this
    exact Nat.min_eq_right (by omega)
  have last {i : Nat} (end_ : i + 1 = n) : 20 + i * m.piece + data i = m.bytes.length := by
    have := (lt_count (i := i + 1) (left := m.left) some_).not.mp (by omega)
    have := inside (i := i) (by omega)
    simp only [data]
    rw [Nat.succ_mul] at *
    omega
  have read {i : Nat} (before : i < n) := cut.read some_ start four encodes first df before
  have blocks (i : Nat) : i * m.piece % 8 = 0 := by rw [Nat.mul_mod, eight]; simp
  have frames : m.frames = (List.range n).map fun i => (m.later i).fragment :=
    frames_range m some_ (by have := cut.waiting; simp only [header, four, start, ↓reduceIte] at this; omega)
  have total {i : Nat} (before : i < n) : (part i).header.totalLength.toNat = 20 + data i := by
    have := inside before
    show (BitVec.ofNat 16 (20 + data i)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    simp only [data]; omega
  obtain ⟨_, _, _, _, _, options, read_, same⟩ := meaning_parts encoded.meaning
  have none_ : d.header.options = [] := by
    have : options = [] := by
      simpa [v4HeaderLen, v4Ihl, first, slice, frameIpv4Options, interpretAll, eq_comm] using read_
    rw [same, this]; rfl
  have ihl : d.header.ihl.toNat = 5 := by rw [same]; simp [v4Ihl, first]
  have payload : d.payload = slice m.bytes 20 m.left := by
    rw [same, left, encoded.length_eq]; simp only [v4HeaderLen, v4Ihl, first]
  have length : d.header.totalLength.toNat = m.bytes.length := by
    rw [same, encoded.length_eq]; exact Nat.mod_eq_of_lt (encoded.length_eq ▸ size)
  have clear : d.header.reservedFlag = false := by
    rw [same]
    exact Bool.eq_false_iff.mpr fun set_ => encoded.valid .reservedFlag ⟨valid_trusted encoded.valid, set_⟩
  have sent {i : Nat} {f : Ipv4Datagram} (at_ : ((List.range n).map part)[i]? = some f) : i < n ∧ f = part i := by
    simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range,
      List.getElem_range] at at_
    obtain ⟨_, ⟨before, rfl⟩, rfl⟩ := at_
    exact ⟨before, rfl⟩
  have size_ (i : Nat) (before : i < n) : (part i).payload.length = data i := by
    have := inside before
    simp only [part, datagram4, slice, List.length_take, List.length_drop, data]; omega
  have before_ {i : Nat} (before : i < n) :
      (((List.range n).map part).take i).map (fun g => g.payload.length) = List.replicate i m.piece := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left before.le, List.map_map]
    refine List.eq_replicate_iff.mpr ⟨by simp, fun _ there => ?_⟩
    obtain ⟨j, small, rfl⟩ := List.mem_map.mp there
    have small := List.mem_range.mp small
    exact (size_ j (by omega)).trans (full (by omega))
  have some' : 0 < n := (lt_count some_).mpr (by omega)
  refine .inr ⟨length ▸ long, (List.range n).map part, Ipv4FragmentationFields.spec {
    df_clear := df
    frags_nonempty := by simpa using some'.ne'
    mtu_ge_68 := least
    encodes := ⟨_, encodes⟩
    data_joined := by
      rw [List.map_map, payload]
      have joined := pieces_joined m.bytes 20 m.piece m.left n
      have all : m.left ≤ n * m.piece := Nat.le_of_not_lt ((lt_count some_).not.mp (lt_irrefl n))
      rwa [Nat.min_eq_right all] at joined
    per_fragment := fun i f at_ => ?_ }, by simp [frames], fun pair there => ?_⟩
  · obtain ⟨before, rfl⟩ := sent at_
    have within := inside before
    have some_data : data i ≠ 0 := by simp only [data]; omega
    have sum : (((List.range n).map part).take i |>.map fun g => g.payload.length).foldl (· + ·) 0 = i * m.piece := by
      rw [before_ before, ← List.sum_eq_foldl_nat, List.sum_replicate_nat]
    have small : data i ≤ m.piece := Nat.min_le_right ..
    simp only [sum, List.length_map, List.length_range, size_ i before, total before, whole.1, Nat.zero_mul,
        Nat.zero_add]
    refine ⟨⟨_, read before⟩, fun _ empty => some_data ?_, blocks i, ?_, fun next => ⟨?_, ?_⟩, fun end_ => ?_, by omega,
      ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => ?_⟩
    · rw [← size_ i before, empty]; rfl
    · show (BitVec.ofNat 13 (i * m.piece / 8)).toNat * 8 = _
      have := blocks i
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · have := inside next
      rw [Nat.succ_mul] at this
      simp only [part, datagram4, decide_eq_true_eq, full next]; omega
    · rw [full next]; exact eight
    · rw [whole.2]
      simp only [part, datagram4, decide_eq_false_iff_not, last end_, lt_irrefl, not_false_eq_true]
    · show _ = d.header.ihl.toNat * 4 + _
      rw [ihl]
    · exact clear
    · show substantive d.header.options = _
      rw [none_]; rfl
  · rw [frames, List.zip_map', List.mem_map] at there
    obtain ⟨i, before, rfl⟩ := there
    have before := List.mem_range.mp before
    have := inside before
    have small : data i ≤ m.piece := Nat.min_le_right ..
    refine ⟨⟨read before, by rw [show (part i).header.tos = d.header.tos from rfl, tos]; rfl⟩, ?_⟩
    rw [later_octets start four, fragment4_length (by omega)]
    omega

end IpLayerQueue.OwedMessage
