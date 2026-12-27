import IpLayer.Lemmas.Queue.FragmentRange
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Lemmas.SpecFields.WireSpec

/-! # An IPv6 message that leaves in fragments is fragmented as RFC 8200 section 4.5 says

`Fragmented.carries6` reads the frames of an ICMPv6 message without extension headers: the ICMPv6 header goes in the
first fragment. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire
open FictionetSpec.Ip.Host.Whole (Carries6Reply)

set_option autoImplicit false

namespace IpLayerQueue.OwedMessage

theorem slice_append (b : List UInt8) (at_ m n : Nat) : slice b at_ (m + n) = slice b at_ m ++ slice b (at_ + m) n := by
  rw [slice, slice, slice, List.take_add, List.drop_drop]

/-- The first header of an IPv6 packet without traffic class and flow label, once its Payload Length and Next Header
are those of a fragment. -/
theorem header6_changed {b : List UInt8} (long : 40 ≤ b.length) (version : v6Version b = 6)
    (traffic : v6TrafficClass b = 0) (label : v6FlowLabel b = 0) (length : Nat) :
    overwrite (overwrite (b.take 40) 6 [44]) 4 (natBytes 2 length) =
      natBytes 4 (6 * 2 ^ 28) ++ natBytes 2 length ++ natBytes 1 44 ++ natBytes 1 (v6HopLimit b) ++
        natBytes 16 (v6Src b) ++ natBytes 16 (v6Dst b) := by
  have word : beNat b 0 4 = 6 * 2 ^ 28 := by
    have := Witness.byteAt_lt b 0
    have := Witness.byteAt_lt b 1
    have := Witness.byteAt_lt b 2
    have := Witness.byteAt_lt b 3
    simp [v6Version, v6TrafficClass, v6FlowLabel, be16, be32, beNat, List.range_succ] at *
    omega
  have hop : beNat b 7 1 = v6HopLimit b := by simp [beNat, v6HopLimit, List.range_succ]
  have octets : b.take 40 = natBytes 4 (6 * 2 ^ 28) ++ (natBytes 2 (beNat b 4 2) ++ (natBytes 1 (beNat b 6 1) ++
      (natBytes 1 (v6HopLimit b) ++ (natBytes 16 (v6Src b) ++ natBytes 16 (v6Dst b))))) := by
    have read (at_ n : Nat) (inside : at_ + n ≤ 40) := IpLayerWireFacts.slice_natBytes b at_ n (by omega)
    rw [← word, ← hop, v6Src, v6Dst, ← read 0 4 (by decide), ← read 4 2 (by decide), ← read 6 1 (by decide),
      ← read 7 1 (by decide), ← read 8 16 (by decide), ← read 24 16 (by decide), ← slice_append b 8 16 16,
      ← slice_append b 7 1 32, ← slice_append b 6 1 33, ← slice_append b 4 2 34, ← slice_append b 0 4 36]
    rfl
  have next : [44] = natBytes 1 44 := by decide
  rw [octets, next]
  simp [overwrite, List.take_append, List.drop_append, List.take_of_length_le]

/-- Of each fragment what follows the eight octets of the ICMPv6 header. -/
def piece6 (m : OwedMessage) (i : Nat) : List UInt8 :=
  if i = 0 then slice m.bytes 48 (min m.left m.piece - 8)
  else slice m.bytes (40 + i * m.piece) (min (m.left - i * m.piece) m.piece)

variable {m : OwedMessage}

theorem piece6_joined (eight : 8 ≤ m.piece) (long : 8 ≤ m.left) {k : Nat} (some_ : k ≠ 0) :
    ((List.range k).map m.piece6).foldr (· ++ ·) [] = slice m.bytes 48 (min (k * m.piece) m.left - 8) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_
  have joined := pieces_joined m.bytes 40 m.piece m.left (k + 1)
  have least : m.piece ≤ (k + 1) * m.piece := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons] at joined ⊢
  have split_ (n : Nat) (some_ : 8 ≤ n) : slice m.bytes 40 n = slice m.bytes 40 8 ++ slice m.bytes 48 (n - 8) := by
    rw [← slice_append, Nat.add_sub_cancel' some_]
  rw [split_ (min ((k + 1) * m.piece) m.left) (by omega)] at joined
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.add_zero] at joined
  rw [split_ (min m.left m.piece) (by omega), List.append_assoc] at joined
  exact List.append_cancel_left joined

theorem lengths_joined (parts : List (List UInt8)) :
    (parts.map List.length).foldl (· + ·) 0 = (parts.foldr (· ++ ·) []).length := by
  rw [← List.sum_eq_foldl_nat]
  induction parts <;> simp_all

variable {p : Ipv6Packet} {cfg : HostConfig}

/-- An ICMPv6 message whose data leave in pieces that fit `limit`, none of them sent yet, is fragmented as RFC 8200
section 4.5 says. -/
theorem Fragmented.carries6 (cut : m.Fragmented) (eight : 8 ≤ m.piece) (start : m.gone = 0)
    (six : m.nextHop.length = 16)
    (encodes : Ipv6Encodes (protocolConfig6 cfg) p m.bytes) (exts : p.exts = []) (tail : p.tail = .upper nhIcmpv6 40)
    (upper : upperHeaderSize (protocolConfig6 cfg) nhIcmpv6 (m.bytes.drop 40) = 8) (label : v6FlowLabel m.bytes = 0)
    (small : m.identification < 2 ^ 32) {limit : Nat} (least : 1280 ≤ limit) (fits : 48 + m.piece ≤ limit)
    (long : m.piece < m.left) : Carries6Reply cfg limit m.bytes m.frames (some (BitVec.ofNat 32 m.identification)) := by
  obtain ⟨version, traffic⟩ : v6Version m.bytes = 6 ∧ v6TrafficClass m.bytes = 0 := by
    rcases cut.datagram with ⟨four, _⟩ | ⟨_, facts⟩
    · omega
    · exact facts
  have some_ : m.piece ≠ 0 := by omega
  have left : m.left = m.bytes.length - 40 := by simp [OwedMessage.left, header, six, start]
  have most := cut.most.trans m.longest_le
  have payload := cut.small
  have whole := cut.piece8
  let n := count m.left m.piece
  have inside {i : Nat} : i < n ↔ i * m.piece < m.left := lt_count some_
  have two : 1 < n := inside.mpr (by omega)
  have all : m.left ≤ n * m.piece := Nat.le_of_not_lt (inside.not.mp (lt_irrefl n))
  have frames : m.frames = (List.range n).map fun i => (m.later i).fragment := frames_range m some_ (by omega)
  have octets (i : Nat) : (m.later i).fragment.bytes =
      fragment6 m.bytes m.identification (i * m.piece) (min (m.left - i * m.piece) m.piece) := by
    simp only [fragment, later, OwedMessage.left, header, six, start, Nat.reduceEqDiff, ↓reduceIte, Nat.zero_add,
      Nat.sub_zero]
  have size {i : Nat} (before : i < n) : (m.later i).fragment.bytes.length =
      48 + min (m.left - i * m.piece) m.piece := by
    have := inside.mp before
    rw [octets]
    simp only [fragment6, slice, List.length_append, length_natBytes, List.length_take, List.length_drop]
    omega
  have encoded := encodes.fields
  let parts : Ipv6Parts :=
    { perFragment := m.bytes.take 40, nhField := 6, extAndUpper := slice m.bytes 40 8,
      fragmentable := slice m.bytes 48 (m.bytes.length - 48) }
  have ends : slice m.bytes 40 8 = (m.bytes.drop 40).take 8 := rfl
  refine .inr ⟨_, 8, parts, m.frames.map (·.bytes), rfl, ⟨p, encodes, ?_, by simp [exts], ?_, ?_⟩, ?_, by simp, ?_⟩
  · have := encoded.length_eq
    omega
  · rw [tail]
    exact ⟨upper.symm, by omega⟩
  · simp [exts, tail, parts]
  · refine ⟨(List.range n).map m.piece6, by simp only [List.length_map, List.length_range]; omega, by simp [frames], least, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [parts, List.length_take]; omega
    · simp only [parts, List.length_take]; omega
    · simp only [parts, slice, List.length_take, List.length_drop]; omega
    · rw [piece6_joined eight (by omega) (by omega), Nat.min_eq_right all, left]
      rfl
    · intro i piece packet at_ sent
      simp only [frames, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range,
        List.getElem_range] at at_ sent
      obtain ⟨_, ⟨before, rfl⟩, rfl⟩ := at_
      obtain ⟨_, ⟨_, ⟨_, rfl⟩, rfl⟩, rfl⟩ := sent
      have within := inside.mp before
      have next : i + 1 < n ↔ i * m.piece + m.piece < m.left := by rw [inside, Nat.succ_mul]
      have blocks : i * m.piece % 8 = 0 := by rw [Nat.mul_mod, whole]; simp
      have gone (later : i ≠ 0) : m.piece ≤ i * m.piece := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero later)
      have before_ (later : i ≠ 0) :
          (((List.range n).map m.piece6).take i |>.map List.length).foldl (· + ·) 0 = i * m.piece - 8 := by
        rw [← List.map_take, List.take_range, Nat.min_eq_left before.le, lengths_joined,
          piece6_joined eight (by omega) later, Nat.min_eq_left within.le]
        have := gone later
        simp only [slice, List.length_take, List.length_drop]
        omega
      let data := min (m.left - i * m.piece) m.piece
      have carried : (if i = 0 then parts.extAndUpper else []) ++ m.piece6 i =
          slice m.bytes (40 + i * m.piece) data := by
        by_cases first : i = 0
        · subst first
          simp only [↓reduceIte, piece6, data, parts, Nat.zero_mul, Nat.sub_zero, Nat.add_zero]
          rw [← slice_append, Nat.add_sub_cancel' (by omega)]
        · simp only [first, ↓reduceIte, piece6, data, List.nil_append]
      have starts : (if i = 0 then 0 else parts.extAndUpper.length +
          (((List.range n).map m.piece6).take i |>.map List.length).foldl (· + ·) 0) = i * m.piece := by
        by_cases first : i = 0
        · simp [first]
        · have := gone first
          rw [ite_eq_right first, before_ first]
          simp only [parts, slice, List.length_take, List.length_drop]
          omega
      have sliced : (slice m.bytes (40 + i * m.piece) data).length = data := by
        simp only [slice, List.length_take, List.length_drop, data]
        omega
      have length : (if i = 0 then parts.extAndUpper else []).length + (m.piece6 i).length = data := by
        rw [← List.length_append, carried, sliced]
      have perFragment : parts.perFragment.length = 40 := by simp only [parts, List.length_take]; omega
      have last : i + 1 = n ↔ ¬ 40 + i * m.piece + data < m.bytes.length := by simp only [data]; omega
      dsimp only
      rw [starts, List.append_assoc _ _ (m.piece6 i), carried, Nat.add_assoc _ _ (m.piece6 i).length, length,
          perFragment,
        List.length_map, List.length_range, sliced]
      refine ⟨by simp only [data]; omega, fun _ => by simp only [data]; omega, blocks, by omega,
        by simp only [data]; omega, ?_, by rw [size before]; omega⟩
      have next_ : UInt8.ofNat (byteAt (m.bytes.take 40) 6) :: [0] =
          natBytes 1 (v6NextHeader m.bytes) ++ natBytes 1 0 := by
        simp only [natBytes, v6NextHeader, byteAt, List.getElem?_take]
        exact congrArg (· :: [0]) (UInt8.toNat_inj.mp (by simp))
      have more : (if i + 1 = n then 0 else 1) = if 40 + i * m.piece + data < m.bytes.length then 1 else 0 := by
        rw [if_congr last rfl rfl, ite_not]
      rw [octets, header6_changed (by omega) version traffic label, fragment6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
        next_, more]
      simp only [List.append_assoc, Nat.sub_self, Nat.zero_add, data]
  · intro pair there
    rw [frames, List.map_map, List.zip_map', List.mem_map] at there
    obtain ⟨i, -, rfl⟩ := there
    refine ⟨rfl, ?_⟩
    show 0 = trafficClass6 (m.later i).fragment.bytes
    rw [octets, (fragment6_fields ..).traffic]

end IpLayerQueue.OwedMessage
