import StackProofs.Top.Glue.PollPublicMulticastApplicationState

/-! The octets of an IGMPv2 or MLDv2 message and of its header, from what their fields read. -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip IpLayerWire

set_option autoImplicit false

namespace StackGlue.Poll

theorem octet_lt (m : List UInt8) (k : Nat) : byteAt m k < 256 := by
  unfold byteAt
  cases m[k]? with
  | none => simp
  | some x => simpa using x.toNat_lt

/-- Any `n` octets of a message are the number they read, written back. -/
theorem slice_natBytes (m : List UInt8) (at' n : Nat) (room : at' + n ≤ m.length) :
    slice m at' n = natBytes n (beNat m at' n) := by
  have len : (slice m at' n).length = n := by simp [slice]; omega
  have read : beNat (slice m at' n) 0 n = beNat m at' n := by
    unfold beNat
    apply List.foldl_ext
    intro acc k hk
    have hk' := List.mem_range.mp hk
    have one : byteAt (slice m at' n) k = byteAt m (at' + k) := by
      unfold byteAt slice
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [Nat.zero_add, one]
  rw [← read]
  exact (beNat_of_wire_length (slice m at' n) n len).symm

/-- `withChecksum` reads only the octets outside the checksum. -/
theorem eq_withChecksum {m plain : List UInt8} {at' : Nat} (summed : m = withChecksum m at')
    (same : overwrite m at' [0, 0] = overwrite plain at' [0, 0]) :
    m = withChecksum plain at' := by
  rw [summed]; unfold withChecksum; rw [same]

theorem slice_split (m : List UInt8) (at' n : Nat) :
    m.drop at' = slice m at' n ++ m.drop (at' + n) := by
  unfold slice; rw [← List.drop_drop, List.take_append_drop]

theorem slice_one {m : List UInt8} {at' value : Nat} (room : at' < m.length)
    (read : byteAt m at' = value) : slice m at' 1 = [UInt8.ofNat value] := by
  rw [slice_natBytes m at' 1 (by omega)]
  have : beNat m at' 1 = value := by simp [beNat, List.range_succ, read]
  have lt : value < 256 := by rw [← read]; exact octet_lt _ _
  rw [this]; simp [natBytes, List.range_succ, Nat.mod_eq_of_lt lt]

/-- The eight octets of an IGMPv2 message that is not a query. -/
theorem igmp_octets {kind : Igmp2Kind} {group : U32} {m : List UInt8}
    (notQuery : kind ≠ .query)
    (encodes : Igmp2Encodes { kind := kind, maxRespTime := 0#8, group := group.bv } m) :
    m = withChecksum ([UInt8.ofNat kind.wireType, 0, 0, 0] ++ natBytes 4 group.val) 2 := by
  obtain ⟨len, _, meaning, summed, code⟩ := encodes
  have len8 : m.length = 8 := len
  have code0 : byteAt m 1 = 0 := code notQuery
  have fields : Igmp2Kind.ofWireType (byteAt m 0) = some kind ∧
      BitVec.ofNat 32 (beNat m 4 4) = group.bv := by
    unfold Igmp2Meaning at meaning
    rw [ite_eq_right (by rw [len]; exact Nat.lt_irrefl _)] at meaning
    have same0 : MulticastWire.byteAt m 0 = byteAt m 0 := rfl
    have same4 : MulticastWire.be32 m 4 = beNat m 4 4 := rfl
    rw [same0, same4] at meaning
    cases read : Igmp2Kind.ofWireType (byteAt m 0) with
    | none => rw [read] at meaning; cases meaning
    | some k =>
      rw [read] at meaning
      simp only [Option.some.injEq, Igmp2Message.mk.injEq] at meaning
      exact ⟨by rw [meaning.1], meaning.2.2⟩
  have first : byteAt m 0 = kind.wireType := by
    have read := fields.1
    unfold Igmp2Kind.ofWireType at read
    split at read
    all_goals first | (cases read; assumption) | cases read
  have last : slice m 4 4 = natBytes 4 group.val := by
    rw [slice_natBytes m 4 4 (by omega)]
    have eq := congrArg BitVec.toNat fields.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using beNat_lt m 4 4)] at eq
    rw [eq]; rfl
  refine eq_withChecksum summed ?_
  have all : m = slice m 0 1 ++ (slice m 1 1 ++ (slice m 2 2 ++ (slice m 4 4 ++ []))) := by
    conv_lhs => rw [← List.drop_zero (l := m), slice_split m 0 1, slice_split m (0 + 1) 1,
      slice_split m (0 + 1 + 1) 2, slice_split m (0 + 1 + 1 + 2) 4,
      List.drop_eq_nil_of_le (show m.length ≤ 0 + 1 + 1 + 2 + 4 by omega)]
  have two : (slice m 2 2).length = 2 := by simp [slice]; omega
  rw [slice_one (by omega) first, slice_one (by omega) code0, last] at all
  obtain ⟨x, y, xy⟩ := List.length_eq_two.mp two
  rw [all, xy]
  rfl

/-- The 28 octets of an MLDv2 Report with one record. -/
theorem mld_octets {kind : Mld2RecordType} {src dst : BitVec 128} {group : U128} {m : List UInt8}
    (encodes : Mld2SingleReportEncodes src dst
      { recordType := kind, multicastAddress := group.bv } m) :
    m = (withChecksum (pseudoHeader6 src dst 28 58 ++
      [143, 0, 0, 0, 0, 0, 0, 1, UInt8.ofNat kind.wireType, 0, 0, 0] ++ natBytes 16 group.val)
      42).drop 40 := by
  obtain ⟨len, h0, h1, h4, h6, h8, h9, h10, h12, _, summed⟩ := encodes
  have len28 : m.length = 28 := len
  rw [len28] at summed
  have last : slice m 12 16 = natBytes 16 group.val := by
    rw [slice_natBytes m 12 16 (by omega)]
    have : beNat m 12 16 = group.val := h12
    rw [this]
  have zero4 : slice m 4 2 = [0, 0] := by
    rw [slice_natBytes m 4 2 (by omega), show beNat m 4 2 = 0 from h4]; rfl
  have one6 : slice m 6 2 = [0, 1] := by
    rw [slice_natBytes m 6 2 (by omega), show beNat m 6 2 = 1 from h6]; rfl
  have zero10 : slice m 10 2 = [0, 0] := by
    rw [slice_natBytes m 10 2 (by omega), show beNat m 10 2 = 0 from h10]; rfl
  have all : m = slice m 0 1 ++ (slice m 1 1 ++ (slice m 2 2 ++ (slice m 4 2 ++ (slice m 6 2 ++
      (slice m 8 1 ++ (slice m 9 1 ++ (slice m 10 2 ++ (slice m 12 16 ++ [])))))))) := by
    conv_lhs => rw [← List.drop_zero (l := m), slice_split m 0 1, slice_split m (0 + 1) 1,
      slice_split m (0 + 1 + 1) 2, slice_split m (0 + 1 + 1 + 2) 2,
      slice_split m (0 + 1 + 1 + 2 + 2) 2, slice_split m (0 + 1 + 1 + 2 + 2 + 2) 1,
      slice_split m (0 + 1 + 1 + 2 + 2 + 2 + 1) 1, slice_split m (0 + 1 + 1 + 2 + 2 + 2 + 1 + 1) 2,
      slice_split m (0 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 2) 16,
      List.drop_eq_nil_of_le (show m.length ≤ 0 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 2 + 16 by omega)]
  have two : (slice m 2 2).length = 2 := by simp [slice]; omega
  obtain ⟨x, y, xy⟩ := List.length_eq_two.mp two
  rw [slice_one (by omega) h0, slice_one (by omega) h1, zero4, one6, slice_one (by omega) h8,
    slice_one (by omega) h9, zero10, last, xy] at all
  have plen : (pseudoHeader6 src dst 28 58).length = 40 := by simp [pseudoHeader6]
  have seal_ := eq_withChecksum (plain := pseudoHeader6 src dst 28 58 ++
      [143, 0, 0, 0, 0, 0, 0, 1, UInt8.ofNat kind.wireType, 0, 0, 0] ++ natBytes 16 group.val)
    (show pseudoHeader6 src dst 28 58 ++ m = withChecksum (pseudoHeader6 src dst 28 58 ++ m) 42
      from summed) (by
      unfold overwrite
      rw [List.append_assoc (pseudoHeader6 src dst 28 58), List.take_append, List.take_append,
        List.drop_append, List.drop_append, plen, all]
      rfl)
  rw [← seal_, List.drop_left' plen]

/-- The 40 octets of an IPv6 header with Traffic Class 0, Flow Label 0, 28 octets of payload,
Next Header 58 and Hop Limit 1. -/
theorem header6_octets {b : List UInt8} {src dst : Nat} (len : 40 ≤ b.length)
    (version : v6Version b = 6) (traffic : v6TrafficClass b = 0) (flow : v6FlowLabel b = 0)
    (payload : v6PayloadLength b = 28) (next : v6NextHeader b = 58) (hop : v6HopLimit b = 1)
    (srcEq : v6Src b = src) (dstEq : v6Dst b = dst) :
    b.take 40 = [0x60, 0, 0, 0, 0, 28, 58, 1] ++ natBytes 16 src ++ natBytes 16 dst := by
  have word : beNat b 0 4 = 0x60000000 := by
    unfold v6Version at version
    unfold v6TrafficClass be16 at traffic
    unfold v6FlowLabel be32 at flow
    have b0 := octet_lt b 0; have b1 := octet_lt b 1
    have b2 := octet_lt b 2; have b3 := octet_lt b 3
    simp [beNat, List.range_succ] at traffic flow ⊢
    omega
  have first : slice b 0 4 = [0x60, 0, 0, 0] := by
    rw [slice_natBytes b 0 4 (by omega), word]; rfl
  have second : slice b 4 2 = [0, 28] := by
    rw [slice_natBytes b 4 2 (by omega), show beNat b 4 2 = 28 from payload]; rfl
  have all : b = slice b 0 4 ++ (slice b 4 2 ++ (slice b 6 1 ++ (slice b 7 1 ++ (slice b 8 16 ++
      (slice b 24 16 ++ b.drop 40))))) := by
    conv_lhs => rw [← List.drop_zero (l := b), slice_split b 0 4, slice_split b (0 + 4) 2,
      slice_split b (0 + 4 + 2) 1, slice_split b (0 + 4 + 2 + 1) 1,
      slice_split b (0 + 4 + 2 + 1 + 1) 16, slice_split b (0 + 4 + 2 + 1 + 1 + 16) 16]
  rw [first, second, slice_one (by omega) next, slice_one (by omega) hop,
    slice_natBytes b 8 16 (by omega), slice_natBytes b 24 16 (by omega),
    show beNat b 8 16 = src from srcEq, show beNat b 24 16 = dst from dstEq] at all
  rw [all]
  simp only [← List.append_assoc]
  rw [List.take_left' (by simp)]
  rfl

end StackGlue.Poll
