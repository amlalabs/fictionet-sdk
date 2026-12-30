import Ipv4Decode
import RfcFormIpHost.State

/-! # What `icmp4Meaning` reads off each kind of message -/

open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerV4

/-- What `icmp4Meaning` reads off a Redirect message `m`, by name. -/
structure Icmp4RedirectRead (m : Bytes) (c : BitVec 8) (g : BitVec 32) (q : Bytes) : Prop where
  len_ge_8 : 8 ≤ m.length
  type_eq : byteAt m 0 = 5
  code_eq : c.toNat = byteAt m 1
  gateway_eq : g = BitVec.ofNat 32 (be32 m 4)
  quote_eq : q = m.drop 8

/-- What `icmp4Meaning` reads off a message `m` of a type it does not know, by name. -/
structure Icmp4UnknownRead (m : Bytes) (ty : BitVec 8) : Prop where
  type_eq : ty.toNat = byteAt m 0
  not_echo_reply : byteAt m 0 ≠ 0
  not_unreachable : byteAt m 0 ≠ 3
  not_source_quench : byteAt m 0 ≠ 4
  not_redirect : byteAt m 0 ≠ 5
  not_echo : byteAt m 0 ≠ 8
  not_time_exceeded : byteAt m 0 ≠ 11
  not_parameter_problem : byteAt m 0 ≠ 12
  not_timestamp : byteAt m 0 ≠ 13
  not_timestamp_reply : byteAt m 0 ≠ 14
  not_information_request : byteAt m 0 ≠ 15
  not_information_reply : byteAt m 0 ≠ 16

theorem icmp4Meaning_cases (m : Bytes) (x : Icmp4Message) (h : icmp4Meaning m = some x) :
    4 ≤ m.length ∧
    match x with
    | .echoReply c .. => 8 ≤ m.length ∧ byteAt m 0 = 0 ∧ c.toNat = byteAt m 1
    | .destinationUnreachable c _ q => 8 ≤ m.length ∧ byteAt m 0 = 3 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .sourceQuench c q => 8 ≤ m.length ∧ byteAt m 0 = 4 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .redirect c g q => Icmp4RedirectRead m c g q
    | .echo c .. => 8 ≤ m.length ∧ byteAt m 0 = 8 ∧ c.toNat = byteAt m 1
    | .timeExceeded c q => 8 ≤ m.length ∧ byteAt m 0 = 11 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .parameterProblem c _ q => 8 ≤ m.length ∧ byteAt m 0 = 12 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .timestamp .. => 8 ≤ m.length ∧ byteAt m 0 = 13
    | .timestampReply .. => 8 ≤ m.length ∧ byteAt m 0 = 14
    | .informationRequest .. => 8 ≤ m.length ∧ byteAt m 0 = 15
    | .informationReply .. => 8 ≤ m.length ∧ byteAt m 0 = 16
    | .unknown ty .. => Icmp4UnknownRead m ty := by
  have hmin4 : 4 ≤ icmp4MinLength (icmpType m) := by
    unfold icmp4MinLength; split <;> [omega; split <;> omega]
  unfold icmp4Meaning at h
  by_cases hlt : m.length < icmp4MinLength (icmpType m)
  · simp [hlt] at h
  simp only [hlt, ↓reduceIte] at h
  have hge_min : icmp4MinLength (icmpType m) ≤ m.length := by omega
  refine ⟨by omega, ?_⟩
  have hcode : (BitVec.ofNat 8 (icmpCode m)).toNat = byteAt m 1 := by
    unfold icmpCode; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Ipv4Decode.byteAt_lt m 1)]
  have htype_b : (BitVec.ofNat 8 (icmpType m)).toNat = byteAt m 0 := by
    unfold icmpType; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Ipv4Decode.byteAt_lt m 0)]
  unfold icmpType at h hge_min
  by_cases h0 : byteAt m 0 = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h0] at hge_min; omega, h0, hcode⟩
  simp only [h0, ↓reduceIte] at h
  by_cases h3 : byteAt m 0 = 3
  · simp only [h3, ↓reduceIte] at h; cases h
    exact ⟨by simp [icmp4MinLength, h3] at hge_min; omega, h3, hcode, rfl⟩
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : byteAt m 0 = 4
  · simp only [h4, ↓reduceIte] at h; cases h
    exact ⟨by simp [icmp4MinLength, h4] at hge_min; omega, h4, hcode, rfl⟩
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : byteAt m 0 = 5
  · simp only [h5, ↓reduceIte] at h; cases h
    exact { len_ge_8 := by simp [icmp4MinLength, h5] at hge_min; omega, type_eq := h5,
            code_eq := hcode, gateway_eq := rfl, quote_eq := rfl }
  simp only [h5, ↓reduceIte] at h
  by_cases h8 : byteAt m 0 = 8
  · simp only [h8, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h8] at hge_min; omega, h8, hcode⟩
  simp only [h8, ↓reduceIte] at h
  by_cases h11 : byteAt m 0 = 11
  · simp only [h11, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h11] at hge_min; omega, h11, hcode, rfl⟩
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : byteAt m 0 = 12
  · simp only [h12, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h12] at hge_min; omega, h12, hcode, rfl⟩
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : byteAt m 0 = 13
  · simp only [h13, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h13] at hge_min; omega, h13⟩
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : byteAt m 0 = 14
  · simp only [h14, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h14] at hge_min; omega, h14⟩
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : byteAt m 0 = 15
  · simp only [h15, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h15] at hge_min; omega, h15⟩
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : byteAt m 0 = 16
  · simp only [h16, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h16] at hge_min; omega, h16⟩
  simp only [h16, ↓reduceIte, Option.some.injEq] at h; cases h
  exact { type_eq := htype_b, not_echo_reply := h0, not_unreachable := h3,
          not_source_quench := h4, not_redirect := h5, not_echo := h8, not_time_exceeded := h11,
          not_parameter_problem := h12, not_timestamp := h13, not_timestamp_reply := h14,
          not_information_request := h15, not_information_reply := h16 }

end IpLayerV4
