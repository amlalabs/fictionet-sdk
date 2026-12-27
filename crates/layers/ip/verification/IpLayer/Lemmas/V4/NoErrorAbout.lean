import RfcFormIpHost

/-! # IP layer proofs: the ICMP messages no error goes about

This file: `icmp4NoErrorAbout_take`, `icmp4NoErrorAbout_of_drop`, `icmp4NotError_of_not_zeroNoErrorAbout4`. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

/-- A prefix of at least one octet tells as much as the whole message. -/
theorem icmp4NoErrorAbout_take (l : List UInt8) (n : Nat) (hn : 0 < n) :
    icmp4NoErrorAbout (l.take n) = icmp4NoErrorAbout l := by
  cases l with
  | nil => simp
  | cons a t =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp [icmp4NoErrorAbout, byteAt]

/-- The first octet after the header is the octet of the message at 0. -/
theorem byteAt_drop_zero (l : List UInt8) (n : Nat) : byteAt (l.drop n) 0 = byteAt l n := by
  unfold byteAt; rw [List.getElem?_drop, Nat.add_zero]

/-- A first fragment no error is owed about carries no RFC 1122 3.2.2 ICMP error message. -/
theorem icmp4NotError_of_not_zeroNoErrorAbout4 {z : Zero} (h : ¬ zeroNoErrorAbout4 z) :
    v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
      icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false := by
  intro hp _
  cases he : icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) with
  | false => rfl
  | true =>
    exfalso; apply h; refine ⟨hp, ?_⟩
    unfold icmp4NoErrorAbout linuxIcmpError4 icmpError4
    rw [byteAt_drop_zero]
    unfold icmp4IsErrorType at he
    simp only [decide_eq_true_eq] at he
    rcases he with e | e | e | e | e <;> simp [e]

end IpLayerV4
