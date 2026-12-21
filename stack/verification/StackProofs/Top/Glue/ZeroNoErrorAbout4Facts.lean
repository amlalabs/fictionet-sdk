import RfcFormIpHost

/-! # Facts about `zeroNoErrorAbout4` for the stack's IPv4 reassembly expiry proofs

`notError_of_not_zeroNoErrorAbout4`: a first fragment Linux owes an error about carries no
RFC 1122 3.2.2 ICMP error message. `zeroNoErrorAbout4_iff_quote`: native `timed_out` asks
`is_icmp_error` of the first `min k 8` data octets of the first fragment; the answer is
`zeroNoErrorAbout4` of that fragment. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace StackGlue.Poll

/-- A first fragment Linux owes an error about carries no RFC 1122 3.2.2 ICMP error message. -/
theorem notError_of_not_zeroNoErrorAbout4 {z : Zero} (h : ¬ zeroNoErrorAbout4 z) :
    v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
      icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false := by
  intro hp _
  cases he : icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) with
  | false => rfl
  | true =>
    exfalso; apply h; refine ⟨hp, ?_⟩
    have hb : byteAt (z.invoking.drop (v4HeaderLen z.invoking)) 0 =
        byteAt z.invoking (v4HeaderLen z.invoking) := by
      unfold byteAt; rw [List.getElem?_drop, Nat.add_zero]
    unfold icmp4NoErrorAbout linuxIcmpError4 icmpError4
    rw [hb]
    unfold icmp4IsErrorType at he
    simp only [decide_eq_true_eq] at he
    rcases he with e | e | e | e | e <;> simp [e]

/-- The quote native `timed_out` tests: the first `min k 8` octets after the header `hl` of a
first fragment of `hl + k` octets. For an ICMP fragment, `is_icmp_error` of it is
`zeroNoErrorAbout4`. -/
theorem zeroNoErrorAbout4_iff_quote {z : Zero} {q : List UInt8} {hl k n : Nat}
    (hp : v4Protocol z.invoking = 1) (hhl : v4HeaderLen z.invoking = hl)
    (hlen : z.invoking.length = hl + k) (hn : n = min k 8)
    (hq : q = (z.invoking.drop hl).take n) :
    zeroNoErrorAbout4 z ↔ icmp4NoErrorAbout q = true := by
  unfold zeroNoErrorAbout4
  rw [hhl, hq]
  have same : icmp4NoErrorAbout ((z.invoking.drop hl).take n) = icmp4NoErrorAbout (z.invoking.drop hl) := by
    rcases hd : z.invoking.drop hl with _ | ⟨a, t⟩
    · simp
    · have hk : 0 < k := by
        have := congrArg List.length hd; simp only [List.length_drop, List.length_cons] at this; omega
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm]; simp [icmp4NoErrorAbout, byteAt]
  rw [same]; exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

end StackGlue.Poll
