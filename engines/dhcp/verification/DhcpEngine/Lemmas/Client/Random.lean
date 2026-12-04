import DhcpEngine.Record.Client.Pol

/-! # The client's retransmission strategy meets RFC 2131 §4.1's randomness MUSTs

`pol_random_must` proves `Dhcp.ClientRandomMust pol id`: the client's delays
(`DhcpClientView.pol`) are a randomized exponential backoff (`BackoffMust`),
and its 'xid' map, the identity, is one-to-one (`XidMapMust`).

The witnesses for `BackoffMust`: no growth past a cap of 64 s
(`cap = some 64000`), a base of 4 s (`base = 4000`), doubling
(`num = 2`, `den = 1`), and a jitter of at most one second (`jMax = 1000`).
The mean before retransmission `k` is then `retryCenter k`.

The sums over all 2^32 random words are never evaluated. Each stage's sum
(`backoffMass pol k`) splits into `2^32 * (retryCenter k - 1000)` plus the
sum of the draws `w mod 2001` (`drawMass`), which does not depend on `k` and
is at most `2000 * 2^32`. That is enough for the mean and growth clauses.
For the spread clause, among the first `n` words at most `⌈n / 2001⌉` give
the same draw, so at least `2^32 - ⌈2^32 / 2001⌉ ≥ 2^30` words give a delay
other than any fixed one. -/

namespace DhcpClientView

/-! ## Sums over lists -/

/-- A running sum's starting value comes out of the sum. -/
theorem foldl_sum_shift {α : Type} (f : α → Nat) : ∀ (l : List α) (a b : Nat),
    l.foldl (fun t w => t + f w) (a + b) = l.foldl (fun t w => t + f w) a + b
  | [], _, _ => rfl
  | x :: l, a, b => by
    simp only [List.foldl_cons]
    rw [show a + b + f x = a + f x + b by omega]
    exact foldl_sum_shift f l (a + f x) b

/-- A constant added to every term adds the constant times the length. -/
theorem foldl_sum_add_const {α : Type} (A : Nat) (f : α → Nat) : ∀ (l : List α) (a : Nat),
    l.foldl (fun t w => t + (A + f w)) a = l.foldl (fun t w => t + f w) a + A * l.length
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_sum_add_const A f l, show a + (A + f x) = a + f x + A by omega,
      foldl_sum_shift f l (a + f x) A, Nat.mul_add, Nat.mul_one]
    omega

/-- A sum of terms each at most `B` is at most `B` times the length. -/
theorem foldl_sum_le {α : Type} (f : α → Nat) (B : Nat) (hf : ∀ x, f x ≤ B) :
    ∀ (l : List α) (a : Nat), l.foldl (fun t w => t + f w) a ≤ a + l.length * B
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := foldl_sum_le f B hf l (a + f x)
    have hx := hf x
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## Counting words by their draw -/

/-- Among the first `n` words, at most `⌈(n - r) / 2001⌉` have `w mod 2001 = r`
(here `r = d - A`); every other word gives `A + w mod 2001 ≠ d`. -/
theorem filter_draw_ne_ge (A d : Nat) : ∀ n : Nat,
    n ≤ ((List.range n).filter (fun w => (A + w % 2001) != d)).length +
      (n + 2000 - (d - A)) / 2001
  | 0 => Nat.zero_le _
  | n + 1 => by
    have ih := filter_draw_ne_ge A d n
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : A + n % 2001 = d
    · have hf : ([n].filter (fun w => (A + w % 2001) != d)).length = 0 := by simp [h]
      rw [hf]
      omega
    · have hf : ([n].filter (fun w => (A + w % 2001) != d)).length = 1 := by simp [h]
      rw [hf]
      omega

/-! ## The strategy -/

/-- Every center is at least 4 s. -/
theorem retryCenter_ge (k : Nat) : 4000 ≤ retryCenter k := by
  unfold retryCenter
  have := Nat.two_pow_pos k
  omega

/-- On a word below 2^32, the draw is the word mod 2001. -/
theorem pol_ofNat (k w : Nat) (hw : w < 2 ^ 32) :
    pol k (UInt32.ofNat w) = retryCenter k - 1000 + w % 2001 := by
  show retryCenter k - 1000 + (UInt32.ofNat w).toNat % 2001 = _
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hw]

/-- The sum of the draws over all 2^32 words. -/
def drawMass : Nat :=
  (List.range (2 ^ 32)).foldl (fun t w => t + (UInt32.ofNat w).toNat % 2001) 0

/-- Each draw is at most 2000, so their sum is at most `2^32 * 2000`. -/
theorem drawMass_le : drawMass ≤ 2 ^ 32 * 2000 := by
  have h := foldl_sum_le (fun w : Nat => (UInt32.ofNat w).toNat % 2001) 2000
    (fun w => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (List.range (2 ^ 32)) 0
  rw [List.length_range, Nat.zero_add] at h
  exact h

/-- A stage's sum: the center less one second for every word, plus the draws. -/
theorem pol_mass (k : Nat) :
    Dhcp.backoffMass pol k = drawMass + (retryCenter k - 1000) * 2 ^ 32 := by
  have h := foldl_sum_add_const (retryCenter k - 1000)
    (fun w : Nat => (UInt32.ofNat w).toNat % 2001) (List.range (2 ^ 32)) 0
  rw [List.length_range] at h
  exact h

/-- At least 2^30 words give a delay other than `d`. -/
theorem pol_spread (k d : Nat) :
    2 ^ 30 ≤ ((List.range (2 ^ 32)).filter (fun w => pol k (UInt32.ofNat w) != d)).length := by
  have hc : ∀ w ∈ List.range (2 ^ 32),
      (pol k (UInt32.ofNat w) != d) = ((retryCenter k - 1000 + w % 2001) != d) := by
    intro w hw
    rw [pol_ofNat k w (List.mem_range.mp hw)]
  rw [List.filter_congr hc]
  have h := filter_draw_ne_ge (retryCenter k - 1000) d (2 ^ 32)
  omega

/-- The client's strategy meets the randomness MUSTs of RFC 2131 §4.1
(`ClientRandomMust`): a randomized exponential backoff with mean 4 s doubled
up to 64 s and jitter within one second (`BackoffMust`), and a one-to-one
'xid' map (`XidMapMust`). -/
theorem pol_random_must : Dhcp.ClientRandomMust DhcpClientView.pol id := by
  refine ⟨⟨some 64000, 4000, 2, ⟨1, 1000, ?_⟩⟩, fun _ _ h => h⟩
  dsimp only
  have hmean : ∀ k, min (4000 * 2 ^ k / 1 ^ k) ((some 64000).getD (4000 * 2 ^ k / 1 ^ k)) =
      retryCenter k := by
    intro k
    simp only [Nat.one_pow, Nat.div_one, Option.getD_some]
    rfl
  refine ⟨by decide, fun c hc => by cases hc; decide, Nat.one_pos, ⟨Nat.one_lt_two,
    by decide, by decide, ⟨fun k w => ?_, fun k => ?_, fun k hk => ?_, pol_spread⟩⟩⟩
  · rw [hmean k]
    have hc := retryCenter_ge k
    have hr : w.toNat % 2001 < 2001 := Nat.mod_lt _ (by decide)
    show retryCenter k - 1000 ≤ retryCenter k - 1000 + w.toNat % 2001 ∧
      retryCenter k - 1000 + w.toNat % 2001 ≤ retryCenter k + 1000
    omega
  · rw [hmean k, pol_mass]
    have hc := retryCenter_ge k
    have hd := drawMass_le
    constructor <;> omega
  · rw [hmean k, hmean (k + 1)] at hk
    rw [pol_mass, pol_mass]
    have hc := retryCenter_ge k
    omega

end DhcpClientView

#print axioms DhcpClientView.pol_random_must
