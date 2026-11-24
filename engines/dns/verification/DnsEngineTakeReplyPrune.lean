import FictionetEngineDns
import DnsProtoSpec
import DnsResolver

/-! # The live server list after a server fault (RFC 1035 7.2)

The live servers of a lookup are its first `count` configured servers whose
bit in the `removed` mask is clear, as the endpoints `rfc/dns` reads. Setting
bit `k` takes exactly server `k` out: when the configured servers are
distinct, that is `Dns.Resolver.PruneRecommended`'s
`after = before.filter (· ≠ server)`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineTakeReplyPrune

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

/-- The live servers of a mask `m` over the servers `sv`. -/
def live {S : Std.Usize} (sv : Array Endpoint S) (cnt m : Nat) : List Dns.Endpoint :=
  (List.range cnt).filterMap fun j =>
    if j < 64 ∧ m / 2 ^ j % 2 = 1 then none else (sv.val[j]?).map fun e => epOf(e)

theorem bit_or (m k j : Nat) (hk : k < 64) :
    ((j < 64 ∧ (m ||| 2 ^ k) / 2 ^ j % 2 = 1) ↔ ((j < 64 ∧ m / 2 ^ j % 2 = 1) ∨ j = k)) := by
  have hb : ∀ x i : Nat, (x / 2 ^ i % 2 = 1) ↔ x.testBit i = true := by
    intro x i
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp
  rw [hb, hb, Nat.testBit_or, Nat.testBit_two_pow]
  constructor
  · rintro ⟨hj, h⟩
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Or.inl ⟨hj, h⟩
    · right; simpa [eq_comm] using h
  · rintro (⟨hj, h⟩ | h)
    · exact ⟨hj, by simp [h]⟩
    · subst h; exact ⟨hk, by simp⟩

/-- Setting bit `k` removes server `k` and no other: with distinct servers,
the new live list is the old one without server `k`. -/
theorem live_remove {S : Std.Usize} (sv : Array Endpoint S) (cnt m k : Nat) (hk : k < 64)
    (hks : k < S.val)
    (hdist : ∀ i j (hi : i < S.val) (hj : j < S.val), i < cnt → j < cnt →
      epOf(sv.val[i]'(by rw [sv.property]; exact hi)) =
        epOf(sv.val[j]'(by rw [sv.property]; exact hj)) → i = j)
    (hkc : k < cnt) :
    live sv cnt (m ||| 2 ^ k) =
      (live sv cnt m).filter (· ≠ epOf(sv.val[k]'(by rw [sv.property]; exact hks))) := by
  have hksl : k < sv.val.length := by rw [sv.property]; exact hks
  unfold live
  rw [List.filter_filterMap]
  apply List.filterMap_congr
  intro j hj
  rw [List.mem_range] at hj
  have hbit := bit_or m k j hk
  by_cases hjk : j = k
  · rw [hjk]
    have h1 : k < 64 ∧ (m ||| 2 ^ k) / 2 ^ k % 2 = 1 := (bit_or m k k hk).mpr (Or.inr rfl)
    simp only [h1, and_self, ↓reduceIte]
    by_cases hr : k < 64 ∧ m / 2 ^ k % 2 = 1
    · simp only [hr, and_self, ↓reduceIte, Option.filter_none]
    · have hr2 : ¬ (m / 2 ^ k % 2 = 1) := fun h => hr ⟨hk, h⟩
      simp only [true_and, hr2, ↓reduceIte, List.getElem?_eq_getElem hksl, Option.map_some,
        Option.filter_some, ne_eq, eq_self_iff_true, not_true_eq_false, decide_false,
        Bool.false_eq_true]
  · by_cases hr : j < 64 ∧ m / 2 ^ j % 2 = 1
    · have h1 : j < 64 ∧ (m ||| 2 ^ k) / 2 ^ j % 2 = 1 := hbit.mpr (Or.inl hr)
      simp only [h1, hr, and_self, ↓reduceIte, Option.filter_none]
    · have hnot : ¬ (j < 64 ∧ (m ||| 2 ^ k) / 2 ^ j % 2 = 1) := fun h => by
        rcases hbit.mp h with h | h
        · exact hr h
        · exact hjk h
      simp only [hnot, hr, ↓reduceIte]
      by_cases hjs : j < S.val
      · have hjsl : j < sv.val.length := by rw [sv.property]; exact hjs
        have hne : epOf(sv.val[j]'hjsl) ≠ epOf(sv.val[k]'hksl) :=
          fun h => hjk (hdist j k hjs hks hj hkc h)
        simp only [List.getElem?_eq_getElem hjsl, Option.map_some, Option.filter_some, ne_eq,
          hne, not_false_eq_true, decide_true, ↓reduceIte]
      · have hjn : sv.val.length ≤ j := by rw [sv.property]; omega
        simp only [List.getElem?_eq_none hjn, Option.map_none, Option.filter_none]

end DnsEngineTakeReplyPrune
