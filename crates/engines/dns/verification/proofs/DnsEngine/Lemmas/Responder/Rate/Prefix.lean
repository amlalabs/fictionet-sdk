import DnsEngine.Effect.Responder.Rate.Cut
import DnsEngine.Top.Rate.Limits

/-! # The rate limit keeps one account for each network

The prefix that an account is kept under is the client's address with the bits past the network's cleared (`prefix_of`). Two clients have the
same prefix exactly when they are of the same network. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address Endpoint)
open responder.rate (Account Config)
open DnsEffect.Responder.Rate (Cut cut_ok)

set_option autoImplicit false

namespace DnsRate

/-- The bit at place `i`: that of the octet `i / 8`, counted from the highest. -/
theorem getElem?_bitsOf (octets : List U8) (i : Nat) : (bitsOf octets)[i]? = octets[i / 8]?.map fun octet => octet.val.testBit (7 - i % 8) := by
  induction octets generalizing i with
  | nil => simp [bitsOf]
  | cons first rest ih =>
    have next : bitsOf (first :: rest) = [7, 6, 5, 4, 3, 2, 1, 0].map first.val.testBit ++ bitsOf rest := rfl
    by_cases here : i < 8
    · have place : ∀ i < 8, [7, 6, 5, 4, 3, 2, 1, 0][i]? = some (7 - i) := by decide
      rw [next, List.getElem?_append_left (by simpa using here), List.getElem?_map, place i here, Nat.div_eq_of_lt here, Nat.mod_eq_of_lt here]
      rfl
    · rw [next, List.getElem?_append_right (by simp; omega), ih]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp here)
      simp

/-- Octets with the bits past the first `bits` cleared are the same exactly when the first `bits` were. -/
private theorem cut_same {n : Usize} {bits : Nat} {a a' b b' : Array U8 n} (cutA : ∀ j < n.val, Cut bits j a.val[j]! a'.val[j]!)
    (cutB : ∀ j < n.val, Cut bits j b.val[j]! b'.val[j]!) : a' = b' ↔ (bitsOf a.val).take bits = (bitsOf b.val).take bits := by
  have lengths : a.val.length = n.val ∧ b.val.length = n.val ∧ a'.val.length = n.val ∧ b'.val.length = n.val := by simp
  constructor
  · rintro rfl
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_take, getElem?_bitsOf]
    have place : 8 * (i / 8) + (7 - (7 - i % 8)) = i := by omega
    have bitA := fun below => cutA (i / 8) below (7 - i % 8) (by omega)
    have bitB := fun below => cutB (i / 8) below (7 - i % 8) (by omega)
    grind
  · intro first
    refine Std.Array.ext _ _ (List.ext_getElem (by omega) fun j inA inB => UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun k => ?_))
    by_cases low : k < 8
    · have bitA := cutA j (by omega) k low
      have bitB := cutB j (by omega) k low
      have bit := congrArg (·[8 * j + (7 - k)]?) first
      simp only [List.getElem?_take, getElem?_bitsOf, show (8 * j + (7 - k)) / 8 = j by omega, show 7 - (8 * j + (7 - k)) % 8 = k by omega] at bit
      grind
    · have small : ∀ octet : U8, octet.val.testBit k = false := fun octet =>
        Nat.testBit_lt_two_pow (octet.hBounds.trans_le (Nat.pow_le_pow_right (by decide) (by simpa using low)))
      rw [small, small]

/-- The prefix that a rate limit with these settings keeps the account of an address under. -/
theorem exists_prefix (settings : Config) : ∃ keep : Address → Address, (∀ a b, keep a = keep b ↔ networkOf settings a = networkOf settings b) ∧
    ∀ {T : Type} (ref : core.convert.AsRef T (Slice Account)) (put : core.convert.AsMut T (Slice Account)) (s : responder.rate.RateLimit T)
      (client : Endpoint), s.config = settings → responder.rate.RateLimit.prefix_of ref put s client = ok (keep client.address) := by
  choose keep4 run4 cut4 using fun octets : Array U8 4#usize => cut_ok octets settings.ipv4_prefix_bits (by scalar_tac)
  choose keep6 run6 cut6 using fun octets : Array U8 16#usize => cut_ok octets settings.ipv6_prefix_bits (by scalar_tac)
  refine ⟨fun | .V4 octets => .V4 (keep4 octets) | .V6 octets => .V6 (keep6 octets), fun a b => ?_, fun ref put s client is => ?_⟩
  · cases a <;> cases b <;> simp only [networkOf, Address.V4.injEq, Address.V6.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and]
    · exact cut_same (cut4 _) (cut4 _)
    · exact cut_same (cut6 _) (cut6 _)
  · rcases client with ⟨_ | _, _⟩ <;> simp [responder.rate.RateLimit.prefix_of, is, run4, run6]

end DnsRate
