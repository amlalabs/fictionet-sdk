import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::spend`, the one place proofs read it

`spend` takes one unit of the work of the lookup in slot `slot` and its two
credits; with no work left it changes nothing (it writes the row back as it
was). `spend_effect` states a run as `SpendRun`, one constructor per
outcome; it is the only proof that unfolds `retry.Dns.spend`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Retry

variable {L S A C Q P X : Usize}

/-- What a run of `spend` on slot `slot` did: with work left, one unit of it
and two credits are taken; with none, the row is written back as it was. -/
inductive SpendRun (s : Dns L S A C Q P X) (slot : Usize) : Dns L S A C Q P X → Prop
  | spent {row : Pending S A} {rem : U32} {cred : U64}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (left : row.remaining > 0#u32)
      (take : row.remaining - 1#u32 = ok rem)
      (charge : s.client_credits - 2#u64 = ok cred) :
      SpendRun s slot { withRow s slot { row with remaining := rem } with client_credits := cred }
  | idle {row : Pending S A}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (none : ¬ row.remaining > 0#u32) :
      SpendRun s slot s

private theorem spend_of_run {s s' : Dns L S A C Q P X} {slot : Usize}
    (run : SpendRun s slot s') : retry.Dns.spend s slot = ok s' := by
  cases run with
  | spent read left take charge =>
    unfold retry.Dns.spend
    rw [rows_index_mut s slot _ read]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair]
    simp only [left, ↓reduceIte, take, charge, bind_ok, bind_tc_ok]
    rfl
  | idle read none =>
    unfold retry.Dns.spend
    rw [rows_index_mut s slot _ read]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair]
    simp only [none, ↓reduceIte]
    exact congrArg ok (withRow_self s slot _ read)

private theorem run_of_spend {s s' : Dns L S A C Q P X} {slot : Usize}
    (h : retry.Dns.spend s slot = ok s') : SpendRun s slot s' := by
  unfold retry.Dns.spend at h
  obtain ⟨⟨row0, back⟩, hmut, h⟩ := bind_ok_inv h
  obtain ⟨row, read, hmut⟩ := bind_ok_inv hmut
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
  by_cases left : row.remaining > 0#u32
  · simp only [uncurry_apply_pair, left, ↓reduceIte] at h
    obtain ⟨rem, take, h⟩ := bind_ok_inv h
    obtain ⟨cred, charge, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .spent read left take charge
  · simp only [uncurry_apply_pair, left, ↓reduceIte] at h
    have hs : s' = withRow s slot row := (ok_inj h).symm
    rw [hs, withRow_self s slot row read]
    exact .idle read left

/-- The effect lemma of `Dns::spend`. -/
theorem spend_effect (s s' : Dns L S A C Q P X) (slot : Usize) :
    retry.Dns.spend s slot = ok s' ↔ SpendRun s slot s' :=
  ⟨run_of_spend, spend_of_run⟩

/-- A spend changes the `lookups` and `client_credits` parts only. -/
theorem SpendRun.same {s s' : Dns L S A C Q P X} {slot : Usize} (run : SpendRun s slot s') :
    ∀ p, p ∉ [DnsPart.lookups, DnsPart.client_credits] → p.Same s s' := by
  cases run with
  | spent => unfold withRow; dns_same
  | idle => intro p _; exact DnsPart.Same.refl p s

/-- A spend runs on a slot in range, and with work left when the resolver
holds the two credits. -/
@[step] theorem spend_spec (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (read : Array.index_usize s.lookups.rows slot = ok row)
    (credits : row.remaining > 0#u32 → 2 ≤ s.client_credits.val) :
    retry.Dns.spend s slot ⦃ s' => SpendRun s slot s' ⦄ := by
  by_cases left : row.remaining > 0#u32
  · obtain ⟨rem, take, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := row.remaining) (y := 1#u32) (by scalar_tac))
    obtain ⟨cred, charge, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := s.client_credits) (y := 2#u64) (by have := credits left; scalar_tac))
    rw [spend_of_run (SpendRun.spent read left take charge), WP.spec_ok]
    exact .spent read left take charge
  · rw [spend_of_run (SpendRun.idle read left), WP.spec_ok]
    exact .idle read left

end DnsEffect.Retry
