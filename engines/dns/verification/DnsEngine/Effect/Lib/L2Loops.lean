import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind

/-! # Helpers for the tick effect files

* `l2_answers_admissible`: a loop's fixpoint induction may assume, of the
  loop it calls back, that every answer it gives meets a relation; the tick
  loops (`advance`, `service`, `touch`, `close_idle`) read their answers
  through it.
* `l2_index_mut`: `index_mut_usize` on an array answers the element and the
  write back.
* `l2_enqueue_with`: `Dns::enqueue` changes the output queue only (the
  resolver's frame of the one call the tick steps end with). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord

set_option autoImplicit false

namespace DnsEffect.Lib

section
unseal Result

private theorem l2_returns_admissible {γ : Type} (value : γ) (property : Prop) :
    Lean.Order.admissible (fun call : Result γ => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := value) isChain
    returns) rfl

end

private theorem l2_answers_admissible0 {γ : Type} (P : γ → Prop) :
    Lean.Order.admissible (fun call : Result γ => ∀ r, call = ok r → P r) := by
  apply Lean.Order.admissible_pi
  intro r
  exact l2_returns_admissible r (P r)

private theorem l2_answers_admissible1 {β : Sort _} {γ : Type} (P : β → γ → Prop) :
    Lean.Order.admissible (fun f : β → Result γ => ∀ b r, f b = ok r → P b r) := by
  apply Lean.Order.admissible_pi
  intro b
  exact Lean.Order.admissible_apply (fun b (call : Result γ) => ∀ r, call = ok r → P b r) b
    (l2_answers_admissible0 (P b))

/-- Every answer of a two-argument function meeting a relation is admissible
for fixpoint induction. -/
theorem l2_answers_admissible {α β : Sort _} {γ : Type} (P : α → β → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → Result γ => ∀ a b r, f a b = ok r → P a b r) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → Result γ) => ∀ b r, g b = ok r → P a b r) a
    (l2_answers_admissible1 (P a))

/-- `index_mut_usize` answers the element `index_usize` reads and the write
back. -/
theorem l2_index_mut {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α)
    (h : Array.index_usize a i = ok x) :
    Array.index_mut_usize a i = ok (x, Std.Array.set a i) := by
  simp [Array.index_mut_usize, h]

variable {L S A C Q P X : Usize}

/-- `Dns::enqueue` answers the resolver with a new output queue and every
other field kept. -/
theorem l2_enqueue_with {s s' : Dns L S A C Q P X} {x : Queued} (h : Dns.enqueue s x = ok s') :
    ∃ q, s' = { s with output := q } := by
  unfold Dns.enqueue at h
  obtain ⟨⟨u, q⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  exact ⟨q, (ok_inj h).symm⟩

/-- `Dns::enqueue` changes the output queue only. -/
theorem l2_enqueue_same {s s' : Dns L S A C Q P X} {x : Queued} (h : Dns.enqueue s x = ok s') :
    ∀ p, p ∉ [DnsPart.output] → p.Same s s' := by
  obtain ⟨q, rfl⟩ := l2_enqueue_with h
  dns_same

/-- Two frames in a row: the parts neither step changes are kept. -/
theorem l2_same_trans {s1 s2 s3 : Dns L S A C Q P X} {l1 l2 l : List DnsPart}
    (h1 : ∀ p, p ∉ l1 → p.Same s1 s2) (h2 : ∀ p, p ∉ l2 → p.Same s2 s3)
    (hl : ∀ p, p ∈ l1 ∨ p ∈ l2 → p ∈ l) : ∀ p, p ∉ l → p.Same s1 s3 :=
  fun p hp => DnsPart.Same.trans (h1 p (fun h => hp (hl p (.inl h))))
    (h2 p (fun h => hp (hl p (.inr h))))

end DnsEffect.Lib
