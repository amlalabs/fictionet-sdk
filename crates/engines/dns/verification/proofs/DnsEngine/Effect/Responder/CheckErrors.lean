import DnsEngine.Effect.Responder.Layout

/-! # Checking the DNS configuration and limits never requests storage -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder

theorem layout_error {A : Type} {b : responder.builder.Builder A} {why}
    (error : b.layout = ok (.Err why)) : why ≠ .Allocation := by
  rintro rfl
  unfold responder.builder.Builder.layout at error
  split at error
  · simp at error
  split at error
  · simp at error
  obtain ⟨out, _, error⟩ := Library.bind_eq_ok.mp error
  cases out <;> simp at error

end DnsEffect.Responder
