import Http1Satisfiable.Wire

/-! RFC 9112 3.1 requires a nonempty token method. Concrete encodings of
selected messages do not establish the codec's universal soundness field. -/

namespace HttpSpec.Interface

open Http1Spec
open Http1Spec.Interface

set_option autoImplicit false

private theorem token_not_empty : ¬ token [] := by
  rintro ⟨n, hn, hp⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a, b, hab, ⟨c, hc, _⟩, _⟩ := hp
    have ha := (List.append_eq_nil_iff.mp hab.symm).1
    rw [ha] at hc
    cases hc

/-- This encoder cannot be used to close the protocol/engine witness, for
any decoder, configuration or connection role. The request soundness field
alone rejects its successful encoding of an empty method. -/
theorem demo_encoder_not_conforming (dec : Decoder) (cfg : DecoderConfig) (server : Bool) :
    ¬ CodecObligations dec cfg server demoEnc := by
  intro h
  let bad : Request := { getReq with method := [] }
  have hs := h.requestSound reqCtx bad .none [] [] (demoRequestHead bad)
    rfl rfl (by simp) (by rfl)
  obtain ⟨_, _, _, hv, _⟩ := hs
  exact token_not_empty hv.1

#print axioms demo_encoder_not_conforming

end HttpSpec.Interface
