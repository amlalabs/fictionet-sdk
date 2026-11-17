import Http1Satisfiable.Wire

/-! RFC 9112 3.1 requires a nonempty token method. Concrete encodings of
selected messages do not establish the codec's universal soundness field.

`demoEnc` is the encoder the runs used before the reference codec existed: it
writes any head it is given. It is kept only as this counterexample. The runs
and the joint witness use the reference encoder, which meets every codec
obligation (`Http1Spec.Ref.ref_codec`; `Http1Satisfiable.Joint`). -/

namespace HttpSpec.Interface

open Http1Spec
open Http1Spec.Interface

set_option autoImplicit false

/-- An encoder that writes every head it is given and checks nothing. -/
def demoEnc : Encoder Unit where
  request _ r k := some (demoRequestHead r, if headOnly k then none else some ())
  response _ r k _ := some (demoResponseHead r, if headOnly k then none else some ())
  content _ data := some (data, ())
  finish _ _ := some []

private theorem token_not_empty : ¬ token [] := by
  rintro ⟨n, hn, hp⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a, b, hab, ⟨c, hc, _⟩, _⟩ := hp
    have ha := (List.append_eq_nil_iff.mp hab.symm).1
    rw [ha] at hc
    cases hc

/-- That encoder cannot be used to close the protocol/engine witness, for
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
