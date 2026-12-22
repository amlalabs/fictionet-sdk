import FictionetEngineDhcp.Groups.values_Kind
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_parameter
import FictionetEngineDhcp.Groups.parameter_in
import FictionetEngineDhcp.Groups.values_valid

/-! # `Client::parameter`, the one place proofs read it

Form: Run + iff (`ParameterRun`, `parameter_effect`).

`parameter` lends the scratch arena as a slice and asks `parameter_in`
whether the message carries a valid configuration parameter `code`; the
client keeps the scratch slice `parameter_in` left. `parameter_effect`
states a run as `ParameterRun`. It is the only proof that unfolds
`Client.parameter`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::parameter`. -/
inductive ParameterRun (c : Client B M V D W S OFFERS OUT) (m : Received B) (code : U8) :
    Bool × Client B M V D W S OFFERS OUT → Prop
  | run {sc sc₁ : Slice U8} {back : Slice U8 → S} {b : Bool}
      (scratch : inst.coreconvertAsMutSelf_ScratchSliceU8Inst.as_mut c.arenas.scratch =
        ok (sc, back))
      (param : parameter_in asRef c.index sc m code = ok (b, sc₁)) :
      ParameterRun c m code (b, { c with arenas := { c.arenas with scratch := back sc₁ } })

/-- The effect lemma of `Client::parameter`. -/
theorem parameter_effect (c : Client B M V D W S OFFERS OUT) (m : Received B) (code : U8)
    (r : Bool × Client B M V D W S OFFERS OUT) :
    Client.parameter asRef cl inst c m code = ok r ↔ ParameterRun asRef inst c m code r := by
  unfold Client.parameter
  constructor
  · intro h
    obtain ⟨⟨sc, back⟩, hs, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨b, sc₁⟩, hp, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    exact .run hs hp
  · intro run
    cases run with
    | run hs hp => exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hp, rfl⟩⟩

end DhcpEffect
