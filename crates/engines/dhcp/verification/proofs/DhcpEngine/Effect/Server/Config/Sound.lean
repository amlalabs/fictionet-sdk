import Library
import DhcpEngine.Lemmas.Server.Lib

/-! # `config::sound`, the one place proofs read it

`sound config`: the pools (`pools_sound`), the four parameter tables (`explicit_sound`,
`clients_sound`, `classes_sound`, `subnets_sound`) and the reply budget (`budget::fits`), in
turn; the answer is the first refusal of one of them.

Form: `sound_true` is the iff for a configuration it takes. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `sound` checks of the pools and of the lists. -/
structure RowsRun (c : server.config.Config) : Prop where
  pools : server.config.pools_sound c.pools = ok (.Ok ())
  explicit : server.config.explicit_sound c = ok (.Ok ())
  clients : server.config.clients_sound c = ok (.Ok ())
  classes : server.config.classes_sound c = ok (.Ok ())
  subnets : server.config.subnets_sound c = ok (.Ok ())

/-- What `sound` checks. -/
structure SoundRun (c : server.config.Config) : Prop extends RowsRun c where
  fits : server.budget.fits c = ok (.Ok ())

/-- The effect lemma of `config::sound`, for a configuration it takes. -/
theorem sound_true (c : server.config.Config) :
    server.config.sound c = ok (.Ok ()) ↔ SoundRun c := by
  unfold server.config.sound
  constructor
  · intro h
    obtain ⟨r1, h1, h⟩ := bind_ok_iff.1 h
    cases r1 <;> simp only [Library.result_branch_ok, Library.result_branch_err,
      Library.result_residual_same, bind_ok, ok.injEq, reduceCtorEq] at h
    obtain ⟨r2, h2, h⟩ := bind_ok_iff.1 h
    cases r2 <;> simp only [Library.result_branch_ok, Library.result_branch_err,
      Library.result_residual_same, bind_ok, ok.injEq, reduceCtorEq] at h
    obtain ⟨r3, h3, h⟩ := bind_ok_iff.1 h
    cases r3 <;> simp only [Library.result_branch_ok, Library.result_branch_err,
      Library.result_residual_same, bind_ok, ok.injEq, reduceCtorEq] at h
    obtain ⟨r4, h4, h⟩ := bind_ok_iff.1 h
    cases r4 <;> simp only [Library.result_branch_ok, Library.result_branch_err,
      Library.result_residual_same, bind_ok, ok.injEq, reduceCtorEq] at h
    obtain ⟨r5, h5, h⟩ := bind_ok_iff.1 h
    cases r5 <;> simp only [Library.result_branch_ok, Library.result_branch_err,
      Library.result_residual_same, bind_ok, ok.injEq, reduceCtorEq] at h
    exact ⟨⟨h1, h2, h3, h4, h5⟩, h⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    simp [h1, h2, h3, h4, h5, h6, Library.result_branch_ok]

end DhcpServerEffect
