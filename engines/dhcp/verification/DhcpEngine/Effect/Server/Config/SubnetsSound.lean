import DhcpEngine.Lemmas.Server.Lib

/-! # `config::subnets_sound`, the one place proofs read it

`subnets_sound config`: every per-subnet parameter names a pool row, and it
is sound (`param_sound`).

Form: a check answering a `Bool`. `subnets_sound_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `subnets_sound` checks of a per-subnet parameter. -/
structure SubnetParamRun (c : server.config.Config) (r : server.config.SubnetParam) : Prop where
  pool : ¬ r.pool ≥ Slice.len c.pools
  param : server.config.param_sound c.values r.code r.value = ok true

/-- The effect lemma of `config::subnets_sound`. -/
theorem subnets_sound_true (c : server.config.Config) :
    server.config.subnets_sound c = ok true ↔
      ∀ j (hj : j < c.subnets.val.length), SubnetParamRun c c.subnets.val[j] := by
  have h := all_loop c.subnets.val.length c.subnets.property
    (server.config.subnets_sound_loop c.pools c.values c.subnets)
    (fun j hj => SubnetParamRun c c.subnets.val[j])
    (by
      intro i z hi hz
      rw [server.config.subnets_sound_loop]
      simp only [(len_lt c.subnets i).2 hi, ↓reduceIte, index_ok c.subnets i hi, bind_ok,
        ite_false_true, guard_true, hz]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩)
    (by
      intro i hi
      have hn : ¬ i < Slice.len c.subnets := fun h => by have := (len_lt c.subnets i).1 h; omega
      rw [server.config.subnets_sound_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  unfold server.config.subnets_sound
  rw [h]
  exact ⟨fun hall j hj => hall j hj (Nat.zero_le _), fun hall j hj _ => hall j hj⟩

end DhcpServerEffect
