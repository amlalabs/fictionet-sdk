import DhcpEngine.Lemmas.Server.Lib

/-! # `config::clients_sound`, the one place proofs read it

`clients_sound config`: every per-client parameter names a pool row, its key
lies in the values arena (`inside`), and it is sound (`param_sound`).

Form: a check answering a `Bool`. `clients_sound_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `clients_sound` checks of a per-client parameter. -/
structure ClientParamRun (c : server.config.Config) (r : server.config.ClientParam) : Prop where
  pool : ¬ r.pool ≥ Slice.len c.pools
  key : server.config.inside c.values r.key.octets = ok true
  param : server.config.param_sound c.values r.code r.value = ok true

/-- The effect lemma of `config::clients_sound`. -/
theorem clients_sound_true (c : server.config.Config) :
    server.config.clients_sound c = ok true ↔
      ∀ j (hj : j < c.clients.val.length), ClientParamRun c c.clients.val[j] := by
  have h := all_loop c.clients.val.length c.clients.property
    (server.config.clients_sound_loop c.pools c.values c.clients)
    (fun j hj => ClientParamRun c c.clients.val[j])
    (by
      intro i z hi hz
      rw [server.config.clients_sound_loop]
      simp only [(len_lt c.clients i).2 hi, ↓reduceIte, index_ok c.clients i hi, bind_ok,
        ite_false_true, guard_true, hz]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨h1, h2, h3, h4⟩)
    (by
      intro i hi
      have hn : ¬ i < Slice.len c.clients := fun h => by have := (len_lt c.clients i).1 h; omega
      rw [server.config.clients_sound_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  unfold server.config.clients_sound
  rw [h]
  exact ⟨fun hall j hj => hall j hj (Nat.zero_le _), fun hall j hj _ => hall j hj⟩

end DhcpServerEffect
