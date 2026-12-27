import DhcpEngine.Lemmas.Server.Lib

/-! # `config::classes_sound`, the one place proofs read it

`classes_sound config`: every per-class parameter's class lies in the values
arena (`inside`), and it is sound (`param_sound`).

Form: a check answering a `Bool`. `classes_sound_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `classes_sound` checks of a per-class parameter. -/
structure ClassParamRun (c : server.config.Config) (r : server.config.ClassParam) : Prop where
  class_ : server.config.inside c.values r.class = ok true
  param : server.config.param_sound c.values r.code r.value = ok true

/-- The effect lemma of `config::classes_sound`. -/
theorem classes_sound_true (c : server.config.Config) :
    server.config.classes_sound c = ok true ↔
      ∀ j (hj : j < c.classes.val.length), ClassParamRun c c.classes.val[j] := by
  have h := all_loop c.classes.val.length c.classes.property
    (server.config.classes_sound_loop c.values c.classes)
    (fun j hj => ClassParamRun c c.classes.val[j])
    (by
      intro i z hi hz
      rw [server.config.classes_sound_loop]
      simp only [(len_lt c.classes i).2 hi, ↓reduceIte, index_ok c.classes i hi, bind_ok,
        guard_true, hz]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩)
    (by
      intro i hi
      have hn : ¬ i < Slice.len c.classes := fun h => by have := (len_lt c.classes i).1 h; omega
      rw [server.config.classes_sound_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  unfold server.config.classes_sound
  rw [h]
  exact ⟨fun hall j hj => hall j hj (Nat.zero_le _), fun hall j hj _ => hall j hj⟩

end DhcpServerEffect
