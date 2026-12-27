import DhcpEngine.Lemmas.Server.Lib

/-! # `config::explicit_sound`, the one place proofs read it

`explicit_sound config`: every explicit parameter is sound (`param_sound`).

Form: a check answering a `Bool`. `explicit_sound_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::explicit_sound`. -/
theorem explicit_sound_true (c : server.config.Config) :
    server.config.explicit_sound c = ok true ↔
      ∀ j (hj : j < c.explicit.val.length),
        server.config.param_sound c.values c.explicit.val[j].code c.explicit.val[j].value = ok true := by
  have h := all_loop c.explicit.val.length c.explicit.property
    (server.config.explicit_sound_loop c.values c.explicit)
    (fun j hj =>
      server.config.param_sound c.values c.explicit.val[j].code c.explicit.val[j].value = ok true)
    (by
      intro i z hi hz
      rw [server.config.explicit_sound_loop]
      simp only [(len_lt c.explicit i).2 hi, ↓reduceIte, index_ok c.explicit i hi, bind_ok,
        guard_true, hz])
    (by
      intro i hi
      have hn : ¬ i < Slice.len c.explicit := fun h => by have := (len_lt c.explicit i).1 h; omega
      rw [server.config.explicit_sound_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  unfold server.config.explicit_sound
  rw [h]
  exact ⟨fun hall j hj => hall j hj (Nat.zero_le _), fun hall j hj _ => hall j hj⟩

end DhcpServerEffect
