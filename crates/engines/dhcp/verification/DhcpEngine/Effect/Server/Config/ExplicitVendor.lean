import DhcpEngine.Lemmas.Server.Lib

/-! # `config::explicit_vendor`, the one place proofs read it

`explicit_vendor arena items rows`: every explicit parameter's value passes
`vendor_value_sound`.

Form: a check answering a `Bool`. `explicit_vendor_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::explicit_vendor`. -/
theorem explicit_vendor_true (arena : Slice U8) (items : server.config.VendorItems)
    (rows : Slice server.config.Param) :
    server.config.explicit_vendor arena items rows = ok true ↔
      ∀ j (hj : j < rows.val.length),
        ∃ s, server.config.octets arena rows.val[j].value = ok s ∧
          server.config.vendor_value_sound items rows.val[j].code s = ok true := by
  have h := all_loop rows.val.length rows.property (server.config.explicit_vendor_loop arena items rows)
    (fun j hj => ∃ s, server.config.octets arena rows.val[j].value = ok s ∧
          server.config.vendor_value_sound items rows.val[j].code s = ok true)
    (by
      intro i z hi hz
      rw [server.config.explicit_vendor_loop]
      simp only [(len_lt rows i).2 hi, ↓reduceIte, index_ok rows i hi, bind_ok, bind_guard_true, hz])
    (by
      intro i hi
      have hn : ¬ i < Slice.len rows := fun h => by have := (len_lt rows i).1 h; omega
      rw [server.config.explicit_vendor_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  unfold server.config.explicit_vendor
  rw [h]
  exact ⟨fun hall j hj => hall j hj (Nat.zero_le _), fun hall j hj _ => hall j hj⟩

end DhcpServerEffect
