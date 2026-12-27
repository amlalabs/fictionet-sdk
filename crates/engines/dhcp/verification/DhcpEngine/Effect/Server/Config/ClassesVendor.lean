import DhcpEngine.Lemmas.Server.Lib

/-! # `config::classes_vendor`, the one place proofs read it

`classes_vendor arena items rows`: every per-class parameter's code is a
defined option and its value passes `vendor_value_sound`.

Form: a check answering a `Bool`. `classes_vendor_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `classes_vendor` checks of a row: its code is a defined option
(`option_defined`) and its value passes `vendor_value_sound`. -/
structure ClassVendorRun (arena : Slice U8) (items : server.config.VendorItems)
    (r : server.config.ClassParam) : Prop where
  defined : dhcp.option_defined r.code = ok true
  value : ∃ s, server.config.octets arena r.value = ok s ∧
    server.config.vendor_value_sound items r.code s = ok true

/-- The effect lemma of `config::classes_vendor`. -/
theorem classes_vendor_true (arena : Slice U8) (items : server.config.VendorItems)
    (rows : Slice server.config.ClassParam) :
    server.config.classes_vendor arena items rows = ok true ↔
      ∀ j (hj : j < rows.val.length),
        ClassVendorRun arena items rows.val[j] := by
  have h := all_loop rows.val.length rows.property (server.config.classes_vendor_loop arena items rows)
    (fun j hj => ClassVendorRun arena items rows.val[j])
    (by
      intro i z hi hz
      rw [server.config.classes_vendor_loop]
      simp only [(len_lt rows i).2 hi, ↓reduceIte, index_ok rows i hi, bind_ok, guard_true, bind_guard_true, hz]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩)
    (by
      intro i hi
      have hn : ¬ i < Slice.len rows := fun h => by have := (len_lt rows i).1 h; omega
      rw [server.config.classes_vendor_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  unfold server.config.classes_vendor
  rw [h]
  exact ⟨fun hall j hj => hall j hj (Nat.zero_le _), fun hall j hj _ => hall j hj⟩

end DhcpServerEffect
