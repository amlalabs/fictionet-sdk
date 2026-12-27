import DhcpEngine.Lemmas.Server.Lib

/-! # `table::bindings_sound`, the one place proofs read it

`bindings_sound config rows len now`: the binding rows a restart restores
are rows the server writes: `len` within the arena, and every row sound
(`binding_sound`), the first of its client (`first_of_client`) and the only
live holder of its address (`sole_holder`).

Form: a check answering a `Bool`. `bindings_sound_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `bindings_sound` checks of binding row `k`. -/
structure BindingsSoundRow (config : server.config.Config) (rows : Slice server.Binding)
    (now : U64) (k : Usize) (hk : k.val < rows.val.length) : Prop where
  sound : server.table.binding_sound config rows.val[k.val] now = ok true
  first : server.table.first_of_client rows k = ok true
  sole : server.table.sole_holder rows k now = ok true

/-- The effect lemma of `table::bindings_sound`. -/
theorem bindings_sound_true (config : server.config.Config) (rows : Slice server.Binding)
    (len : Usize) (now : U64) :
    server.table.bindings_sound config rows len now = ok true ↔
      ∃ hlen : len.val ≤ rows.val.length,
        ∀ (k : Usize) (hk : k.val < len.val), BindingsSoundRow config rows now k (by omega) := by
  unfold server.table.bindings_sound
  by_cases hgt : len > Slice.len rows
  · have hn : ¬ len.val ≤ rows.val.length := by
      have : (Slice.len rows).val < len.val := hgt
      have hl : (Slice.len rows).val = rows.val.length := by simp [Slice.len]
      omega
    simp only [hgt, ↓reduceIte]
    exact ⟨fun h => by simp at h, fun ⟨h, _⟩ => absurd h hn⟩
  · have hlen : len.val ≤ rows.val.length := by
      have : ¬ (Slice.len rows).val < len.val := hgt
      have hl : (Slice.len rows).val = rows.val.length := by simp [Slice.len]
      omega
    simp only [hgt, ↓reduceIte]
    have h := all_loop len.val (by have := rows.property; omega)
      (server.table.bindings_sound_loop config.pools config.values config.explicit
        config.clients config.classes config.subnets config.recognized config.host
        config.default_lease config.maximum_lease config.lease_requests config.offer_hold_ms
        config.decline_probation_s config.unicast config.boot_server config.server_name
        config.boot_file config.client_id_bytes_max config.vendor_items config.hardware_clients_max rows len now)
      (fun j hj => ∀ u : Usize, (hu : u.val = j) → BindingsSoundRow config rows now u (by omega))
      (by
        intro i z hi hz
        rw [server.table.bindings_sound_loop]
        simp only [(UScalar.lt_equiv i len).2 hi, ↓reduceIte, index_ok rows i (by omega),
          bind_ok, guard_true, hz]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨fun u hu => ?_, h4⟩
          have hui : u = i := UScalar.eq_of_val_eq hu
          subst hui
          exact ⟨h1, h2, h3⟩
        · rintro ⟨row, h4⟩
          have r := row i rfl
          exact ⟨r.sound, r.first, r.sole, h4⟩)
      (by
        intro i hi
        have hn : ¬ i < len := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
        rw [server.table.bindings_sound_loop]
        simp only [hn, ↓reduceIte])
      0#usize
    rw [h]
    constructor
    · intro hall
      exact ⟨hlen, fun k hk => hall k.val hk (Nat.zero_le _) k rfl⟩
    · rintro ⟨_, hall⟩ j hj _ u hu
      subst hu
      exact hall u hj

end DhcpServerEffect
