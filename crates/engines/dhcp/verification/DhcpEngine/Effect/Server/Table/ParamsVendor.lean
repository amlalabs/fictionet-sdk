import DhcpEngine.Lemmas.Server.Stored

/-! # `table::params_vendor`, the one place proofs read it

`params_vendor items params`: every entry of a restored parameter set lies
inside the parameter octets and has a value `config::vendor_value_sound`
accepts. The loop reads each entry without a bound check of its own, so it
answers `true` only on at most `PARAMS_MAX` entries.

Form: a check answering a `Bool`. `params_vendor_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `params_vendor` checks of one entry. -/
structure ParamsVendorRow (items : server.config.VendorItems) (p : server.Params)
    (e : server.Stored) : Prop where
  inside : e.start.val + e.length.val ≤ 308
  vendor : ∃ s : Slice U8, s.val = storedOctets p e ∧
    server.config.vendor_value_sound items e.code s = ok true

/-- The effect lemma of `table::params_vendor`. -/
theorem params_vendor_true (items : server.config.VendorItems) (p : server.Params) :
    server.table.params_vendor items p = ok true ↔
      ∃ _ : p.count.val ≤ 154, ∀ k (hk : k < p.count.val),
        ParamsVendorRow items p (p.entries.val[k]'(by rw [stored_entries_len]; omega)) := by
  have h := all_loop p.count.val (by scalar_tac) (server.table.params_vendor_loop items p)
    (fun j hj => ∃ hj' : j < 154,
      ParamsVendorRow items p (p.entries.val[j]'(by rw [stored_entries_len]; omega)))
    (by
      intro i z hi hz
      by_cases h154 : i.val < 154
      · obtain ⟨en, hen, henv, hcs⟩ := stored_end (p.entries.val[i.val]'(by
          rw [stored_entries_len]; omega))
        rw [server.table.params_vendor_loop]
        simp only [(UScalar.lt_equiv i p.count).2 hi, ↓reduceIte, stored_index p i h154, lift,
          bind_ok, hen, bind_guard_true, hz]
        constructor
        · rintro ⟨⟨s, hs, hv⟩, hz'⟩
          obtain ⟨hin, hsv⟩ := (stored_value_ok p _ en henv hcs s).1 hs
          exact ⟨⟨h154, hin, s, hsv, hv⟩, hz'⟩
        · rintro ⟨⟨_, hin, s, hsv, hv⟩, hz'⟩
          exact ⟨⟨s, (stored_value_ok p _ en henv hcs s).2 ⟨hin, hsv⟩, hv⟩, hz'⟩
      · have hidx : Array.index_usize p.entries i = fail .arrayOutOfBounds := by
          simp [Array.index_usize, List.getElem?_eq_none (show p.entries.val.length ≤ i.val by
            rw [stored_entries_len]; omega)]
        rw [server.table.params_vendor_loop]
        simp only [(UScalar.lt_equiv i p.count).2 hi, ↓reduceIte, hidx, bind_fail]
        constructor
        · intro hc; simp at hc
        · rintro ⟨⟨h', -⟩, -⟩; omega)
    (by
      intro i hi
      have hn : ¬ i < p.count := fun h => by have := (UScalar.lt_equiv i p.count).1 h; omega
      rw [server.table.params_vendor_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have hv : server.table.params_vendor items p = server.table.params_vendor_loop items p 0#usize :=
    rfl
  rw [hv, h]
  constructor
  · intro hall
    have hc : p.count.val ≤ 154 := by
      by_contra hc
      obtain ⟨h', -⟩ := hall 154 (by omega) (Nat.zero_le _)
      omega
    exact ⟨hc, fun k hk => (hall k hk (Nat.zero_le _)).2⟩
  · rintro ⟨hc, hall⟩ j hj _
    exact ⟨by omega, hall j hj⟩

end DhcpServerEffect
