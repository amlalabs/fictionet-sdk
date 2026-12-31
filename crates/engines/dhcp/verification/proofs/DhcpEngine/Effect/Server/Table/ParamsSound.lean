import DhcpEngine.Lemmas.Server.Stored
import DhcpEngine.Effect.Server.Top.ParamsMax
import DhcpEngine.Effect.Server.Top.ParamBytesMax

/-! # `table::params_sound`, the one place proofs read it

`params_sound params`: a restored parameter set holds at most `PARAMS_MAX`
entries, and every entry lies inside the parameter octets, has a code the
configuration may carry (`select::config_param`), and a value
`option_valid` accepts.

Form: a check answering a `Bool`. `params_sound_true` is the iff for `true`;
every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `params_sound` checks of one entry. -/
structure ParamsSoundRow (p : server.Params) (e : server.Stored) : Prop where
  inside : e.start.val + e.length.val ≤ 308
  code : server.select.config_param e.code = ok true
  valid : ∃ s : Slice U8, s.val = storedOctets p e ∧
    fictionet_proto_dhcp.dhcp.option_valid e.code s = ok true

/-- The effect lemma of `table::params_sound`. -/
theorem params_sound_true (p : server.Params) :
    server.table.params_sound p = ok true ↔
      ∃ _ : p.count.val ≤ 154, ∀ k (hk : k < p.count.val),
        ParamsSoundRow p (p.entries.val[k]'(by rw [stored_entries_len]; omega)) := by
  unfold server.table.params_sound
  rw [PARAMS_MAX_eq]
  by_cases hgt : p.count > 154#usize
  · have hn : ¬ p.count.val ≤ 154 := by have : (154#usize).val < p.count.val := hgt; simpa using
      this
    simp only [hgt, ↓reduceIte]
    exact ⟨fun h => by simp at h, fun ⟨h, _⟩ => absurd h hn⟩
  · have hc : p.count.val ≤ 154 := by
      have : ¬ (154#usize).val < p.count.val := hgt
      simp at this; omega
    simp only [hgt, ↓reduceIte]
    have h := all_loop p.count.val (by have := usize_ge_2_32; scalar_tac)
      (server.table.params_sound_loop p.count p.entries p.octets)
      (fun j hj => ParamsSoundRow p (p.entries.val[j]'(by rw [stored_entries_len]; omega)))
      (by
        intro i z hi hz
        obtain ⟨en, hen, henv, hcs⟩ := stored_end (p.entries.val[i.val]'(by
          rw [stored_entries_len]; omega))
        rw [server.table.params_sound_loop]
        simp only [(UScalar.lt_equiv i p.count).2 hi, ↓reduceIte, stored_index p i (by omega),
          lift, bind_ok, hen, PARAM_BYTES_MAX_eq, ite_false_true, guard_true, bind_guard_true,
          hz]
        constructor
        · rintro ⟨-, hcode, ⟨s, hs, hv⟩, hz'⟩
          obtain ⟨hin, hsv⟩ := (stored_value_ok p _ en henv hcs s).1 hs
          exact ⟨⟨hin, hcode, s, hsv, hv⟩, hz'⟩
        · rintro ⟨⟨hin, hcode, s, hsv, hv⟩, hz'⟩
          refine ⟨?_, hcode, ⟨s, (stored_value_ok p _ en henv hcs s).2 ⟨hin, hsv⟩, hv⟩, hz'⟩
          intro hgt
          have : (308#usize).val < en.val := hgt
          simp at this
          omega)
      (by
        intro i hi
        have hn : ¬ i < p.count := fun h => by have := (UScalar.lt_equiv i p.count).1 h; omega
        rw [server.table.params_sound_loop]
        simp only [hn, ↓reduceIte])
      0#usize
    have hp : server.table.params_sound_loop p.count p.entries p.octets 0#usize = ok true ↔ _ := h
    rw [hp]
    constructor
    · intro hall
      exact ⟨hc, fun k hk => hall k hk (Nat.zero_le _)⟩
    · rintro ⟨_, hall⟩ j hj _
      exact hall j hj

end DhcpServerEffect
