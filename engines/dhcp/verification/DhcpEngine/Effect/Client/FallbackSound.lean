import FictionetEngineDhcp.Groups.fallback_sound
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.ConfigurationCodes
import DhcpEngine.Effect.Client.CatalogRows

/-! # `fallback_sound`, the one place proofs read it

Form: Run + iff (`FallbackSoundRun`, `fallback_sound_effect`), one outcome.

`fallback_sound` checks the host keepalive (RFC 1122 §4.2.3.6), the room for
the catalog rows and the default codes (`configuration_codes`).
`fallback_sound_effect` is the only proof that unfolds `fallback_sound`;
`fallback_sound_of_empty` (no default rows and a keepalive of at least two
hours pass) is read from it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- A run of `fallback_sound`: the room left beside the catalog and the
default codes' check. -/
inductive FallbackSoundRun (config : ClientConfig) (defaults : Slice Parameter) : Bool → Prop
  | run {room : Usize} {codes : Bool}
      (room_left : core.num.Usize.MAX - Slice.len (Array.to_slice CATALOG) = ok room)
      (configurable : configuration_codes defaults = ok codes) :
      FallbackSoundRun config defaults
        (((config.host.keepalive_interval_seconds >= 7200#u32) &&
          (Slice.len defaults <= room)) && codes)

/-- The effect lemma of `fallback_sound`. -/
theorem fallback_sound_effect (config : ClientConfig) (defaults : Slice Parameter) (r : Bool) :
    fallback_sound config defaults = ok r ↔ FallbackSoundRun config defaults r := by
  unfold fallback_sound
  rw [catalog_lift, bind_ok]
  constructor
  · intro h
    obtain ⟨room, hroom, h⟩ := bind_eq_ok.mp h
    obtain ⟨codes, hc, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    exact .run hroom hc
  · intro run
    cases run with
    | run hroom hc =>
      dsimp only
      rw [hroom, bind_ok, hc, bind_ok]

/-- With no default rows and a keepalive of at least two hours, the check
passes. -/
theorem fallback_sound_of_empty (config : ClientConfig) (defaults : Slice Parameter)
    (hk : config.host.keepalive_interval_seconds >= 7200#u32)
    (hlen : Slice.len defaults = 0#usize) :
    fallback_sound config defaults = ok true := by
  have hsub : (core.num.Usize.MAX - Slice.len (Array.to_slice CATALOG) : Result Usize)
      ⦃ fun _ => True ⦄ := by
    have := catalog_slice_len
    step*
  obtain ⟨j, hj, -⟩ := ok_of_spec hsub
  have h := (fallback_sound_effect config defaults _).mpr
    (.run (config := config) hj (configuration_codes_of_empty defaults hlen))
  have hj8 : (0#usize : Usize) ≤ j := by scalar_tac
  have hb : (((config.host.keepalive_interval_seconds >= 7200#u32) &&
      (Slice.len defaults <= j)) && true) = true := by
    rw [hlen]; simp [hk, hj8]
  rw [hb] at h
  exact h

end DhcpEffect
