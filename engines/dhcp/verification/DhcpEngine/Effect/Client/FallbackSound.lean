import FictionetEngineDhcp.Groups.fallback_sound
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.ConfigurationCodes
import DhcpEngine.Effect.Client.CatalogRows

/-! # `fallback_sound`, the one place proofs read it

Form: not yet the method's form: `fallback_sound_of_empty` reads only the call on empty rows.

`fallback_sound` checks the host keepalive (RFC 1122 §4.2.3.6), the room for
the catalog rows and the default codes. With no default rows and a keepalive
of at least two hours it passes (`fallback_sound_of_empty`), the only proof
that unfolds `fallback_sound`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- With no default rows and a keepalive of at least two hours, the check
passes. -/
theorem fallback_sound_of_empty (config : ClientConfig) (defaults : Slice Parameter)
    (hk : config.host.keepalive_interval_seconds >= 7200#u32)
    (hlen : Slice.len defaults = 0#usize) :
    fallback_sound config defaults = ok true := by
  unfold fallback_sound
  have hs : lift (Array.to_slice CATALOG) = ok (Array.to_slice CATALOG) := rfl
  have hsub : (core.num.Usize.MAX - Slice.len (Array.to_slice CATALOG) : Result Usize)
      ⦃ fun _ => True ⦄ := by
    have := catalog_slice_len
    step*
  obtain ⟨j, hj, -⟩ := ok_of_spec hsub
  simp only [hs, bind_ok, hj, hlen, configuration_codes_of_empty defaults hlen]
  have hj8 : (0#usize : Usize) ≤ j := by scalar_tac
  simp [hk, hj8]

end DhcpEffect
