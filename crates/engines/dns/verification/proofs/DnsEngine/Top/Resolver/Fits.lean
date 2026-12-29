import FictionetEngineDns
import DnsEngine.Effect.Tick.Fits
import DnsEngine.Lemmas.Resolver.Endpoint

/-! # Which source may send to a server, against `rfc/dns` -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation

namespace DnsEngineRetry

/-- RFC 791 3.1, RFC 8200 3: `tick::fits` takes a source for a server exactly when the two are
of one family and the source has the address the caller asked for, or the caller asked for none
(the unspecified address). The source's port plays no part. -/
theorem fits_rfc (source remote : Endpoint) (wanted : Address) :
    ∃ r, tick.fits source remote wanted = ok r ∧
      (r = true ↔ Dns.Endpoint.SameFamily epOf(source) epOf(remote) ∧
        ((∀ o ∈ addrOf(wanted), o = 0) ∨ addrOf(wanted) = epOf(source).addr)) := by
  refine ⟨_, DnsEffect.Tick.fits_eq source remote wanted, ?_⟩
  rw [DnsEngineConfig.same_family_iff, DnsEngineConfig.address_inj,
    ← DnsEngineConfig.unspecified_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

end DnsEngineRetry
