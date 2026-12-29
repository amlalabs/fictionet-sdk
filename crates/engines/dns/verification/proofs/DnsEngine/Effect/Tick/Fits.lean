import FictionetEngineDns
import DnsEngine.Effect.Tick.Unspecified

/-! # `tick::fits`, the one place proofs read it

`fits from remote wanted` says whether the configured source `from` may send
to `remote` for a server that asks for source address `wanted`: it must be of
`remote`'s address family, and `wanted` is either unspecified or `from`'s
own address. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open EndpointsProofs (isV4)

set_option autoImplicit false

namespace DnsEffect.Tick

theorem fits_eq (frm remote : Endpoint) (wanted : Address) :
    tick.fits frm remote wanted =
      ok (decide (isV4 frm.address = isV4 remote.address) &&
        (isUnspecified wanted || decide (wanted = frm.address))) := by
  unfold tick.fits
  simp only [EndpointsProofs.is_v4_spec, unspecified_eq, AddressSame.address_eq, bind_ok]
  cases isV4 frm.address <;> cases isV4 remote.address <;> rfl

/-- A source that fits is of the server's family. -/
theorem fits_family {frm remote : Endpoint} {wanted : Address}
    (fit : tick.fits frm remote wanted = ok true) :
    isV4 frm.address = isV4 remote.address := by
  rw [fits_eq, ok.injEq, Bool.and_eq_true] at fit
  exact of_decide_eq_true fit.1

end DnsEffect.Tick
