import FictionetEngineDns

/-! # `Dns::handle_in_use`, the one place proofs read it

`handle_in_use` asks the lookup slots whether a live lookup holds handle
`handle` (`Slots::any` with the handle as the test). It is straight-line:
its equation is `dns_handle_in_use_eq`.

This file is the only one that unfolds `Dns.handle_in_use`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- `handle_in_use` is `Slots::any` over the live lookups by handle. -/
theorem dns_handle_in_use_eq (s : Dns L S A C Q P X) (handle : U64) :
    Dns.handle_in_use s handle =
      slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups handle := by
  unfold Dns.handle_in_use; rfl

end DnsEffect.Lib
