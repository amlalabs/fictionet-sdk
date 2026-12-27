import FictionetEngineDns

/-! # `Dns::has_connection`, the one place proofs read it

`has_connection` asks the connection table whether a connection with key
`key` is open (`table::any` with the key as the test). It is straight-line:
its equation `dns_has_connection_eq` is the only proof that unfolds
`Dns.has_connection`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- `has_connection` is `table::any` over the open connections by key. -/
theorem dns_has_connection_eq (s : Dns L S A C Q P X) (key : U64) :
    Dns.has_connection s key =
      table.any table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection
        s.connections s.connection_count key := by
  unfold Dns.has_connection; rfl

end DnsEffect.Lib
