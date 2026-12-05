import FictionetEngineDns

/-! # `query::FLAGS_RD` and `query::OPT`, the one place proofs read them

`FLAGS_RD` is the header flag word of the resolver's queries: only RD
(recursion desired) set, 0x0100 (RFC 1035 4.1.1). `OPT` is the OPT
pseudo-record's type, 41 (RFC 6891 6.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Query

theorem flags_rd_eq : query.FLAGS_RD = 256#u16 := by
  unfold query.FLAGS_RD; rfl

theorem flags_rd_val : query.FLAGS_RD.val = 256 := by
  rw [flags_rd_eq]; rfl

theorem opt_eq : query.OPT = 41#u16 := by
  unfold query.OPT; rfl

theorem opt_val : query.OPT.val = 41 := by
  rw [opt_eq]; rfl

end DnsEffect.Query
