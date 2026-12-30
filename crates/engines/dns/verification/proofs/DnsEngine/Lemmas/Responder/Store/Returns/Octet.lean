import FictionetEngineDns

/-! # An octet can be read at any place, past the end too -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

@[step]
theorem octet_returns (x : Slice U8) (place : Usize) : responder.names.octet x place ⦃ fun _ => True ⦄ := by
  unfold responder.names.octet
  step*

end DnsStoreReturns
