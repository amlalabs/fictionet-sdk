import DnsEngine.Effect.Responder.Store.Scan

/-! # `store::delegation_data`, the one place proofs read it

`delegation_data` places a record of TYPE `kind` at the origin of the inner
zone `inner` that the zone it is added to delegates: an NS record goes in
both zones (`Ok (some inner)`), a DS record in the delegating zone only
(`Ok none`), and anything else is refused as `Outside`
(`delegationData`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- Where a record of TYPE `kind` at a delegated origin goes. -/
def delegationData (kind : U16) (inner : Usize) :
    core.result.Result (Option Usize) responder.Refusal :=
  if kind = responder.store.NS then core.result.Result.Ok (some inner)
  else if kind = responder.store.DS then core.result.Result.Ok none
  else core.result.Result.Err responder.Refusal.Outside

/-- The effect of `store::delegation_data`. -/
theorem delegation_data_eq (kind : U16) (inner : Usize) :
    responder.store.delegation_data kind inner = ok (delegationData kind inner) := by
  unfold responder.store.delegation_data delegationData
  by_cases h1 : kind = responder.store.NS
  · rw [ite_yes h1, ite_yes h1]
  · rw [ite_no h1, ite_no h1]
    by_cases h2 : kind = responder.store.DS
    · rw [ite_yes h2, ite_yes h2]
    · rw [ite_no h2, ite_no h2]

end DnsEffect.Responder.Store
