import FictionetEngineDns

/-! # Copying octets returns, whether they fit or not -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

@[step]
theorem copy_loop_returns (x : Slice U8) (from_ count : Usize) (out : Slice U8) (to_ i : Usize)
    (source : from_.val + count.val ≤ x.length) (room : to_.val + count.val ≤ out.length) :
    responder.names.copy_loop x from_ count out to_ i ⦃ fun written => written.length = out.length ⦄ := by
  rw [responder.names.copy_loop]
  step*
termination_by count.val - i.val
decreasing_by scalar_decr_tac

/-- Octets are copied if there is room for them all. -/
@[step]
theorem copy_returns (x : Slice U8) (from_ count : Usize) (out : Slice U8) (to_ : Usize) :
    responder.names.copy x from_ count out to_ ⦃ copied written => written.length = out.length ∧
      (copied = true → to_.val + count.val ≤ out.length) ⦄ := by
  unfold responder.names.copy
  step*

end DnsStoreReturns
