import DnsEngine.Lemmas.Responder.Store.Returns.Octet

/-! # The comparison of octets returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

@[step]
theorem same_octets_loop_returns (x : Slice U8) (a alen : Usize) (y : Slice U8) (b i : Usize)
    (counted : a.val + alen.val ≤ Usize.max) (counted' : b.val + alen.val ≤ Usize.max) :
    responder.store.same_octets_loop x a alen y b i ⦃ fun _ => True ⦄ := by
  rw [responder.store.same_octets_loop]
  step*
termination_by alen.val - i.val
decreasing_by scalar_decr_tac

@[step]
theorem same_octets_returns (x : Slice U8) (a alen : Usize) (y : Slice U8) (b blen : Usize)
    (counted : a.val + alen.val ≤ Usize.max) (counted' : b.val + blen.val ≤ Usize.max) :
    responder.store.same_octets x a alen y b blen ⦃ fun _ => True ⦄ := by
  unfold responder.store.same_octets
  step*

end DnsStoreReturns
