import DnsEngine.Lemmas.Responder.Store.Returns.Names
import DnsEngine.Lemmas.Responder.Store.Returns.SameOctets

/-! # The comparison of two RDATAs returns, whatever they hold

Only the RDATA of an SOA record is taken apart further than its names, and a program cannot add one with `add_record`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

@[step]
theorem name_end_loop_returns (x : Slice U8) (here : Usize) (room : Roomy x) :
    zones.name_end_loop x here ⦃ fun _ => True ⦄ := by
  rw [zones.name_end_loop]
  have : x.length + 256 ≤ Usize.max := room
  step*
termination_by x.length - here.val
decreasing_by scalar_decr_tac

@[step]
theorem same_mx_returns (x : Slice U8) (a alen : Usize) (y : Slice U8) (b blen : Usize)
    (counted : a.val + alen.val ≤ Usize.max) (counted' : b.val + blen.val ≤ Usize.max) :
    responder.store.same_mx x a alen y b blen ⦃ fun _ => True ⦄ := by
  unfold responder.store.same_mx
  step*

@[step]
theorem one_name_returns (kind : U16) : responder.store.one_name kind ⦃ fun _ => True ⦄ := by
  unfold responder.store.one_name
  step*

@[step]
theorem same_data_returns (kind : U16) (x : Slice U8) (a alen : Usize) (y : Slice U8) (b blen : Usize)
    (counted : a.val + alen.val ≤ Usize.max) (counted' : b.val + blen.val ≤ Usize.max) (roomX : Roomy x) (roomY : Roomy y)
    (notSoa : kind ≠ responder.store.SOA) : responder.store.same_data kind x a alen y b blen ⦃ fun _ => True ⦄ := by
  unfold responder.store.same_data responder.store.same_two_names
  step*

end DnsStoreReturns
