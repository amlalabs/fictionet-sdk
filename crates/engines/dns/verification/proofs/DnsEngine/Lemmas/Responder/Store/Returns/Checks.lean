import DnsEngine.Lemmas.Responder.Store.Returns.SameData
import DnsEngine.Lemmas.Responder.Store.Returns.Searches

/-! # The checks of a new record return -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
  {capacity : Capacity}

@[step]
theorem covered_returns (kind : U16) (x : Slice U8) (data : Usize) (counted : data.val < Usize.max) :
    responder.store.covered kind x data ⦃ fun _ => True ⦄ := by
  unfold responder.store.covered
  step*

@[step]
theorem ttl_ok_loop_returns (class_ : U16) (owner : Slice U8) (kind : U16) (ttl : U32) (cover : U16) (i : Usize)
    (loadable : Loadable MI capacity s) :
    responder.store.Server.ttl_ok_loop MI s class_ owner kind ttl cover i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.ttl_ok_loop]
  step*
  have := loadable.octetsCounted
  grind
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem ttl_ok_returns (class_ : U16) (owner : Slice U8) (kind : U16) (ttl : U32) (data : Slice U8)
    (loadable : Loadable MI capacity s) :
    responder.store.Server.ttl_ok MI s class_ owner kind ttl data ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.ttl_ok
  step*

@[step]
theorem data_class_returns (class_ : U16) : responder.store.data_class class_ ⦃ fun _ => True ⦄ := by
  unfold responder.store.data_class
  step*

@[step]
theorem storable_returns (kind : U16) : responder.store.storable kind ⦃ fun allowed => allowed = true → kind ≠ responder.store.SOA ⦄ := by
  unfold responder.store.storable
  step*

@[step]
theorem held_loop_returns (zone : Usize) (owner : Slice U8) (kind : U16) (data : Slice U8) (i : Usize)
    (loadable : Loadable MI capacity s) (room : Roomy data) (notSoa : kind ≠ responder.store.SOA) :
    responder.store.Server.held_loop MI s zone owner kind data i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.held_loop]
  have := loadable.octetsCounted
  step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem record_ok_returns (zone : Usize) (owner : Slice U8) (kind : U16) (ttl : U32) (data : Slice U8)
    (loadable : Loadable MI capacity s) (ownerRoom : Roomy owner)
    (dataRoom : Roomy data) :
    responder.store.Server.record_ok MI s zone owner kind ttl data ⦃ fun checked => checked = .Ok () → kind ≠ responder.store.SOA ⦄ := by
  unfold responder.store.Server.record_ok
  step*

end DnsStoreReturns
