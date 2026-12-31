import DnsEngine.Lemmas.Responder.Store.Returns.Writes

/-! # Marking the NS rows at cuts returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {capacity : Capacity}

@[step]
theorem mark_cut_loop_returns (lawful : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) (z owner n i : Usize)
    (loadable : Loadable MI capacity s) (inUse : n.val ≤ s.records_len.val) :
    responder.store.Server.mark_cut_loop MI s z owner n i ⦃ fun s' => Loadable MI capacity s' ∧ s'.records_len = s.records_len ⦄ := by
  rw [responder.store.Server.mark_cut_loop]
  have := loadable.recordsInUse
  step*
  split <;> step*
  split <;> step*
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem mark_cut_returns (lawful : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) (z owner : Usize)
    (loadable : Loadable MI capacity s) :
    responder.store.Server.mark_cut MI s z owner ⦃ fun s' => Loadable MI capacity s' ∧ s'.records_len = s.records_len ⦄ := by
  unfold responder.store.Server.mark_cut
  step*

@[step]
theorem mark_cuts_loop_returns (lawful : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) (z n i : Usize)
    (loadable : Loadable MI capacity s) (inUse : n.val ≤ s.records_len.val) :
    responder.store.Server.mark_cuts_loop MI s z n i ⦃ fun s' => Loadable MI capacity s' ∧ s'.records_len = s.records_len ⦄ := by
  rw [responder.store.Server.mark_cuts_loop]
  have := loadable.recordsInUse
  step*
  split <;> step*
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem mark_cuts_returns (lawful : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) (z : Usize)
    (loadable : Loadable MI capacity s) :
    responder.store.Server.mark_cuts MI s z ⦃ fun s' => Loadable MI capacity s' ∧ s'.records_len = s.records_len ⦄ := by
  unfold responder.store.Server.mark_cuts
  step*

end DnsStoreReturns
