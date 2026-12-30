import DnsEngine.Lemmas.Responder.Store.Returns.Checks
import DnsEngine.Lemmas.Responder.Store.Returns.Data
import DnsEngine.Lemmas.Responder.Store.Returns.Writes

/-! # `add_record` returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
  {capacity : Capacity}

/-- The staged record is added, refused, or there already. The tables stay as readable as they were. -/
@[step]
theorem add_staged_returns (lawful : DnsResponderArena.MemoryLawful MI) (zone : Usize) (owner : Slice U8) (kind : U16) (ttl : U32)
    (count : Usize) (loadable : Loadable MI capacity s) (short : owner.length ≤ 255) (room : Roomy owner)
    (staged : count.val ≤ capacity.stage) :
    responder.store.Server.add_staged MI s zone owner kind ttl count ⦃ _ s' =>
      Loadable MI capacity s' ∧ s.records_len.val ≤ s'.records_len.val ⦄ := by
  unfold responder.store.Server.add_staged
  have := loadable.recordsCounted
  have := loadable.recordsInUse
  have := loadable.stageCounted
  step*
  case h2 => cases val <;> step* <;> grind [Loadable]
  all_goals grind [Loadable, Roomy]

@[step]
theorem kind_returns (data : records.Data) : records.Data.kind data ⦃ fun _ => True ⦄ := by
  unfold records.Data.kind
  cases data <;> step*

/-- `add_record` returns. The tables stay as readable as they were. -/
@[step]
theorem add_record_returns (lawful : DnsResponderArena.MemoryLawful MI) (zone : Usize) (record : records.Record)
    (loadable : Loadable MI capacity s) :
    responder.store.Server.add_record MI s zone record ⦃ _ s' =>
      Loadable MI capacity s' ∧ s.records_len.val ≤ s'.records_len.val ⦄ := by
  unfold responder.store.Server.add_record
  step*
  case capacity => exact capacity
  all_goals grind [Loadable]

end DnsStoreReturns
