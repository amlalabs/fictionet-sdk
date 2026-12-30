import DnsEngine.Lemmas.Responder.Store.Returns.AddRecord

/-! # `add_zone` returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
  {capacity : Capacity}

/-- The rows of the new zone are written, or refused. They count from the next line of `add_zone` on. -/
@[step]
theorem zone_rows_returns (lawful : DnsResponderArena.MemoryLawful MI) (z : Usize) (origin : Slice U8) (class_ : U16) (ttl : U32)
    (soa : records.Soa) (loadable : Loadable MI capacity s) (short : origin.length ≤ 255)
    (zoneRoom : z.val < capacity.zones)
    (room : s.records_len.val < capacity.records) :
    responder.store.Server.zone_rows MI s z origin class_ ttl soa ⦃ made s' => Loadable MI capacity s' ∧
      s'.records_len = s.records_len ∧ (made = .Ok () → ∀ zones_len records_len : Usize, records_len.val = s'.records_len.val + 1 →
        Loadable MI capacity { s' with zones_len, records_len }) ⦄ := by
  unfold responder.store.Server.zone_rows
  have := loadable.recordsCounted
  have := loadable.recordsInUse
  step*
  any_goals exact capacity
  all_goals try step*
  any_goals apply And.intro
  all_goals grind [Loadable, Holds, DataInside, DataInside.more]

/-- `add_zone` returns. The tables stay as readable as they were. -/
theorem add_zone_returns (lawful : DnsResponderArena.MemoryLawful MI) (zone : responder.store.Zone) (loadable : Loadable MI capacity s) :
    responder.store.Server.add_zone MI s zone ⦃ _ s' => Loadable MI capacity s' ⦄ := by
  unfold responder.store.Server.add_zone
  have := loadable.recordsCounted
  have := loadable.recordsInUse
  step*
  any_goals exact capacity
  · grind
  split <;> step*
  any_goals exact capacity
  all_goals try step*
  all_goals grind [Loadable, Holds, DataInside]

end DnsStoreReturns
