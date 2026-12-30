import DnsEngine.Lemmas.Responder.Store.Returns.Data
import DnsEngine.Lemmas.Responder.Store.Returns.Writes

/-! # `block` returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
  {capacity : Capacity}

/-- `block` returns. The tables stay as readable as they were. -/
theorem block_returns (lawful : DnsResponderArena.MemoryLawful MI) (blocked : names.Name) (loadable : Loadable MI capacity s) :
    responder.store.Server.block MI s blocked ⦃ _ s' => Loadable MI capacity s' ⦄ := by
  unfold responder.store.Server.block
  step*
  all_goals grind [Loadable]

end DnsStoreReturns
