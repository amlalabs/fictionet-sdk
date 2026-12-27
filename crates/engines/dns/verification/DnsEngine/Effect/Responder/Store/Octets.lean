import FictionetEngineDns

/-! # `Server::octets`, the one place proofs read it

`octets` is the octets arena as a slice: the memory's `as_ref` of it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The effect of `Server::octets`: the arena's view. -/
theorem octets_eq (s : responder.Server M Z R B O S X) :
    responder.store.Server.octets MI s =
      MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets := by
  unfold responder.store.Server.octets; rfl

end DnsEffect.Responder.Store
