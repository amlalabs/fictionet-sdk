import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Effect.Responder.Store.OwnedBy

/-! # `Server::at_cut`, the one place proofs read it

Whether the name at `at` in the stage is the owner of the cut's NS record
`cut`: `owned_by`, asked of the stage. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

variable {M Z R B O S X : Type}

/-- The effect of `at_cut` on the stage it reads. -/
theorem at_cut_eq (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (cut at_ : Usize)
    {st : Slice U8} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    responder.resolve.Server.at_cut MI s cut at_ = responder.store.Server.owned_by MI s cut st at_ := by
  unfold responder.resolve.Server.at_cut responder.store.Server.owned_by
  simp only [view, bind_ok]

end DnsEffect.Responder.Resolve
