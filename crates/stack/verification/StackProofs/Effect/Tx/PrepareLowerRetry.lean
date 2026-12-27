import StackProofs.Effect.Tx.LinkIpChain
import LinkLayer.Top.WakeRuns
import LinkLayer.Top.WantRetry

/-! # Link's retry for an IP offer that cannot be sent now -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackDriven.Prepare

open StackEffect.Tx (linkMem)

variable {R MB : Usize}

/-- The generated Link operation supplies a retry time or waits for lower
output whenever a retry request succeeds. -/
theorem link_retry_some (s : Stack R MB) (request : fictionet_interface_packets.Frame U32)
    {retry : Option layer.Retry} {link : _}
    (run : linkTakes.LayerInst.want_retry s.link s.last_now request = ok (retry, link)) :
    ∃ r, retry = some r := by
  obtain ⟨_, wakes⟩ := LinkLayerTop.wake_runs link
  have again := LinkLayerTop.want_retry_of_want linkMem (LinkLayerTop.want_of_want_retry linkMem run) wakes
  exact ⟨_, (Library.ok_pair_inj (run.symm.trans again)).1⟩

end StackDriven.Prepare

#print axioms StackDriven.Prepare.link_retry_some
