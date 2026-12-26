import StackProofs.Effect.Tx.LinkIpChain
import Library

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
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
    linkMem s.link s.last_now request = _ at run
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · split at run <;> exact ⟨_, (congrArg Prod.fst (Library.ok_inj run)).symm⟩
  · exact ⟨_, (congrArg Prod.fst (Library.ok_inj run)).symm⟩

end StackDriven.Prepare

#print axioms StackDriven.Prepare.link_retry_some
