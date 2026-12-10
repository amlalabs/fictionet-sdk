import LinkWork.ReportQuery
import LinkWork.Loops.TableScans
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_header

/-! # Work of the public header query -/

open Aeneas Aeneas.Std Result Counted LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.Nd.has_tentative_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.has_tentative Mem self) 7 := by
  have ownedCost : Bounded (nd.Nd.owned Mem self) 2 := by
    unfold nd.Nd.owned
    bound_done
  unfold nd.Nd.has_tentative
  apply (Bounded.bind_tick (K := 6))
  apply (Bounded.bind_dep (K₂ := 4) ownedCost)
  intro rows c run
  have native := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp (nd.Nd.owned.down Mem self)) (rows, c) run
  have hlen := owned_success_len_le self rows native
  apply (nd.Nd.has_tentative_loop_rounds_le rows 0#usize).mono
  scalar_tac

/-- The header query adds one entry step to the decision's work bound. -/
theorem Link.header_work (self : ArrayLink) (request : fictionet_interface_packets.Frame U32)
    {K : Nat} (decision : Bounded (Link.decide Mem self request) K) :
    Bounded (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem self request)
      (1 + K) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  apply Bounded.bind_tick
  rw [← Nat.add_zero K]
  apply Bounded.bind decision
  intro s
  cases s <;> exact Bounded.pure _

end fictionet_layer_link.Counted
