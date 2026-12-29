import RfcFormLinkCalls.Memory
import LinkWork.ReportQuery
import LinkWork.Loops.TableScans
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_header

/-! # Work of the public header query -/

open Aeneas Aeneas.Std Result Counted LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

theorem nd.Nd.has_tentative_configured_work (self : lm.NdState) :
    Bounded (nd.Nd.has_tentative lm.mem self) 7 := by
  have ownedCost : Bounded (nd.Nd.owned lm.mem self) 2 := by
    unfold nd.Nd.owned
    bound_done
  unfold nd.Nd.has_tentative
  apply (Bounded.bind_tick (K := 6))
  apply (Bounded.bind_dep (K₂ := 4) ownedCost)
  intro rows c run
  have native := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp (nd.Nd.owned.down lm.mem self)) (rows, c) run
  have hlen := owned_success_len_le self rows native
  apply (nd.Nd.has_tentative_loop_rounds_le rows 0#usize).mono
  scalar_tac

private theorem remember_neighbour_work (self : lm.State) (slot : Usize) :
    Bounded (Link.remember_neighbour lm.mem self slot) 2 := by
  unfold Link.remember_neighbour
  apply (Bounded.bind_tick (K := 1))
  apply Bounded.bind (K₂ := 0) (Bounded.storage _)
  intro rows
  apply Bounded.bind_lift
  intro row _
  exact Bounded.pure _

/-- Header preparation adds two entries and at most one hint lookup. -/
theorem Link.header_work (self : lm.State) (request : fictionet_interface_packets.Frame U32)
    {K : Nat} (decision : Bounded (Link.decide lm.mem self request) K) :
    Bounded (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem self request)
      (1 + (1 + (K + 2))) := by
  have prepareCost : Bounded (Link.prepare_header lm.mem self request) (1 + (K + 2)) := by
    unfold Link.prepare_header
    apply Bounded.bind_tick
    apply Bounded.bind decision
    intro answer
    cases answer with
    | Now header =>
      obtain ⟨len, ⟨mac, slot⟩, least⟩ := header
      change Bounded (if slot != core.num.Usize.MAX then
        (Link.remember_neighbour lm.mem self slot).bind fun next => C.pure (fictionet_core.layer.Sending.Now ⟨len, mac, least⟩, next)
        else C.pure (fictionet_core.layer.Sending.Now ⟨len, mac, least⟩, self)) 2
      split
      · exact Bounded.bind (K₂ := 0) (remember_neighbour_work self slot) (fun _ => Bounded.pure _)
      · exact Bounded.pure_le _ _
    | Later | Never _ => exact Bounded.pure_le _ _
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  apply Bounded.bind_tick
  rw [← Nat.add_zero (1 + (K + 2))]
  apply Bounded.bind prepareCost
  rintro ⟨answer, _⟩
  cases answer <;> exact Bounded.pure _

end fictionet_layer_link.Counted
