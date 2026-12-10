import LinkWork.Loops.OwnPlacement
import FictionetLayerLinkCounted.discovery_Link_report
import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # Work of the configured address report query -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem address_report_work (link : ArrayLink) (address : U128)
    (hlen : link.nd.own_len.val ≤ 4) :
    Bounded (discovery.Link.report Mem link address) 10 := by
  have ownedCost : Bounded (nd.Nd.owned Mem link.nd) 2 := by
    unfold nd.Nd.owned
    bound_done
  have placeCost : Bounded (nd.Nd.own_place Mem link.nd address) 8 := by
    unfold nd.Nd.own_place
    apply (Bounded.bind_tick (K := 7))
    apply (Bounded.bind_dep (K₂ := 5) ownedCost)
    intro s c run
    obtain ⟨sl, slRun, _, slLen⟩ := LinkLayerNdCore.owned_spec link.nd hlen
    have native := (Counted.okThen_iff _ _).mp
      ((Counted.down_iff_okThen _ _).mp (nd.Nd.owned.down Mem link.nd)) (s, c) run
    rw [slRun] at native
    have eq := Result.ok_injective native
    change sl = s at eq
    subst s
    unfold nd.own_place_in
    apply (Bounded.bind_tick (K := 4))
    apply (nd.own_place_in_loop_rounds_le sl address 0#usize).mono
    scalar_tac
  unfold discovery.Link.report
  bound_done

end fictionet_layer_link.Counted
