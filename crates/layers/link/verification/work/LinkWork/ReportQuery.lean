import LinkWork.Loops.OwnPlacement
import FictionetLayerLinkCounted.discovery_Link_report
import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # Work of the configured address report query -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

theorem owned_success_bounds (self : lm.NdState) :
    ∀ rows, fictionet_layer_link.nd.Nd.owned lm.mem self = ok rows →
      self.own_len.val ≤ 4 ∧ (Slice.len rows).val ≤ 4 := by
  intro rows run
  by_cases hlen : self.own_len.val ≤ 4
  · obtain ⟨sl, read, _, len⟩ := LinkLayerNdCore.owned_spec self hlen
    rw [read] at run
    have e := Library.ok_inj run
    subst rows
    exact ⟨hlen, by simpa only [Slice.len_val, len] using hlen⟩
  · unfold fictionet_layer_link.nd.Nd.owned at run
    rw [mem_own_ref, bind_ok] at run
    change core.slice.index.SliceIndexRangeToUsizeSlice.index
      { «end» := self.own_len } self.own.to_slice = ok rows at run
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at run
    have outside : ¬ self.own_len.val ≤ self.own.to_slice.length := by
      simp only [Slice.length, Array.val_to_slice, self.own.property]
      scalar_tac
    rw [ite_eq_right outside] at run
    simp at run

theorem owned_success_len_le (self : lm.NdState) (rows : Slice nd.Own)
    (run : fictionet_layer_link.nd.Nd.owned lm.mem self = ok rows) :
    (Slice.len rows).val ≤ 4 := (owned_success_bounds self rows run).2

theorem nd.Nd.own_place_configured_work (self : lm.NdState) (address : U128) :
    Bounded (nd.Nd.own_place lm.mem self address) 8 := by
  have ownedCost : Bounded (nd.Nd.owned lm.mem self) 2 := by
    unfold nd.Nd.owned
    bound_done
  unfold nd.Nd.own_place
  apply (Bounded.bind_tick (K := 7))
  apply (Bounded.bind_dep (K₂ := 5) ownedCost)
  intro s c run
  have native := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp (nd.Nd.owned.down lm.mem self)) (s, c) run
  have hlen := owned_success_len_le self s native
  unfold nd.own_place_in
  apply (Bounded.bind_tick (K := 4))
  apply (nd.own_place_in_loop_rounds_le s address 0#usize).mono
  scalar_tac

theorem nd.Nd.own_place_success_len_le (self : lm.NdState) (address : U128) (at_ : Usize)
    (run : fictionet_layer_link.nd.Nd.own_place lm.mem self address = ok at_) :
    self.own_len.val ≤ 4 := by
  unfold fictionet_layer_link.nd.Nd.own_place at run
  obtain ⟨rows, read, _⟩ := Library.bind_ok_inv run
  exact (owned_success_bounds self rows read).1

theorem address_report_work (link : lm.State) (address : U128) :
    Bounded (discovery.Link.report lm.mem link address) 10 := by
  have placeCost := nd.Nd.own_place_configured_work link.nd address
  unfold discovery.Link.report
  bound_done

end fictionet_layer_link.Counted
