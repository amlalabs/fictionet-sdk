import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.OurSynsWs

/-! # Window Scale on our SYNs, over the events of a log

Only a SYN of ours changes `OurSynsWs`. -/

open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopInv

/-- SYNs that crossed stay crossed. -/
theorem crossingSyns_front {p q : List Event} (plain : crossingSyns (p ++ q) = false) : crossingSyns p = false := by
  unfold crossingSyns ourSyns txs rxs at plain ⊢
  simp only [List.filterMap_append, List.map_append, List.filter_append, List.any_append, Bool.and_eq_false_iff,
    Bool.or_eq_false_iff] at plain ⊢
  exact plain.imp And.left And.left

theorem OurSynsWs.none {p : List Event} (none_ : ourSyns p = []) : OurSynsWs p := by
  unfold OurSynsWs
  rw [none_]
  exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem OurSynsWs.append {p q : List Event} (h : OurSynsWs p) (same : ourSyns (p ++ q) = ourSyns p) :
    OurSynsWs (p ++ q) := by
  unfold OurSynsWs
  rw [same]
  refine ⟨fun plain => h.1 (crossingSyns_front plain), fun s inside lacks => ?_⟩
  obtain ⟨syn, first, lacked⟩ := h.2 s inside lacks
  exact ⟨syn, peerInitialSyn_append_of_some first, lacked⟩

end TcpLayerTopInv
