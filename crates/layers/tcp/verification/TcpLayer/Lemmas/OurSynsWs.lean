import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.OurSynsWs

/-! # Window Scale and Timestamps on our SYNs, over the events of a log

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
  unfold OurSynsWs OurSynsAlike
  rw [none_]
  exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem OurSynsAlike.append {lacks : Segment → Bool} {p q : List Event} (h : OurSynsAlike lacks p)
    (same : ourSyns (p ++ q) = ourSyns p) : OurSynsAlike lacks (p ++ q) := by
  unfold OurSynsAlike
  rw [same]
  exact fun plain => h (crossingSyns_front plain)

/-- A segment sent keeps our SYNs alike when, if it is a SYN, it is like those before it. -/
theorem OurSynsAlike.sent {lacks : Segment → Bool} {p : List Event} {x : Tx} (h : OurSynsAlike lacks p)
    (like : crossingSyns (p ++ [.sent x]) = false → x.seg.isSyn = true → ∀ s ∈ ourSyns p, lacks s = lacks x.seg) :
    OurSynsAlike lacks (p ++ [.sent x]) := by
  intro plain
  have old := h (crossingSyns_front plain)
  rw [Handshake.ourSyns_sent]
  cases syn : x.seg.isSyn with
  | false => simpa using old
  | true =>
    have like := like plain syn
    simp only [↓reduceIte, List.mem_append, List.mem_singleton]
    rintro s1 (in1 | rfl) s2 (in2 | rfl)
    · exact old s1 in1 s2 in2
    · exact like s1 in1
    · exact (like s2 in2).symm
    · rfl

theorem OurSynsWs.append {p q : List Event} (h : OurSynsWs p) (same : ourSyns (p ++ q) = ourSyns p) :
    OurSynsWs (p ++ q) := by
  refine ⟨h.1.append same, fun s inside lacks => ?_, h.2.2.1.append same, same ▸ h.2.2.2⟩
  rw [same] at inside
  obtain ⟨syn, first, lacked⟩ := h.2.1 s inside lacks
  exact ⟨syn, peerInitialSyn_append_of_some first, lacked⟩

end TcpLayerTopInv
