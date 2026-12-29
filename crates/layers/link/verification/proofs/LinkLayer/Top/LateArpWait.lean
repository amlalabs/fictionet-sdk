import LinkLayer.Top.EthernetAt
import LinkLayer.Top.RestsUntilReady

/-! # An ARP row cannot keep a lookup waiting a second past Link's clock -/

open Aeneas.Std
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem EthernetAt.no_waits4_after {link : lm.State} (eth : EthernetAt link)
    (hold : link.unreachable_ms.val ≤ 3000) {address : U32} {time : U64}
    (late : link.now.val + 1000 ≤ time.val) : ¬ Waits4 link address time := by
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  have ready (row : fictionet_layer_link.Neighbour) (member : row ∈ link.neighbours.val) :
      restsUntil row ≤ time.val := by
    refine (rests_until_ready inv hold member).trans ?_
    cases asked : row.asked with
    | Never => simp [whenReady]
    | At last =>
      simpa only [asked, whenReady] using (min_le_right U64.max (last.val + 1000)).trans
        (Nat.add_le_add_right (inv.nb_asked_le row member last asked) 1000 |>.trans late)
  rintro (⟨row, member, _, _, still⟩ | every)
  · exact (Nat.not_lt_of_ge (ready row member)) still
  · have nonempty : link.neighbours.val ≠ [] := by
      intro empty
      have places := inv.notice_places.room.neighbour
      rw [empty] at places
      exact absurd places (lt_irrefl _)
    obtain ⟨row, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact (Nat.not_lt_of_ge (ready row member)) (every row member).2

#print axioms EthernetAt.no_waits4_after

end LinkLayerTop
