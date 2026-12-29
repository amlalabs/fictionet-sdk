import LinkLayer.Inv.State.Invariant
import LinkLayer.Top.Waits

/-! # How long a row rests after its last request

A failure is remembered for no more than three seconds, and an address is asked for three times, a second apart. So the
failure that a row's place remembers is over a second after the last request, and the row rests no longer. -/

open Aeneas Aeneas.Std fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State} {row : Neighbour}

theorem rests_until_ready (inv : StateInv c s q) (hold : s.unreachable_ms.val ≤ 3000) (member : row ∈ s.neighbours.val) :
    restsUntil row ≤ whenReady row.asked 1000 := by
  unfold restsUntil arpRetryAt
  split
  · rename_i open_
    split
    · rename_i three
      obtain ⟨last, history⟩ := ((inv.nb_arp_attempts row member open_).2 (by omega)).2
      have ends := (inv.nb_hold_ends row member).2 open_ (by omega) last history.asked
      rw [three] at ends
      refine max_le le_rfl ?_
      rw [history.asked]
      exact le_min (by scalar_tac) (by omega)
    · exact le_rfl
  · exact le_rfl

#print axioms rests_until_ready

end LinkLayerTop
