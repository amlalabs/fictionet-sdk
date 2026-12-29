import LinkLayer.Effect.HasIpv4Broadcasts

/-! # What Link answers about the broadcast addresses it holds, for the stack -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `Link::has_ipv4_broadcasts` tells yes exactly for the list the link holds. -/
theorem has_ipv4_broadcasts_answers (s : lm.State) (broadcasts : Slice U32) :
    ∃ same, Link.has_ipv4_broadcasts lm.mem s broadcasts = ok same ∧
      (same = true ↔ s.broadcasts_len.val ≤ 4 ∧
        broadcasts.val = s.ipv4_broadcasts.val.take s.broadcasts_len.val) :=
  LinkEffect.has_ipv4_broadcasts_spec s broadcasts

/-- A link with no broadcast address holds the empty list. -/
theorem has_no_ipv4_broadcasts (s : lm.State) (none : s.broadcasts_len = 0#usize) (broadcasts : Slice U32)
    (empty : broadcasts.val = []) : Link.has_ipv4_broadcasts lm.mem s broadcasts = ok true := by
  obtain ⟨same, run, tells⟩ := has_ipv4_broadcasts_answers s broadcasts
  rw [run, tells.mpr ⟨by rw [none]; decide, by rw [empty, none]; rfl⟩]

#print axioms has_ipv4_broadcasts_answers
#print axioms has_no_ipv4_broadcasts

end LinkLayerTop
