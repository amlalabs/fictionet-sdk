import LinkLayer.Top.NotLearned
import RfcFormLinkStation

/-! # Eight addresses in use fill the count of `NotLearned`

`NotLearned` adds the lengths of three lists: the pairs, the requests with no answer, and the requests of the
last second for an address in neither. Eight addresses that are each in one of them make the sum eight. -/

set_option autoImplicit false

namespace StackAccept

theorem eight_counted {q : _root_.Link.Station.State} {others : List _root_.Link.Bytes} (apart : others.Nodup)
    (eight : others.length = 8)
    (used : ∀ a ∈ others, a ∈ q.table.map (·.1.spa) ∨ a ∈ q.unanswered.map Prod.fst ∨
      ∃ time, (a, time) ∈ q.asked ∧ q.clock < time + 1000) :
    8 ≤ q.table.length + q.unanswered.length +
      (q.asked.filter fun x => decide (q.clock < x.2 + 1000 ∧ x.1 ∉ q.unanswered.map Prod.fst ∧
        x.1 ∉ q.table.map (·.1.spa))).length :=
  LinkLayerForm.eight_arp_places_counted apart eight used

#print axioms eight_counted

end StackAccept
