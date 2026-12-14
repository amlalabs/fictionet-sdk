import StackProofs.Effect.Stack.DrainRel
import StackProofs.Effect.Stack.DrainRelExact
import StackProofs.Effect.Stack.DrainRelExactAll
import StackProofs.Effect.Stack.DrainDueArp
import StackProofs.Effect.Stack.DrainDueArpRel

/-! # The link drain's top theorems

What `Stack::drain_link_up` does over IP's relation and the link's
invariant, kept as the stack's top results beside the acceptance-pinned
`StackDifftest.drain_link_up_quiescent_rfc`:

* `StackDifftest.drain_link_up_rel_of_inv`: the drain before both link
  deadlines keeps IP's relation, the RFC run grown by the queued notices;
* `StackDifftest.drain_link_up_rel_exact_all_of_inv`: the same with IP's
  exact answer for every queued notice (unreachable hops, parameters,
  address reports, a new router);
* `StackDifftest.drain_link_up_due_arp` and `drain_link_up_due_arp_of_rel`:
  the drain with the ARP timer due hands IP one `Unreachable4` notice per
  failed neighbour and polls again at once. -/
