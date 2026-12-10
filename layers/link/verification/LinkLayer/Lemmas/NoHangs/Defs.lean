import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Inv.State.Ring

/-! # What `link_no_hangs` reads of a link

* `NhGround s`: the facts every Ethernet link `link_meets_rfc` relates
  has, and the shadow of a link with IPv6 disabled has too: the invariant,
  the Router Solicitation timing (`SolicitAtInv`) and the room kept for
  every live resolution (`ResolutionCapacity`). The no-hangs lemmas are
  stated on it, so one proof serves both Ethernet relations.
* `nhRank s`: the rank of `NoHangs.wakes`, built on the progress proof's
  `coreWakeRank`: `4 * (coreWakeRank + unresolved ARP rows) +
  2 * [arp_due < min next_arp (U64.max - 1)] + [due < next_due]`. The ARP
  flag reads the next request's time short of the never-deadline, as
  `request_header` stores it at the clock's end with every place held:
  against `next_arp` itself a quiet due rest there keeps the rank
  (`a_quiet_due_rest_at_the_clocks_end_lowers_the_proof_rank`). Checked
  natively on every move (`layers/link/src/no_hangs_tests.rs`,
  `proof_rank`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress

set_option autoImplicit false

namespace LinkNoHangs

/-- The facts the no-hangs lemmas read. -/
def NhGround (s : ArrayLink) : Prop :=
  ∃ c q, StateInv c s q ∧ SolicitAtInv s ∧ ResolutionCapacity s

/-- The ARP rows still being resolved. -/
def unresolvedCount (s : ArrayLink) : Nat :=
  s.neighbours.val.countP fun n => match n.kept with | .Unresolved => true | _ => false

/-- **The rank of `NoHangs.wakes`.** -/
def nhRank (s : ArrayLink) : Nat :=
  4 * (coreWakeRank s + unresolvedCount s) +
    2 * (if s.arp_due.val < min (pureExactArpDue s) (U64.max - 1) then 1 else 0) +
    (if s.due.val < pureNextDue s then 1 else 0)

end LinkNoHangs
