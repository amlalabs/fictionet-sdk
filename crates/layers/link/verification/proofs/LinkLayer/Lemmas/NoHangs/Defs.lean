import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Inv.State.Ring

/-! # What `link_no_hangs` reads of a link

* `NhGround s`: the facts every Ethernet link `link_meets_rfc` relates
  has, and the shadow of a link with IPv6 disabled has too: the invariant,
  the Router Solicitation timing (`SolicitAtInv`) and the room kept for
  every live resolution (`ResolutionCapacity`). The no-hangs lemmas are
  stated on it, so one proof serves both Ethernet relations.
* `nhRank s`: the rank of `NoHangs.wakes`, built on the progress proof's
  `coreWakeRank`: `4 * (coreWakeRank + ARP requests left) +
  2 * [arp_due < min next_arp (U64.max - 1)] + [due < next_due]`. A request
  written counts one less, which outweighs the ARP flag: with the table full
  the timer is then at the first place to come free, before the next
  request. The ARP
  flag reads the next request's time short of the never-deadline, as
  `request_header` stores it at the clock's end with every place held:
  against `next_arp` itself a quiet due rest there keeps the rank
  (`a_quiet_due_rest_at_the_clocks_end_lowers_the_proof_rank`). Checked
  natively on every move (`crates/layers/link/src/tests/no_hangs.rs`,
  `proof_rank`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The facts the no-hangs lemmas read. -/
def NhGround (s : lm.State) : Prop :=
  ∃ c q, StateInv c s q ∧ SolicitAtInv s ∧ ResolutionCapacity s

/-- The requests left to an ARP row being resolved, and one more until it fails. -/
def asksLeft (n : Neighbour) : Nat :=
  if LinkEffect.isPending n.kept then 4 - n.sent.val else 0

/-- `asksLeft` of all ARP rows. -/
def arpAsksLeft (s : lm.State) : Nat :=
  (s.neighbours.val.map asksLeft).sum

/-- **The rank of `NoHangs.wakes`.** -/
noncomputable def nhRank (s : lm.State) : Nat :=
  4 * (coreWakeRank s + arpAsksLeft s) +
    2 * (if s.arp_due.val < min (pureExactArpDue s) (U64.max - 1) then 1 else 0) +
    (if s.due.val < pureNextDue s then 1 else 0)

end LinkNoHangs
