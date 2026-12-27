import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours

/-! # `Link::set_ipv4_broadcasts` on a link that holds no IPv4 neighbour

With no neighbour row in use (`neighbours_used = 0`), the call sets the
directed broadcasts and their count, sets the ARP timer anew, and changes
nothing else: there is no row to clear and none to trim. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkDriven

variable {M A N O N6 R6 D6 Ow OU : Type}

private theorem clear_loop_unused {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {cur final : Link M A N O N6 R6 D6 Ow OU}
    (loop : LinkEffect.SetIpv4BroadcastsLoopRun mem cur 0#usize final)
    (unused : cur.neighbours_used = 0#usize) : final = cur := by
  cases loop with
  | done _ => rfl
  | clear inside => rw [unused] at inside; exact absurd inside (by decide)
  | keep inside => rw [unused] at inside; exact absurd inside (by decide)

private theorem trim_unused (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {cur final : Link M A N O N6 R6 D6 Ow OU}
    (trim : Link.trim_neighbours mem cur = ok final)
    (unused : cur.neighbours_used = 0#usize) : final = cur := by
  cases (LinkEffect.trim_neighbours_effect mem cur final).mp trim with
  | ok asRef loop =>
    generalize used : cur.neighbours_used = z at loop
    cases loop with
    | zero => rw [← used]
    | stopNonEmpty nz => rw [unused] at used; exact absurd used.symm nz
    | stopCooldown nz => rw [unused] at used; exact absurd used.symm nz
    | step nz => rw [unused] at used; exact absurd used.symm nz

/-- `set_ipv4_broadcasts` on a link with no neighbour row in use changes the
directed broadcasts, their count and the ARP timer alone; the timer is
where `Link::rearm_arp` puts it on the link with the new broadcasts. -/
theorem set_broadcasts_unused (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s s' : Link M A N O N6 R6 D6 Ow OU) (bs : Slice U32)
    (unused : s.neighbours_used = 0#usize)
    (run : Link.set_ipv4_broadcasts mem s bs = ok s') :
    ∃ places len due,
      Link.rearm_arp mem { s with ipv4_broadcasts := places, broadcasts_len := len } =
        ok { s with ipv4_broadcasts := places, broadcasts_len := len, arp_due := due } ∧
      s' = { s with ipv4_broadcasts := places, broadcasts_len := len, arp_due := due } := by
  obtain ⟨w, r⟩ := LinkEffect.set_ipv4_broadcasts_to_run mem s bs s' run
  have afterLoop := clear_loop_unused r.loopRun unused
  have afterTrim := trim_unused mem r.trimCall (by rw [afterLoop]; exact unused)
  have rearm := r.rearmCall
  rw [afterTrim, afterLoop] at rearm
  refine ⟨w.placesBack w.places1, w.broadcastsLen, w.arpDue, rearm, ?_⟩
  rw [r.outEq, afterTrim, afterLoop]

end LinkDriven
