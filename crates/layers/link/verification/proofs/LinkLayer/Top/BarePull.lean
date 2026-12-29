import LinkLayer.Effect.Pull
import LinkLayer.Lemmas.BareIp.Inv

/-! # A pull of a bare IP link

No timer and no ARP failure is due there, so a pull only takes the first notice away. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerBareIp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {ahead : Prop} {c : _root_.Link.Calls.Config} {s s' : lm.State} {q : _root_.Link.Calls.State} {now : U64}

/-- Neither timer pass of a pull does anything. -/
theorem bare_passes_idle (inv : BareIpInv (ahead := ahead) c s q) (now : U64) :
    (if (advancedLink s now).now ≥ (advancedLink s now).due then
        discovery.Link.timers lm.mem (advancedLink s now) (advancedLink s now).now
      else ok (advancedLink s now)) = ok (advancedLink s now) ∧
    (if (advancedLink s now).now ≥ (advancedLink s now).arp_due then
        Link.fail_due_arp lm.mem (advancedLink s now) (advancedLink s now).now
      else ok (advancedLink s now)) = ok (advancedLink s now) := by
  obtain ⟨_, _, _, ticked⟩ := bare_log_tick inv now
  constructor
  · split
    · exact bare_timers_noop ticked
    · rfl
  · split
    · exact fail_due_arp_idle _ _ fun n member => (ticked.nb_idle n member).1
    · rfl

/-- A pull that hands a notice up leaves one fewer. -/
theorem bare_pull_lowers (inv : BareIpInv (ahead := ahead) c s q) {x : fictionet_interface_packets.ToIp (Slice U8)}
    (run : lm.takes.pull s now = ok (.Up x, s')) : s'.owed_up_len.val < s.owed_up_len.val := by
  obtain ⟨s2, s3, popped, timers, arp, less, same, retry, _⟩ := pull_owed_pops lm.mem s now (pull_up_owed lm.mem s now run)
  obtain ⟨idle, idleArp⟩ := bare_passes_idle inv now
  obtain rfl := Library.ok_inj (timers.symm.trans idle)
  obtain rfl := Library.ok_inj (arp.symm.trans idleArp)
  rw [retryAfterPop_bare lm.mem (before := advancedLink s now) inv.medium (by rw [same])] at retry
  rw [← Library.ok_inj retry]
  change popped.owed_up_len.val + 1 = s.owed_up_len.val at less
  omega

#print axioms bare_passes_idle
#print axioms bare_pull_lowers

end LinkLayerTop
