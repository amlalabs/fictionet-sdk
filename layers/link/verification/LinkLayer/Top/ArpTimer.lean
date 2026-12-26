import LinkLayer.Effect.ArrivePasses
import LinkLayer.Effect.Entry
import LinkLayer.Effect.SetReceiveLimit
import LinkLayer.Top.Hardware

/-! # What leaves Link's ARP timer

A frame that Link does not take itself, a pull that hands nothing up, and the settings. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {a b : ArrayLink} {now : U64}

theorem arrive_timer {below : fictionet_interface_frames.Wire (Slice U8)}
    {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
    (ran : linkTakes.arrive a now below = ok (answer, b)) (more : answer ≠ .Done) : b.arp_due = a.arp_due := by
  rcases arrive_passes ran more with rfl | ⟨_, advance⟩
  · rfl
  · exact (advance_step_kept advance).timer

theorem pull_timer (ran : linkTakes.pull a now = ok (.Nothing, b)) : b.arp_due = a.arp_due := by
  by_cases quiet : Quiet a now
  · rw [← (Library.ok_pair_inj ((pull_quiet Mem quiet).symm.trans ran)).2]
  · cases (pull_owed_effect Mem _ _ _ _).mp ((pull_busy Mem quiet).symm.trans ran) with
    | @nothing timed _ passes =>
      have timers : timed.arp_due = a.arp_due := by
        have run := passes.timers
        have start := (advance_step_kept (advance_eq Mem a now)).timer
        split at run
        · exact (timers_step_kept run).timer.trans start
        · exact Library.ok_inj run ▸ start
      have run := passes.arp
      split at run
      · exact (fail_due_arp_keeps_parts Mem run).arp_due.trans timers
      · exact Library.ok_inj run ▸ timers

theorem set_receive_limit_timer {limit} (ran : Link.set_receive_limit Mem a limit = ok b) : b.arp_due = a.arp_due :=
  (set_receive_limit_keeps_parts Mem ran).arp_due

theorem set_hardware_addr_timer {address taken} (ran : Link.set_hardware_addr Mem a address = ok (taken, b)) :
    b.arp_due = a.arp_due := by
  rw [LinkHardware.set_hardware_addr_spec, ok.injEq] at ran
  split at ran
  · split at ran <;> cases ran <;> rfl
  all_goals cases ran; rfl

#print axioms arrive_timer
#print axioms pull_timer
#print axioms set_receive_limit_timer
#print axioms set_hardware_addr_timer

end LinkLayerTop
