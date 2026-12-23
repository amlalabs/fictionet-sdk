import StackProofs.Top.Glue.NoticePull
import FictionetStack.Groups.next_config_gen
import FictionetStack.Groups.Stack_copied
import FictionetStack.Groups.Stack_poll_maintenance
import FictionetStack.Groups.Stack_poll_maintenance_now
import FictionetStack.Groups.Stack_sync6

/-! # What native maintenance reads and in which order -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {R MB : Usize} {T B G C O X U P D A : Type}

/-- The call moves the stack's clock, then is `poll_maintenance_now`. -/
theorem poll_maintenance_now_of_poll_maintenance {V : Type} {upper : Upper V} {s after : Stack R MB} {u u' : V}
    {raw now : U64} (ran : Stack.poll_maintenance upper s u raw = ok (now, after, u')) :
    ∃ timed changed, Stack.advance_clock s raw = ok (now, timed) ∧
      Stack.poll_maintenance_now upper timed u = ok (changed, after, u') := by
  unfold Stack.poll_maintenance at ran
  obtain ⟨⟨_, timed⟩, clock, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨changed, _, _⟩, maintained, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, same⟩ := Library.ok_pair_inj ran
  cases same
  exact ⟨timed, changed, clock, maintained⟩

/-- After the clock is clamped, optional Link notices precede TCP reports
and UDP reports. The cache readback uses the IP state after those pulls. -/
theorem poll_maintenance_order
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A) (raw : U64) :
    Stack.poll_maintenance (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u raw =
      Std.bind (Stack.advance_clock s raw) (fun (now, timed) =>
        Std.bind
          (if (timed.link.owed_up_len > 0#usize) || (timed.last_now ≥ timed.link_due)
          then Stack.drain_link_up (upper.Transports.Insts.Fictionet_stackUpper tcp udp) timed u
          else ok (timed, u))
          (fun (lower, afterLink) =>
            Std.bind (upper.Transports.Insts.Fictionet_stackUpper.pull_loop0 tcp afterLink lower.last_now true)
              (fun afterTcp =>
                Std.bind (upper.Transports.Insts.Fictionet_stackUpper.pull_loop1 udp afterTcp lower.last_now true)
                  (fun afterUdp =>
                    Std.bind (Stack.sync6 lower) (fun (_, cached) => ok (now, cached, afterUdp)))))) := by
  unfold Stack.poll_maintenance Stack.poll_maintenance_now Stack.pull
  dsimp only [upper.Transports.Insts.Fictionet_stackUpper]
  unfold upper.Transports.Insts.Fictionet_stackUpper.pull
  simp only [Std.bind_assoc]
  congr 1
  funext timed
  obtain ⟨now, timed⟩ := timed
  simp
  congr 1
  funext drained
  obtain ⟨lower, afterLink⟩ := drained
  simp [Std.bind_assoc]
  congr 1
  funext afterTcp
  congr 1
  funext afterUdp
  congr 1
  funext synced
  obtain ⟨changed, cached⟩ := synced
  simp only [bind_ok, uncurry_apply_pair]

/-- The maintenance cache reads IP's configuration generation. It copies
from the same post-pull IP state exactly when the generation changed. -/
theorem sync6_readback_eq (s : Stack R MB) :
    Stack.sync6 s =
      (do
        let conf ← fictionet_layer_ip.Host.configured6 (StackEffect.Tx.ipMem R MB) s.ip.host
        if conf.changes = s.generation then ok (false, s)
        else
          let cached ← Stack.copied s
          ok (true, cached)) := rfl

#print axioms poll_maintenance_order
#print axioms sync6_readback_eq

end StackGlue
