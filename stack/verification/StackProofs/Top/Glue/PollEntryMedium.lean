import StackProofs.Top.Glue.PollReceiveLoopMedium
import StackProofs.Top.Glue.PollEntryPrefixPull
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.PullPop

/-! Neither a timer pass nor the drain of pending link reports changes
which medium the interface will use on its next frame. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

private theorem swept_medium {s timers after : ArrayLink} {now : U64}
    (tick : (if (LinkEffect.advancedLink s now).now ≥ (LinkEffect.advancedLink s now).due then
        discovery.Link.timers Mem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now
      else ok (LinkEffect.advancedLink s now)) = ok timers)
    (arp : (if (LinkEffect.advancedLink s now).now ≥ timers.arp_due then
        Link.fail_due_arp Mem timers (LinkEffect.advancedLink s now).now else ok timers) = ok after) :
    after.medium = s.medium := by
  have first : timers.medium = s.medium := by
    split at tick
    · exact timers_keeps_medium (s := LinkEffect.advancedLink s now) tick
    · rw [← Library.ok_inj tick]
      rfl
  split at arp
  · exact LinkEffect.fail_due_arp_preserves (P := fun t => t.medium = s.medium)
      (fun old run => (LinkEffect.queue_up_keeps_parts Mem run).medium.trans old)
      (fun old _ _ _ => old) first arp
  · cases Library.ok_inj arp
    exact first

theorem link_pull_keeps_medium {s after : ArrayLink} {now : U64} {result}
    (read : StackEffect.linkPull s now = ok (result, after)) : after.medium = s.medium := by
  cases result with
  | Taken => exact (link_pull_ne_taken read rfl).elim
  | Nothing =>
    rcases LinkEffect.pull_nothing_read Mem s now read with ⟨_, _, eq⟩ | pass
    · rw [eq]
    obtain ⟨_, tick, arp, _⟩ := LinkEffect.pull_owed_nothing Mem s now pass
    exact swept_medium tick arp
  | Up =>
    obtain ⟨_, before, popped, tick, arp, _, fields, retry, _⟩ :=
      LinkEffect.pull_owed_pops Mem s now (LinkEffect.pull_up_owed Mem s now read)
    have kept : popped.medium = before.medium := by rw [fields]
    have out := LinkEffect.retryAfterPop_fields Mem kept retry
    rw [out]
    exact kept.trans (swept_medium tick arp)

variable {R MB : Usize}

theorem drain_link_up_keeps_medium {U : Type} {upper : Upper U} {s after : Stack R MB} {u u' : U}
    (run : Stack.drain_link_up upper s u = ok (after, u')) :
    after.link.medium = s.link.medium := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨l, i, last⟩, drain, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).1
  have history := (StackEffect.drain_link_up_loop_iff upper s.link s.ip u s.last_now (l, i, last)).1 drain
  have keeps : ∀ {start ip first out}, StackEffect.DrainRun (R := R) (MB := MB)
      upper s.last_now start ip first out → out.1.medium = start.medium := by
    intro start ip first out steps
    induction steps with
    | stop read => exact link_pull_keeps_medium read
    | taken read _ _ ih | up read _ _ _ _ _ ih => exact ih.trans (link_pull_keeps_medium read)
  rw [StackEffect.sync_link_due_eq] at sync
  split at sync <;> (rw [← Library.ok_inj sync]; exact keeps history)

/-- Maintenance preserves the medium even when it runs discovery timers,
pops notices and synchronizes a changed IPv6 configuration. -/
theorem maintenance_keeps_medium
    {TM UM TE UE B G C O U P D A : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)
    {self : iface.InterfaceOf R MB} {s' : Stack R MB}
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P D A} {changed : Bool}
    (run : Stack.poll_maintenance_now (socketUpper tcp udp) self.stack ss = ok (changed, s', after)) :
    s'.link.medium = self.stack.link.medium := by
  rw [poll_maintenance_now_eq] at run
  obtain ⟨⟨lower, _⟩, branch, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, sync, run⟩ := Library.bind_ok_inv run
  cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
  have kept := (sync6_related { self with stack := lower } ss sync
    (control := ⟨.First, .Nothing, .Nothing⟩) rfl).1
  rw [kept]
  split at branch
  · exact drain_link_up_keeps_medium branch
  · cases (Library.ok_pair_inj branch).1
    rfl

#print axioms link_pull_keeps_medium
#print axioms maintenance_keeps_medium

end StackGlue.Poll
