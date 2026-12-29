import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.StationKept
import StackProofs.Top.Glue.PollEntryPrefixPull

/-! Neither a timer pass nor the drain of pending link reports changes
which medium the interface will use on its next frame. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

theorem drain_link_up_keeps_medium {U : Type} {upper : Upper U} {s after : stackOn! lm R MB} {u u' : U}
    (run : Stack.drain_link_up lm.mem upper s u = ok (after, u')) :
    after.link.medium = s.link.medium := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨l, i, last⟩, drain, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).1
  have history := (StackEffect.drain_link_up_loop_iff upper s.link s.ip u s.last_now (l, i, last)).1 drain
  have keeps : ∀ {start ip first out}, StackEffect.DrainRun (lm := lm) (R := R) (MB := MB)
      upper s.last_now start ip first out → out.1.medium = start.medium := by
    intro start ip first out steps
    induction steps with
    | stop read => exact (StationLater.pull read).medium
    | taken read _ _ ih | up read _ _ _ _ _ ih => exact ih.trans (StationLater.pull read).medium
  rw [StackEffect.sync_link_due_eq] at sync
  split at sync <;> (rw [← Library.ok_inj sync]; exact keeps history)

/-- Maintenance preserves the medium even when it runs discovery timers,
pops notices and synchronizes a changed IPv6 configuration. -/
theorem maintenance_keeps_medium
    {TM UM TE UE B G C O U P D A : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)
    {self : ifaceOn! lm R MB} {s' : stackOn! lm R MB}
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P D A} {changed : Bool}
    (run : Stack.poll_maintenance_now lm.mem (socketUpper tcp udp) self.stack ss = ok (changed, s', after)) :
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

end StackGlue.Poll
