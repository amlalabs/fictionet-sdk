import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollPublicStackStep
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixLower
import StackProofs.Top.Glue.PollPublicMaintenanceFields
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps
import StackProofs.Top.Glue.PollNetTraceReachedClocked

/-! # The clock step of a public poll

The step writes the clocks alone, so the model stays as it is. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A step that shows nothing: what holds after it holds at the model before it. -/
theorem PublicPollRan.of_same_model {before after : p.State} {m : PublicModel p} {extra : PublicModel p → Prop}
    {T : PollClock} (dev : after.dev = before.dev)
    (limit : after.ifaceState.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit)
    (changed : after.ifaceState.changed = before.ifaceState.changed)
    (addressing : after.ifaceState.cx.asked = before.ifaceState.cx.asked)
    (at_ : PublicPollAt p after m) (holds : extra m) (time : after.ifaceState.stack.last_now = T.now := by rfl)
    (kept : SocketsKept before.sockets after.sockets := by exact ⟨⟨id, id, id⟩, rfl, rfl⟩)
    (stood : PublicTcpStood m before.sockets.tcp.host after.sockets.tcp.host [] := by exact .same rfl)
    (micros : after.sockets.tcp.host.micros = T.micros := by rfl) :
    PublicPollRan p before after m (PublicNoDevice before after) extra T :=
  ⟨m, [], .refl m, ⟨rfl, dev⟩, rfl, by simp, by simp [PublicObservation.framesRead],
    by simp [PublicObservation.framesOverLimit], limit, .of_none changed addressing kept stood, .same time rfl rfl rfl micros, at_, holds⟩

/-- The clock step does not read the receive limit. -/
theorem MaintenanceClock.unlimited {im : IpMemory} {before timed : ifaceOn! lm im} {timestamp : fictionet_core.Time}
    (clock : MaintenanceClock before timestamp timed) :
    MaintenanceClock { before with stack := unlimitedStack before.stack } timestamp
      { timed with stack := unlimitedStack timed.stack } := by
  cases clock with
  | same eq => exact .same eq
  | clamped moved clamp => exact .clamped (before := { before with stack := unlimitedStack before.stack }) moved clamp

theorem public_clock_law (p : PublicProfile) : PublicClockLaw p := by
  intro before timestamp eff timed advance m at_
  have stack := iface_advance_time_stack advance
  obtain ⟨ready, _, _⟩ := advance_time_keeps_ready advance at_.lower.ready
  obtain ⟨_, _, maxTime, timeRead⟩ :=
    (maintenanceClock_iff.mp ⟨_, advance⟩).times at_.lower.maxTime at_.lower.timeRead
  have cx : timed.cx = before.ifaceState.cx := by
    cases maintenanceClock_iff.mp ⟨_, advance⟩ <;> rfl
  have changed : timed.changed = before.ifaceState.changed := by
    cases maintenanceClock_iff.mp ⟨_, advance⟩ <;> rfl
  have lower : PublicLowerReached p timed m := by
    refine { at_.lower with
      ready, maxTime, timeRead, lower := ?_, sources := ?_, anyIpCopied := ?_, sizesCopied := ?_, owed := ?_, medium := ?_,
      bare := ?_, marked := ?_
      deviceMtu := ?_, installed := ?_, called := StackStep.keeps_linkCalled (.untouched (by rw [stack])) at_.lower.called
      held := at_.lower.held.same_link (by rw [stack]) (by rw [stack]) (by rw [stack]) (by rw [cx]) changed (by rw [stack])
      arp := at_.lower.arp.frame rfl rfl (by rw [stack]) }
    · obtain ⟨_, advanced⟩ := maintenanceClock_iff.mpr (maintenanceClock_iff.mp ⟨_, advance⟩).unlimited
      exact ColdWildcardLowerAt.advance_time
        (before := { before.ifaceState with stack := unlimitedStack before.ifaceState.stack })
        at_.lower.lower at_.lower.ready.any_limit advanced
    · rw [stack]; exact ⟨at_.lower.sources.1, at_.lower.sources.2, at_.lower.sources.3, at_.lower.sources.4⟩
    · rw [stack]; exact at_.lower.anyIpCopied
    · rw [stack]; exact at_.lower.sizesCopied
    · rw [stack]; exact at_.lower.medium
    · rw [stack]; exact at_.lower.bare
    · rw [stack]; exact at_.lower.marked
    · rw [cx]; exact at_.lower.deviceMtu
    · exact at_.lower.installed.of_same (by rw [stack]; exact .refl _)
    · rw [stack]; exact at_.lower.owed
  exact .of_same_model rfl (by change timed.stack.link.receive_limit = _; rw [stack]) changed (by rw [cx])
    (PublicReached.clocked (state := before.withIface timed) (at_.of_same_link rfl rfl rfl lower at_.tcp at_.udp at_.crossed at_.synced)
      timed.stack.last_now timed.clockMicros) .same (stood := .clocked _)

#print axioms public_clock_law

end StackGlue.Poll
