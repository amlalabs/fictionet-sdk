import StackProofs.Top.Glue.PollPublicPollJoinGroups
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollNativeUnifiedIpTimeoutSet
import StackProofs.Top.Glue.StaysInsideGrown

/-! # The call that sets the reassembly timeout

It is one event of IP's log and one native call. IP hears the
call from above and, when it refuses the timeout, answers `refused`; both are the stack's own
setting, which the transports never see. Link, the transports and what passed between the layers
stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The host's IP state with the reassembly timeout `ms` stored. -/
def withTimeout {im : _root_.Ip.Calls.IpMemory} (s : StackDriven.IpState im) (ms : U64) : StackDriven.IpState im :=
  { s with host := { s.host with config := { s.host.config with reassembly_timeout_ms := ms } } }

theorem PublicLowerReached.timeout_set {before : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p before m)
    {out : stackOn! p.link p.ip} {timeout : core.time.Duration} {answer : Bool}
    (run : Stack.set_reassembly_timeout p.link.mem p.ip.mem before.stack timeout = ok (answer, out)) :
    ∃ owed, IpCallsRan [⟨.setReassembly (StackEffect.millis timeout) answer, before.stack.last_now, before.stack.ip,
        out.ip⟩] m.owed.ip owed.ip ∧
      PublicLowerReached p { before with stack := out }
        (m.lowerWent m.applied m.linkTarget [] [] [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
          (timeoutCalls (StackEffect.millis timeout) answer) owed) := by
  have next := ipNativeUnifiedRel_timeout (before := before.stack) at_.lower.ip run
  refine ⟨⟨out.ip⟩, by rw [at_.owed.layer]; exact .one (.setReassembly run), ?_⟩
  have shape : ∃ t : U64, out = { before.stack with ip := withTimeout before.stack.ip t } := by
    rcases StackEffect.set_reassembly_timeout_cases run with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨before.stack.ip.host.config.reassembly_timeout_ms, rfl⟩
  obtain ⟨t, rfl⟩ := shape
  refine { at_ with
    lower := ?_, ready := ⟨at_.ready.linkDue, at_.ready.linkClock, at_.ready.ipClock⟩
    sources := at_.sources.of_cache_eq rfl rfl, installed := ?_, owed := ⟨rfl⟩, held := at_.held.same_link rfl
    arp := at_.arp.frame rfl (List.append_nil _) rfl }
  · simp only [PublicModel.lowerWent, List.append_nil]
    rcases at_.lower with staged | aligned
    · exact .inl ⟨staged.link, staged.targetTime, next, staged.clock⟩
    · exact .inr ⟨aligned.link, next, aligned.clock⟩
  · have installed := at_.installed
    unfold InstalledRoutesFrom at installed ⊢
    simp only [PublicModel.lowerWent] at installed ⊢
    exact installed

/-- The call and IP's answer to it are lessons: no transport sees them, and Link is not called. -/
theorem timeoutCalls_alone (ms : U64) (answer : Bool) : LowerAlone [] (timeoutCalls ms answer) := by
  cases answer <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The call shows one setting of IP, the call from above, and IP's refusal when it refuses. -/
theorem PublicReached.timeout_set {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {out : stackOn! p.link p.ip} {timeout : core.time.Duration} {answer : Bool}
    (run : Stack.set_reassembly_timeout p.link.mem p.ip.mem before.ifaceState.stack timeout = ok (answer, out))
    {made : PublicCall p before (before.withStack out)} (device : made.DeviceCalls [])
    (one : made.IpSteps
      [⟨.own, [stackCall (.setReassembly (StackEffect.millis timeout) answer) before.ifaceState.stack out]⟩]) :
    made.Valid p m (m.lowerWent m.applied m.linkTarget [] [] [.evolved (.setting (.timeout (StackEffect.millis
      timeout) answer))]
          (timeoutCalls (StackEffect.millis timeout) answer) ⟨out.ip⟩)
        (lowerSeen p [] [] [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
          (timeoutCalls (StackEffect.millis timeout) answer)) ∧
      PublicReached p (before.withStack out)
        (m.lowerWent m.applied m.linkTarget [] [] [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
          (timeoutCalls (StackEffect.millis timeout) answer) ⟨out.ip⟩) := by
  obtain ⟨⟨layer⟩, calls, lower⟩ := reached.lower.timeout_set run
  obtain rfl : layer = out.ip := lower.owed.layer
  have alone := timeoutCalls_alone (StackEffect.millis timeout) answer
  have seen := m.lowerWent_follows m.applied m.linkTarget [] []
    [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
    (timeoutCalls (StackEffect.millis timeout) answer) (owed := ⟨out.ip⟩)
  have shown : PublicObservation.device (lowerSeen p [] []
      [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
      (timeoutCalls (StackEffect.millis timeout) answer)) = [] := by
    simp [lowerSeen, PublicObservation.device, List.filterMap_map]
  exact ⟨{
    follows := seen
    device := by rw [shown]; exact device
    ipSteps := ⟨[⟨⟨.own, [_]⟩, m, m⟩], one,
      .own seen (.same (List.append_nil _)) calls rfl (alone.unasked rfl) rfl List.prefix_rfl
        (by simp [lowerSeen, PublicObservation.links, List.filterMap_map]) (.more rfl rfl)⟩
    frames := by simp [lowerSeen, PublicObservation.links, PublicObservation.deviceLinkFrames, linkDeviceFrames,
      List.filterMap_map]
    bypass := fun _ here => by simp [lowerSeen] at here
    read := by simp [lowerSeen, PublicObservation.framesRead, List.filterMap_map]
    overLimit := by simp [lowerSeen, PublicObservation.framesOverLimit, List.filterMap_map] },
    reached.of_link_log_append rfl rfl (by simp [PublicModel.lowerWent]) lower reached.tcp
      { reached.udp with }
      (reached.crossed.lowerWent (StaysInside.quiet · (List.forall_mem_singleton.mpr rfl)) alone lower)
      reached.synced⟩

#print axioms PublicLowerReached.timeout_set
#print axioms timeoutCalls_alone
#print axioms PublicReached.timeout_set

end StackGlue.Poll
