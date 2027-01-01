import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNotices
import StackProofs.Top.Glue.PollReturnsLinkCounted
import StackProofs.Top.Glue.PollReturnsNotices

/-! # Link's notices from any state inside a poll

Link may stand behind the time its history has reached, and it carries a receive limit that its
history does not know. Neither stops the loop. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls StackEffect
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- **The loop over Link's notices returns from any state inside a poll.** -/
theorem PublicPollAt.notices_return {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m) {U : Type}
    {upper : Upper U} {K : U → Prop} (above : UpperTold upper K) {u : U} (told : K u) :
    ∃ after u', Stack.drain_link_up p.link.mem p.ip.mem upper before.ifaceState.stack u = ok (after, u') ∧ K u' := by
  have hands : HandsOff (fun link h => ∃ l, m.base.link.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) := by
    rw [m.base.linkRel]
    exact configuredLinkRelForMedium_hands_six_notice_mtu m.base.medium m.base.linkMtu
  obtain ⟨_, -, held⟩ := at_.link_log_held
  have counted := link_counted
    (at_.lower.called.set_receive_limit (LinkLayerTop.set_receive_limit_eq _ _ core.num.Usize.MAX)) held rfl
    before.ifaceState.stack.last_now
  have loop := fun {link : p.link.State} {ll lh il ih} same (live : m.base.link.Rel₁ link ll lh) ip clock =>
    notices_taken (cfg := m.base.ipCfg) (e4 := []) (g4 := []) (g6 := []) (six := publicInitialSix) (ctor := m.base.ipStart)
      (il := il) (ih := ih) (ip := before.ifaceState.stack.ip) above hands m.base.ipMtu same counted live ip clock told
  obtain ⟨_, final, u', run, kept⟩ : ∃ last final u', DrainRun upper before.ifaceState.stack.last_now
      (unlimitedStack before.ifaceState.stack).link before.ifaceState.stack.ip u (last, final, u') ∧ K u' := by
    rcases at_.lower.lower with staged | aligned
    · rcases m.base.linkClock.pull_bridge staged.link staged.targetTime with idle | same
      · exact ⟨_, _, _, .stop idle, told⟩
      · obtain ⟨_, _, _, run, kept, -⟩ := loop same (m.base.linkClock.at_target staged.link) staged.ip staged.clock
        exact ⟨_, _, _, run, kept⟩
    · obtain ⟨_, _, _, run, kept, -⟩ := loop rfl aligned.link aligned.ip aligned.clock
      exact ⟨_, _, _, run, kept⟩
  obtain ⟨last, -, run⟩ := (drain_any_limit (LinkLayerTop.set_receive_limit_back _ _
    (LinkLayerTop.receive_limit_eq p.link.mem _)) run).1
  have due : ∀ s : stackOn! p.link p.ip, ∃ s', Stack.sync_link_due p.link.mem p.ip.mem s = ok s' := by
    intro s; unfold Stack.sync_link_due; split <;> exact ⟨_, rfl⟩
  obtain ⟨after, dueRun⟩ := due { before.ifaceState.stack with link := last, ip := final }
  refine ⟨after, u', ?_, kept⟩
  unfold Stack.drain_link_up
  rw [(drain_link_up_loop_iff ..).mpr run, Std.bind_ok]
  simp only [uncurry_apply_pair, dueRun, Std.bind_ok]

#print axioms PublicPollAt.notices_return

end StackGlue.Poll
