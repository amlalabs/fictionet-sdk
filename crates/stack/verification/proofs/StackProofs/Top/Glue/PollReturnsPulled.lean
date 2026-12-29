import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNotices
import StackProofs.Top.Glue.PollReturnsNotices

/-! # Link's notices from any state inside a poll

Link may stand behind the time its history has reached, and it carries a receive limit that its
history does not know. Neither stops the loop. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls StackEffect
open StackDriven.Prepare (ipTakes)
open LinkReceiveLimit (unboundedReceive)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A pull of the Link without a limit is one of the Link with its own. -/
private theorem limited_pull {link next : p.link.State} {now : U64} {a}
    (run : linkPull (unboundedReceive link) now = ok (a, next)) :
    ∃ after, linkPull link now = ok (a, after) ∧ unboundedReceive after = next := by
  obtain ⟨same, kept⟩ := LinkReceiveLimit.pull_kept p.link.mem now run
  refine ⟨_, same link.receive_limit, ?_⟩
  have limit : next.receive_limit = core.num.Usize.MAX := (congrArg (fun r => r.2.receive_limit) kept).symm
  change { next with receive_limit := core.num.Usize.MAX } = next
  rw [← limit]

private theorem limited_drain {U : Type} {upper : Upper U} {now : U64} {free : p.link.State}
    {ip : StackDriven.IpState p.R p.MB} {u : U} {out} (run : DrainRun upper now free ip u out) :
    ∀ link, unboundedReceive link = free → ∃ last, DrainRun upper now link ip u (last, out.2) := by
  induction run with
  | stop pull =>
    rintro link rfl
    obtain ⟨_, pull, _⟩ := limited_pull pull
    exact ⟨_, .stop pull⟩
  | up pull done read handed told _ ih =>
    rintro link rfl
    obtain ⟨_, pull, same⟩ := limited_pull pull
    obtain ⟨_, rest⟩ := ih _ same
    exact ⟨_, .up pull done read handed told rest⟩
  | taken pull told _ ih =>
    rintro link rfl
    obtain ⟨_, pull, same⟩ := limited_pull pull
    obtain ⟨_, rest⟩ := ih _ same
    exact ⟨_, .taken pull told rest⟩

/-- The same loop from a Link whose first pull is the same. -/
private theorem drain_first {U : Type} {upper : Upper U} {now : U64} {link other : p.link.State}
    {ip : StackDriven.IpState p.R p.MB} {u : U} {out} (same : linkPull link now = linkPull other now)
    (run : DrainRun upper now other ip u out) : DrainRun upper now link ip u out := by
  cases run with
  | stop pull => exact .stop (same.trans pull)
  | up pull done read handed told rest => exact .up (same.trans pull) done read handed told rest
  | taken pull told rest => exact .taken (same.trans pull) told rest

/-- **The loop over Link's notices returns from any state inside a poll.** -/
theorem PublicPollAt.notices_return {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m) {U : Type}
    {upper : Upper U} {K : U → Prop} (above : UpperTold upper K) {u : U} (told : K u) :
    ∃ after u', Stack.drain_link_up p.link.mem upper before.ifaceState.stack u = ok (after, u') ∧ K u' := by
  have hands : HandsOff (fun link h => ∃ l, m.base.link.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) := by
    rw [m.base.linkRel]
    exact configuredLinkRelForMedium_hands_six_notice_mtu m.base.medium m.base.linkMtu
  have loop := fun {link : p.link.State} {ll lh il ih} (live : m.base.link.Rel₁ link ll lh) ip clock =>
    notices_taken (cfg := m.base.ipCfg) (e4 := []) (g4 := []) (g6 := []) (six := publicInitialSix) (ctor := m.base.ipStart)
      (il := il) (ih := ih) (ip := before.ifaceState.stack.ip) above hands m.base.ipMtu
      (linkNoticesLeft m.base.mtu m.base.medium before.ifaceState.stack.last_now)
      (fun rel run => configuredLink_pull_lowers (m.base.linkRel ▸ rel) run) live ip clock told
  obtain ⟨last, final, u', run, kept⟩ : ∃ last final u', DrainRun upper before.ifaceState.stack.last_now
      before.ifaceState.stack.link before.ifaceState.stack.ip u (last, final, u') ∧ K u' := by
    have free : ∃ last final u', DrainRun upper before.ifaceState.stack.last_now
        (unboundedReceive before.ifaceState.stack.link) before.ifaceState.stack.ip u (last, final, u') ∧ K u' := by
      rcases at_.lower.lower with staged | aligned
      · rcases m.base.linkClock.pull_bridge staged.link staged.targetTime with idle | same
        · exact ⟨_, _, _, .stop idle, told⟩
        · obtain ⟨last, final, u', run, kept, _⟩ := loop (m.base.linkClock.at_target staged.link) staged.ip staged.clock
          exact ⟨last, final, u', drain_first same run, kept⟩
      · obtain ⟨last, final, u', run, kept, _⟩ := loop aligned.link aligned.ip aligned.clock
        exact ⟨last, final, u', run, kept⟩
    obtain ⟨_, _, u', run, kept⟩ := free
    obtain ⟨_, run⟩ := limited_drain run _ rfl
    exact ⟨_, _, u', run, kept⟩
  have due : ∀ s : stackOn! p.link p.R p.MB, ∃ s', Stack.sync_link_due p.link.mem s = ok s' := by
    intro s; unfold Stack.sync_link_due; split <;> exact ⟨_, rfl⟩
  obtain ⟨after, dueRun⟩ := due { before.ifaceState.stack with link := last, ip := final }
  refine ⟨after, u', ?_, kept⟩
  unfold Stack.drain_link_up
  rw [(drain_link_up_loop_iff ..).mpr run, Std.bind_ok]
  simp only [uncurry_apply_pair, dueRun, Std.bind_ok]

#print axioms PublicPollAt.notices_return

end StackGlue.Poll
