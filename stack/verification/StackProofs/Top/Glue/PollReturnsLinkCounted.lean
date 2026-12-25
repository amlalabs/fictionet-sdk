import LinkLayer.Top.Driven.Counted
import StackProofs.Top.Glue.PollLinkKeeps
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # Link's notices are counted in every state a program reaches

The notices Link can still give are bounded (`NoticesLeft`) on each medium. No call of a poll
raises them once its frames came. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkDriven
open LinkLayerTop (LinkCalled)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem link_counted {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : fictionet_layer_link.Medium}
    {s t : StackDriven.LinkState} {l h} {ahead : Prop} (called : LinkCalled 4#usize False s)
    (rel : configuredLinkLogRelForMedium cfg mtu medium ahead t l h) (nd : s.nd = t.nd) (now : U64) :
    NoticesLeft now (pullsLeft now s) s := by
  unfold configuredLinkLogRelForMedium at rel
  cases medium with
  | Ip => obtain ⟨⟨_, body⟩, -⟩ := rel; exact .of_bare called body.inv nd now
  | Ethernet =>
    dsimp only at rel
    split at rel
    · obtain ⟨⟨_, body⟩, -⟩ := rel; exact .of_ethernet called body.inv nd now
    · obtain ⟨⟨_, body⟩, -⟩ := rel; exact .of_disabled called body.inv nd now

private theorem stage_counted {R MB : Usize} {cfg : _root_.Link.Calls.Config} {mtu : U32}
    {medium : fictionet_layer_link.Medium} {s t : StackDriven.LinkState} {tick : U64} {l h} {ahead : Prop}
    (called : LinkCalled 4#usize False s)
    (stage : (configuredLinkStagedClockLaws R MB cfg mtu medium ahead).Stage t tick l h)
    (nd : s.nd = t.nd) (now : U64) :
    NoticesLeft now (pullsLeft now s) s := by
  cases medium with
  | Ip => exact link_counted (mtu := mtu) (medium := .Ip) (ahead := ahead) called ⟨stage.1.1, stage.2⟩ nd now
  | Ethernet =>
    by_cases wide : 1280 ≤ mtu.val
    · rw [configuredLinkStage_ethernet wide] at stage
      obtain ⟨⟨⟨_, body⟩, _⟩, -⟩ := stage
      exact .of_ethernet called body.at_target.inv nd now
    · rw [configuredLinkStage_disabledV6 wide] at stage
      obtain ⟨_, body⟩ := stage.1.1.at_target
      exact .of_disabled called body.inv nd now

private theorem stage_cast {E : Type} {R MB : Usize}
    {Rel Rel' : StackDriven.LinkState → List E → List PollLinkEv → Prop}
    (same : Rel = Rel') (laws : LinkStagedClockLaws R MB Rel) : (same ▸ laws).Stage = laws.Stage := by
  subst same; rfl

theorem PublicReached.link_counted {p : PublicProfile} {s : p.State} {m : PublicModel p} (reached : PublicReached p s m)
    (now : U64) : NoticesLeft now (pullsLeft now s.ifaceState.stack.link) s.ifaceState.stack.link := by
  rcases reached.lower.lower with staged | aligned
  · have stage := staged.link
    unfold PublicBase.linkClock at stage
    rw [stage_cast] at stage
    exact stage_counted reached.lower.called stage rfl now
  · have rel := aligned.link
    rw [m.base.linkRel] at rel
    exact Poll.link_counted reached.lower.called rel rfl now

/-- The calls of an egress loop raise no count of notices. -/
theorem link_counts (n : Nat) : LinkSends fun now link => NoticesLeft now n link :=
  ⟨⟨.want, .send_to, .wrap_resolved⟩, .advance, .pull, .prepare, .emit, .want_retry, .header, .wrap⟩

end StackGlue.Poll
