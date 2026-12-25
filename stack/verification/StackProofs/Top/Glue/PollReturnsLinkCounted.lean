import LinkLayer.Top.Driven.Counted
import StackProofs.Top.Glue.PollLinkKeeps
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # Link's notices are counted in every state a program reaches

What bounds the notices Link can still give (`CacheCounted`) holds of Link's cache on each medium. No call of a poll
raises them once its frames came. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkDriven
open LinkLayerReady (LinkReady)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem link_counted {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : fictionet_layer_link.Medium}
    {s : StackDriven.LinkState} {l h} {ahead : Prop} (rel : configuredLinkLogRelForMedium cfg mtu medium ahead s l h)
    (ready : LinkReady s) : CacheCounted s := by
  unfold configuredLinkLogRelForMedium at rel
  cases medium with
  | Ip => obtain ⟨⟨_, body⟩, -⟩ := rel; exact .of_bare ready body.inv
  | Ethernet =>
    dsimp only at rel
    split at rel
    · obtain ⟨⟨_, body⟩, -⟩ := rel; exact .of_inv body.inv
    · obtain ⟨⟨_, body⟩, -⟩ := rel; exact .of_disabled body.inv

private theorem stage_counted {R MB : Usize} {cfg : _root_.Link.Calls.Config} {mtu : U32}
    {medium : fictionet_layer_link.Medium} {s : StackDriven.LinkState} {t : U64} {l h} {ahead : Prop}
    (stage : (configuredLinkStagedClockLaws R MB cfg mtu medium ahead).Stage s t l h) (ready : LinkReady s) :
    CacheCounted s := by
  cases medium with
  | Ip => exact link_counted (mtu := mtu) (medium := .Ip) (ahead := ahead) ⟨stage.1.1, stage.2⟩ ready
  | Ethernet =>
    by_cases wide : 1280 ≤ mtu.val
    · rw [configuredLinkStage_ethernet wide] at stage
      obtain ⟨⟨⟨_, body⟩, _⟩, -⟩ := stage
      exact (CacheCounted.of_inv body.at_target.inv).same_nd ready rfl
    · rw [configuredLinkStage_disabledV6 wide] at stage
      obtain ⟨_, body⟩ := stage.1.1.at_target
      exact (CacheCounted.of_disabled body.inv).same_nd ready rfl

private theorem stage_cast {E : Type} {R MB : Usize} {Rel Rel' : StackDriven.LinkState → List E → List PollLinkEv → Prop}
    (same : Rel = Rel') (laws : LinkStagedClockLaws R MB Rel) : (same ▸ laws).Stage = laws.Stage := by
  subst same; rfl

theorem PublicReached.link_counted {p : PublicProfile} {s : p.State} {m : PublicModel p} (reached : PublicReached p s m) :
    CacheCounted s.ifaceState.stack.link := by
  have ready : LinkReady s.ifaceState.stack.link := reached.lower.called.ready.1
  suffices CacheCounted (unlimitedStack s.ifaceState.stack).link from this.same_nd ready rfl
  have ready : LinkReady (unlimitedStack s.ifaceState.stack).link := ready.unread rfl
  rcases reached.lower.lower with staged | aligned
  · have stage := staged.link
    unfold PublicBase.linkClock at stage
    rw [stage_cast] at stage
    exact stage_counted stage ready
  · have rel := aligned.link
    rw [m.base.linkRel] at rel
    exact Poll.link_counted rel ready

/-- The calls of an egress loop raise no count of notices. -/
theorem link_counts (n : Nat) : LinkSends fun now link => Counted now n link :=
  ⟨.advance, .pull, .prepare, .emit, .want, .want_retry, .header, .wrap, .send_to, .wrap_resolved⟩

end StackGlue.Poll
