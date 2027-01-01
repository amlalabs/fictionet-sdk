import LinkLayer.Top.Driven.Counted
import StackProofs.Top.Glue.PollLinkKeeps
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # Link's notices are counted in every state a program reaches

The notices Link can still give are bounded (`NoticesLeft`) on each medium. No call of a poll
raises them once its frames came. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkDriven
open LinkLayerTop (LinkCalled)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Of a link that calls led to, when a related one has its state of Neighbor Discovery. -/
theorem link_counted {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : fictionet_layer_link.Medium}
    {s t : lm.State} {l h} {ahead : Prop} (called : LinkCalled .DEFAULT False s)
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

theorem PublicReached.link_counted {p : PublicProfile} {s : p.State} {m : PublicModel p} (reached : PublicReached p s m)
    (now : U64) : NoticesLeft now (pullsLeft now s.ifaceState.stack.link) s.ifaceState.stack.link := by
  obtain ⟨_, -, held⟩ := reached.link_log_held
  exact Poll.link_counted reached.lower.called held (LinkLayerTop.limited_nd ..).symm now

/-- The calls of an egress loop raise no count of notices. -/
theorem link_counts (n : Nat) : LinkSends fun now (link : lm.State) => NoticesLeft now n link :=
  ⟨⟨.want, .send_to, .wrap_resolved⟩, ⟨.advance, .prepare, .emit, .want_retry, .header, .wrap⟩, .pull⟩

end StackGlue.Poll
