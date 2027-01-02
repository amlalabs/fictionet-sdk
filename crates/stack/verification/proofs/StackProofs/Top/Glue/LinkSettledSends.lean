import LinkLayer.Top.RestsAt
import StackProofs.Top.Glue.PollLinkKeeps

/-! # The calls a poll makes to send keep a settled link so -/

open Aeneas Aeneas.Std Result
open LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

theorem settled_sends {start : lm.State} : LinkSends fun now => LinkSettled now start where
  want := LinkLayerArp.want_preserves LinkSettled.keeper
  send_to := LinkSettled.send_to
  wrap_resolved := LinkLayerArp.wrap_resolved_preserves LinkSettled.keeper
  advance kept ran := (LinkSettled.keeper.start kept ran).holds
  prepare := LinkLayerArp.prepare_preserves LinkSettled.keeper
  emit := LinkLayerArp.emit_preserves LinkSettled.keeper
  want_retry kept ran := LinkLayerArp.want_preserves LinkSettled.keeper kept (want_of_want_retry _ ran)
  header := LinkSettled.header
  wrap := LinkLayerArp.wrap_preserves LinkSettled.keeper
  pull kept ran := (kept.pull ran).1

theorem rests_sends : LinkSends (lm := lm) RestsAt where
  want := LinkLayerArp.want_preserves RestsAt.keeper
  send_to := RestsAt.send_to
  wrap_resolved := LinkLayerArp.wrap_resolved_preserves RestsAt.keeper
  advance rests ran := (RestsAt.keeper.start rests ran).holds
  prepare := LinkLayerArp.prepare_preserves RestsAt.keeper
  emit := LinkLayerArp.emit_preserves RestsAt.keeper
  want_retry rests ran := LinkLayerArp.want_preserves RestsAt.keeper rests (want_of_want_retry _ ran)
  header := RestsAt.header
  wrap := LinkLayerArp.wrap_preserves RestsAt.keeper
  pull := RestsAt.pull

end StackGlue.Poll
