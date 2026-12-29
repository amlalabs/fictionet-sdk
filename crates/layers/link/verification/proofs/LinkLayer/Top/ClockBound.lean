import LinkLayer.Effect.Entry
import LinkLayer.Effect.HeaderFrame
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Top.WantRetry

/-! # How far a call moves the link's clock

A call that is told a time leaves the clock at or before any `bound` that the time and the old clock were at or before.
A call that is told none leaves the clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop.ClockBound

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {now : U64} {bound : Nat} {out out' : Slice U8}
  {request : fictionet_interface_packets.Frame U32}

/-- Every step keeps the bound, when the time it is told is within it. -/
private theorem keeper : Keeper (lm := lm) (fun s => s.now.val ≤ bound) (told := (·.val ≤ bound)) :=
  clockKeeper (R := (·.val ≤ bound)) fun time old => advancedNow_le old time

section Told

variable (old : a.now.val ≤ bound) (time : now.val ≤ bound)
include old time

theorem advance (ran : Link.advance lm.mem a now = ok b) : b.now.val ≤ bound := keeper.advanced old ran time

theorem arrive {frame answer} (ran : lm.takes.arrive a now frame = ok (answer, b)) : b.now.val ≤ bound :=
  arrive_preserves keeper old ran time

theorem pull {answer} (ran : lm.takes.pull a now = ok (answer, b)) : b.now.val ≤ bound :=
  pull_preserves keeper old ran time

theorem prepare {answer} (ran : lm.layer.prepare a now = ok (answer, b)) : b.now.val ≤ bound :=
  prepare_preserves (keeper.sending time) old ran

theorem emit (ran : lm.layer.emit a now out = ok (b, out')) : b.now.val ≤ bound :=
  emit_preserves (keeper.sending time) old ran

theorem want (ran : lm.layer.want a now request = ok b) : b.now.val ≤ bound :=
  want_preserves (keeper.sending time) old ran

theorem want_retry {answer} (ran : lm.layer.want_retry a now request = ok (answer, b)) : b.now.val ≤ bound :=
  want old time (want_of_want_retry lm.mem ran)

theorem wrap (ran : lm.layer.wrap a now request out = ok (b, out')) : b.now.val ≤ bound :=
  wrap_preserves (keeper.sending time) old ran

theorem wrap_resolved {mac} (ran : Link.wrap_resolved lm.mem a now request mac out = ok (b, out')) : b.now.val ≤ bound :=
  wrap_resolved_preserves (keeper.sending time) old ran

end Told

theorem header {answer} (ran : lm.layer.header a request = ok (answer, b)) : b.now = a.now := by
  rw [header_frame lm.mem ran]

theorem send_to {answer} (ran : Link.send_to lm.mem a request = ok (answer, b)) : b.now = a.now :=
  header (header_of_send_to lm.mem _ _ _ _ ran).choose_spec

theorem address4 {asked} (ran : Link.address4 lm.mem a asked = ok b) : b.now = a.now := (address4_step_kept ran).clock

theorem request6 {asked} (ran : discovery.Link.request lm.mem a now asked = ok b) : b.now = a.now :=
  (request_step_kept ran).clock

end LinkLayerTop.ClockBound
