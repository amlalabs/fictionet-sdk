import LinkLayer.Effect.Discovery.Resolving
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

variable {a b : ArrayLink} {now : U64} {bound : Nat} {out out' : Slice U8}
  {request : fictionet_interface_packets.Frame U32}

/-- Every step keeps the bound, when the time it is told is within it. -/
private theorem keeper : Keeper (fun s => s.now.val ≤ bound) (told := (·.val ≤ bound)) :=
  clockKeeper (R := (·.val ≤ bound)) fun time old => advancedNow_le old time

section Told

variable (old : a.now.val ≤ bound) (time : now.val ≤ bound)
include old time

theorem advance (ran : Link.advance Mem a now = ok b) : b.now.val ≤ bound := keeper.advanced old ran time

theorem arrive {frame answer} (ran : linkTakes.arrive a now frame = ok (answer, b)) : b.now.val ≤ bound :=
  arrive_preserves keeper old ran time

theorem pull {answer} (ran : linkTakes.pull a now = ok (answer, b)) : b.now.val ≤ bound :=
  pull_preserves keeper old ran time

theorem prepare {answer} (ran : linkLayer.prepare a now = ok (answer, b)) : b.now.val ≤ bound :=
  prepare_preserves (keeper.sending time) old ran

theorem emit (ran : linkLayer.emit a now out = ok (b, out')) : b.now.val ≤ bound :=
  emit_preserves (keeper.sending time) old ran

theorem want (ran : linkLayer.want a now request = ok b) : b.now.val ≤ bound :=
  want_preserves (keeper.sending time) old ran

theorem want_retry {answer} (ran : linkLayer.want_retry a now request = ok (answer, b)) : b.now.val ≤ bound :=
  want old time (want_of_want_retry Mem ran)

theorem wrap (ran : linkLayer.wrap a now request out = ok (b, out')) : b.now.val ≤ bound :=
  wrap_preserves (keeper.sending time) old ran

theorem wrap_resolved {mac} (ran : Link.wrap_resolved Mem a now request mac out = ok (b, out')) : b.now.val ≤ bound :=
  wrap_resolved_preserves (keeper.sending time) old ran

end Told

theorem header {answer} (ran : linkLayer.header a request = ok (answer, b)) : b.now = a.now := by
  rw [header_frame Mem ran]

theorem send_to {answer} (ran : Link.send_to Mem a request = ok (answer, b)) : b.now = a.now :=
  header (header_of_send_to Mem _ _ _ _ ran).choose_spec

theorem resolving_v6 {hop} (ran : linkLayer.resolving_v6 a request = ok (hop, b)) : b.now = a.now := by
  obtain ⟨_, read, _⟩ := resolving_v6_read a request
  rw [(Library.ok_pair_inj (read.symm.trans ran)).2]

theorem address4 {asked} (ran : Link.address4 Mem a asked = ok b) : b.now = a.now := (address4_step_kept ran).clock

theorem request6 {asked} (ran : discovery.Link.request Mem a now asked = ok b) : b.now = a.now :=
  (request_step_kept ran).clock

#print axioms arrive
#print axioms pull
#print axioms prepare
#print axioms emit
#print axioms want_retry
#print axioms wrap
#print axioms wrap_resolved
#print axioms send_to
#print axioms resolving_v6
#print axioms address4
#print axioms request6

end LinkLayerTop.ClockBound
