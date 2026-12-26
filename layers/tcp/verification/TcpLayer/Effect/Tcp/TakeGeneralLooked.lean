import Library
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock

/-! # `Tcp::take_general_looked`, read from the general path

`take_general_looked` is the general arrival path on a host whose clock has
stepped, given the row lookup its caller made (`Lookup`): the row `find_for`
names (`Found`), that it names none (`Missing`), or no lookup yet
(`Unlooked`, when the path runs `find_for` itself). `take_general_with_mtu`
is the clock step and then the path with no lookup.

Proofs read it through these lemmas only:

* `general_unlooked`: with no lookup, on a host whose clock is already
  `now`, it is `take_general_with_mtu` (the second step changes nothing);
* `general_stepped`: `take_general_with_mtu` on any host, as the path with no
  lookup on the host with its clock stepped;
* `looked_found`, `looked_missing`: a lookup that answers what `find_for`
  answers for the segment's ports gives the path with no lookup.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakeGeneralLooked

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A bind whose continuations agree on every value its first step answers:
the only other answers stop the bind (a failure has no value to go on). -/
theorem bind_congr_of_ok {α β : Type} {x : Result α} {f g : α → Result β}
    (same : ∀ a, x = ok a → f a = g a) : Aeneas.Std.bind x f = Aeneas.Std.bind x g := by
  cases x with
  | ret r => simp only [bind_ok]; exact same r rfl
  | vis i k =>
    cases i with
    | fail e =>
      simp only [bind_vis]
      congr 1
      funext o
      exact nomatch o
  | div => simp only [bind_div]

/-- On a host whose clock is `now`, the path with no lookup is
`take_general_with_mtu`: its own step changes nothing. -/
theorem general_unlooked (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (mtu : U32) (clock : s.clock = now) :
    Tcp.take_general_looked mem s network bytes syns ce now mtu .Unlooked =
      Tcp.take_general_with_mtu mem s network bytes syns ce now mtu := by
  unfold Tcp.take_general_with_mtu
  rw [TcpLayerStepClock.step_clock_of_le mem s now
    (by rw [clock]; exact TcpLayerStepClock.callTime_le now), clock, bind_ok]
  rfl

/-- `take_general_with_mtu` is the clock step and then the path with no lookup. -/
theorem general_stepped (s : Tcp M Bf Rn Rw Ow) (now : U64) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (mtu : U32) :
    Tcp.take_general_with_mtu mem s network bytes syns ce now mtu =
      Tcp.take_general_looked mem (TcpLayerStepClock.stepped s now) network bytes syns ce
        (TcpLayerStepClock.effNow s now) mtu .Unlooked := by
  unfold Tcp.take_general_with_mtu
  rw [TcpLayerStepClock.step_clock_eq, bind_ok]
  rfl

/-- `take_general` on a host whose clock is `now` is the path with no lookup. -/
theorem take_general_eq_looked (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (clock : s.clock = now) :
    Tcp.take_general mem s network bytes syns ce now =
      Tcp.take_general_looked mem s network bytes syns ce now 0#u32 .Unlooked := by
  unfold Tcp.take_general
  exact (general_unlooked mem s now network bytes syns ce 0#u32 clock).symm

/-- A lookup that names the row `find_for` names for the segment's ports
gives the path with no lookup. -/
theorem looked_found (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) (mtu : U32) (at_ : Usize)
    (named : ∀ d, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok d) →
      Tcp.find_for mem s network d.fields.source_port d.fields.destination_port = ok (some at_)) :
    Tcp.take_general_looked mem s network bytes syns ce now mtu (.Found at_) =
      Tcp.take_general_looked mem s network bytes syns ce now mtu .Unlooked := by
  unfold Tcp.take_general_looked
  refine bind_congr_of_ok (fun received decode => ?_)
  cases received with
  | Ok d => simp only [named d decode]
  | Err e => rfl

/-- A lookup that found no row, when `find_for` names none for the
segment's ports, gives the path with no lookup. -/
theorem looked_missing (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) (mtu : U32)
    (none_named : ∀ d, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok d) →
      Tcp.find_for mem s network d.fields.source_port d.fields.destination_port = ok none) :
    Tcp.take_general_looked mem s network bytes syns ce now mtu .Missing =
      Tcp.take_general_looked mem s network bytes syns ce now mtu .Unlooked := by
  unfold Tcp.take_general_looked
  refine bind_congr_of_ok (fun received decode => ?_)
  cases received with
  | Ok d => simp only [none_named d decode]
  | Err e => rfl

end TcpLayerTakeGeneralLooked
