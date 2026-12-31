import Library
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock

/-! # `Tcp::take_general_looked`, read from the general path

`take_general_looked` is the general arrival path on a host whose clock has
stepped, given the row lookup its caller made (`Lookup`): the row `find_for`
names (`Found`), that it names none (`Missing`), or no lookup yet
(`Unlooked`, when the path runs `find_for` itself). `takeGeneral` is the
clock step and then the path with no lookup: what `Tcp::take` does for a
segment that it does not take on a header prediction.

* `general_unlooked`: with no lookup, on a host whose clock is already
  `now`, the path is `takeGeneral` (the second step changes nothing);
* `general_stepped`: `takeGeneral` on any host, as the path with no lookup on
  the host with its clock stepped;
* `looked_found`, `looked_missing`: a lookup that answers what `find_for`
  answers for the segment's ports gives the path with no lookup.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The general arrival path from a call's time: the clock step, and then the
path with no row looked up yet. -/
def takeGeneral {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (now : U64) (mtu : U32) : Result (Arrived × Tcp M Bf Rn Rw Ow) := do
  let (eff, stepped) ← Tcp.step_clock mem s now
  Tcp.take_general_looked mem stepped network bytes syns traffic eff mtu .Unlooked

end TcpEffect

namespace TcpLayerTakeGeneralLooked

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- On a host whose clock is `now`, the path with no lookup is
`takeGeneral`: its own step changes nothing. -/
theorem general_unlooked (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    {mtu : U32} (clock : s.clock = now) :
    Tcp.take_general_looked mem s network bytes syns traffic now mtu .Unlooked =
      TcpEffect.takeGeneral mem s network bytes syns traffic now mtu := by
  unfold TcpEffect.takeGeneral
  rw [TcpLayerStepClock.step_clock_of_le mem s now
    (by rw [clock]; exact TcpLayerStepClock.callTime_le now), clock, bind_ok]
  rfl

/-- `takeGeneral` is the clock step and then the path with no lookup. -/
theorem general_stepped (s : Tcp M Bf Rn Rw Ow) (now : U64) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (mtu : U32) :
    TcpEffect.takeGeneral mem s network bytes syns traffic now mtu =
      Tcp.take_general_looked mem (TcpLayerStepClock.stepped s now) network bytes syns traffic
        (TcpLayerStepClock.effNow s now) mtu .Unlooked := by
  unfold TcpEffect.takeGeneral
  rw [TcpLayerStepClock.step_clock_eq, bind_ok]
  rfl

/-- A lookup that names the row `find_for` names for the segment's ports
gives the path with no lookup. -/
theorem looked_found (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64) (mtu : U32) (at_ : Usize)
    (named : ∀ d, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok d) →
      Tcp.find_for mem s network d.fields.source_port d.fields.destination_port = ok (some at_)) :
    Tcp.take_general_looked mem s network bytes syns traffic now mtu (.Found at_) =
      Tcp.take_general_looked mem s network bytes syns traffic now mtu .Unlooked := by
  unfold Tcp.take_general_looked
  refine Library.bind_congr_of_ok (fun received decode => ?_)
  cases received with
  | Ok d => simp only [named d decode]
  | Err e => rfl

/-- A lookup that found no row, when `find_for` names none for the
segment's ports, gives the path with no lookup. -/
theorem looked_missing (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64) (mtu : U32)
    (none_named : ∀ d, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok d) →
      Tcp.find_for mem s network d.fields.source_port d.fields.destination_port = ok none) :
    Tcp.take_general_looked mem s network bytes syns traffic now mtu .Missing =
      Tcp.take_general_looked mem s network bytes syns traffic now mtu .Unlooked := by
  unfold Tcp.take_general_looked
  refine Library.bind_congr_of_ok (fun received decode => ?_)
  cases received with
  | Ok d => simp only [none_named d decode]
  | Err e => rfl

end TcpLayerTakeGeneralLooked
