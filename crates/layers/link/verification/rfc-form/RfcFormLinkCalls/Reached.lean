import RfcFormLinkReading
import FictionetLayerLink

/-! # Every link that public calls lead to

`Reached` is over the translated calls of `crates/layers/link` themselves, each with any arguments, so it leaves out no state a
user can bring the link to. It is here and not with the proofs for `#rfc_acceptance` to read it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace Link
namespace Calls

/-- `memory::Arrays`'s `Memory` instance. -/
abbrev ArraysMemory :=
  memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- `Link<Arrays>`. -/
abbrev LinkOfArrays :=
  fictionet_layer_link.Link memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize)
    (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

/-- The calls of `Takes`, for the link. -/
abbrev linkOfArraysTakes :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
    ArraysMemory

/-- The calls of `Layer`, for the link. -/
abbrev linkOfArraysLayer :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal ArraysMemory

/-- `s` is reached from `Link::new` by public calls. -/
inductive Reached : LinkOfArrays → Prop
  | new {config arenas medium address sources deviceMtu s}
      (ran : Link.new ArraysMemory config arenas medium address sources deviceMtu = ok (some s)) : Reached s
  | advance {s now s'} (before : Reached s) (ran : Link.advance ArraysMemory s now = ok s') : Reached s'
  | arrive {s now frame answer s'} (before : Reached s)
      (ran : linkOfArraysTakes.arrive s now frame = ok (answer, s')) : Reached s'
  | refused {s now why s'} (before : Reached s) (ran : linkOfArraysTakes.refused s now why = ok s') : Reached s'
  | pull {s now answer s'} (before : Reached s) (ran : linkOfArraysTakes.pull s now = ok (answer, s')) : Reached s'
  | prepare {s now answer s'} (before : Reached s)
      (ran : linkOfArraysLayer.prepare s now = ok (answer, s')) : Reached s'
  | emit {s now out s' out'} (before : Reached s)
      (ran : linkOfArraysLayer.emit s now out = ok (s', out')) : Reached s'
  | unsent {s now why s'} (before : Reached s) (ran : linkOfArraysLayer.unsent s now why = ok s') : Reached s'
  | deferred {s now s'} (before : Reached s) (ran : linkOfArraysLayer.deferred s now = ok s') : Reached s'
  | unblocked {s s'} (before : Reached s) (ran : linkOfArraysLayer.unblocked s = ok s') : Reached s'
  | want {s now request s'} (before : Reached s) (ran : linkOfArraysLayer.want s now request = ok s') : Reached s'
  | want_retry {s now request answer s'} (before : Reached s)
      (ran : linkOfArraysLayer.want_retry s now request = ok (answer, s')) : Reached s'
  | header {s request answer s'} (before : Reached s)
      (ran : linkOfArraysLayer.header s request = ok (answer, s')) : Reached s'
  | wrap {s now request out s' out'} (before : Reached s)
      (ran : linkOfArraysLayer.wrap s now request out = ok (s', out')) : Reached s'
  | send_to {s request answer s'} (before : Reached s)
      (ran : Link.send_to ArraysMemory s request = ok (answer, s')) : Reached s'
  | wrap_resolved {s now request mac out s' out'} (before : Reached s)
      (ran : Link.wrap_resolved ArraysMemory s now request mac out = ok (s', out')) : Reached s'
  | learn {s address mac now insert announced merged s'} (before : Reached s)
      (ran : Link.learn ArraysMemory s address mac now insert announced = ok (merged, s')) : Reached s'
  | call {s now request answer s'} (before : Reached s)
      (ran : Link.call ArraysMemory s now request = ok (answer, s')) : Reached s'
  | address4 {s request s'} (before : Reached s) (ran : Link.address4 ArraysMemory s request = ok s') : Reached s'
  | request {s now request s'} (before : Reached s)
      (ran : discovery.Link.request ArraysMemory s now request = ok s') : Reached s'
  | set_ipv4_broadcasts {s broadcasts s'} (before : Reached s)
      (ran : Link.set_ipv4_broadcasts ArraysMemory s broadcasts = ok s') : Reached s'
  | set_hardware_addr {s address taken s'} (before : Reached s)
      (ran : Link.set_hardware_addr ArraysMemory s address = ok (taken, s')) : Reached s'
  | set_receive_limit {s limit s'} (before : Reached s)
      (ran : Link.set_receive_limit ArraysMemory s limit = ok s') : Reached s'

end Calls
end Link
