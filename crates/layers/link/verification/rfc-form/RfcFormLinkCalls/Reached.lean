import RfcFormLinkCalls.Memory

/-! # Every link that public calls lead to

`Reached` is over the translated calls of `crates/layers/link` themselves, each with any arguments, so it leaves out no state a
user can bring the link to. It is here and not with the proofs for `#rfc_acceptance` to read it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace Link
namespace Calls

/-- `s` is reached from `Link::new` by public calls. -/
inductive Reached {m : LinkMemory} : m.State → Prop
  | new {config arenas medium address sources deviceMtu s}
      (ran : Link.new m.mem config arenas medium address sources deviceMtu = ok (some s)) : Reached s
  | advance {s now s'} (before : Reached s) (ran : Link.advance m.mem s now = ok s') : Reached s'
  | arrive {s now frame answer s'} (before : Reached s)
      (ran : m.takes.arrive s now frame = ok (answer, s')) : Reached s'
  | refused {s now why s'} (before : Reached s) (ran : m.takes.refused s now why = ok s') : Reached s'
  | pull {s now answer s'} (before : Reached s) (ran : m.takes.pull s now = ok (answer, s')) : Reached s'
  | prepare {s now answer s'} (before : Reached s)
      (ran : m.layer.prepare s now = ok (answer, s')) : Reached s'
  | emit {s now out s' out'} (before : Reached s)
      (ran : m.layer.emit s now out = ok (s', out')) : Reached s'
  | unsent {s now why s'} (before : Reached s) (ran : m.layer.unsent s now why = ok s') : Reached s'
  | deferred {s now s'} (before : Reached s) (ran : m.layer.deferred s now = ok s') : Reached s'
  | unblocked {s s'} (before : Reached s) (ran : m.layer.unblocked s = ok s') : Reached s'
  | want {s now request s'} (before : Reached s) (ran : m.layer.want s now request = ok s') : Reached s'
  | want_retry {s now request answer s'} (before : Reached s)
      (ran : m.layer.want_retry s now request = ok (answer, s')) : Reached s'
  | header {s request answer s'} (before : Reached s)
      (ran : m.layer.header s request = ok (answer, s')) : Reached s'
  | wrap {s now request out s' out'} (before : Reached s)
      (ran : m.layer.wrap s now request out = ok (s', out')) : Reached s'
  | send_to {s request answer s'} (before : Reached s)
      (ran : Link.send_to m.mem s request = ok (answer, s')) : Reached s'
  | wrap_resolved {s now request mac out s' out'} (before : Reached s)
      (ran : Link.wrap_resolved m.mem s now request mac out = ok (s', out')) : Reached s'
  | learn {s address mac now insert announced merged s'} (before : Reached s)
      (ran : Link.learn m.mem s address mac now insert announced = ok (merged, s')) : Reached s'
  | call {s now request answer s'} (before : Reached s)
      (ran : Link.call m.mem s now request = ok (answer, s')) : Reached s'
  | address4 {s request s'} (before : Reached s) (ran : Link.address4 m.mem s request = ok s') : Reached s'
  | request {s now request s'} (before : Reached s)
      (ran : discovery.Link.request m.mem s now request = ok s') : Reached s'
  | set_ipv4_broadcasts {s broadcasts s'} (before : Reached s)
      (ran : Link.set_ipv4_broadcasts m.mem s broadcasts = ok s') : Reached s'
  | set_hardware_addr {s address taken s'} (before : Reached s)
      (ran : Link.set_hardware_addr m.mem s address = ok (taken, s')) : Reached s'
  | set_receive_limit {s limit s'} (before : Reached s)
      (ran : Link.set_receive_limit m.mem s limit = ok s') : Reached s'

end Calls
end Link
