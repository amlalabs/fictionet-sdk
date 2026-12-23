import LinkLayer.Inv.State.Memory

/-! # The links that calls lead to

A link starts at `Link::new`. `LinkCalled s` says that calls lead from there to
`s`, in any order and each at any time; the only premise of a step is the
call's own run. The calls are those the stack makes, and `unsent`, `deferred`,
`unblocked` and `call`.

`Link` has more public functions that change it (`arp`, `set_addresses`,
`timers`, ...). The stack calls none of them itself, and a link that someone
else changed with one of them is not covered. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- Calls lead from `Link::new` to `s`. -/
inductive LinkCalled : ArrayLink → Prop
  | new {config arenas medium address sources deviceMtu s}
      (ran : Link.new Mem config arenas medium address sources deviceMtu = ok (some s)) : LinkCalled s
  | advance {s now s'} (before : LinkCalled s) (ran : Link.advance Mem s now = ok s') : LinkCalled s'
  | arrive {s now frame answer s'} (before : LinkCalled s)
      (ran : linkTakes.arrive s now frame = ok (answer, s')) : LinkCalled s'
  | refused {s now why s'} (before : LinkCalled s) (ran : linkTakes.refused s now why = ok s') : LinkCalled s'
  | pull {s now answer s'} (before : LinkCalled s) (ran : linkTakes.pull s now = ok (answer, s')) : LinkCalled s'
  | prepare {s now answer s'} (before : LinkCalled s)
      (ran : linkLayer.prepare s now = ok (answer, s')) : LinkCalled s'
  | emit {s now out s' out'} (before : LinkCalled s)
      (ran : linkLayer.emit s now out = ok (s', out')) : LinkCalled s'
  | unsent {s now why s'} (before : LinkCalled s) (ran : linkLayer.unsent s now why = ok s') : LinkCalled s'
  | deferred {s now s'} (before : LinkCalled s) (ran : linkLayer.deferred s now = ok s') : LinkCalled s'
  | unblocked {s s'} (before : LinkCalled s) (ran : linkLayer.unblocked s = ok s') : LinkCalled s'
  | want {s now request s'} (before : LinkCalled s)
      (ran : linkLayer.want s now request = ok s') : LinkCalled s'
  | want_retry {s now request answer s'} (before : LinkCalled s)
      (ran : linkLayer.want_retry s now request = ok (answer, s')) : LinkCalled s'
  | header {s request answer s'} (before : LinkCalled s)
      (ran : linkLayer.header s request = ok (answer, s')) : LinkCalled s'
  | wrap {s now request out s' out'} (before : LinkCalled s)
      (ran : linkLayer.wrap s now request out = ok (s', out')) : LinkCalled s'
  | send_to {s request answer s'} (before : LinkCalled s)
      (ran : Link.send_to Mem s request = ok (answer, s')) : LinkCalled s'
  | wrap_resolved {s now request mac out s' out'} (before : LinkCalled s)
      (ran : Link.wrap_resolved Mem s now request mac out = ok (s', out')) : LinkCalled s'
  | learn {s address mac now insert announced merged s'} (before : LinkCalled s)
      (ran : Link.learn Mem s address mac now insert announced = ok (merged, s')) : LinkCalled s'
  | call {s now request answer s'} (before : LinkCalled s)
      (ran : Link.call Mem s now request = ok (answer, s')) : LinkCalled s'
  | address4 {s request s'} (before : LinkCalled s) (ran : Link.address4 Mem s request = ok s') : LinkCalled s'
  | request {s now request s'} (before : LinkCalled s)
      (ran : discovery.Link.request Mem s now request = ok s') : LinkCalled s'
  | set_ipv4_broadcasts {s broadcasts s'} (before : LinkCalled s)
      (ran : Link.set_ipv4_broadcasts Mem s broadcasts = ok s') : LinkCalled s'
  | set_hardware_addr {s address taken s'} (before : LinkCalled s)
      (ran : Link.set_hardware_addr Mem s address = ok (taken, s')) : LinkCalled s'
  | set_receive_limit {s limit s'} (before : LinkCalled s)
      (ran : Link.set_receive_limit Mem s limit = ok s') : LinkCalled s'

end LinkLayerTop
