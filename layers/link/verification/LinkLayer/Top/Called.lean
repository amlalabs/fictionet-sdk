import LinkLayer.Inv.State.Memory

/-! # The links that calls lead to

A link starts at `Link::new`. `LinkCalled places s` says that calls lead to `s`
from a link made with room for `places` directed broadcasts, in any order and
each at any time; the only premise of a step is the call's own run. The calls are those the stack makes, and `unsent`, `deferred`,
`unblocked` and `call`.

`Link` has more public functions that change it (`arp`, `set_addresses`,
`timers`, ...). The stack calls none of them itself, and a link that someone
else changed with one of them is not covered. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- Calls lead from `Link::new`, with room for `places` directed broadcasts, to `s`. -/
inductive LinkCalled (places : Usize) : ArrayLink → Prop
  | new {config arenas medium address sources deviceMtu s}
      (ran : Link.new Mem config arenas medium address sources deviceMtu = ok (some s))
      (room : config.addresses = places) : LinkCalled places s
  | advance {s now s'} (before : LinkCalled places s) (ran : Link.advance Mem s now = ok s') : LinkCalled places s'
  | arrive {s now frame answer s'} (before : LinkCalled places s)
      (ran : linkTakes.arrive s now frame = ok (answer, s')) : LinkCalled places s'
  | refused {s now why s'} (before : LinkCalled places s) (ran : linkTakes.refused s now why = ok s') : LinkCalled places s'
  | pull {s now answer s'} (before : LinkCalled places s) (ran : linkTakes.pull s now = ok (answer, s')) : LinkCalled places s'
  | prepare {s now answer s'} (before : LinkCalled places s)
      (ran : linkLayer.prepare s now = ok (answer, s')) : LinkCalled places s'
  | emit {s now out s' out'} (before : LinkCalled places s)
      (ran : linkLayer.emit s now out = ok (s', out')) : LinkCalled places s'
  | unsent {s now why s'} (before : LinkCalled places s) (ran : linkLayer.unsent s now why = ok s') : LinkCalled places s'
  | deferred {s now s'} (before : LinkCalled places s) (ran : linkLayer.deferred s now = ok s') : LinkCalled places s'
  | unblocked {s s'} (before : LinkCalled places s) (ran : linkLayer.unblocked s = ok s') : LinkCalled places s'
  | want {s now request s'} (before : LinkCalled places s)
      (ran : linkLayer.want s now request = ok s') : LinkCalled places s'
  | want_retry {s now request answer s'} (before : LinkCalled places s)
      (ran : linkLayer.want_retry s now request = ok (answer, s')) : LinkCalled places s'
  | header {s request answer s'} (before : LinkCalled places s)
      (ran : linkLayer.header s request = ok (answer, s')) : LinkCalled places s'
  | wrap {s now request out s' out'} (before : LinkCalled places s)
      (ran : linkLayer.wrap s now request out = ok (s', out')) : LinkCalled places s'
  | send_to {s request answer s'} (before : LinkCalled places s)
      (ran : Link.send_to Mem s request = ok (answer, s')) : LinkCalled places s'
  | wrap_resolved {s now request mac out s' out'} (before : LinkCalled places s)
      (ran : Link.wrap_resolved Mem s now request mac out = ok (s', out')) : LinkCalled places s'
  | learn {s address mac now insert announced merged s'} (before : LinkCalled places s)
      (ran : Link.learn Mem s address mac now insert announced = ok (merged, s')) : LinkCalled places s'
  | call {s now request answer s'} (before : LinkCalled places s)
      (ran : Link.call Mem s now request = ok (answer, s')) : LinkCalled places s'
  | address4 {s request s'} (before : LinkCalled places s) (ran : Link.address4 Mem s request = ok s') : LinkCalled places s'
  | request {s now request s'} (before : LinkCalled places s)
      (ran : discovery.Link.request Mem s now request = ok s') : LinkCalled places s'
  | set_ipv4_broadcasts {s broadcasts s'} (before : LinkCalled places s)
      (ran : Link.set_ipv4_broadcasts Mem s broadcasts = ok s') : LinkCalled places s'
  | set_hardware_addr {s address taken s'} (before : LinkCalled places s)
      (ran : Link.set_hardware_addr Mem s address = ok (taken, s')) : LinkCalled places s'
  | set_receive_limit {s limit s'} (before : LinkCalled places s)
      (ran : Link.set_receive_limit Mem s limit = ok s') : LinkCalled places s'

end LinkLayerTop
