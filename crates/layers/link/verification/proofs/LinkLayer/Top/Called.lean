import LinkLayer.Inv.State.Memory

/-! # The links that calls lead to

A link starts at `Link::new`. `LinkCalled config defers s` says that calls lead to `s`
from a link that `Link::new` made of `config`, with any number of places for neighbors, in any order and
each at any time; the only premise of a step is the call's own run. The calls
are those the stack makes, and `unsent`, `unblocked`, `call` and, when `defers`
holds, `deferred`: the stack never tells the link of a deferral.

`Link` has more public functions that change it (`arp`, `set_addresses`,
`timers`, ...). The stack calls none of them itself, and a link that someone
else changed with one of them is not covered. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Calls lead to `s` from `Link::new` of `config`, but for the number of neighbors it asks the memory for; `deferred` is one of them only when `defers` holds. -/
inductive LinkCalled (config : memory.Config) (defers : Prop) : lm.State → Prop
  | new {neighbours neighbours6 arenas medium address sources deviceMtu s}
      (ran : Link.new lm.mem { config with neighbours, neighbours6 } arenas medium address sources deviceMtu = ok (some s)) : LinkCalled config defers s
  | advance {s now s'} (before : LinkCalled config defers s)
      (ran : Link.advance lm.mem s now = ok s') : LinkCalled config defers s'
  | arrive {s now frame answer s'} (before : LinkCalled config defers s)
      (ran : lm.takes.arrive s now frame = ok (answer, s')) : LinkCalled config defers s'
  | refused {s now why s'} (before : LinkCalled config defers s)
      (ran : lm.takes.refused s now why = ok s') : LinkCalled config defers s'
  | pull {s now answer s'} (before : LinkCalled config defers s)
      (ran : lm.takes.pull s now = ok (answer, s')) : LinkCalled config defers s'
  | prepare {s now answer s'} (before : LinkCalled config defers s)
      (ran : lm.layer.prepare s now = ok (answer, s')) : LinkCalled config defers s'
  | emit {s now out s' out'} (before : LinkCalled config defers s)
      (ran : lm.layer.emit s now out = ok (s', out')) : LinkCalled config defers s'
  | unsent {s now why s'} (before : LinkCalled config defers s)
      (ran : lm.layer.unsent s now why = ok s') : LinkCalled config defers s'
  | deferred {s now s'} (may : defers) (before : LinkCalled config defers s)
      (ran : lm.layer.deferred s now = ok s') : LinkCalled config defers s'
  | unblocked {s s'} (before : LinkCalled config defers s)
      (ran : lm.layer.unblocked s = ok s') : LinkCalled config defers s'
  | want {s now request s'} (before : LinkCalled config defers s)
      (ran : lm.layer.want s now request = ok s') : LinkCalled config defers s'
  | want_retry {s now request answer s'} (before : LinkCalled config defers s)
      (ran : lm.layer.want_retry s now request = ok (answer, s')) : LinkCalled config defers s'
  | header {s request answer s'} (before : LinkCalled config defers s)
      (ran : lm.layer.header s request = ok (answer, s')) : LinkCalled config defers s'
  | wrap {s now request out s' out'} (before : LinkCalled config defers s)
      (ran : lm.layer.wrap s now request out = ok (s', out')) : LinkCalled config defers s'
  | send_to {s request answer s'} (before : LinkCalled config defers s)
      (ran : Link.send_to lm.mem s request = ok (answer, s')) : LinkCalled config defers s'
  | wrap_resolved {s now request mac out s' out'} (before : LinkCalled config defers s)
      (ran : Link.wrap_resolved lm.mem s now request mac out = ok (s', out')) : LinkCalled config defers s'
  | learn {s address mac now insert announced merged s'} (before : LinkCalled config defers s)
      (ran : Link.learn lm.mem s address mac now insert announced = ok (merged, s')) : LinkCalled config defers s'
  | call {s now request answer s'} (before : LinkCalled config defers s)
      (ran : Link.call lm.mem s now request = ok (answer, s')) : LinkCalled config defers s'
  | address4 {s request s'} (before : LinkCalled config defers s)
      (ran : Link.address4 lm.mem s request = ok s') : LinkCalled config defers s'
  | request {s now request s'} (before : LinkCalled config defers s)
      (ran : discovery.Link.request lm.mem s now request = ok s') : LinkCalled config defers s'
  | set_ipv4_broadcasts {s broadcasts s'} (before : LinkCalled config defers s)
      (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s') : LinkCalled config defers s'
  | set_hardware_addr {s address taken s'} (before : LinkCalled config defers s)
      (ran : Link.set_hardware_addr lm.mem s address = ok (taken, s')) : LinkCalled config defers s'
  | set_receive_limit {s limit s'} (before : LinkCalled config defers s)
      (ran : Link.set_receive_limit lm.mem s limit = ok s') : LinkCalled config defers s'

end LinkLayerTop
