import UdpLayer.Inv.Sim

/-! # What a step returns, and the `rfc/udp` step it is

The result shapes the step lemmas share: `Returns`, what a translated
function returns and what that is in `rfc/udp`'s terms; `HostAnswer`, a call
answered as one host step (bind, close, the bootstrap calls, receive, the
queries): the host's step, the answer standing for its result, and `Sim`
after it; `SendStep`, the event a send call is. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `f` returns `v`, and `after` holds of it: what the return is in
`rfc/udp`'s terms. -/
structure Returns {α : Type} (f : Result α) (v : α) (after : Prop) : Prop where
  /-- What the function returns. -/
  returns : f = ok v
  /-- What the return is in `rfc/udp`'s terms. -/
  after : after

/-- A call answered as `rfc/udp`'s host step from `host` on event `e`: the
host steps to result `res` and state `host'`, the answer `a` stands for `res`,
and the layer's state `s'` stands for the run `q'`, `a` handed up after
`ups`. -/
structure HostAnswer (c : Cfg) (host : Udp.Host.State) (e : Udp.Host.Event Msg)
    (res : Udp.Host.Result Msg) (host' : Udp.Host.State) (a : An) (s' : Udp X M P R AD)
    (q' : Udp.Host.Run) (ups : List Up') (n : Usize) : Prop where
  /-- The host's step on the call. -/
  step : Udp.Host.Step (Message := Msg) host e res host'
  /-- The answer stands for the host's result. -/
  answer : answerUp a (.result res)
  /-- `Sim` after the call, its answer handed up. -/
  sim : Sim mem c s' q' (ups ++ [.answer a]) n

/-- The event `ev` a send call `req` answered with `x` is, from run `q` to
`q'`: a factual `rfc/udp` event and its run step, nothing from below, the send
taken from above, the answer handed up, nothing down, and `Sim` after it. -/
structure SendStep (facts : Udp.Host.Facts) (q : Udp.Host.Run)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
    (x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)) (out : Slice U8)
    (c : Cfg) (s' : Udp X M P R AD) (ups : List Up') (n : Usize) (ev : Udp.Host.Ev Msg)
    (q' : Udp.Host.Run) : Prop where
  /-- The event is factual under `facts`. -/
  factual : ev.Factual facts q
  /-- The run steps on the event. -/
  step : Udp.Host.RunStep (Message := Msg) q ev q'
  /-- The event takes nothing from below. -/
  below : ev.below = []
  /-- The event takes the send from above. -/
  above : ev.above = [.send (sendOf req)]
  /-- The answer is the event's up. -/
  up : List.Forall₂ answerUp [(x, out)] ev.up
  /-- The event gives nothing down. -/
  down : ev.down = []
  /-- `Sim` after the call, its answer handed up. -/
  sim : Sim mem c s' q' (ups ++ [.answer (x, out)]) n

end UdpLayerSim
