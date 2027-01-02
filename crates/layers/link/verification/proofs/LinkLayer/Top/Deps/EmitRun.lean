import LinkLayer.Top.Deps.Takes

/-! # What an `emit` of one frame did -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `emit` wrote one frame into `out`: the events `es` from `q`, at the link's time. -/
structure EmitRun (c : _root_.Link.Calls.Config) (s : lm.State) (now : U64) (q : _root_.Link.Calls.State)
    (out : Slice U8) (s' : lm.State) (out' : Slice U8) (es : List _root_.Link.Calls.Ev)
    (q' : _root_.Link.Calls.State) : Prop where
  run : lm.layer.emit s now out = ok (s', out')
  out_len : out'.length = out.length
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_nil : es.flatMap (_root_.Link.Calls.rfc c).below = []
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_eq : es.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)]
  time_ok : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val
  plain : ∀ e ∈ es, PlainFrame e
  inv : StateInv c s' q'
  solicit_at : SolicitAtInv s'
  clean : CleanAt c s q s.now.val → CleanAt c s' q' s.now.val

end LinkLayerTop
