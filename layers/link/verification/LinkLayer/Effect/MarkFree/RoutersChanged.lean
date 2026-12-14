import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.MarkFree.QueueUp

/-! # `discovery.Link.routers_changed` reads no deferral mark

See `MarkFree/Base.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

/-- Router changes preserve the deferral mark, including when they queue
new parameters for the upper layer. -/
theorem routers_changed_mark {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU)
    (d : When) (count : U64) :
    discovery.Link.routers_changed mem (withMark d self) count =
      (discovery.Link.routers_changed mem (withMark .Never self) count >>= fun r => ok (withMark d r)) := by
  cases self
  mark_free [discovery.Link.routers_changed, discovery.Link.owe_parameters,
    discovery.Link.parameters, Link.owe_up, queueUp_mark]

end LinkMarkFree
