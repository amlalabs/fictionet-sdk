import FictionetLayerTcp.Groups.stream_Status

/-! Ending reports whether the peer closed the receive side.
`ended_eq` is the only proof that unfolds the translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem ended_eq (s : stream.Status) :
    stream.Status.Insts.Fictionet_interface_streamsOverEnding.ended s = ok s.ended := by
  unfold stream.Status.Insts.Fictionet_interface_streamsOverEnding.ended
  rfl

end TcpEffect
