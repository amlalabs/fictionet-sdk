import FictionetLayerTcp.Groups.stream_Status

/-! Ending reports the octets still held by the send ring.
`queued_eq` is the only proof that unfolds the translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem queued_eq (s : stream.Status) :
    stream.Status.Insts.Fictionet_interface_streamsOverEnding.queued s = ok s.queued := by
  unfold stream.Status.Insts.Fictionet_interface_streamsOverEnding.queued
  rfl

end TcpEffect
