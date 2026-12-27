import StackProofs.Top.Glue.PollNetTraceCrossing

/-! # The protocol numbers of the two transports

TCP's is 6 and UDP's is 17. The layers' Tops do not say so; the two constants are opened here and
nowhere else in the acceptance proofs. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll

theorem tcp_protocol_number : fictionet_layer_tcp.PROTOCOL = 6#u8 := by unfold fictionet_layer_tcp.PROTOCOL; rfl

theorem udp_protocol_number : fictionet_layer_udp.PROTOCOL = 17#u8 := by unfold fictionet_layer_udp.PROTOCOL; rfl

end StackGlue.Poll
