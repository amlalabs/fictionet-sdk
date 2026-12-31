import StackProofs.Acceptance.PublicProfile

/-! # Buffers that no TCP socket can have -/

open Aeneas.Std fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- A window of these buffers could not be told from an old one. -/
def TcpMisfit (buffers : sockets.layout.TcpBuffers) : Prop :=
  Usize.max / 2 < buffers.receive_bytes.val ∨ Usize.max / 2 < buffers.send_bytes.val

end StackAccept
