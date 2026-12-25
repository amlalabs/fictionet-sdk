import FictionetLayerTcp.Groups.output_Conn_text_untimed

/-! # `Conn::text_untimed`, the one place proofs read it

Text waits with nothing in flight, and the persist timer does not run for it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The answer of `text_untimed`. -/
def textUntimed (self : conn.Conn B E) : Bool :=
  self.incarnation.send.max = self.incarnation.send.una && self.incarnation.timers.persist = seq.FAR &&
    self.send_buffer.len > 0#usize

theorem text_untimed_eq (self : conn.Conn B E) :
    output.Conn.text_untimed iR iM eR eM self = ok (textUntimed self) := rfl

end TcpEffect
