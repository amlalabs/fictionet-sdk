import FictionetLayerTcp

/-! # `Conn::paws_rejects`, the one place proofs read it

`paws_rejects` runs the PAWS check (`paws_rejects_fields`) on a segment's
header flags and Timestamps option. `paws_rejects_eq` states it and is the
only proof that unfolds `arrive.Conn.paws_rejects`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The effect lemma of `Conn::paws_rejects`: `paws_rejects_fields` on the
segment's flags and Timestamps option. -/
theorem paws_rejects_eq (row : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.paws_rejects iR iM eR eM row seg =
      arrive.Conn.paws_rejects_fields iR iM eR eM row seg.flags seg.stamps := by
  unfold arrive.Conn.paws_rejects
  rfl

end TcpEffect
