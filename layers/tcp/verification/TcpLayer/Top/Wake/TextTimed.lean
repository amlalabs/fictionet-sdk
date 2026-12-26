import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Late.Rest.Kept

/-! # The text of every row has a time it waits from

A SEND of text that no timer runs for sets the mark `text_untimed` of the host, and `held_text_waits` clears it. With the
mark off, the text of every row that rests counts its wait from the host's clock at the latest (`TextTimed`). -/

open Aeneas.Std fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- While the mark is off, text that rests in a row has waited since the host's time at the latest. -/
def TextTimed (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  s.text_untimed = false → ∀ i row, SlotSome mem s i row → TcpLayerLate.TextRests row →
    TcpLayerLate.TextFrom row s.clock.val

end TcpTop
