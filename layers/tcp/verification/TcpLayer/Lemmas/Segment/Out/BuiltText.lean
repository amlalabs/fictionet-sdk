import FictionetLayerTcp
import TcpSegmentRfc.EncodeOptions
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.FullHeaderLen

/-! # The text of a built segment

`build` answers a segment only when its header and text fit in the largest TCP segment of the IP
layer (RFC 9293 section 3.1), so the text, as the `usize` it is written with, is far below the
largest `usize`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false

namespace TcpLayerSegmentOut

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem built_text_room (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (run : output.Conn.build iR iM eR eM c pl = ok (some b)) :
    (UScalar.cast .Usize pl.text).val + 8 ≤ Usize.max := by
  have word : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have full : ∀ {window : U16} {header : Usize},
      output.Conn.full_header_len iR iM eR eM c pl window (UScalar.cast .Usize pl.text) =
        ok (some header) → (UScalar.cast .Usize pl.text).val ≤ 65535 := by
    intro window header sized
    match (TcpEffect.full_header_len_effect iR iM eR eM c pl _ _ _).mp sized with
    | .mk (outgoing := outgoing) (header_ok := length) .. =>
      obtain ⟨r, answer, fits⟩ := ok_of_spec (TcpSegmentRfc.header_len_spec
        c.incarnation.ends.network outgoing 0#usize (UScalar.cast .Usize pl.text))
      rw [length] at answer
      obtain rfl := Library.ok_inj answer
      have largest : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf c.incarnation.ends.network) ≤ 65535 := by
        cases c.incarnation.ends.network <;> simp [TcpProtoSpec.maxSegmentLen, TcpSegmentRfc.netOf]
      have := fits.2.2.2
      omega
  match (TcpEffect.build_effect iR iM eR eM c pl (some b)).mp run with
  | .full_some (header_ok := sized) .. => have := full sized; omega
  | .fallback_some (header_ok := sized) .. => have := full sized; omega
  | .fast (fits := fits) .. =>
    have cap : (UScalar.cast .Usize pl.text).val ≤ 65495 := by
      cases stamps : c.incarnation.agreed.stamps <;> rw [stamps] at fits
      · exact fits
      · exact Nat.le_trans fits (by decide)
    omega

end TcpLayerSegmentOut
