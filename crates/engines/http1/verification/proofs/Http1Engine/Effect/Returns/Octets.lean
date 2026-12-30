import Http1Engine.PublicReturns
import Http1Engine.Effect.Fields.Tail

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open fictionet_core.byte_stream.octets
open fictionet_proto_http1

theorem bytes_returns (read : ∀ b, Returns (aR.as_ref b)) (o : Octets B) :
    Returns (Octets.bytes aR o) := by
  cases o with
  | Range piece =>
    obtain ⟨_, view⟩ := read piece.bytes
    simp only [Octets.bytes, fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref,
      view, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
  | Short short =>
    simp only [Octets.bytes, Short.bytes, lift, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get]
    split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

theorem decoder_octets (d : http1.decoder.Decoder HEAD LINES) (v : Slice U8) :
    Returns (http1.decoder.Decoder.octets d v) := by
  simp only [http1.decoder.Decoder.octets, lift, bind_ok]
  split
  · simp only [http1.class.part, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
  · exact ⟨_, Http1EngineLengthBody.tail_eq v d.origin⟩

theorem octets_returns (read : ∀ b, Returns (aR.as_ref b)) :
    Returns (Http1.octets aR aM cB hH kK cC s) := by
  unfold Http1.octets
  split
  · simp only [lift, bind_ok]
    exact decoder_octets _ _
  · rename_i held _
    obtain ⟨_, bytes⟩ := bytes_returns aR read held.bytes
    simp only [bytes, Http1EngineLengthBody.tail_eq, bind_ok]
    exact decoder_octets _ _

end Http1EngineReturns
