import Http1Engine.PublicReturns
import Http1Engine.Effect.Core.Queue

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open fictionet_proto_http1

theorem read_field (d : http1.decoder.Decoder HEAD LINES) (i : Usize) :
    Returns (http1.decoder.Decoder.field d i) := by
  simp only [http1.decoder.Decoder.field, lift, bind_ok, core.slice.Slice.get,
    core.slice.index.Usize.get]
  split
  · exact ⟨_, rfl⟩
  split <;> exact ⟨_, rfl⟩

theorem field_returns (i : Usize) :
    Returns (Http1.field aR aM cB hH kK cC s i) := by
  unfold Http1.field
  split
  · exact read_field _ _
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  have bound : i.val < s.field_rows.val.length := by rw [Array.property]; scalar_tac
  rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ (List.getElem?_eq_getElem bound),
    bind_ok]
  exact read_field _ _

end Http1EngineReturns
