import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Underway
import Http1Engine.Effect.Returns.Octets
import Http1Engine.Effect.Returns.DecoderTotal

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts Http1EngineLengthBody
open fictionet_proto_http1 http1.decoder
open fictionet_core.byte_stream.octets

variable {s} {did : Bool}

theorem Underway.decoder (path : Underway aR aM cB hH kK cC s did) :
    DecoderPath s.decoder := path.safe.right.left.right.right.right.left

theorem Underway.end_returns (path : Underway aR aM cB hH kK cC s did) :
    Returns s.decoder.end := reached_end path.decoder

theorem read_segment {d : Decoder HEAD LINES} (path : DecoderPath d)
    (read : ∀ b, Returns (aR.as_ref b)) (held : Held B) :
    ∃ bytes, Octets.bytes aR held.bytes = ok bytes ∧
      Returns (d.step (tailSlice bytes held.at)) := by
  obtain ⟨bytes, view⟩ := bytes_returns aR read held.bytes
  exact ⟨bytes, view, reached_step path _⟩

theorem Underway.request_reader (path : Underway aR aM cB hH kK cC s did) :
    ∃ d, Decoder.impl.request s.decoder = ok d ∧ DecoderPath d := by
  obtain ⟨_, _, opened⟩ := Http1BridgeDecoder.begin_spec s.decoder
  exact ⟨_, opened, .begin path.decoder opened⟩

theorem Underway.response_reader (path : Underway aR aM cB hH kK cC s did)
    (asked : http1.head.Asked) :
    ∃ d, Decoder.impl.response s.decoder asked = ok d ∧ DecoderPath d := by
  obtain ⟨_, _, opened⟩ := Http1BridgeDecoder.begin_spec { s.decoder with asked }
  exact ⟨_, opened, .response (asked := asked) path.decoder opened⟩

end Http1EngineReturns
