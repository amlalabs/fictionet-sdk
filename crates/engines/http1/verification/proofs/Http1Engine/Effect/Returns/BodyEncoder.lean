import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryHeadWrites
import Http1Engine.Effect.Http1.RetryEncoderSafe

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts fictionet_proto_http1 http1.encoder
open fictionet_core.byte_stream.octets

theorem short_room (short : Short) : Returns (Short.room short) := by
  simp only [Short.room, Array.to_slice_mut, bind_ok, lift]
  exact ⟨_, rfl⟩

theorem short_keep (short : Short) (n : Usize) : Returns (Short.keep short n) := by
  unfold Short.keep
  split <;> exact ⟨_, rfl⟩

theorem content (e : Encoder K LINES) (n : Usize) (out : Slice U8) :
    Returns (Encoder.content kK e n out) := by
  unfold Encoder.content
  split
  · exact ⟨_, rfl⟩
  cases e.state <;> simp only [lift, bind_ok]
  case Chunked =>
    refine (Http1Bridge.Encoder.chunk_size_line_spec out (UScalar.cast .U64 n)).elim fun _ rest => ?_
    obtain ⟨pair, made, _⟩ := rest
    obtain ⟨length, buf⟩ := pair
    rw [made, bind_ok, uncurry_apply_pair]
    cases length <;> exact ⟨_, rfl⟩
  case Length => split <;> exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

theorem content_end (e : Encoder K LINES) (out : Slice U8) :
    Returns (Encoder.content_end kK e out) := by
  unfold Encoder.content_end
  cases e.state
  case Chunk =>
    obtain ⟨⟨len, _⟩, wrote⟩ := write_returns out 0#usize
      (Array.to_slice (Array.make 2#usize [13#u8, 10#u8]))
    simp only [lift, bind_ok, uncurry_apply_pair, wrote]
    cases len <;> exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

/-- Between commands an unfinished trailer section cannot be present. -/
theorem finish_body {e : Encoder K LINES} (safe : EncoderSafe e) (out : Slice U8) :
    Returns (Encoder.finish kK e out) := by
  unfold Encoder.finish
  split
  · exact ⟨_, rfl⟩
  cases st : e.state
  case Trailers => cases safe.2 st
  case Chunked =>
    obtain ⟨⟨len, _⟩, wrote⟩ := write_returns out 0#usize
      (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8]))
    simp only [lift, bind_ok, uncurry_apply_pair, wrote]
    cases len <;> exact ⟨_, rfl⟩
  case Length =>
    simp only [lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩
  all_goals
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩

end Http1EngineReturns
