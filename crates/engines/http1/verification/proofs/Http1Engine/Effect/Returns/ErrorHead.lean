import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.ShortCopy
import Http1Engine.Effect.Returns.ErrorFields

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core.byte_stream.octets

set_option autoImplicit false

namespace Http1EngineReturns

open fictionet_proto_http1 http1.encoder http1.send
open Http1EnginePorts Http1EnginePorts.Sender

variable {H K : Type} {L : Usize} {hH : fields.Head H} (kK : Knowledge K)
private theorem finish_error {e : Encoder K L} {out : Slice U8} (calls : RetryCalls hH kK)
    (clean : Clean e out) (ctx : ServerSendCtx) (kind : http1.head.BodyKind)
    (back : Slice U8 → Array U8 128#usize) :
    Returns (do
      let (answer, enc, data) ← Encoder.head kK e out (.Response ctx) kind
      match answer with
      | .Ok n =>
        if n = 0#usize then ok (none, enc)
        else
          let cut ← if n > SHORT then ok SHORT else ok 0#usize
          let a ← fields.part (back data).to_slice 0#usize cut
          let first ← rules.short_copy a
          let b ← fields.part (back data).to_slice cut n
          let last ← rules.short_copy b
          ok (some (first, last), enc)
      | .Err _ => ok (none, enc)) := by
  obtain ⟨⟨answer, enc, data⟩, run⟩ := automatic_head_returns kK calls clean ctx kind
  rw [run, bind_ok, uncurry_apply_pair]
  cases answer with
  | Err _ => exact ⟨_, rfl⟩
  | Ok n =>
    simp only [uncurry_apply_pair]
    split
    · exact ⟨_, rfl⟩
    · have cut : ∃ i, (if n > SHORT then ok SHORT else ok 0#usize) = ok i := by
        split <;> exact ⟨_, rfl⟩
      obtain ⟨i, atCut⟩ := cut
      obtain ⟨a, part⟩ := part_returns (back data).to_slice 0#usize i
      obtain ⟨_, first⟩ := short_copy_returns a
      obtain ⟨b, tail⟩ := part_returns (back data).to_slice i n
      obtain ⟨_, last⟩ := short_copy_returns b
      simp only [atCut, part, first, tail, last, bind_ok]
      exact ⟨_, rfl⟩

theorem error_head_returns (calls : RetryCalls hH kK) (e : Encoder K L) (request : RequestFacts)
    (date : Option (Array U8 29#usize)) (received : Bool) (status : U16) (kind : http1.head.BodyKind) :
    Returns (rules.error_head kK e request date received status kind) := by
  obtain ⟨rc, auto⟩ : Returns rules.automatic_context := ⟨_, rfl⟩
  let empty := (Std.Array.empty U8).to_slice
  obtain ⟨ctx, context⟩ := response_context_returns request empty rc date true received
  obtain ⟨⟨out, back⟩, room⟩ : Returns (core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) (Array.repeat 128#usize 0#u8) ()) := by
      simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
        core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut,
        bind_tc_ok]
      exact ⟨_, rfl⟩
  obtain ⟨⟨r, first, buf⟩, start⟩ := status_line_returns kK e out
    http1.start.Version.HTTP_11 status empty
  unfold empty at context start
  simp only [rules.error_head, lift, auto, context, room, start, bind_ok, uncurry_apply_pair]
  cases r
  case Err =>
    simp only [core.result.Result.is_ok, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
    exact ⟨_, rfl⟩
  case Ok u =>
    cases u
    have clean := Sender.empty (status_started kK start)
      (Http1Bridge.Encoder.status_line_ok_inv kK start).2.1
    refine (automatic_field kK clean
      (Array.make 14#usize [67#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8, 45#u8,
        76#u8, 101#u8, 110#u8, 103#u8, 116#u8, 104#u8]).to_slice (Array.make 1#usize [48#u8]).to_slice).elim
        fun result proof => ?_
    obtain ⟨line, kept⟩ := proof
    obtain ⟨r, written, data⟩ := result
    cases r
    case Err =>
      simp only [core.result.Result.is_ok, bind_ok, Bool.false_eq_true, ↓reduceIte, line, uncurry_apply_pair]
      exact ⟨_, rfl⟩
    case Ok u =>
      cases u
      simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte, line, uncurry_apply_pair]
      cases date
      case' none => have prepared := kept rfl
      case' some today =>
        refine (automatic_field kK (kept rfl)
          (Array.make 4#usize [68#u8, 97#u8, 116#u8, 101#u8]).to_slice today.to_slice).elim
            fun result proof => ?_
        obtain ⟨r, _, _⟩ := result
        obtain ⟨stamp, dated⟩ := proof
        simp only [stamp, bind_ok, uncurry_apply_pair]
        cases r
        case Err =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
          exact ⟨_, rfl⟩
        case' Ok u =>
          cases u
          have prepared := dated rfl
      all_goals
        refine (automatic_field kK prepared closeName closeValue).elim fun result proof => ?_
        obtain ⟨r, _, _⟩ := result
        obtain ⟨close, final⟩ := proof
        unfold closeName closeValue at close
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, close]
        cases r
        case Err =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
          exact ⟨_, rfl⟩
        case Ok u =>
          cases u
          simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
          exact finish_error kK calls (final rfl) ctx kind back

end Http1EngineReturns
