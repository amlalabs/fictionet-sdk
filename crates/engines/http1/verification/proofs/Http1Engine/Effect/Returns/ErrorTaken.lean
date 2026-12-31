import Http1DateValue
import Http1Engine.Effect.Http1.ErrorTaken
import Http1Engine.Effect.Returns.ErrorFields

/-! # An error response always has a head

The limits every configuration keeps leave room for it, so the engine never
fails to answer a refused request. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EngineReturns

open fictionet_proto_http1 http1.encoder http1.send
open Http1Bridge Http1Spec Http1Spec.Ref
open Http1EnginePorts Http1EnginePorts.Sender

variable {K : Type} {L : Usize} (kK : Knowledge K)

/-- What the engine tells the encoder of the exchange when it refuses the request. -/
private theorem error_context {request : RequestFacts} {date : Option (Array U8 29#usize)}
    {received : Bool} {status : U16} {kind : http1.head.BodyKind} {rc ctx}
    (auto : rules.automatic_context = ok rc)
    (run : rules.response_context request (Std.Array.empty U8).to_slice rc date true received = ok ctx)
    (code : 400 ≤ status.val) (plain : status ≠ 426#u16)
    (suits : kind = if sb (alloc.vec.Vec.deref request.method) = str "HEAD" then .None
      else .Length 0#u64) : ErrorContext ctx (date.map (·.to_slice)) status kind := by
  cases Result.ok_injective auto
  obtain ⟨_, acceptable⟩ := part_returns (Std.Array.empty U8).to_slice 0#usize 0#usize
  have value (o : Option (alloc.vec.Vec U8)) : ∃ v, rules.value_bytes o = ok v := by
    cases o <;> exact ⟨_, rfl⟩
  obtain ⟨_, te⟩ := value request.te
  obtain ⟨_, upgrade⟩ := value request.upgrade
  cases date <;>
    simp only [rules.response_context, te, upgrade, acceptable, bind_ok, lift] at run <;>
    cases Result.ok_injective run <;>
    exact { closes := rfl, clock := rfl, dated := rfl, length := rfl, error := code,
            plain := plain, kind_eq := suits }

theorem error_head_taken {e e' : Encoder K L} {sent} (idle : e.state = .Idle)
    {request : RequestFacts} {date : Option (Array U8 29#usize)} {received : Bool} {status : U16}
    {kind : http1.head.BodyKind}
    (stamp : ∀ now ∈ date, (parseImfFixdate (sb now.to_slice)).isSome = true)
    (code : 400 ≤ status.val ∧ status.val ≤ 599) (plain : status ≠ 426#u16)
    (suits : kind = if sb (alloc.vec.Vec.deref request.method) = str "HEAD" then .None
      else .Length 0#u64)
    (rows : 3 ≤ L.val) (line : rules.ERROR_LINE.val ≤ e.limits.max_field_line.val)
    (size : rules.ERROR_FIELDS.val ≤ e.limits.max_header.val)
    (run : rules.error_head kK e request date received status kind = ok (sent, e')) :
    sent ≠ none := by
  obtain ⟨rc, auto⟩ : ∃ rc, rules.automatic_context = ok rc := ⟨_, rfl⟩
  obtain ⟨ctx, context⟩ := response_context_returns request (Std.Array.empty U8).to_slice rc date true
    received
  have own := error_context auto context code.1 plain suits
  obtain ⟨out, back, storage, long⟩ : ∃ (out : Slice U8) (back : _), core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      (Array.repeat 128#usize 0#u8) () = ok (out, back) ∧ out.val.length = 128 := by
    simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut,
      bind_tc_ok]
    exact ⟨_, _, rfl, by simp⟩
  obtain ⟨e₁, o₁, start, opened⟩ := status_opens kK (out := out) idle long
    (status := status) ⟨by omega, code.2⟩ (reason := (Std.Array.empty U8).to_slice) rfl
  have least : rules.ERROR_LINE.val = 35 ∧ rules.ERROR_FIELDS.val = 77 := by
    simp only [rules.ERROR_LINE, rules.ERROR_FIELDS]; exact ⟨rfl, rfl⟩
  obtain ⟨e₂, o₂, length, counted⟩ := opened.field kK
    (Array.make 14#usize [67#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8, 45#u8,
      76#u8, 101#u8, 110#u8, 103#u8, 116#u8, 104#u8]).to_slice (Array.make 1#usize [48#u8]).to_slice
    (by decide +kernel) (by simp; omega) (size := 17) (by decide +kernel) (by omega) (by omega)
  have named : sb (Array.make 14#usize [67#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8,
      45#u8, 76#u8, 101#u8, 110#u8, 103#u8, 116#u8, 104#u8]).to_slice = str "Content-Length" ∧
      sb (Array.make 1#usize [48#u8]).to_slice = str "0" ∧
      sb (Array.make 4#usize [68#u8, 97#u8, 116#u8, 101#u8]).to_slice = str "Date" := by
    decide +kernel
  have last : sb closeName = str "Connection" ∧ sb closeValue = str "close" := by decide +kernel
  simp only [rules.error_head, lift, auto, context, storage, start, length,
    core.result.Result.is_ok, bind_ok, ↓reduceIte, uncurry_apply_pair] at run
  have now : ∀ d ∈ date.map (·.to_slice), (parseImfFixdate (sb d)).isSome = true := by
    simpa using stamp
  cases date
  case' none => have dated := counted
  case' some today =>
    obtain ⟨valid, wide⟩ := Http1Rfc.SendDate.imf_value (stamp today rfl)
    obtain ⟨e₃, o₃, stamped, dated⟩ := counted.field kK
      (Array.make 4#usize [68#u8, 97#u8, 116#u8, 101#u8]).to_slice today.to_slice
      (by simp only [Encoder.fieldOk, sendFieldB, valid, named]; decide +kernel) (by simp; omega)
      (size := 35) (by rw [wide, named.2.2]; decide +kernel) (by omega) (by omega)
    simp only [stamped, bind_ok, ↓reduceIte, uncurry_apply_pair] at run
  all_goals
    obtain ⟨_, _, closed, ready⟩ := dated.field kK closeName closeValue (by decide +kernel)
      (by simp; omega) (size := 17) (by decide +kernel) (by omega) (by omega)
    unfold closeName closeValue at closed
    simp only [closed, bind_ok, ↓reduceIte, uncurry_apply_pair] at run
    simp only [named, last, List.nil_append] at ready
    obtain ⟨⟨_, _, _⟩, taken, rest⟩ := bind_eq_ok.mp run
    obtain ⟨w, rfl, wide⟩ := ready.head kK own now (by omega) (by omega) (by omega) taken
    have some_ : w ≠ 0#usize := by rintro rfl; simp at wide
    simp only [uncurry_apply_pair, some_, ↓reduceIte, bind_eq_ok] at rest
    grind only [ok.injEq]

end Http1EngineReturns
