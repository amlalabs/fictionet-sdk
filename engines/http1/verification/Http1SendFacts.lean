import Http1BridgeClass
import FictionetEngineHttp1.Groups.rules_value_bytes

namespace Http1EngineProofs

open Aeneas Aeneas.Std Result
open fictionet_engine_http1

theorem field_part_spec (bytes : Slice U8) (start stop : Usize) :
    ∃ out, fields.part bytes start stop = ok out ∧
      out.val = Http1Bridge.range bytes.val start.val stop.val := by
  unfold fields.part
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases h : start.val ≤ stop.val ∧ stop.val ≤ bytes.val.length
  · have h' : start ≤ stop ∧ stop ≤ bytes.length := h
    simp only [h', and_self, ↓reduceIte, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Http1Bridge.range, h, and_self, ↓reduceIte, Slice.from_val, List.slice]
    rw [List.drop_take]
  · have h' : ¬ (start ≤ stop ∧ stop ≤ bytes.length) := h
    simp only [h', ↓reduceIte, bind_ok]
    refine ⟨Array.to_slice (Std.Array.empty U8), rfl, ?_⟩
    simp only [Http1Bridge.range, h, ↓reduceIte]
    rfl

theorem value_bytes_spec (bytes : Option (alloc.vec.Vec U8)) :
    rules.value_bytes bytes = ok (bytes.map alloc.vec.Vec.deref) := by
  cases bytes <;> rfl

/-- Sender context comes from the retained request and supplied application
facts. Every span is interpreted by the same checked slicing rule, including
invalid spans. No later decoder head can replace the request's fields. -/
theorem response_context_spec (request : RequestFacts) (bytes : Slice U8)
    (context : ResponseContext) (date : Option (Std.Array U8 29#usize)) (closes received : Bool) :
    ∃ ctx, rules.response_context request bytes context date closes received = ok ctx ∧
      ctx.method = alloc.vec.Vec.deref request.method ∧
      ctx.request_version = request.version ∧
      ctx.request_te = request.te.map alloc.vec.Vec.deref ∧
      ctx.request_upgrade = request.upgrade.map alloc.vec.Vec.deref ∧
      ctx.get_length = context.get_length ∧
      ctx.upgrade_acceptable.val = Http1Bridge.range bytes.val
        context.upgrade_acceptable.start.val context.upgrade_acceptable.end.val ∧
      ctx.persistent = true ∧ ctx.has_clock = date.isSome ∧
      ctx.clock_now = date.map Array.to_slice ∧
      ctx.before_content_read = !received ∧
      ctx.client_needs_downgrade = context.client_needs_downgrade ∧ ctx.closes = closes := by
  obtain ⟨acceptable, ha, va⟩ := field_part_spec bytes
    context.upgrade_acceptable.start context.upgrade_acceptable.end
  cases hd : date with
  | none =>
    refine ⟨{
      method := alloc.vec.Vec.deref request.method,
      request_version := request.version, request_te := request.te.map alloc.vec.Vec.deref,
      request_upgrade := request.upgrade.map alloc.vec.Vec.deref, get_length := context.get_length,
      upgrade_acceptable := acceptable, persistent := true, has_clock := false, clock_now := none,
      before_content_read := !received, client_needs_downgrade := context.client_needs_downgrade,
      closes }, ?_, rfl, rfl, rfl, rfl, rfl, va, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [rules.response_context, value_bytes_spec, ha, core.option.Option.is_some]
  | some reading =>
    refine ⟨{
      method := alloc.vec.Vec.deref request.method,
      request_version := request.version, request_te := request.te.map alloc.vec.Vec.deref,
      request_upgrade := request.upgrade.map alloc.vec.Vec.deref, get_length := context.get_length,
      upgrade_acceptable := acceptable, persistent := true, has_clock := true,
      clock_now := some (Array.to_slice reading), before_content_read := !received,
      client_needs_downgrade := context.client_needs_downgrade, closes },
      ?_, rfl, rfl, rfl, rfl, rfl, va, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [rules.response_context, value_bytes_spec, ha, core.option.Option.is_some, lift]

#print axioms response_context_spec

end Http1EngineProofs
