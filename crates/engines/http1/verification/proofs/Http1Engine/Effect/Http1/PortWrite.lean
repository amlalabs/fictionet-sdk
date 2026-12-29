import Http1Engine.Effect.Http1.PortRoom
import Http1Engine.Effect.Proto.EncoderLengths
import Http1BridgeEncoderField

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_proto_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok uadd_ok)
open Http1EnginePortRoom (fields_room_length FieldWidth)
open Http1EngineRuns (request_line_filled status_line_filled last_chunk_filled head_length
  finish_trailers_length)

set_option autoImplicit false

namespace Http1EnginePortWrite

private theorem contradictory {error : http1.encoder.Refused}
    (read : (core.result.Result.Ok () : core.result.Result Unit http1.encoder.Refused) = .Err error) :
    False := by cases read

private theorem field_length {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    {before after : http1.encoder.Encoder K LINES} {out written nameView valueView : Slice U8}
    (read : http1.encoder.Encoder.field inst before out nameView valueView = ok (.Ok (), after, written)) :
    after.filled.val = before.filled.val + (nameView.length + 2 + valueView.length + 2) := by
  obtain ⟨trailer, state⟩ : ∃ trailer : Bool,
      (before.state = .Head ∧ trailer = false) ∨ (before.state = .Trailers ∧ trailer = true) := by
    rcases Http1Bridge.Encoder.field_ok_state inst read with head | tail
    · exact ⟨false, .inl ⟨head, rfl⟩⟩
    · exact ⟨true, .inr ⟨tail, rfl⟩⟩
  obtain ⟨line, result, next, readback⟩ :=
    Http1Bridge.Encoder.field_spec inst before trailer state out nameView valueView
  obtain ⟨buffer, ran, bytes, checks⟩ := readback
  obtain ⟨_, invalid, full, limits⟩ := checks
  obtain ⟨small, big, trailerLimit, finalChecks⟩ := limits
  obtain ⟨headLimit, wrote⟩ := finalChecks
  rw [read] at ran
  simp only [ok_eq_ok, Prod.mk.injEq] at ran
  obtain ⟨rfl, rfl, rfl⟩ := ran
  have valid : Http1Bridge.Encoder.fieldOk trailer
      ⟨Http1Bridge.sb nameView, Http1Bridge.sb valueView⟩ = true := by
    cases checked : Http1Bridge.Encoder.fieldOk trailer ⟨Http1Bridge.sb nameView, Http1Bridge.sb valueView⟩
    · exact (contradictory (invalid checked).1).elim
    · rfl
  have spare : before.count.val < LINES.val := by
    by_contra blocked
    exact (contradictory (full valid (by omega)).1).elim
  have room : before.filled.val + line.length + 2 ≤ out.length := by
    by_contra short
    exact (contradictory (small valid spare (by simpa only [Slice.length] using
      (Nat.lt_of_not_ge short))).1).elim
  have fits32 : before.filled.val + line.length + 2 ≤ 4294967295 := by
    by_contra large
    exact (contradictory (big valid spare room (by omega)).1).elim
  have tailOk (tail : trailer = true) : Http1Bridge.Encoder.withinOk before line = true := by
    cases checked : Http1Bridge.Encoder.withinOk before line
    · exact (contradictory (trailerLimit valid spare room fits32 tail checked).1).elim
    · rfl
  have headOk (head : trailer = false) : line.length ≤ before.limits.max_field_line.val := by
    by_contra long
    exact (contradictory (headLimit valid spare room fits32 head (by omega)).1).elim
  obtain ⟨at_, stop, _, written⟩ := wrote valid spare room fits32 tailOk headOk
  obtain ⟨startAt, stopAt, _, afterField⟩ := written
  obtain ⟨_, _, same⟩ := afterField
  rw [same]
  subst line
  simp only [List.length_append, List.length_cons, List.length_nil, Slice.length] at startAt ⊢
  omega

/-- The field writer advances by the sizes counted by preflight, apart from
the final empty line that the encoder appends after the field loop. -/
theorem write_fields_counted {H K : Type} {LINES : Usize}
    (api : fields.Head H) (inst : http1.send.Knowledge K) (head : H)
    {before after : http1.encoder.Encoder K LINES} {out written : Slice U8}
    {lines used : Usize} (counted : rules.fields_room api head lines = ok (some used))
    (read : rules.write_fields api inst before out head = ok (true, after, written)) :
    after.filled.val + 2 = before.filled.val + used.val := by
  obtain ⟨fieldSection⟩ := fields_room_length api head counted
  let octets := fieldSection.octets
  let count := fieldSection.count
  let lengths := fieldSection.lengths
  have len : lengths.length = count.val := fieldSection.lengthCount
  have total : used.val = lengths.sum + 2 := fieldSection.total
  unfold rules.write_fields at read
  simp only [fieldSection.octetsRead, fieldSection.countRead, bind_ok] at read
  have bump (i : Usize) (before : http1.encoder.Encoder K LINES) (out : Slice U8) :
      rules.write_fields_loop api inst before out head octets count true i = ok (true, after, written) →
      after.filled.val = before.filled.val + (lengths.drop i.val).sum := by
    generalize dist : count.val - i.val = pending
    induction pending generalizing i before out with
    | zero =>
      intro run
      have past : ¬ i < count := fun lt => by
        have lt := (UScalar.lt_equiv _ _).mp lt
        omega
      rw [rules.write_fields_loop.eq_1] at run
      simp only [past, ↓reduceIte] at run
      have same := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
      have empty : lengths.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [← same, empty]
    | succ pending ih =>
      intro run
      have inside : i.val < count.val := by omega
      have beforeEnd : i < count := (UScalar.lt_equiv _ _).mpr inside
      obtain ⟨line⟩ := fieldSection.fields i inside
      rw [rules.write_fields_loop.eq_1] at run
      simp only [beforeEnd, ↓reduceIte, line.found, bind_ok] at run
      have nameRead : fields.part octets line.field.name.start line.field.name.end = ok line.nameView :=
        line.nameRead
      have valueRead : fields.part octets line.field.value.start line.field.value.end = ok line.valueView :=
        line.valueRead
      simp only [nameRead, valueRead, bind_ok] at run
      obtain ⟨⟨next, outNext, reply⟩, wrote, run⟩ := bind_eq_ok.mp run
      obtain ⟨accepted, checked, run⟩ := bind_eq_ok.mp run
      obtain ⟨at_, advanced, run⟩ := bind_eq_ok.mp run
      have moved : at_.val = i.val + 1 := uadd_ok advanced
      cases reply with
      | Err _ =>
        have rejected : accepted = false := by simpa using (ok_eq_ok.mp checked).symm
        subst accepted
        rw [rules.write_fields_loop.eq_1] at run
        simp at run
      | Ok u =>
        cases u
        have accepted' : accepted = true := by simpa using (ok_eq_ok.mp checked).symm
        subst accepted
        obtain ⟨⟨reply, next', outNext'⟩, wrote, same⟩ := bind_eq_ok.mp wrote
        change ok (next', outNext', reply) = ok (next, outNext, core.result.Result.Ok ()) at same
        simp only [ok_eq_ok, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        have step := field_length inst wrote
        have rest := ih at_ next' outNext' (by omega) run
        have atRange : i.val < lengths.length := len ▸ inside
        have size : lengths[i.val] = line.nameView.length + 2 + line.valueView.length + 2 :=
          Option.some.inj ((List.getElem?_eq_getElem atRange).symm.trans line.size)
        rw [List.drop_eq_getElem_cons atRange, List.sum_cons, size]
        rw [moved] at rest
        omega
  have writtenWidth := bump 0#usize before out read
  change after.filled.val = before.filled.val + lengths.sum at writtenWidth
  omega

/-- The optional connection field contributes nineteen encoded octets. -/
theorem close_line_length {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    {before after : http1.encoder.Encoder K LINES} {out written : Slice U8}
    (read : http1.encoder.Encoder.field inst before out
      (Array.to_slice (Array.make 10#usize [67#u8, 111#u8, 110#u8, 110#u8, 101#u8,
        99#u8, 116#u8, 105#u8, 111#u8, 110#u8]))
      (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8, 101#u8])) =
      ok (.Ok (), after, written)) :
    after.filled.val = before.filled.val + 19 :=
  field_length inst read

section
variable {H K : Type} {LINES : Usize}
  (api : fields.Head H) (inst : http1.send.Knowledge K) (head : H)
  {before started filled after : http1.encoder.Encoder K LINES}
  {out startBytes fieldBytes written : Slice U8} {lines used length : Usize}
  {version : http1.start.Version} {context : http1.send.SendContext} {kind : http1.head.BodyKind}

/-- The request room count measures what the successful encoder writes. -/
theorem request_length {method target : Slice U8}
    (counted : rules.fields_room api head lines = ok (some used))
    (start : http1.encoder.Encoder.request_line inst before out method target version =
      ok (.Ok (), started, startBytes))
    (fields : rules.write_fields api inst started startBytes head = ok (true, filled, fieldBytes))
    (finish : http1.encoder.Encoder.head inst filled fieldBytes context kind = ok (.Ok length, after, written)) :
    length.val = 12 + method.length + target.length + used.val := by
  have first := request_line_filled inst start
  have middle := write_fields_counted api inst head counted fields
  have last := head_length inst finish
  omega

/-- A response uses the status-line width, the counted section and the
additional field width, which is zero or is given by close_line_length. -/
theorem response_length {reason readyBytes : Slice U8} {status : U16}
    {ready : http1.encoder.Encoder K LINES} {extra : Nat}
    (counted : rules.fields_room api head lines = ok (some used))
    (start : http1.encoder.Encoder.status_line inst before out version status reason =
      ok (.Ok (), started, startBytes))
    (fields : rules.write_fields api inst started startBytes head = ok (true, filled, fieldBytes))
    (close : ready.filled.val = filled.filled.val + extra)
    (finish : http1.encoder.Encoder.head inst ready readyBytes context kind = ok (.Ok length, after, written)) :
    length.val = 15 + reason.length + used.val + extra := by
  have first := status_line_filled inst start
  have middle := write_fields_counted api inst head counted fields
  have last := head_length inst finish
  omega

/-- The final trailers use the zero chunk and the counted field section. -/
theorem trailer_length
    (counted : rules.fields_room api head lines = ok (some used))
    (start : http1.encoder.Encoder.last_chunk inst before out = ok (.Ok (), started, startBytes))
    (fields : rules.write_fields api inst started startBytes head = ok (true, filled, fieldBytes))
    (state : filled.state = .Trailers)
    (finish : http1.encoder.Encoder.finish inst filled fieldBytes = ok (.Ok length, after, written)) :
    length.val = 3 + used.val := by
  have first := last_chunk_filled inst start
  have middle := write_fields_counted api inst head counted fields
  have last := finish_trailers_length inst state finish
  omega

end

end Http1EnginePortWrite
