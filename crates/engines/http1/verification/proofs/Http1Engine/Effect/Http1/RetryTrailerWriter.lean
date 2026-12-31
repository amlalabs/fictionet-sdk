import Http1Engine.Effect.Http1.RetryTrailers
import Http1RfcSendHead
import FictionetEngineHttp1.Groups.rules_write_fields_loop

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1Bridge Http1Bridge.Encoder Http1Rfc.SendHead http1.encoder

set_option autoImplicit false

namespace Http1EnginePorts

variable {K H : Type} {L : Usize} (api : http1.send.Knowledge K)

/- Trailer validation looks up field names and checks Connection options
   in the copy of the head retained by the encoder. -/
def SavedHead (e : Encoder K L) : Prop :=
  NamesValid e.head_names ∧ ∀ h, http1.send.Kept.view e.accepted = ok h → HeaderOptions h

private def AllowedRow (bytes : List U8) (r : http1.lines.Row) : Prop :=
  r.bare_cr = false ∧ r.start.val ≤ r.name_end.val ∧ r.name_end.val ≤ bytes.length ∧
    Http1Spec.headerOnlyField (Http1ChunkLine.specBytes
      (Http1Bridge.range bytes r.start.val r.name_end.val)) = false

private structure TrailersWritten (e : Encoder K L) (out : Slice U8) : Prop where
  saved : SavedHead e
  state : e.state = .Trailers
  fits : e.filled.val ≤ out.val.length
  table : e.count.val ≤ L.val
  lines : e.count.val ≤ e.filled.val
  small : e.count.val < 2 ^ 32
  rows : ∀ i, i < e.count.val →
    AllowedRow (out.val.take e.filled.val) (rowsOf e.rows.to_slice i)

private theorem AllowedRow.append {a : List U8} {r : http1.lines.Row}
    (good : AllowedRow a r) (b : List U8) : AllowedRow (a ++ b) r := by
  obtain ⟨bare, start, stop, valid⟩ := good
  exact ⟨bare, start, by simp; omega, by rw [range_prefix _ _ _ _ start stop]; exact valid⟩

private theorem record_field {e : Encoder K L} {out nm v o : Slice U8}
    (written : TrailersWritten e out)
    (allowed : Http1Spec.headerOnlyField (sb nm) = false)
    (last next : Usize) (rows : Array http1.lines.Row L)
    (room : e.count.val < L.val)
    (size : last.val = e.filled.val + (nm.val ++ [58#u8, 32#u8] ++ v.val).length)
    (stop : next.val = last.val + 2) (fits : next.val ≤ out.val.length) (small : next.val < 2^32)
    (bytes : o.val = overwrite out.val e.filled.val
      (nm.val ++ [58#u8, 32#u8] ++ v.val ++ [13#u8, 10#u8]))
    (row : rows.val = e.rows.val.set e.count.val
      { http1.lines.Row.EMPTY with
        start := UScalar.cast .U32 e.filled, «end» := UScalar.cast .U32 last,
        name_end := UScalar.cast .U32 (core.num.Usize.wrapping_add e.filled nm.len),
        value_start := UScalar.cast .U32 (core.num.Usize.wrapping_sub last v.len),
        value_end := UScalar.cast .U32 last, clean := true, known := Http1Bridge.Field.knownRef (sb nm) }) :
    TrailersWritten { e with
      filled := next, count := core.num.Usize.wrapping_add e.count 1#usize, rows := rows } o := by
  let a := out.val.take e.filled.val
  have alen : a.length = e.filled.val := List.length_take_of_le written.fits
  let suffix := nm.val ++ [58#u8, 32#u8] ++ v.val ++ [13#u8, 10#u8]
  have llen : next.val = e.filled.val + suffix.length := by simp [suffix, stop, size]; omega
  have joined : o.val.take next.val = a ++ suffix := by
    rw [bytes, llen]
    exact Http1Rfc.take_overwrite _ _ _ (by omega)
  have inc : (core.num.Usize.wrapping_add e.count 1#usize).val = e.count.val + 1 :=
    wadd_val _ _ (by scalar_tac)
  have lines := written.lines
  have bound : e.count.val + 1 ≤ next.val := by omega
  refine { saved := written.saved, state := written.state, fits := ?_, table := ?_, lines := ?_,
           small := ?_, rows := ?_ }
  · simpa only [bytes, overwrite_length] using fits
  · exact inc ▸ room
  · exact inc ▸ bound
  · exact inc ▸ lt_of_le_of_lt bound small
  · intro i lt
    change i < (core.num.Usize.wrapping_add e.count 1#usize).val at lt
    simp only [rowsOf, joined, Array.val_to_slice, row]
    by_cases earlier : i < e.count.val
    · rw [List.getElem?_set_ne (by omega)]
      simpa only [rowsOf, Array.val_to_slice] using (written.rows i earlier).append suffix
    have same : i = e.count.val := by omega
    rw [same, List.getElem?_set_self (by simpa using room)]
    have lastByte : (core.num.Usize.wrapping_add e.filled nm.len).val = e.filled.val + nm.val.length := by
      simp only [List.length_append] at size
      rw [wadd_val _ _ (by simp; scalar_tac)]
      simp
    have nameEnd : e.filled.val + nm.val.length < 2^32 := by
      simp only [List.length_append] at size
      omega
    simp only [Option.getD_some, AllowedRow, Http1BridgeLines.row_EMPTY_eq,
      cast32_small e.filled (by omega), cast32_small _ (by rw [lastByte]; omega), lastByte]
    refine ⟨trivial, by omega, by simp [suffix, alen], ?_⟩
    rw [← alen]
    have eq : a ++ suffix = a ++ nm.val ++ ([58#u8, 32#u8] ++ v.val ++ [13#u8, 10#u8]) := by
      simp only [suffix, List.append_assoc]
    rw [eq, range_mid]
    exact allowed

private theorem field_keeps {e after : Encoder K L} {out nm v o : Slice U8}
    (written : TrailersWritten e out)
    (run : Encoder.field api e out nm v = ok (.Ok (), after, o)) : TrailersWritten after o := by
  have spec := field_spec api e true (.inr ⟨written.state, rfl⟩) out nm v
  obtain ⟨line, r, next, rest⟩ := spec
  refine rest.elim fun buf detail => ?_
  obtain ⟨read, definition, _, checks⟩ := detail
  rw [run] at read
  have same := Result.ok_injective read
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  refine checks.elim fun invalid rest => ?_
  obtain ⟨full, limits⟩ := rest
  refine limits.elim fun short others => ?_
  obtain ⟨big, long, _, wrote⟩ := others
  cases valid : fieldOk true ⟨sb nm, sb v⟩ with
  | false => cases (invalid valid).1
  | true =>
    have allowed : Http1Spec.headerOnlyField (sb nm) = false := by
      simp [fieldOk] at valid
      exact valid.2.2
    have room : e.count.val < L.val := by
      by_contra h
      cases (full valid (by omega)).1
    have fits : e.filled.val + line.length + 2 ≤ out.val.length := by
      by_contra h
      cases (short valid room (by omega)).1
    have small : e.filled.val + line.length + 2 ≤ 4294967295 := by
      by_contra h
      cases (big valid room fits (by omega)).1
    have within : withinOk e line = true := by
      cases test : withinOk e line
      · cases (long valid room fits small rfl test).1
      · rfl
    obtain ⟨last, stop, rows, values⟩ := wrote valid room fits small (fun _ => within) (by simp)
    refine values.elim fun size rest => ?_
    obtain ⟨len, _, effect⟩ := rest
    exact effect.elim fun bytes more => by
      obtain ⟨row, eq⟩ := more
      subst line
      rw [eq]
      exact record_field written allowed last stop rows room size len (by omega) (by omega) bytes row

structure HeadCalls (head : fields.Head H) : Prop where
  octets : ∀ h, ∃ bytes, head.octets h = ok bytes
  count : ∀ h, ∃ n, head.fields h = ok n
  field : ∀ h i, ∃ line, head.field h i = ok line

theorem part_returns (bytes : Slice U8) (start stop : Usize) :
    ∃ v, fields.part bytes start stop = ok v := by
  simp only [fields.part, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

theorem write_loop_preserves (head : fields.Head H) (calls : HeadCalls head)
    (valid : Encoder K L → Slice U8 → Prop)
    (mode : ∀ {e out}, valid e out → e.state = .Head ∨ e.state = .Trailers)
    (keeps : ∀ {e out nm v next buf}, valid e out →
      Encoder.field api e out nm v = ok (.Ok (), next, buf) → valid next buf)
    (h : H) (octets : Slice U8) (count i : Usize) (e : Encoder K L) (out : Slice U8)
    (written : valid e out) :
    ∃ answer, rules.write_fields_loop head api e out h octets count true i = ok answer ∧
      (answer.1 = true → valid answer.2.1 answer.2.2) := by
  rw [rules.write_fields_loop.eq_1]
  simp only [↓reduceIte]
  split
  · obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    obtain ⟨field, read⟩ := calls.field h i
    rw [read, bind_ok]
    have fieldRun (nm v : Slice U8) :
        ∃ result, Encoder.field api e out nm v = ok result := by
      have allowed : (e.state = .Head ∧ (match e.state with | .Trailers => true | _ => false) = false) ∨
          (e.state = .Trailers ∧ (match e.state with | .Trailers => true | _ => false) = true) := by
        rcases mode written with st | st <;> simp [st]
      obtain ⟨_, _, _, rest⟩ := field_spec api e _ allowed out nm v
      exact rest.elim fun _ proof => ⟨_, proof.left⟩
    have resume (nm v : Slice U8) (result : core.result.Result Unit http1.encoder.Refused ×
        Encoder K L × Slice U8) (run : Encoder.field api e out nm v = ok result) :
        ∃ answer, (do
          let good ← core.result.Result.is_ok result.1
          rules.write_fields_loop head api result.2.1 result.2.2 h octets count good j) = ok answer ∧
          (answer.1 = true → valid answer.2.1 answer.2.2) := by
      rcases result with ⟨(_ | err), next, buf⟩
      · simp only [core.result.Result.is_ok, bind_ok]
        exact write_loop_preserves head calls valid mode keeps h octets count j next buf (keeps written run)
      · simp only [core.result.Result.is_ok, bind_ok]
        rw [rules.write_fields_loop.eq_1]
        exact ⟨_, rfl, by simp⟩
    cases field with
    | none =>
      obtain ⟨result, run⟩ := fieldRun (Array.to_slice (Std.Array.empty U8)) (Array.to_slice (Std.Array.empty U8))
      have again := resume _ _ _ run
      rcases result with ⟨_, _, _⟩
      simp only [lift, bind_ok, run, uncurry_apply_pair, inc]
      exact again
    | some line =>
      obtain ⟨nm, nameRead⟩ := part_returns octets line.name.start line.name.end
      obtain ⟨v, valueRead⟩ := part_returns octets line.value.start line.value.end
      obtain ⟨result, run⟩ := fieldRun nm v
      have again := resume _ _ _ run
      rcases result with ⟨_, _, _⟩
      simp only [nameRead, valueRead, bind_ok, run, uncurry_apply_pair, inc]
      exact again
  · exact ⟨_, rfl, fun _ => written⟩
termination_by count.val - i.val
decreasing_by scalar_tac

private theorem read_trailers {e : Encoder K L} {out : Slice U8} (written : TrailersWritten e out)
    (sec : http1.head.Section) (rows : Slice http1.lines.Row) (bytes : Slice U8)
    (data : bytes.val = Http1Bridge.range out.val 0 e.filled.val)
    (linked : Http1Bridge.Head.RowsAre e.rows.to_slice rows fieldShape (rowsOf e.rows.to_slice) e.count.val) :
    ∃ t, http1.send.Headers.new bytes (e.rows.from_slice rows).to_slice e.count sec = ok t ∧
      TrailerNames t := by
  refine ⟨_, headers_new_eq _ _ _ _, ?_⟩
  intro i lt
  obtain ⟨r, found, same, _⟩ := linked.read i.val lt
  have valid : AllowedRow (out.val.take e.filled.val) r := by
    rw [same]
    exact written.rows i.val lt
  have rowsEq : (e.rows.from_slice rows).to_slice.val = rows.val := by
    rw [Array.val_to_slice, Std.Array.from_slice_val]
    simp [linked.length]
  have sameBytes : bytes.val = out.val.take e.filled.val := by
    simp [data, Http1Bridge.range, written.fits]
  obtain ⟨nm, part, view⟩ := part_spec bytes (UScalar.cast .Usize r.start) (UScalar.cast .Usize r.name_end)
  refine ⟨nm, ?_, ?_⟩
  · simp only [http1.send.Headers.name, Http1BridgeLines.row_spec, rowsEq, found, Option.getD_some,
      bind_ok, lift, part]
  · rw [Http1Bridge.Field.cast_usize_u32, Http1Bridge.Field.cast_usize_u32, sameBytes] at view
    unfold sb
    rw [view]
    obtain ⟨_, _, _, allowed⟩ := valid
    exact allowed

private theorem write_returns (out : Slice U8) (start : Usize) (bytes : Slice U8) :
    ∃ result, http1.encoder.write out start bytes = ok result := by
  obtain ⟨result, run, _⟩ := write_spec out start bytes
  exact ⟨_, run⟩

private theorem finish_returns (calls : TrailerCalls api) {e : Encoder K L} {out : Slice U8}
    (written : TrailersWritten e out) : ∃ answer, Encoder.finish api e out = ok answer := by
  unfold Encoder.finish
  split
  · exact ⟨_, rfl⟩
  simp only [written.state, lift, bind_ok, uncurry_apply_pair, ↓reduceIte, Array.to_slice_mut]
  split
  · exact ⟨_, rfl⟩
  have sectionRun := written_section_spec e.rows.to_slice e.count
    (by simpa using written.table) written.small (fun i lt => (written.rows i lt).1)
  refine sectionRun.elim fun sec result => ?_
  obtain ⟨rows, sectionRead, _, linked⟩ := result
  obtain ⟨bytes, part, data⟩ := part_spec out 0#usize e.filled
  obtain ⟨t, made, names⟩ := read_trailers written sec rows bytes data linked
  have fit : t.count.val ≤ L.val := by
    rw [headers_new_eq] at made
    cases Result.ok_injective made
    exact written.table
  obtain ⟨tail, built, good, _⟩ := names_build_returns e.trailer_names t fit
  have view : ∃ h, http1.send.Kept.view e.accepted = ok h := by
    unfold http1.send.Kept.view
    exact ⟨_, rfl⟩
  obtain ⟨h, viewed⟩ := view
  obtain ⟨_, checked⟩ := trailers_return api e.knowledge calls (written.saved.2 h viewed)
    written.saved.1 names good e.request e.trace e.has_clock
  obtain ⟨pair, write⟩ := write_returns out e.filled (Array.to_slice (Array.make 2#usize [13#u8, 10#u8]))
  simp only [sectionRead, bind_ok, uncurry_apply_pair, part, made, built, viewed, checked, write]
  split
  · rcases pair with ⟨_ | _, _⟩ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem last_chunk_returns (e : Encoder K L) (out : Slice U8) :
    ∃ answer, Encoder.last_chunk api e out = ok answer := by
  by_cases chunked : e.state = .Chunked
  · obtain ⟨pair, write⟩ := write_returns out 0#usize
      (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8]))
    simp only [Encoder.last_chunk, chunked, bind_ok, uncurry_apply_pair, ↓reduceIte, lift, write]
    split
    · exact ⟨_, rfl⟩
    · rcases pair with ⟨_ | _, _⟩ <;> exact ⟨_, rfl⟩
  · exact ⟨_, last_chunk_eq_bad_state api e out chunked⟩

theorem write_trailers_returns (calls : TrailerCalls api) (head : fields.Head H) (reads : HeadCalls head)
    {e start : Encoder K L} {out buf : Slice U8} (h : H) (saved : e.state = .Chunked → SavedHead e)
    (last : Encoder.last_chunk api e out = ok (.Ok (), start, buf)) :
    ∃ result, rules.write_fields head api start buf h = ok result ∧
      (result.1 = true → ∃ answer, Encoder.finish api result.2.1 result.2.2 = ok answer) := by
  obtain ⟨state, startEq⟩ := Http1Rfc.SendBody.last_chunk_ok_inv api last
  obtain ⟨w, write, eq⟩ := startEq
  have written : TrailersWritten start buf := by
    obtain ⟨_, ran, bytes, size⟩ := write_spec out 0#usize
      (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8]))
    rw [write] at ran
    cases Result.ok_injective ran
    rw [eq]
    refine { saved := saved state, state := rfl, fits := ?_, table := Nat.zero_le _,
             lines := Nat.zero_le _, small := by simp, rows := by simp }
    rw [bytes, overwrite_length]
    simp only [Option.map_some] at size
    split at size
    · rwa [Option.some.inj size]
    · cases size
  obtain ⟨octets, read⟩ := reads.octets h
  obtain ⟨n, count⟩ := reads.count h
  obtain ⟨result, run, kept⟩ := write_loop_preserves api head reads TrailersWritten
    (fun w => .inr w.state) (field_keeps api) h octets n 0#usize start buf written
  simp only [rules.write_fields, read, count, bind_ok]
  exact ⟨result, run, fun good => finish_returns api calls (kept good)⟩

end Http1EnginePorts
