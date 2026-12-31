import Http1Engine.Effect.Http1.RetryRequestEncoding

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Rfc.SendHead Http1Spec Http1Spec.Ref
open http1.encoder http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} {L : Usize} (api : Knowledge K)

open fictionet_engine_http1

variable {e next : Encoder K L} {out data : Slice U8}

/-- The bytes written for each field pass the encoder's value check,
including its exclusion of leading and trailing whitespace. -/
def Clean (e : Encoder K L) (out : Slice U8) : Prop :=
  ∃ fs, Written e out fs ∧ ∀ f ∈ fs, fieldValueB f.value = true

theorem Clean.started (written : Clean e out) : Started e out :=
  written.elim fun fs spec => ⟨fs, spec.1⟩

theorem empty (written : Started e out) (count : e.count.val = 0) : Clean e out := by
  obtain ⟨fs, rows⟩ := written
  have nil := List.eq_nil_of_length_eq_zero (rows.cnt.symm.trans count)
  exact ⟨_, rows, by simp [nil]⟩

theorem field {nm v} (written : Clean e out)
    (run : Encoder.field api e out nm v = ok (.Ok (), next, data)) : Clean next data := by
  obtain ⟨fs, rows, good⟩ := written
  refine ⟨_, (written_field api rows run).1, ?_⟩
  intro f mem
  rcases List.mem_append.mp mem with old | last
  · exact good f old
  obtain rfl := List.mem_singleton.mp last
  refine (Http1Bridge.Encoder.field_spec api e false (.inl ⟨rows.st, rfl⟩) out nm v).elim fun _ rest =>
    rest.elim fun _ more => more.elim fun _ spec => spec.elim fun _ checks => ?_
  obtain ⟨ran, _, _, detail⟩ := checks
  refine detail.elim fun invalid _ => ?_
  rw [run] at ran
  cases Result.ok_injective ran
  by_contra bad
  exact absurd (invalid (by simp [Http1Bridge.Encoder.fieldOk, sendFieldB, bad])).1 (by simp)

theorem fields {H : Type} (head : fields.Head H) (reads : HeadCalls head)
    {h : H} (initial : Clean e out)
    (run : rules.write_fields head api e out h = ok (true, next, data)) : Clean next data := by
  obtain ⟨bytes, read⟩ := reads.octets h
  obtain ⟨n, count⟩ := reads.count h
  simp only [rules.write_fields, read, count, bind_ok] at run
  obtain ⟨_, ran, valid⟩ := write_loop_preserves api head reads Clean
    (fun ⟨_, written, _⟩ => .inl written.st) (fun w step => field api w step)
    h bytes n 0#usize e out initial
  cases Result.ok_injective (ran.symm.trans run)
  exact valid rfl

open Http1Bridge.Head (SectionIs RowsAre)

structure Chained (h : Headers) (src : Slice http1.lines.Row) (fs : List Field) : Prop where
  index : SectionIs fieldShape (rowsOf src) fs.length h.section
  rows : RowsAre src h.rows fieldShape (rowsOf src) fs.length
  lines : LinesAre h.bytes.val fieldShape (rowsOf src) fs
  names : NamesAre h.bytes.val (rowsOf src) fs
  values : ∀ f ∈ fs, fieldValueB f.value = true
  size : (fs.map (fun f => f.value.length + 1)).sum ≤ Usize.max

def Prepared (h : Headers) : Prop := ∃ src fs, Chained h src fs

private theorem part_of {h : Headers} {a b : U32} {f : Bytes}
    (read : Http1Bridge.Field.seg h.bytes.val a.val b.val = f) :
    ∃ v, http1.class.part h.bytes (UScalar.cast .Usize a) (UScalar.cast .Usize b) = ok v ∧ sb v = f := by
  obtain ⟨v, view, data⟩ := part_spec h.bytes (UScalar.cast .Usize a) (UScalar.cast .Usize b)
  exact ⟨v, view, by rw [sb, data, Head.cast32, Head.cast32]; exact read⟩

/-- Row `i` gives the name of field `i` back. -/
theorem Chained.name {h : Headers} {src fs} (chain : Chained h src fs) (i : Usize) (inside : i.val < fs.length) :
    ∃ nm, Headers.name h i = ok nm ∧ sb nm = fs[i.val].name := by
  obtain ⟨r, read, eq, _⟩ := chain.rows.read i.val inside
  simp only [Headers.name, Http1BridgeLines.row_spec, read, Option.getD_some, lift, bind_ok]
  rw [eq]
  exact part_of (chain.names.names _ inside).2.2

/-- Row `i` gives the value of field `i` back. -/
theorem Chained.value {h : Headers} {src fs} (chain : Chained h src fs) (i : Usize) (inside : i.val < fs.length) :
    ∃ v, Headers.value h i = ok v ∧ sb v = fs[i.val].value := by
  obtain ⟨r, read, eq, _⟩ := chain.rows.read i.val inside
  simp only [Headers.value, Http1BridgeLines.row_spec, read, Option.getD_some, lift, bind_ok]
  rw [eq]
  exact part_of (chain.lines.value _ inside)

theorem prepare_written {sec rows bytes h fs} (hw : Written e out fs)
    (valid : ∀ f ∈ fs, fieldValueB f.value = true)
    (run : http1.head.written_section e.rows.to_slice e.count = ok (sec, rows))
    (part : http1.class.part out 0#usize e.filled = ok bytes)
    (made : Headers.new bytes (e.rows.from_slice rows).to_slice e.count sec = ok h) :
    ∃ src, Chained h src fs ∧ h.count.val = fs.length := by
  have len : e.count.val ≤ L.val := hw.cnt.symm ▸ hw.tbl
  refine (written_section_spec e.rows.to_slice e.count (by simpa using len)
    (by rw [hw.cnt]; exact hw.small)
    (fun i lt => by rw [hw.cnt] at lt; exact (hw.rows i lt).2.2.1)).elim fun _ rest =>
      rest.elim fun _ spec => ?_
  obtain ⟨sectionRead, index, chained⟩ := spec
  cases Result.ok_injective (sectionRead.symm.trans run)
  obtain ⟨_, view, val⟩ := part_spec out 0#usize e.filled
  cases Result.ok_injective (view.symm.trans part)
  have prefixEq : bytes.val = out.val.take e.filled.val := by
    rw [val, Http1Bridge.range, Http1ChunkLine.if_t ⟨by simp, hw.fit⟩]
    simp
  have same : (e.rows.from_slice rows).to_slice = rows := by
    apply Slice.ext
    rw [Http1Bridge.Encoder.to_slice_val]
    exact Std.Array.from_slice_val _ _ (by rw [chained.length]; simp)
  rw [same, headers_new_eq] at made
  cases Result.ok_injective made
  rw [hw.cnt] at index chained
  refine ⟨e.rows.to_slice, {
    index, rows := chained, values := valid, size := hw.sum.trans (by scalar_tac)
    names := by rw [prefixEq]; exact hw.names
    lines := { length := fun _ _ => rfl, known := fun i hi => (hw.rows i hi).1
               next := fun i hi => (hw.rows i hi).2.1
               le := fun i hi => And.left (And.right (And.right (And.right (hw.rows i hi))))
               fits := ?_, value := ?_ } }, hw.cnt⟩
  · intro i hi
    change _ ≤ bytes.val.length
    rw [prefixEq, List.length_take, Nat.min_eq_left hw.fit]
    exact And.left (And.right (And.right (And.right (And.right (hw.rows i hi)))))
  · intro i hi
    simp only [prefixEq]
    exact And.right (And.right (And.right (And.right (And.right (hw.rows i hi)))))

theorem prepare_counted {sec rows bytes h} (written : Clean e out)
    (run : http1.head.written_section e.rows.to_slice e.count = ok (sec, rows))
    (part : http1.class.part out 0#usize e.filled = ok bytes)
    (made : Headers.new bytes (e.rows.from_slice rows).to_slice e.count sec = ok h) :
    ∃ src fs, Chained h src fs ∧ h.count.val = fs.length := by
  obtain ⟨fs, rows, valid⟩ := written
  obtain ⟨src, chain⟩ := prepare_written rows valid run part made
  exact ⟨src, fs, chain⟩

theorem prepare {sec rows bytes h} (written : Clean e out)
    (run : http1.head.written_section e.rows.to_slice e.count = ok (sec, rows))
    (part : http1.class.part out 0#usize e.filled = ok bytes)
    (made : Headers.new bytes (e.rows.from_slice rows).to_slice e.count sec = ok h) :
    Prepared h := by
  obtain ⟨src, fs, chain, _⟩ := prepare_counted written run part made
  exact ⟨src, fs, chain⟩

end Http1EnginePorts.Sender
