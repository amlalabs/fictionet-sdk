import Http1Engine.Effect.Http1.RetryTrailerWriter
import Http1SendHeadClose

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc.SendHead Http1Rfc.SendBody http1.encoder http1.send
open Http1Bridge.Head (SectionIs RowsAre)

set_option autoImplicit false

namespace Http1EnginePorts

private theorem copied {A : Type} (clone : core.clone.Clone A) (same : ∀ x, clone.clone x = ok x)
    (old : alloc.vec.Vec A) (empty : A) (data : Slice A) :
    ∃ reset next, alloc.vec.Vec.resize clone old 0#usize empty = ok reset ∧
      alloc.vec.Vec.extend_from_slice clone reset data = ok next ∧ next.val = data.val := by
  obtain ⟨reset, clear, size⟩ := Http1ChunkLine.of_spec
    (alloc.vec.Vec.resize_spec clone old 0#usize empty (same _))
  obtain ⟨_, copy, eq, _⟩ := Http1ChunkLine.of_spec
    (Std.List.clone_spec (clone := clone.clone) (l := data.val) (fun x _ => same x))
  have zero : reset.val = [] := by simpa [List.resize] using size
  have fits : reset.length + data.length ≤ Usize.max := by
    simp only [alloc.vec.Vec.length, zero, List.length_nil, Nat.zero_add]
    scalar_tac
  refine ⟨reset, ?_⟩
  simp only [alloc.vec.Vec.extend_from_slice, fits, ↓reduceDIte, copy, bind_tc_ok]
  exact ⟨_, clear, rfl, by simp [eq, zero]⟩

/-- Saving a chunked message copies the written bytes and just the
populated rows. Both vectors have been cleared before they grow. -/
theorem kept_returns (old : Kept) (h : Headers) (fits : h.count.val ≤ h.rows.val.length) :
    ∃ saved, Kept.keep old h = ok saved := by
  refine (copied core.clone.CloneU8 (fun _ => rfl) old.bytes 0#u8 h.bytes).elim fun _ spec => ?_
  obtain ⟨_, reset, extend, _⟩ := spec
  have bound : h.count ≤ h.rows.length := fits
  simp only [Kept.keep, reset, extend, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, bound, ↓reduceIte]
  let lines := Slice.from (h.rows.val.slice 0 h.count.val) (by scalar_tac)
  refine (copied http1.lines.Row.Insts.CoreCloneClone (fun _ => rfl)
    old.rows http1.lines.Row.EMPTY lines).elim fun _ spec => ?_
  obtain ⟨_, clear, fill, _⟩ := spec
  simp only [lines] at fill
  rw [clear, bind_ok, fill, bind_ok]
  exact ⟨_, rfl⟩

private theorem kept_data {old saved : Kept} {h view : Headers}
    (fits : h.count.val ≤ h.rows.val.length)
    (keep : Kept.keep old h = ok saved) (read : Kept.view saved = ok view) :
    view.bytes.val = h.bytes.val ∧ view.rows.val = h.rows.val.take h.count.val ∧
      view.section = h.section := by
  have copiedBytes := copied core.clone.CloneU8 (fun _ => rfl) old.bytes 0#u8 h.bytes
  refine copiedBytes.elim fun _ info => ?_
  obtain ⟨_, reset, extend, contents⟩ := info
  have bound : h.count ≤ h.rows.length := fits
  simp only [Kept.keep, reset, extend, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, bound, ↓reduceIte] at keep
  let lines := Slice.from (h.rows.val.slice 0 h.count.val) (by scalar_tac)
  have copiedRows := copied http1.lines.Row.Insts.CoreCloneClone (fun _ => rfl) old.rows http1.lines.Row.EMPTY lines
  refine copiedRows.elim fun _ info => ?_
  obtain ⟨_, clear, fill, copiedLines⟩ := info
  simp only [lines] at fill copiedLines
  rw [clear, bind_ok, fill, bind_ok] at keep
  cases Result.ok_injective keep
  cases Result.ok_injective read
  simp only [alloc.vec.Vec.deref, Slice.from_val, contents, copiedLines, List.slice]
  simp

variable {K : Type} {L : Usize} (api : Knowledge K)

private theorem kept_options {e : Encoder K L} {out : Slice U8} {fs : List Http1Spec.Field}
    (written : Written e out fs) {sec rows bytes h saved}
    (sectionRun : http1.head.written_section e.rows.to_slice e.count = ok (sec, rows))
    (part : http1.class.part out 0#usize e.filled = ok bytes)
    (made : Headers.new bytes (e.rows.from_slice rows).to_slice e.count sec = ok h)
    (keep : Kept.keep e.accepted h = ok saved) (view : Headers) (read : Kept.view saved = ok view) :
    HeaderOptions view := by
  rw [headers_new_eq] at made
  cases Result.ok_injective made
  have table : e.count.val ≤ L.val := by rw [written.cnt]; exact written.tbl
  obtain ⟨bytesEq, rowsEq, secEq⟩ := kept_data (by simpa using table) keep read
  obtain ⟨_, _, run, facts⟩ := written_section_spec e.rows.to_slice e.count (by simpa using table)
    (by rw [written.cnt]; exact written.small)
    (fun i lt => by rw [written.cnt] at lt; exact And.left (And.right (And.right (written.rows i lt))))
  rw [sectionRun] at run
  cases Result.ok_injective run
  obtain ⟨_, got, data⟩ := part_spec out 0#usize e.filled
  rw [part] at got
  cases Result.ok_injective got
  have bytesView : view.bytes.val = out.val.take e.filled.val := by
    simpa [data, Http1Bridge.range, written.fit] using bytesEq
  have rowsView : view.rows.val = rows.val.take e.count.val := by
    have len := (And.right facts).length
    simp only [Array.val_to_slice] at len
    simpa only [Array.val_to_slice, Std.Array.from_slice_val _ _ (by simpa using len)] using rowsEq
  rw [written.cnt] at facts rowsView
  have linked : RowsAre view.rows view.rows fieldShape (rowsOf e.rows.to_slice) fs.length := by
    refine ⟨rfl, ?_, fun _ _ => rfl⟩
    intro i lt
    rw [rowsView, List.getElem?_take_of_lt lt]
    exact (And.right facts).read i lt
  have lines : Http1Rfc.LinesAre view.bytes.val fieldShape (rowsOf e.rows.to_slice) fs := by
    rw [bytesView]
    refine { length := fun _ _ => rfl, known := fun i lt => (written.rows i lt).1,
             next := fun i lt => (written.rows i lt).2.1, le := ?_, fits := ?_, value := ?_ }
    all_goals
      intro i lt
      have row := And.right (And.right (And.right (written.rows i lt)))
    · exact row.1
    · rw [List.length_take_of_le written.fit]
      exact row.2.1
    · exact row.2.2
  intro nm
  refine ⟨_, Http1Rfc.SendHeadClose.head_option (fs := fs) view ?_ nm⟩
  intro j str pos lt known
  obtain ⟨_, none, join, _⟩ := Http1Rfc.section_known _ _ _ _ _ _ _ (And.left facts)
    linked lines j.val str pos lt known
  obtain ⟨fi, first, size⟩ := Http1Rfc.first_cast sec j
  refine ⟨fi, by rw [secEq]; exact first, ?_⟩
  cases combined : Http1Spec.combinedValue fs str with
  | none => exact size.trans (none.mpr combined)
  | some v => rw [size]; exact join v combined

/-- Only chunked messages can enter the trailer writer, including after
cancelling a refused trailer or finishing a content chunk. -/
def EncoderSafe (e : Encoder K L) (writing : Bool := false) : Prop :=
  ((e.state = .Chunked ∨ e.state = .Chunk ∨ e.state = .Trailers) → SavedHead e) ∧
  (e.state = .Trailers → writing = true)

variable {e next : Encoder K L} {out buf : Slice U8}

private theorem chunked_saved {ctx len fs}
    (written : Written e out fs)
    (run : Encoder.head api e out ctx .Chunked = ok (.Ok len, next, buf)) : SavedHead next := by
  simp only [Encoder.head, written.st, lift, bind_ok, uncurry_apply_pair, ↓reduceIte,
    Array.to_slice_mut, Http1Bridge.Encoder.refuse_eq] at run
  split at run
  · simp at run
  obtain ⟨⟨sec, rows⟩, sectionRun, run⟩ := bind_ok_iff.mp run
  simp only [uncurry_apply_pair] at run
  obtain ⟨bytes, part, run⟩ := bind_ok_iff.mp run
  obtain ⟨h, made, run⟩ := bind_ok_iff.mp run
  have fits : h.count.val ≤ L.val := by
    rw [headers_new_eq] at made
    cases Result.ok_injective made
    simpa [written.cnt] using written.tbl
  obtain ⟨names, built, good, _⟩ := names_build_returns e.head_names h fits
  rw [built, bind_ok] at run
  obtain ⟨facts, _, run⟩ := bind_ok_iff.mp run
  cases valid : facts.valid with
  | false => simp [valid] at run
  | true =>
    simp only [valid, Bool.and_self, ↓reduceIte] at run
    obtain ⟨saved, keep, run⟩ := bind_ok_iff.mp run
    split at run
    · simp at run
    obtain ⟨pair, _, run⟩ := bind_ok_iff.mp run
    generalize pair = result at run
    rcases result with ⟨_ | _, _⟩
    · simp at run
    have eq := Result.ok_injective run
    rw [← (Prod.mk.inj (Prod.mk.inj eq).2).1]
    exact ⟨good, kept_options written sectionRun part made keep⟩

theorem head_safe {ctx kind r} (before : EncoderSafe e)
    (written : kind = http1.head.BodyKind.Chunked → ∃ fs, Written e out fs)
    (run : Encoder.head api e out ctx kind = ok (r, next, buf)) : EncoderSafe next := by
  cases r with
  | Ok n =>
    have state := (head_ok_inv api run).2.2.1
    cases kind with
    | Chunked =>
      obtain ⟨_, start⟩ := written rfl
      exact ⟨fun _ => chunked_saved api start run, by simp [state, kindState]⟩
    | Length n =>
      unfold EncoderSafe
      rw [state]
      simp only [kindState]
      split <;> simp
    | _ => simp [EncoderSafe, state, kindState]
  | Err err =>
    cases state : e.state
    case Head =>
      simp only [Encoder.head, state, lift, bind_ok, uncurry_apply_pair, ↓reduceIte,
        Array.to_slice_mut, Http1Bridge.Encoder.refuse_eq] at run
      suffices next.state = .Head by simp [EncoderSafe, this]
      split at run
      · cases Result.ok_injective run; rfl
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_iff.mp run
      simp only [uncurry_apply_pair] at run
      iterate 6 obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
      split at run
      · cases Result.ok_injective run; rfl
      obtain ⟨pair, _, run⟩ := bind_ok_iff.mp run
      generalize pair = result at run
      rcases result with ⟨_ | _, _⟩
      · cases Result.ok_injective run; rfl
      · cases kind <;> simp at run
        split at run <;> simp at run
    all_goals
      simp only [Encoder.head, state, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
        ↓reduceIte, Http1Bridge.Encoder.refuse_eq, Http1Bridge.Encoder.eta_state e state] at run
      cases Result.ok_injective run
      exact before

end Http1EnginePorts
