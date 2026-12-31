import Http1Engine.Effect.Http1.RetryAppend
import Http1Engine.Effect.Http1.RetryConnectionOptions

/-! # What the sender checks give over the fields as written

`RetryWritten.lean` says which fields the rows of a head hold. Here each check
that walks the rows gives its answer from those fields. -/

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Spec http1.send

open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} {L : Usize} (api : Knowledge K) {h : Headers} {src : Slice http1.lines.Row}
  {fs : List Field}

/-- Rows whose name is another one add nothing to a combined value. -/
private theorem combined_skip (chain : Chained h src fs) (count : h.count.val = fs.length)
    (nm : Slice U8) (out : alloc.vec.Vec U8) (found : Bool) (i : Usize)
    (other : ∀ f ∈ fs.drop i.val, ciEq f.name (sb nm) = false) :
    Headers.combined_loop h.bytes h.rows h.count h.section nm out found i = ok (out, found) := by
  rw [Headers.combined_loop.eq_1]
  split
  · have inside : i.val < fs.length := by scalar_tac
    obtain ⟨_, read, eq⟩ := chain.name i inside
    obtain ⟨j, inc, step⟩ := usize_add_ok i 1#usize (by scalar_tac)
    rw [List.drop_eq_getElem_cons inside] at other
    have rest := combined_skip chain count nm out found j
      (by rw [step]; exact fun f mem => other f (.tail _ mem))
    have differs := other _ List.mem_cons_self
    cases h
    simp only [read, send_same_spec, eq, differs, inc, bind_ok, Bool.false_eq_true, ↓reduceIte,
      uncurry_apply_pair]
    exact rest
  · rfl
termination_by h.count.val - i.val
decreasing_by scalar_tac

/-- A field that is not in the head has no combined value. -/
theorem combined_absent (chain : Chained h src fs) (count : h.count.val = fs.length) (nm : Slice U8)
    (other : ∀ f ∈ fs, ciEq f.name (sb nm) = false) : Headers.combined h nm = ok none := by
  simp only [Headers.combined, combined_skip chain count nm _ _ 0#usize (by simpa using other),
    bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- The combined value of a field on the first line only is the value of that line. -/
theorem combined_first {f : Field} {rest : List Field} (chain : Chained h src (f :: rest))
    (count : h.count.val = (f :: rest).length) (nm : Slice U8) (same : ciEq f.name (sb nm) = true)
    (other : ∀ g ∈ rest, ciEq g.name (sb nm) = false) :
    ∃ v, Headers.combined h nm = ok (some v) ∧ sb (alloc.vec.Vec.deref v) = f.value := by
  obtain ⟨_, read, eq⟩ := chain.name 0#usize (by simp)
  obtain ⟨v, value, data⟩ := chain.value 0#usize (by simp)
  obtain ⟨out, add, bytes⟩ := append (alloc.vec.Vec.new U8) v (by simp)
  obtain ⟨j, inc, step⟩ := usize_add_ok 0#usize 1#usize (by scalar_tac)
  have skip := combined_skip chain count nm out true j (by rw [step]; simpa using other)
  refine ⟨out, ?_, ?_⟩
  · have busy : 0#usize < h.count := by simp only [List.length_cons] at count; scalar_tac
    cases h
    simp only [List.getElem_cons_zero, UScalar.ofNatCore_val_eq] at eq
    rw [Headers.combined, Headers.combined_loop.eq_1, ite_eq_left busy]
    simp only [read, send_same_spec, eq, same, value, add, inc, skip, bind_ok, uncurry_apply_pair,
      ↓reduceIte, Bool.false_eq_true]
  · simpa [sb, alloc.vec.Vec.deref, bytes] using data

/-- `count_of` counts the lines with that name. -/
private theorem count_rest (chain : Chained h src fs) (count : h.count.val = fs.length)
    (nm : Slice U8) (i n : Usize) (low : n.val ≤ i.val) :
    ∃ out, Headers.count_of_loop h.bytes h.rows h.count h.section nm i n = ok out ∧
      out.val = n.val + countOf (fs.drop i.val) (sb nm) := by
  rw [Headers.count_of_loop.eq_1]
  split
  · have inside : i.val < fs.length := by scalar_tac
    obtain ⟨_, read, eq⟩ := chain.name i inside
    obtain ⟨j, inc, step⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have one : (core.num.Usize.wrapping_add n 1#usize).val = n.val + 1 :=
      wadd_val _ _ (by scalar_tac)
    have hit := count_rest chain count nm j (core.num.Usize.wrapping_add n 1#usize) (by scalar_tac)
    have miss := count_rest chain count nm j n (by scalar_tac)
    rw [List.drop_eq_getElem_cons inside]
    rw [step] at hit miss
    cases h
    simp only [read, send_same_spec, eq, inc, bind_ok]
    cases same : ciEq fs[i.val].name (sb nm) <;>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, countOf, valuesOf, List.filter_cons, same]
    · exact miss
    · obtain ⟨out, run, size⟩ := hit
      exact ⟨out, run, by simp [size, one, countOf, valuesOf]; omega⟩
  · exact ⟨n, rfl, by rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl⟩
termination_by h.count.val - i.val
decreasing_by all_goals scalar_tac

theorem count_of (chain : Chained h src fs) (count : h.count.val = fs.length) (nm : Slice U8) :
    ∃ out, Headers.count_of h nm = ok out ∧ out.val = countOf fs (sb nm) := by
  simpa [Headers.count_of] using count_rest chain count nm 0#usize 0#usize (by simp)

/-- A check of every line passes when it passes each field of the head. -/
theorem fields_pass (chain : Chained h src fs) (count : h.count.val = fs.length)
    (known : ∀ nm v, Http1Spec.Field.mk (sb nm) (sb v) ∈ fs → http1.send.known_field nm v = ok true)
    (i : Usize) :
    http1.send.fields_ok_loop h.bytes h.rows h.count h.section i true = ok true := by
  rw [http1.send.fields_ok_loop.eq_1]
  split
  · have inside : i.val < fs.length := by simp at *; scalar_tac
    obtain ⟨nm, read, called⟩ := chain.name i inside
    obtain ⟨v, value, data⟩ := chain.value i inside
    have good := known nm v (by rw [called, data]; exact List.getElem_mem inside)
    obtain ⟨j, inc, step⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have rest := fields_pass chain count known j
    cases h
    simp only [read, value, good, inc, bind_ok]
    exact rest
  · rfl
termination_by h.count.val - i.val
decreasing_by scalar_tac

/-- Every Date line that has the time of the clock passes. -/
theorem dates_pass (chain : Chained h src fs) (count : h.count.val = fs.length) (now : Slice U8)
    (current : ∀ f ∈ fs, ciEq f.name (str "Date") = true → f.value = sb now) (i : Usize) :
    http1.send.dates_equal_loop h.bytes h.rows h.count h.section now i true = ok true := by
  rw [http1.send.dates_equal_loop.eq_1]
  split
  · have inside : i.val < fs.length := by scalar_tac
    obtain ⟨nm, read, called⟩ := chain.name i inside
    obtain ⟨v, value, data⟩ := chain.value i inside
    have good : (¬ ciEq (sb nm) (str "Date") = true) ∨ v.val = now.val := by
      by_cases date : ciEq (sb nm) (str "Date") = true
      · have eq := current _ (List.getElem_mem inside) (called ▸ date)
        exact .inr (Http1ChunkLine.specBytes_inj (data.trans eq))
      · exact .inl date
    obtain ⟨j, inc, step⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have rest := dates_pass chain count now current j
    have word : sb (Array.to_slice (Array.make 4#usize [68#u8, 97#u8, 116#u8, 101#u8])) =
        str "Date" := by decide +kernel
    cases h
    simp only [read, value, lift, send_same_spec, exact_spec, word, inc, bind_ok]
    rcases good with other | equal
    · simpa [other] using rest
    · simpa [equal] using rest
  · rfl
termination_by h.count.val - i.val
decreasing_by scalar_tac

/-- No name is refused as a repeated one when none is marked as repeated. -/
theorem repeats_pass (k : K) {names : Names L} (indexed : names.indexed = true)
    (single : ∀ k < h.count.val, names.repeated.val[k]? = some false) (i : Usize) :
    http1.send.repeats_loop api k h.bytes h.rows h.count h.section names i true = ok true := by
  rw [http1.send.repeats_loop.eq_1]
  split
  · have inside : i.val < h.count.val := by simp at *; scalar_tac
    have flag : Names.impl.repeated names h i = ok false := by
      simp only [Names.impl.repeated, indexed, ↓reduceIte, lift, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq, Array.val_to_slice, single _ inside,
        bind_ok]
    obtain ⟨j, inc, step⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have rest := repeats_pass k indexed single j
    cases h
    simp only [flag, inc, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact rest
  · rfl
termination_by h.count.val - i.val
decreasing_by scalar_tac

/-- Fields the rules settle need no option of their own in Connection. -/
theorem options_pass (k : K) (chain : Chained h src fs)
    (count : h.count.val = fs.length) (settled : ∀ f ∈ fs, ∀ other,
      connectionSpecificKnown other f.name = true → ciEq f.name (str "Connection") = true)
    (i : Usize) {b : Bool}
    (run : http1.send.connection_fields_loop api k h.bytes h.rows h.count h.section h.bytes h.rows
      h.count h.section i true = ok b) : b = true := by
  rw [http1.send.connection_fields_loop.eq_1] at run
  split at run
  · have inside : i.val < fs.length := by simp at *; scalar_tac
    obtain ⟨nm, read, called⟩ := chain.name i inside
    obtain ⟨j, inc, step⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have later {b} := options_pass (b := b) k chain count settled j
    cases h
    simp only [read, bind_ok] at run
    obtain ⟨_, specific, rest⟩ := bind_eq_ok.mp run
    have query := specific
    simp only [http1.send.connection_specific, lift, send_same_spec, bind_ok] at query
    obtain ⟨other, asked, _⟩ := bind_eq_ok.mp query
    cases Result.ok_injective
      (specific.symm.trans (SendKnowledge.connection_specific_spec api asked))
    have own := settled _ (List.getElem_mem inside) (fun _ => other)
    rw [← called] at own
    have word : sb (Array.to_slice (Array.make 10#usize [67#u8, 111#u8, 110#u8, 110#u8, 101#u8,
        99#u8, 116#u8, 105#u8, 111#u8, 110#u8])) = str "Connection" := by decide +kernel
    simp only [lift, send_same_spec, word, inc, bind_ok] at rest
    split at rest
    · rename_i yes
      simp only [own yes, ↓reduceIte, bind_ok] at rest
      exact later rest
    · simp only [bind_ok] at rest
      exact later rest
  · exact (Result.ok_injective run).symm
termination_by h.count.val - i.val
decreasing_by scalar_tac

end Http1EnginePorts.Sender
