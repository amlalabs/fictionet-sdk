import Http1Engine.Effect.Http1.RetryNames
import Http1SendKnowledge

open Aeneas Aeneas.Std Result fictionet_proto_http1
open http1.send Http1Bridge Http1Spec

set_option autoImplicit false

namespace Http1EnginePorts

variable {K : Type} {L : Usize} (api : Knowledge K) (k : K)

/-- The four knowledge queries used by the trailer checks. -/
structure TrailerCalls : Prop where
  list : ∀ k nm, ∃ b, api.list_based k nm = ok b
  specific : ∀ k nm, ∃ b, api.connection_specific k nm = ok b
  allowed : ∀ k nm, ∃ b, api.trailer_allowed k nm = ok b
  sensitive : ∀ k nm v, ∃ b, api.sensitive_field k nm v = ok b

def HeaderOptions (h : Headers) : Prop :=
  ∀ nm, ∃ b, Headers.option h nm = ok b

def TrailerNames (h : Headers) : Prop :=
  ∀ i : Usize, i.val < h.count.val →
    ∃ nm, Headers.name h i = ok nm ∧ headerOnlyField (sb nm) = false

theorem value_returns (h : Headers) (i : Usize) :
    ∃ v, Headers.value h i = ok v := by
  simp only [Headers.value, Http1BridgeLines.row_spec, lift, bind_ok]
  generalize UScalar.cast _ _ = start
  generalize UScalar.cast _ _ = stop
  obtain ⟨_, run, _⟩ := part_spec h.bytes start stop
  exact ⟨_, run⟩

/-- All the special grammars checked by this function belong to fields
that the writer has already excluded from the trailer section. -/
private theorem known_trailer (nm v : Slice U8) (valid : headerOnlyField (sb nm) = false) :
    http1.send.known_field nm v = ok true := by
  have skip (w : Slice U8) (mem : sb w ∈ headerOnlyNames.map lowerBytes) :
      http1.class.same nm w = ok false := by
    rw [same_spec]
    apply congrArg ok
    apply decide_eq_false
    intro same
    rw [headerOnlyField_lower, ← any_len, same] at valid
    have yes : (headerOnlyNames.map lowerBytes).any (fun c => decide (sb w = c)) = true :=
      List.any_eq_true.mpr ⟨_, mem, decide_eq_true rfl⟩
    exact Bool.noConfusion (yes.symm.trans valid)
  unfold http1.send.known_field
  simp (disch := decide +kernel) only [lift, bind_ok, skip, Bool.false_eq_true,
    ↓reduceIte, not_false_eq_true, decide_true]
  split <;> rfl

private theorem fields_return (t : Headers) (names : TrailerNames t) (i : Usize) (valid : Bool) :
    ∃ b, http1.send.fields_ok_loop t.bytes t.rows t.count t.section i valid = ok b := by
  rw [http1.send.fields_ok_loop.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨nm, read, allowed⟩ := names i (by scalar_tac)
    obtain ⟨v, value⟩ := value_returns t i
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have again := fields_return t names j true
    cases t
    simp only [read, value, known_trailer nm v allowed, inc, bind_ok]
    exact again
  · exact ⟨_, rfl⟩
termination_by t.count.val - i.val
decreasing_by scalar_tac

theorem connections_return (specific : ∀ nm, ∃ b, api.connection_specific k nm = ok b) (h t : Headers)
    (options : HeaderOptions h) (i : Usize) (valid : Bool) :
    ∃ b, http1.send.connection_fields_loop api k h.bytes h.rows h.count h.section
      t.bytes t.rows t.count t.section i valid = ok b := by
  rw [http1.send.connection_fields_loop.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨nm, read⟩ := name_returns t i
    obtain ⟨_, answer⟩ := specific nm
    have query := Http1Rfc.SendKnowledge.connection_specific_spec api answer
    obtain ⟨_, option⟩ := options nm
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have again := connections_return specific h t options j
    cases h
    cases t
    simp only [read, lift, send_same_spec, query, option, bind_ok, inc]
    repeat' split
    all_goals simp only [bind_ok]; exact again _
  · exact ⟨_, rfl⟩
termination_by t.count.val - i.val
decreasing_by scalar_tac

private theorem repeats_return (calls : TrailerCalls api) (h t : Headers)
    (head tail : Names L) (good : NamesValid head) (indexed : tail.indexed = true)
    (i : Usize) (valid : Bool) :
    ∃ b, http1.send.repeats_across_loop api k h.bytes h.rows h.count h.section head
      t.bytes t.rows t.count t.section tail i valid = ok b := by
  rw [http1.send.repeats_across_loop.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨nm, read⟩ := name_returns t i
    obtain ⟨_, find⟩ := names_has_returns good h nm
    obtain ⟨_, query⟩ := calls.list k nm
    have check : ∃ b, http1.send.list_based api k nm = ok b := by
      simp only [http1.send.list_based, lift, send_same_spec, query, bind_ok]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨_, check⟩ := check
    have flag : ∃ b, Names.impl.repeated tail t i = ok b := by
      simp only [Names.impl.repeated, indexed, ↓reduceIte, lift, core.slice.Slice.get,
        core.slice.index.Usize.get, bind_ok]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨_, flag⟩ := flag
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have again := repeats_return calls h t head tail good indexed j
    cases h
    cases t
    simp only [read, find, check, flag, lift, send_same_spec, bind_ok, inc]
    repeat' split
    all_goals simp only [bind_ok]; exact again _
  · exact ⟨_, rfl⟩
termination_by t.count.val - i.val
decreasing_by scalar_tac

private theorem checks_return (calls : TrailerCalls api) (t : Headers)
    (request trace clock valid : Bool) (i : Usize) :
    ∃ b, http1.send.trailers_ok_loop api k t.bytes t.rows t.count t.section
      request trace clock valid i = ok b := by
  rw [http1.send.trailers_ok_loop.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨nm, read⟩ := name_returns t i
    obtain ⟨v, value⟩ := value_returns t i
    obtain ⟨_, allowed⟩ := calls.allowed k nm
    obtain ⟨_, sensitive⟩ := calls.sensitive k nm v
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have again (b : Bool) := checks_return calls t request trace clock b j
    cases t
    simp only [read, value, header_only_spec, allowed, http1.send.trace_field, sensitive, lift,
      send_same_spec, inc, bind_ok]
    repeat' split
    all_goals simp only [bind_ok]; exact again _
  · exact ⟨_, rfl⟩
termination_by t.count.val - i.val
decreasing_by scalar_tac

theorem trailers_return (calls : TrailerCalls api) {h t : Headers} {head tail : Names L}
    (options : HeaderOptions h) (good : NamesValid head) (names : TrailerNames t)
    (indexed : NamesValid tail) (request trace clock : Bool) :
    ∃ b, http1.send.trailers_ok api k h head t tail (request, trace, clock) = ok b := by
  obtain ⟨_, fields⟩ := fields_return t names 0#usize true
  obtain ⟨_, repeats⟩ := repeats_return api k calls h t head tail good indexed.1 0#usize true
  obtain ⟨_, connections⟩ := connections_return api k (calls.specific k) h t options 0#usize true
  simp only [http1.send.trailers_ok, http1.send.fields_ok, http1.send.repeats_across,
    http1.send.connection_options_across, http1.send.connection_fields,
    fields, repeats, connections, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · exact checks_return api k calls t request trace clock true 0#usize

end Http1EnginePorts
