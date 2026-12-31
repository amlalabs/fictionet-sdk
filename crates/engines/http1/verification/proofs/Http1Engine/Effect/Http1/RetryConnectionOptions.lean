import Http1Engine.Effect.Http1.RetryWrittenChecks

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Spec http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} (api : Knowledge K)

/-- The two knowledge queries made while checking Connection options. -/
structure ConnectionQueries : Prop where
  specific : ∀ k nm, ∃ b, api.connection_specific k nm = ok b
  endToEnd : ∀ k nm, ∃ b, api.end_to_end k nm = ok b

private theorem classify (calls : ConnectionQueries api) (k : K) (nm : Slice U8) :
    ∃ b, http1.send.end_to_end api k nm = ok b := by
  obtain ⟨_, run⟩ := calls.endToEnd k nm
  exact ⟨_, SendKnowledge.end_to_end_spec api run⟩

/-- The answers for each name, as one function of its octets. -/
private theorem answers (calls : ConnectionQueries api) (k : K) :
    ∃ e : Bytes → Bool, ∀ nm, http1.send.end_to_end api k nm = ok (e (sb nm)) := by
  choose e run using classify api calls k
  refine ⟨Function.extend sb e fun _ => false, fun nm => ?_⟩
  have sb_inj : Function.Injective (sb : Slice U8 → Bytes) := fun _ _ eq =>
    Slice.ext _ _ (Http1ChunkLine.specBytes_inj eq)
  rw [run, sb_inj.extend_apply]

private abbrev options := EndToEnd.Insts.Fictionet_proto_http1Http1FieldMember api

/-- A member of Connection is one token, and its answer is kept. -/
private theorem end_to_end_reads {k : K} {e : Bytes → Bool}
    (answer : ∀ nm, http1.send.end_to_end api k nm = ok (e (sb nm))) (h : Headers) :
    Field.MemberReadsOn (fun m => m.k = k) (options api) h.bytes h.rows Ref.scanTokenElem
      (fun m t => { m with found := e t || m.found }) where
  read m c x r own reads _ _ := by
    obtain ⟨i, token, rest⟩ := Field.token_spec reads
    obtain ⟨size, seg, after⟩ := rest
    obtain ⟨nm, view, data⟩ := part_spec h.bytes c.at i
    have called : sb nm = (x :: r).takeWhile isTchar := by rw [sb, data, ← seg]
    refine ⟨i != c.at, { m with found := e (sb nm) || m.found }, ?_⟩
    refine ⟨{ c with «at» := i }, ?_, ?_, ?_⟩
    · simp only [EndToEnd.Insts.Fictionet_proto_http1Http1FieldMember.member, token, view, own,
        answer, bind_ok, uncurry_apply_pair]
      cases e (sb nm) <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or]
    · rw [Field.bne_usize, size, Ref.scanTokenElem]
      cases (x :: r).takeWhile isTchar <;> simp
    · intro a rest scanned
      rw [Ref.scanTokenElem] at scanned
      split at scanned <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at scanned
      obtain ⟨rfl, rfl⟩ := scanned
      exact ⟨by rw [called], after⟩
  absorb_inv _ _ own := own
  shrink := Field.elemScan_shrink Ref.scanTokenElem_ok

variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

theorem header_options (chain : Chained h src fs) : HeaderOptions h := by
  obtain ⟨i, read, spec⟩ := joined chain _ _ _ CONNECTION_val (by decide) (by decide)
    knownRef_connection
  exact fun nm => ⟨_, SendOption.option_spec h nm i read _ spec⟩

/-- The whole list answers yes when one of its members does. -/
private theorem list_answers {k : K} {e : Bytes → Bool}
    (answer : ∀ nm, http1.send.end_to_end api k nm = ok (e (sb nm))) {i : Usize} {v : Bytes}
    (joined : Field.Joined h.bytes h.rows i.val v) {m : EndToEnd K} (own : m.k = k)
    (fresh : m.found = false) :
    (do
      let (valid, find) ← http1.field.list (options api) h.bytes h.rows i m false
      ok (valid && find.found)) = ok ((Field.listOf false Ref.scanTokenElem v).any (·.any e)) := by
  obtain ⟨last, run, found⟩ := Field.list_spec_on _ (options api) h.bytes h.rows Ref.scanTokenElem _
    (end_to_end_reads api answer h) (Field.elemScan_first Ref.scanTokenElem_ok)
    (Field.elemScan_empty Ref.scanTokenElem_ok) i v joined m own false
  have kept (es : List Bytes) (m : EndToEnd K) :
      (es.foldl (fun m t => { m with found := e t || m.found }) m).found = (es.any e || m.found) := by
    induction es generalizing m with
    | nil => rfl
    | cons t ts ih => rw [List.foldl_cons, ih, List.any_cons]; simp [Bool.or_left_comm, Bool.or_assoc]
  rw [run, bind_ok, uncurry_apply_pair]
  cases list : Field.listOf false Ref.scanTokenElem v with
  | none => rfl
  | some es => simp [found es list, kept, fresh]

/-- Whether Connection names a field that goes beyond this connection. -/
theorem end_to_end (calls : ConnectionQueries api) (k : K) (chain : Chained h src fs) :
    ∃ e : Bytes → Bool, (∀ nm, http1.send.end_to_end api k nm = ok (e (sb nm))) ∧
      Headers.option_end_to_end api h k = ok
        (((combinedValue fs (str "Connection")).bind (Field.listOf false Ref.scanTokenElem)).any
          (·.any e)) := by
  obtain ⟨e, answer⟩ := answers api calls k
  obtain ⟨i, read, spec⟩ := joined chain _ _ _ CONNECTION_val (by decide) (by decide)
    knownRef_connection
  refine ⟨e, answer, ?_⟩
  rw [Headers.option_end_to_end, read, bind_ok]
  cases got : combinedValue fs (str "Connection") with
  | none =>
    rw [got] at spec
    rw [Field.usize_eq_zero spec]
    rfl
  | some v =>
    rw [got] at spec
    rw [Http1ChunkLine.if_f (Field.usize_ne_zero (Field.Joined.ne_zero spec))]
    exact list_answers api answer spec (by rfl) (by rfl)

theorem connection_options (calls : ConnectionQueries api) (k : K) (chain : Chained h src fs) :
    ∃ b, http1.send.connection_options api k h = ok b := by
  obtain ⟨_, fields⟩ := connections_return api k (calls.specific k) h h (header_options chain)
    0#usize true
  obtain ⟨_, _, check⟩ := end_to_end api calls k chain
  simp only [http1.send.connection_options, http1.send.connection_fields, fields, check, bind_ok]
  exact ⟨_, rfl⟩

end Http1EnginePorts.Sender
