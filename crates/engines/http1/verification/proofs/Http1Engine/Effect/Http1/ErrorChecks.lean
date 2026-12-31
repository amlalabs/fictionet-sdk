import Http1Engine.Effect.Http1.ConnectionAnswers
import Http1Engine.Effect.Http1.ErrorFields
import Http1Engine.Effect.Http1.RetrySingleRow
import Http1RfcSendHead.ResponseSpecs
import Http1SendContinue

/-! # The sender checks pass the engine's own error response -/

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Rfc.SendHead Http1Spec Http1Spec.Ref http1.send
open Http1EnginePorts.Sender.errorFields (values_other)

open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} {L : Usize} (api : Knowledge K) {h : Headers} {src : Slice http1.lines.Row}
  {date : Option (Slice U8)} {ctx : http1.send.ServerSendCtx} {status : U16} {kind : http1.head.BodyKind}

/-- What the engine says of the exchange when it answers with an error. -/
structure ErrorContext (ctx : http1.send.ServerSendCtx) (date : Option (Slice U8)) (status : U16)
    (kind : http1.head.BodyKind) : Prop where
  closes : ctx.closes = true
  clock : ctx.clock_now = date
  dated : ctx.has_clock = date.isSome
  length : ctx.get_length = some 0#u64
  error : 400 ≤ status.val
  plain : status ≠ 426#u16
  kind_eq : kind = if sb ctx.method = str "HEAD" then .None else .Length 0#u64

/-- The rows of the error response, and how many there are. -/
structure ErrorRows (h : Headers) (src : Slice http1.lines.Row) (date : Option (Slice U8)) : Prop where
  chain : Chained h src (errorFields (date.map sb))
  count : h.count.val = (errorFields (date.map sb)).length

private theorem absent (rows : ErrorRows h src date) (nm : Slice U8)
    (other : ∀ m ∈ [str "Content-Length", str "Date", str "Connection"], ciEq m (sb nm) = false) :
    Headers.combined h nm = ok none :=
  combined_absent rows.chain rows.count nm (errorFields.names other)

private theorem error_codings (rows : ErrorRows h src date) (v : http1.start.Version) :
    response_codings ctx h v status = ok true := by
  obtain ⟨_, lines, _⟩ := counted rows.chain _ _ _ CONTENT_LENGTH_val (by decide) (by decide) knownRef_cl
  have none_ := absent rows (Array.to_slice (Array.make 17#usize [84#u8, 114#u8, 97#u8, 110#u8,
    115#u8, 102#u8, 101#u8, 114#u8, 45#u8, 69#u8, 110#u8, 99#u8, 111#u8, 100#u8, 105#u8, 110#u8,
    103#u8])) (by decide +kernel)
  simp only [response_codings, lift, exact_spec, Headers.lines, lines, bind_ok, none_]

private theorem error_length (rows : ErrorRows h src date) (own : ErrorContext ctx date status kind) :
    response_length ctx h status = ok true := by
  obtain ⟨_, lines, _⟩ := counted rows.chain _ _ _ CONTENT_LENGTH_val (by decide) (by decide) knownRef_cl
  have word : sb (Array.to_slice (Array.make 14#usize [67#u8, 111#u8, 110#u8, 116#u8, 101#u8,
      110#u8, 116#u8, 45#u8, 76#u8, 101#u8, 110#u8, 103#u8, 116#u8, 104#u8])) =
      str "Content-Length" := by decide +kernel
  obtain ⟨v, found, value⟩ := combined_first rows.chain rows.count _ (by rw [word]; decide +kernel)
    (by rw [word]; exact errorFields.after_length)
  have one : (alloc.vec.Vec.deref v).val.length = 1 := by
    rw [← Http1ChunkLine.specBytes_length]
    change (sb _).length = _
    rw [value]
    decide +kernel
  obtain ⟨table, made, joined⟩ := SendTokenList.single_row_joined (alloc.vec.Vec.deref v) (by omega)
  rw [value] at joined
  obtain ⟨n, read, zero⟩ := Cl.content_length_digits (first := 1#usize) joined (by decide +kernel)
    (by decide +kernel) (by rw [show (str "0").length = 1 by decide +kernel]; scalar_tac)
    core.num.U64.MAX (by rw [show decValue (str "0") = 0 by decide +kernel]; exact Nat.zero_le _)
  have nil : n = 0#u64 := UScalar.eq_of_val_eq (by rw [zero]; decide +kernel)
  have := own.error
  have late : ¬ status < 200#u16 ∧ status ≠ 204#u16 ∧ ¬ status < 300#u16 := by
    refine ⟨by scalar_tac, fun eq => by simp [eq] at this, by scalar_tac⟩
  simp only [response_length, lift, exact_spec, Headers.lines, lines, bind_ok, late, decide_false,
    Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, found, made, read, own.length, nil,
    bne_self_eq_false]
  split <;> rfl

private theorem error_body (own : ErrorContext ctx date status kind) :
    response_body ctx status kind = ok true := by
  have word : sb (Array.to_slice (Array.make 4#usize [72#u8, 69#u8, 65#u8, 68#u8])) = str "HEAD" := by
    decide +kernel
  have head : ctx.method.val = (Array.to_slice (Array.make 4#usize [72#u8, 69#u8, 65#u8, 68#u8])).val ↔
      sb ctx.method = str "HEAD" := by
    rw [← word]
    exact ⟨fun eq => by rw [sb, eq, sb], Http1ChunkLine.specBytes_inj⟩
  simp only [response_body, lift, exact_spec, bind_ok, head, own.kind_eq]
  split
  · rfl
  · rename_i other
    have not_head : sb ctx.method ≠ str "HEAD" := fun eq => other (by simp [eq])
    simp [not_head]

private theorem error_upgrade (rows : ErrorRows h src date) (k : K)
    (own : ErrorContext ctx date status kind) : response_upgrade api k ctx h status = ok true := by
  have late : status ≠ 101#u16 := fun eq => by have := own.error; rw [eq] at this; simp at this
  have none_ := absent rows (Array.to_slice (Array.make 7#usize [85#u8, 112#u8, 103#u8, 114#u8,
    97#u8, 100#u8, 101#u8])) (by decide +kernel)
  simp [response_upgrade, lift, none_, late, own.plain]

/-- Connection names only `close`, which is not a field. -/
private theorem error_options {k : K} {b : Bool} (rows : ErrorRows h src date)
    (run : http1.send.connection_options api k h = ok b) : b = true := by
  obtain ⟨_, fields, rest⟩ := bind_eq_ok.mp run
  obtain ⟨_, further, answer⟩ := bind_eq_ok.mp rest
  obtain ⟨e, meaning, beyond⟩ := end_to_end (total api) (total_queries api) k rows.chain
  have settled (other : Bytes → Bool) : ∀ n ∈ [str "Content-Length", str "Date", str "Connection"],
      connectionSpecificKnown other n = true → ciEq n (str "Connection") = true := by
    have each : ∀ n ∈ [str "Content-Length", str "Date", str "Connection"],
        ciEq n (str "TE") = false ∧ ciEq n (str "Upgrade") = false ∧
        ciEq n (str "Keep-Alive") = false ∧
        (forAllRecipients n = true ∨ ciEq n (str "Connection") = true) := by decide +kernel
    intro n mem specific
    obtain ⟨te, upgrade, keep, free | own⟩ := each n mem
    · simp [connectionSpecificKnown, te, upgrade, keep, free] at specific
    · exact own
  have close : e (str "close") = false := by
    have word : sb (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8, 101#u8])) =
        str "close" := by decide +kernel
    obtain ⟨b, asked⟩ := (total_queries api).endToEnd k (Array.to_slice (Array.make 5#usize [99#u8, 108#u8,
      111#u8, 115#u8, 101#u8]))
    have rule := Result.ok_injective
      ((meaning _).symm.trans (SendKnowledge.end_to_end_spec (total api) asked))
    rw [← word, rule, word]
    cases b <;> decide +kernel
  have list : Field.listOf false scanTokenElem (str "close") = some [str "close"] := by decide +kernel
  rw [errorFields.connection] at beyond
  cases Result.ok_injective ((option_keeps api further).symm.trans beyond)
  cases options_pass api k rows.chain rows.count
    (fun f mem other => errorFields.names (settled other) f mem) 0#usize fields
  simpa [list, close] using (Result.ok_injective answer).symm

private theorem error_connection {k : K} {b : Bool} (rows : ErrorRows h src date)
    (own : ErrorContext ctx date status kind)
    (run : response_connection api k ctx h status = ok b) : b = true := by
  obtain ⟨n, lines, zero⟩ := counted rows.chain _ _ _ UPGRADE_val (by decide) (by decide) knownRef_upgrade
  rw [countOf, values_other (by decide +kernel)] at zero
  obtain ⟨i, read, spec⟩ := joined rows.chain _ _ _ CONNECTION_val (by decide) (by decide)
    knownRef_connection
  rw [errorFields.connection] at spec
  have option (nm : Slice U8) := SendOption.option_spec h nm i read _ spec
  have close : SendOption.optReading (some (str "close")) (sb (Array.to_slice (Array.make 5#usize
      [99#u8, 108#u8, 111#u8, 115#u8, 101#u8]))) = true := by decide +kernel
  have nil : n = 0#usize := UScalar.eq_of_val_eq (by simpa using zero)
  simp only [response_connection, lift, Headers.lines, lines, option, nil, bind_ok] at run
  obtain ⟨_, options, rest⟩ := bind_eq_ok.mp (by simpa using run)
  cases error_options api rows options
  simpa [close, own.closes] using rest.symm

private theorem error_dates (rows : ErrorRows h src date) (own : ErrorContext ctx date status kind) :
    response_dates ctx h status = ok true := by
  obtain ⟨n, counted, size⟩ := count_of rows.chain rows.count
    (Array.to_slice (Array.make 4#usize [68#u8, 97#u8, 116#u8, 101#u8]))
  have word : sb (Array.to_slice (Array.make 4#usize [68#u8, 97#u8, 116#u8, 101#u8])) =
      str "Date" := by decide +kernel
  rw [word, countOf, errorFields.dates] at size
  simp only [response_dates, lift, counted, bind_ok, own.dated, own.clock]
  cases date with
  | none =>
    have zero : n = 0#usize := UScalar.eq_of_val_eq (by simpa using size)
    simp [zero]
  | some now =>
    have one : n = 1#usize := UScalar.eq_of_val_eq (by simpa using size)
    have pass := dates_pass rows.chain rows.count now (fun f mem same => by
      have : f.value ∈ valuesOf (errorFields (some (sb now))) (str "Date") :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, same⟩)
      simpa [errorFields.dates] using this) 0#usize
    simpa [one, dates_equal] using pass

private theorem error_head_pass {k : K} {names : Names L} {b : Bool}
    (indexed : names.indexed = true) (single : ∀ i < h.count.val, names.repeated.val[i]? = some false)
    (rows : ErrorRows h src date) (stamp : ∀ now ∈ date, (parseImfFixdate (sb now)).isSome = true)
    (own : ErrorContext ctx date status kind)
    (run : response_head api k ctx h names (http1.start.Version.HTTP_11, status) kind = ok b) :
    b = true := by
  rw [response_head_connection api k ctx h names http1.start.Version.HTTP_11 status kind rfl
    (.inl (by have := own.error; omega))
    (fields_pass rows.chain rows.count (error_known (by simpa using stamp)) 0#usize)
    (repeats_pass api k indexed single 0#usize) (error_codings rows _) (error_length rows own)
    (error_body own) (error_upgrade api rows k own) (error_dates rows own)] at run
  exact error_connection api rows own run

private theorem error_framed (rows : ErrorRows h src date) :
    http1.encoder.framed_as h.bytes h.rows h.section false (.Length 0#u64) = ok true := by
  obtain ⟨te, first, coded⟩ := joined rows.chain _ _ _ TRANSFER_ENCODING_val (by decide) (by decide)
    knownRef_te
  obtain ⟨cl, at_, spec⟩ := joined rows.chain _ _ _ CONTENT_LENGTH_val (by decide) (by decide)
    knownRef_cl
  rw [combinedValue, values_other (by decide +kernel)] at coded
  rw [errorFields.length] at spec
  obtain ⟨n, read, zero⟩ := Cl.content_length_digits spec (by decide +kernel) (by decide +kernel)
    (by rw [show (str "0").length = 1 by decide +kernel]; scalar_tac)
    core.num.U64.MAX (by rw [show decValue (str "0") = 0 by decide +kernel]; exact Nat.zero_le _)
  have nil : n = 0#u64 := UScalar.eq_of_val_eq (by rw [zero]; decide +kernel)
  simp [http1.encoder.framed_as, http1.head.framing, first, at_, Field.usize_eq_zero coded, read, nil,
    http1.encoder.same_kind]

private theorem error_lists (rows : ErrorRows h src date) (e : http1.encoder.Encoder K L) :
    http1.encoder.Encoder.lists api e h.bytes h.rows h.section = ok true := by
  obtain ⟨i, read, spec⟩ := joined rows.chain _ _ _ CONNECTION_val (by decide) (by decide)
    knownRef_connection
  obtain ⟨j, first, none_⟩ := joined rows.chain _ _ _ EXPECT_val (by decide) (by decide) knownRef_expect
  rw [errorFields.connection] at spec
  rw [combinedValue, values_other (by decide +kernel)] at none_
  have list : Field.listOf true scanTokenElem (str "close") = some [str "close"] := by decide +kernel
  simp [http1.encoder.Encoder.lists, read, first, Field.connection_spec _ _ _ _ spec true, list,
    Field.expect_spec _ _ _ _ none_ true]

private theorem error_ok (rows : ErrorRows h src date) (own : ErrorContext ctx date status kind)
    {e : http1.encoder.Encoder K L} (coded_as : e.status = status) {asked : http1.head.Asked}
    (method : http1.head.asked ctx.method = ok asked) :
    http1.encoder.Encoder.response_ok api e h.bytes h.rows h.section asked kind = ok true := by
  obtain ⟨te, coded, none_⟩ := counted rows.chain _ _ _ TRANSFER_ENCODING_val (by decide) (by decide)
    knownRef_te
  obtain ⟨cl, sized, _⟩ := counted rows.chain _ _ _ CONTENT_LENGTH_val (by decide) (by decide) knownRef_cl
  rw [countOf, values_other (by decide +kernel)] at none_
  have nil : te = 0#usize := UScalar.eq_of_val_eq (by simpa using none_)
  have := own.error
  have late : ¬ status < 200#u16 ∧ ¬ status ≤ 199#u16 ∧ ¬ status < 300#u16 ∧ ¬ status ≤ 299#u16 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
  have other : status ≠ 101#u16 ∧ status ≠ 204#u16 ∧ status ≠ 304#u16 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; simp at this)
  rw [Head.asked_spec] at method
  cases Result.ok_injective method
  have framed := error_framed rows
  have apart : str "CONNECT" ≠ str "HEAD" := by decide +kernel
  by_cases head : sb ctx.method = str "HEAD" <;> [skip; by_cases connect : sb ctx.method = str "CONNECT"] <;>
    simp [http1.encoder.Encoder.response_ok, error_lists api rows e, at_least_11_spec,
      http1.head.bodiless, own.kind_eq, Encoder.same_kind_refl, *]

/-- Every check of the encoder passes the engine's own error response. -/
theorem error_facts {e : http1.encoder.Encoder K L} {facts : http1.encoder.HeadFacts}
    (indexed : e.head_names.indexed = true)
    (single : ∀ i < h.count.val, e.head_names.repeated.val[i]? = some false)
    (rows : ErrorRows h src date) (stamp : ∀ now ∈ date, (parseImfFixdate (sb now)).isSome = true)
    (own : ErrorContext ctx date status kind) (coded_as : e.status = status)
    (version : e.version = http1.start.Version.HTTP_11) (response : e.request = false)
    (run : http1.encoder.Encoder.head_facts api e h e.head_names (.Response ctx) kind = ok facts) :
    facts.valid = true := by
  obtain ⟨asked, method⟩ := SendContinue.asked_ok ctx.method
  rw [head_facts_response_eq, response_facts_eq, method, bind_ok,
    error_ok api rows own coded_as method, bind_ok, version, coded_as, response] at run
  obtain ⟨_, checked, eq⟩ := bind_eq_ok.mp run
  cases error_head_pass api indexed single rows stamp own checked
  cases Result.ok_injective eq
  rfl

end Http1EnginePorts.Sender
