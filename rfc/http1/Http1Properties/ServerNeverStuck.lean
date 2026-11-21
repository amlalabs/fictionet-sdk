import Http1Reference

/-! # A server always has an allowed outcome

`ServerAllowedUnder` is what a server may do with the octets received for the
current request, for every recipient choice, limit, target context, field
definitions, progress, input and connection state. `server_never_stuck`: in
every one of those states some outcome is allowed. When an error with a
required status applies, the error response; when a request with
100-continue is owed an immediate answer, the 100 (Continue) while the
connection is open, and otherwise the request, or an error response, or the
error response the RFC allows for an incomplete request; otherwise closing
(RFC 9112 9.5: "A client, server, or proxy MAY close the transport connection
at any time").
-/

namespace Http1Spec.Properties

open Http1Spec.Ref

/-! ## Errors -/

theorem exact_required (e : RequestError) (h : ErrorExactStatus e ≠ none) :
    ErrorHasRequiredStatus e = true := by
  cases e with
  | framing f => cases f <;> simp_all [ErrorExactStatus, ErrorHasRequiredStatus]
  | _ => simp_all [ErrorExactStatus, ErrorHasRequiredStatus]

theorem required_mandatory (e : RequestError) (h : ErrorHasRequiredStatus e = true) :
    ErrorOptional e = false := by
  cases e with
  | framing f => cases f <;> simp_all [ErrorOptional, ErrorHasRequiredStatus]
  | _ => simp_all [ErrorOptional, ErrorHasRequiredStatus]

/-- Every error has a status its response may carry. -/
theorem statusOk_exists (e : RequestError) : ∃ s, ErrorStatusOk e s := by
  cases e with
  | targetTooLong => exact ⟨414, rfl⟩
  | lengthRequired => exact ⟨411, rfl⟩
  | contentTooLarge => exact ⟨413, rfl⟩
  | expectationFailed => exact ⟨417, rfl⟩
  | framing f => cases f <;> exact ⟨400, by simp [ErrorStatusOk, isErrorStatus]⟩
  | _ => exact ⟨400, by simp [ErrorStatusOk, isErrorStatus, isClientError]⟩

/-! ## A body that has not started -/

theorem recvChunked_empty_not {ch : Choices} {af : Bool} {cb : ChunkedBody} {rest : Bytes}
    {tlen : Nat} : ¬ RecvChunked ch af [] cb rest tlen := by
  rintro ⟨parts, lastRaw, _, tsect, _, endT, h, _⟩
  have := congrArg List.length h
  simp [CRLF] at this

/-- The last chunk alone, "0" CRLF and the empty line, is a chunked body. -/
theorem recvChunked_last (ch : Choices) (af : Bool) :
    RecvChunked ch af (str "0" ++ CRLF ++ CRLF) ⟨[], [], []⟩ [] 0 := by
  refine ⟨[], str "0", str "0", [], [], CRLF, by simp [concat], .nil, by decide, ?_,
    ⟨str "0", [], by simp, by decide, by decide, ⟨[], rfl, .nil⟩⟩, .nil, Or.inl rfl,
    ⟨[], [], [], .nil, rfl, .nil, .nil⟩, rfl⟩
  unfold NormCR
  cases ch.bareCR <;> decide

theorem readBody_none_yet {ch : Choices} {conn : ConnEnd} {kind : BodyKind}
    (hk : contentFollows kind) :
    ¬ ∃ c t r tl, ReadBody ch true conn kind [] c t (some r) tl := by
  rintro ⟨c, t, r, tl, h⟩
  cases kind with
  | length n =>
    have hn : n > 0 := hk
    generalize hs : ([] : Bytes) = s at h
    cases h with
    | length hb =>
      have := congrArg List.length hs
      simp at this
      omega
  | chunked others =>
    generalize hs : ([] : Bytes) = s at h
    cases h with
    | chunked hc =>
      subst hs
      exact recvChunked_empty_not hc
  | _ => exact hk.elim

theorem readBody_can_finish {ch : Choices} {conn : ConnEnd} {kind : BodyKind}
    (hk : contentFollows kind) :
    ∃ ext c t r tl, ReadBody ch true conn kind ([] ++ ext) c t (some r) tl := by
  cases kind with
  | length n =>
    refine ⟨List.replicate n 0, List.replicate n 0, [], [], 0, ?_⟩
    have := ReadBody.length (ch := ch) (allowFold := true) (conn := conn) (rest := [])
      (List.length_replicate (n := n) (a := (0 : UInt8)))
    simpa using this
  | chunked others =>
    exact ⟨_, _, _, _, _, .chunked (recvChunked_last ch true)⟩
  | _ => exact hk.elim

/-- A request whose head is in, waiting for 100 (Continue) with no content
yet, has its body pending. -/
theorem bodyPending_of_expects {ch : Choices} {input : Bytes} (h : expectsContinue ch input) :
    bodyPending ch input .open := by
  obtain ⟨rl, fs, ah, kind, hf, _, _, hfr, hk, rfl⟩ := h
  exact ⟨rl, fs, [], kind, hf, hfr, readBody_none_yet hk, readBody_can_finish hk⟩

/-! ## Delivering a request -/

theorem ciEq_comm (a b : Bytes) : ciEq a b = ciEq b a := by
  unfold ciEq
  exact Bool.beq_comm

theorem valuesOf_append (a b : List Field) (n : Bytes) :
    valuesOf (a ++ b) n = valuesOf a n ++ valuesOf b n := by
  simp [valuesOf, List.filter_append]

/-- RFC 9110 8.6: a Content-Length list of one repeated value can always be
replaced by that value. -/
theorem normalize_exists (fs : List Field) : ∃ nz, NormalizeContentLength True fs nz := by
  classical
  by_cases hN : ∃ n, NeedsClNormalization True fs n
  · obtain ⟨n, hn⟩ := hN
    obtain ⟨_, _, v, es, _, _, hrl, hne, hall⟩ := id hn
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil es hne
    refine ⟨fs.filter (fun f => !ciEq f.name (str "Content-Length")) ++
        [⟨str "Content-Length", e⟩],
      Or.inr ⟨n, e, hn, Fields.list_mem hrl e he, hall e he, ?_, ?_⟩⟩
    · rw [valuesOf_append, ServerOkFacts.valuesOf_filter_self]
      simp [valuesOf, ciEq]
    · intro name hname
      rw [valuesOf_append, ServerOkFacts.valuesOf_filter_other fs _ name hname]
      have : ciEq (str "Content-Length") name = false := by rw [ciEq_comm]; exact hname
      simp [valuesOf, this]
  · exact ⟨fs, Or.inl ⟨hN, rfl⟩⟩

/-- A request whose fields are safe can be delivered: the fields as received
(the Content-Length list replaced by its value where needed), the Host lines
dropped for an absolute-form target, every trailer kept. -/
theorem delivers_exists (defs : FieldDefs) (r : Request)
    (hs : FieldsSafe defs (r.headers ++ r.trailers)) : ∃ d, Delivers defs r d := by
  obtain ⟨nz, hnz⟩ := normalize_exists r.headers
  have hkeep := ServerOkFacts.trailerPartition_keep False r.trailers
  have hmerged : ∀ f ∈ ([] : List Field),
      headerOnlyField f.name = false ∧ defs.mergeable f.name = true :=
    fun f hf => absurd hf List.not_mem_nil
  obtain ⟨m, tg, v, hd, c, cods, ts, hi⟩ := r
  cases tg with
  | absolute u =>
    refine ⟨⟨m, .absolute u, v, nz.filter (fun f => !ciEq f.name (str "Host")), c, cods, ts, hi⟩,
      hs, rfl, rfl, rfl, rfl, ⟨nz, hnz, ?_⟩, rfl, rfl⟩
    exact ⟨⟨ts, [], hkeep, ServerOkFacts.fieldsEquiv_of_values (fun _ _ => rfl), hmerged,
      ServerOkFacts.fieldsEquiv_of_values (fun n hn => ServerOkFacts.valuesOf_filter_other nz _ n
        (by simp at hn; exact hn.1)),
      fun n _ h => absurd rfl h⟩, Or.inl (ServerOkFacts.valuesOf_filter_self nz _)⟩
  | origin p q =>
    exact ⟨⟨m, .origin p q, v, nz, c, cods, ts, hi⟩, hs, rfl, rfl, rfl, rfl,
      ⟨nz, hnz, ts, [], hkeep, ServerOkFacts.fieldsEquiv_of_values (fun _ _ => rfl), hmerged,
        ServerOkFacts.fieldsEquiv_of_values (fun _ _ => rfl), fun n _ h => absurd rfl h⟩, rfl, rfl⟩
  | authority h p =>
    exact ⟨⟨m, .authority h p, v, nz, c, cods, ts, hi⟩, hs, rfl, rfl, rfl, rfl,
      ⟨nz, hnz, ts, [], hkeep, ServerOkFacts.fieldsEquiv_of_values (fun _ _ => rfl), hmerged,
        ServerOkFacts.fieldsEquiv_of_values (fun _ _ => rfl), fun n _ h => absurd rfl h⟩, rfl, rfl⟩
  | asterisk =>
    exact ⟨⟨m, .asterisk, v, nz, c, cods, ts, hi⟩, hs, rfl, rfl, rfl, rfl,
      ⟨nz, hnz, ts, [], hkeep, ServerOkFacts.fieldsEquiv_of_values (fun _ _ => rfl), hmerged,
        ServerOkFacts.fieldsEquiv_of_values (fun _ _ => rfl), fun n _ h => absurd rfl h⟩, rfl, rfl⟩

/-! ## The theorem -/

/-- Among the errors that apply, one that the error branch of
`ServerAllowedUnder` may answer: a mandatory one if any applies, one with a
required status if any applies, one with an exact status if any applies. -/
theorem error_choice (RE : RequestError → Prop) (hex : ∃ e, RE e) :
    ∃ e, RE e ∧ ((¬ ∃ e', RE e' ∧ ErrorOptional e' = false) ∨ ErrorOptional e = false) ∧
      ((¬ ∃ e', RE e' ∧ ErrorHasRequiredStatus e' = true) ∨ ErrorHasRequiredStatus e = true) ∧
      ((¬ ∃ e', RE e' ∧ ErrorExactStatus e' ≠ none) ∨ ErrorExactStatus e ≠ none) := by
  classical
  by_cases hx : ∃ e, RE e ∧ ErrorExactStatus e ≠ none
  · obtain ⟨e, he, hxe⟩ := hx
    have hr := exact_required e hxe
    exact ⟨e, he, Or.inr (required_mandatory e hr), Or.inr hr, Or.inr hxe⟩
  by_cases hr : ∃ e, RE e ∧ ErrorHasRequiredStatus e = true
  · obtain ⟨e, he, hre⟩ := hr
    exact ⟨e, he, Or.inr (required_mandatory e hre), Or.inr hre, Or.inl hx⟩
  by_cases hm : ∃ e, RE e ∧ ErrorOptional e = false
  · obtain ⟨e, he, hme⟩ := hm
    exact ⟨e, he, Or.inr hme, Or.inl hr, Or.inl hx⟩
  · obtain ⟨e, he⟩ := hex
    exact ⟨e, he, Or.inl hm, Or.inl hr, Or.inl hx⟩

/-- In every state a server can be in for the current request, some outcome is
allowed. -/
theorem server_never_stuck (lim : Limits) (ch : Choices) (understood : TransferCoding → Bool)
    (tctx : TargetContext) (defs : FieldDefs) (prog : Progress) (input : Bytes) (conn : ConnEnd) :
    ∃ out, ServerAllowedUnder lim ch understood tctx defs prog input conn out := by
  classical
  have errBranch : (∃ e, RequestErrorAt lim ch understood tctx input conn e) → ∃ e s,
      RequestErrorAt lim ch understood tctx input conn e ∧
      ((¬ ∃ e', RequestErrorAt lim ch understood tctx input conn e' ∧ ErrorOptional e' = false) ∨
        ErrorOptional e = false) ∧
      ((¬ ∃ e', RequestErrorAt lim ch understood tctx input conn e' ∧
          ErrorHasRequiredStatus e' = true) ∨ ErrorHasRequiredStatus e = true) ∧
      ((¬ ∃ e', RequestErrorAt lim ch understood tctx input conn e' ∧ ErrorExactStatus e' ≠ none) ∨
        ErrorExactStatus e ≠ none) ∧
      AnswersError ch input conn e (.reject s none) := fun hex => by
    obtain ⟨e, he, h1, h2, h3⟩ := error_choice _ hex
    obtain ⟨s, hs⟩ := statusOk_exists e
    exact ⟨e, s, he, h1, h2, h3, hs, trivial⟩
  have reqOf : (∃ e, RequestErrorAt lim ch understood tctx input conn e ∧
      ErrorHasRequiredStatus e = true) → ∃ e, RequestErrorAt lim ch understood tctx input conn e :=
    fun ⟨e, he, _⟩ => ⟨e, he⟩
  cases prog with
  | answered =>
    exact ⟨.closeQuietly, by unfold ServerAllowedUnder; dsimp only; exact Or.inl rfl⟩
  | behind =>
    unfold ServerAllowedUnder; dsimp only
    by_cases hreq : ∃ e, RequestErrorAt lim ch understood tctx input conn e ∧
      ErrorHasRequiredStatus e = true
    · obtain ⟨e, s, he, h1, h2, h3, ha⟩ := errBranch (reqOf hreq)
      exact ⟨.reject s none, Or.inr (Or.inl ⟨e, he, h1, h2, h3, ha⟩)⟩
    · exact ⟨.closeQuietly, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hreq, fun h => nomatch h.1⟩)))⟩
  | sent100 =>
    unfold ServerAllowedUnder; dsimp only
    by_cases hreq : ∃ e, RequestErrorAt lim ch understood tctx input conn e ∧
      ErrorHasRequiredStatus e = true
    · obtain ⟨e, s, he, h1, h2, h3, ha⟩ := errBranch (reqOf hreq)
      exact ⟨.reject s none, Or.inr (Or.inl ⟨e, he, h1, h2, h3, ha⟩)⟩
    · exact ⟨.closeQuietly, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hreq, fun h => nomatch h.1⟩)))⟩
  | fresh =>
    unfold ServerAllowedUnder; dsimp only
    by_cases hreq : ∃ e, RequestErrorAt lim ch understood tctx input conn e ∧
      ErrorHasRequiredStatus e = true
    · obtain ⟨e, s, he, h1, h2, h3, ha⟩ := errBranch (reqOf hreq)
      exact ⟨.reject s none, Or.inr (Or.inl ⟨e, he, h1, h2, h3, ha⟩)⟩
    by_cases hx : ¬ expectsContinue ch input
    · exact ⟨.closeQuietly, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hreq, fun h => hx h.2⟩)))⟩
    replace hx : expectsContinue ch input := Classical.not_not.mp hx
    by_cases hany : ∃ e, RequestErrorAt lim ch understood tctx input conn e
    · obtain ⟨e, s, he, h1, h2, h3, ha⟩ := errBranch hany
      exact ⟨.reject s none, Or.inr (Or.inl ⟨e, he, h1, h2, h3, ha⟩)⟩
    have hnm : ¬ ∃ e, RequestErrorAt lim ch understood tctx input conn e ∧
        ErrorOptional e = false :=
      fun ⟨e, he, _⟩ => hany ⟨e, he⟩
    by_cases hopen : conn = .open
    · subst hopen
      obtain ⟨rl, fs, ah, kind, hf, h11, _⟩ := id hx
      exact ⟨.continue100, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, bodyPending_of_expects hx, rl, fs, ah, hf, h11⟩))))))⟩
    by_cases hR : ∃ req rest mc, RecvRequest lim ch input conn req rest mc
    · obtain ⟨req, rest, mc, hr⟩ := hR
      by_cases hsafe : FieldsSafe defs (req.headers ++ req.trailers)
      · obtain ⟨d, hd⟩ := delivers_exists defs req hsafe
        exact ⟨.accept d rest true, Or.inl ⟨req, rest, mc, d, true, hr, hnm, rfl, hd, fun _ => rfl⟩⟩
      · exact ⟨.reject 400 none, Or.inr (Or.inr (Or.inl ⟨hnm, req, rest, mc, 400, hr, hsafe,
          by decide, rfl⟩))⟩
    · exact ⟨.reject 400 none, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hopen, ⟨hR, Or.inl hany⟩, hnm, 400, by decide, rfl⟩))))⟩

end Http1Spec.Properties
