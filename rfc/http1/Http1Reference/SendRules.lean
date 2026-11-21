import Http1Reference.SendCheck
import Http1Reference.ChunkLine

/-!
# More sender rules, decided (RFC 9110 2.3, 5.6.3, 5.6.4, 7.2, 9.3.4, 14.4, 15)

The rules the spec's senders grew with the RFC audit (`RequestSendWith`,
`RequestSendRecommended`, `ResponseSendWith`, `ResponseSendRecommended`), each
decided by a function and tied to the spec's own predicate by an `_iff`
theorem: field lines written as a sender SHOULD write them, values without
spare whitespace or quoted-pairs, section sizes within the sender's own
recipient limits, Host first, the fields a 401, 405, 206 and 304 response
carries, and the validators a PUT response leaves out.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## Counting over two sections -/

theorem countOf_append (a b : List Field) (n : Bytes) :
    countOf (a ++ b) n = countOf a n + countOf b n := by
  simp [countOf, valuesOf, List.filter_append]

theorem combined_none_iff (fs : List Field) (n : Bytes) :
    combinedValue fs n = none ↔ countOf fs n = 0 := by
  unfold combinedValue countOf
  cases valuesOf fs n <;> simp

theorem combined_some_count {fs : List Field} {n v : Bytes} (h : combinedValue fs n = some v) :
    countOf fs n > 0 := by
  rcases Nat.eq_zero_or_pos (countOf fs n) with h0 | h0
  · rw [(combined_none_iff fs n).mpr h0] at h
    cases h
  · exact h0

/-! ## Field lines as a sender SHOULD write them (RFC 9112 5.1; RFC 9110 5.6.3) -/

theorem fieldLineOf_spare {f : Field} (h : sendFieldB f = true) :
    FieldLineSpare (fieldLineOf f) f := by
  obtain ⟨hn, hv⟩ := (sendFieldB_iff f).mp h
  exact ⟨rfl, hn, hv⟩

/-- The lines `fieldLinesOf` gives are the lines a sender SHOULD write. -/
theorem sendFieldsSpare_canonical (fs : List Field) (h : fs.all sendFieldB = true) :
    SendFields FieldLineSpare (fieldLinesOf fs) fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact Each2.cons (fieldLineOf_spare h.1) (ih h.2)

/-- A field section written as a sender SHOULD write it is `fieldLinesOf`,
and every field passes the line check. -/
theorem sendFieldsSpare_inv {lines : List Bytes} {fs : List Field}
    (h : SendFields FieldLineSpare lines fs) :
    lines = fieldLinesOf fs ∧ fs.all sendFieldB = true := by
  unfold SendFields at h
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hr _ ih =>
    obtain ⟨hs, hn, hv⟩ := hr
    refine ⟨?_, ?_⟩
    · rw [ih.1, hs]
      rfl
    · rw [List.all_cons, ih.2, Bool.and_true]
      exact (sendFieldB_iff _).mpr ⟨hn, hv⟩

/-! ## Spare values (RFC 9110 5.6.3, 5.6.4) -/

/-- A known field's value has no whitespace or quoted-pair it could do without. -/
def spareFieldB (f : Field) : Bool := !knownSyntaxField f.name || spareValue f.value

theorem spareFields_iff (fs : List Field) : fs.all spareFieldB = true ↔ SpareFields fs := by
  unfold SpareFields spareFieldB
  rw [List.all_eq_true]
  constructor
  · intro h f hf hk
    have := h f hf
    rw [hk] at this
    simpa using this
  · intro h f hf
    cases hk : knownSyntaxField f.name with
    | false => rfl
    | true => simp [h f hf hk]

/-! ## Section sizes (RFC 9110 2.3) -/

def sectionWithinB (maxSection maxLine : Nat) (sect : Bytes) (lines : List Bytes) : Bool :=
  decide (sect.length ≤ maxSection) && lines.all (fun l => decide (l.length ≤ maxLine))

theorem sectionWithinB_iff (maxSection maxLine : Nat) (sect : Bytes) (lines : List Bytes) :
    sectionWithinB maxSection maxLine sect lines = true ↔
      SectionWithin maxSection maxLine sect lines := by
  unfold sectionWithinB SectionWithin
  simp [List.all_eq_true]

/-- The header section `fieldLinesOf` makes of these fields, with its empty
line, and its lines are within these limits. -/
def headSectionWithinB (own : Limits) (fs : List Field) : Bool :=
  sectionWithinB own.maxHeader own.maxFieldLine (joinLines (fieldLinesOf fs) ++ CRLF)
    (fieldLinesOf fs)

/-- The trailer section `fieldLinesOf` makes of these fields and its lines are
within these limits. -/
def trailerSectionWithinB (own : Limits) (fs : List Field) : Bool :=
  sectionWithinB own.maxTrailer own.maxFieldLine (joinLines (fieldLinesOf fs)) (fieldLinesOf fs)

theorem trailerSectionWithinB_nil (own : Limits) : trailerSectionWithinB own [] = true := by
  simp [trailerSectionWithinB, sectionWithinB, fieldLinesOf, joinLines]

/-! ## Host first (RFC 9110 7.2) -/

def hostFirstB : List Field → Bool
  | f :: _ => ciEq f.name (str "Host")
  | [] => false

theorem hostFirstB_iff (fs : List Field) :
    hostFirstB fs = true ↔ ∃ f rest, fs = f :: rest ∧ ciEq f.name (str "Host") = true := by
  cases fs with
  | nil => simp [hostFirstB]
  | cons f rest => simp [hostFirstB]

/-! ## A rule over the names of a list -/

theorem all_guard_iff {α : Type} (l : List α) (g : α → Bool) (P : α → Prop)
    [DecidablePred P] :
    l.all (fun a => !g a || decide (P a)) = true ↔ ∀ a ∈ l, g a = true → P a := by
  rw [List.all_eq_true]
  constructor
  · intro h a ha hg
    have := h a ha
    rw [hg] at this
    simpa using this
  · intro h a ha
    cases hg : g a with
    | false => rfl
    | true => simp [h a ha hg]

/-! ## 401: a challenge (RFC 9110 15.5.2) -/

def challengeB (ctx : ServerSendCtx) (fs : List Field) : Bool :=
  (valuesOf fs (str "WWW-Authenticate")).any ctx.challengeApplies

theorem challengeB_iff (ctx : ServerSendCtx) (fs : List Field) :
    challengeB ctx fs = true ↔
      ∃ v ∈ valuesOf fs (str "WWW-Authenticate"), ctx.challengeApplies v = true := by
  unfold challengeB
  rw [List.any_eq_true]

/-! ## 405: Allow lists the supported methods (RFC 9110 15.5.6) -/

def allowListB (allowed : List Bytes) (fs : List Field) : Bool :=
  match combinedValue fs (str "Allow") with
  | some v =>
    match senderList scanTokenElem v with
    | some ms => ms.all (fun m => decide (m ∈ allowed)) && allowed.all (fun m => decide (m ∈ ms))
    | none => false
  | none => false

theorem allowListB_iff (allowed : List Bytes) (fs : List Field) :
    allowListB allowed fs = true ↔
      ∃ v ms, combinedValue fs (str "Allow") = some v ∧ SenderList token v ms ∧
        (∀ m ∈ ms, m ∈ allowed) ∧ (∀ m ∈ allowed, m ∈ ms) := by
  unfold allowListB
  cases hc : combinedValue fs (str "Allow") with
  | none => simp
  | some v =>
    dsimp only
    cases hp : senderList scanTokenElem v with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro v' ms hv hs
      cases hv
      rw [(senderList_self_iff scanTokenElem_ok v ms).mpr hs] at hp
      cases hp
    | some ms =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨v, ms, rfl, (senderList_self_iff scanTokenElem_ok v ms).mp hp, h1, h2⟩
      · rintro ⟨v', ms', hv, hs, h1, h2⟩
        cases hv
        rw [(senderList_self_iff scanTokenElem_ok v ms').mpr hs] at hp
        cases hp
        exact ⟨h1, h2⟩

/-! ## 206 and 304: the fields of the 200 (RFC 9110 15.3.7, 15.4.5) -/

def fieldsIn200B (ctx : ServerSendCtx) (fs : List Field) : Bool :=
  ctx.fieldsIn200.all (fun n => !sameAsIn200 n || decide (countOf fs n ≥ 1))

theorem fieldsIn200B_iff (ctx : ServerSendCtx) (fs : List Field) :
    fieldsIn200B ctx fs = true ↔
      ∀ n ∈ ctx.fieldsIn200, sameAsIn200 n = true → countOf fs n ≥ 1 :=
  all_guard_iff _ _ _

def representationIn200B (ctx : ServerSendCtx) (fs : List Field) : Bool :=
  ctx.fieldsIn200.all (fun n =>
    !representationHeaderKnown ctx.representationHeader n || decide (countOf fs n ≥ 1))

theorem representationIn200B_iff (ctx : ServerSendCtx) (fs : List Field) :
    representationIn200B ctx fs = true ↔
      ∀ n ∈ ctx.fieldsIn200, representationHeaderKnown ctx.representationHeader n = true →
        countOf fs n ≥ 1 :=
  all_guard_iff _ _ _

/-! ## 206: Content-Range for a single part (RFC 9110 14.4, 15.3.7.1) -/

/-- After the range unit and its SP comes a position, not the `*` of an
unsatisfied-range. -/
def rangeFormB (v : Bytes) : Bool :=
  match v.dropWhile isTchar with
  | _ :: x :: _ => x != bStar
  | _ => false

theorem tchars_of_token {v : Bytes} (h : token v) : v.all isTchar = true := by
  have := (tokenB_iff v).mpr h
  unfold tokenB at this
  simp only [Bool.and_eq_true] at this
  exact this.2

theorem digits_of_length {v : Bytes} (h : contentLengthValue v) :
    ∃ x t, v = x :: t ∧ isDigit x = true := by
  have := (contentLengthValueB_iff v).mpr h
  unfold contentLengthValueB at this
  cases v with
  | nil => simp at this
  | cons x t =>
    simp only [List.all_cons, Bool.and_eq_true] at this
    exact ⟨x, t, rfl, this.2.1⟩

theorem sp_not_tchar : isTchar bSP = false := by decide

theorem digit_not_star : ∀ x : Byte, isDigit x = true → (x != bStar) = true := by decide

/-- What comes after the range unit and its SP. -/
theorem dropWhile_unit {unit rest : Bytes} (hu : token unit) :
    (unit ++ [bSP] ++ rest).dropWhile isTchar = bSP :: rest := by
  have e : unit ++ [bSP] ++ rest = unit ++ bSP :: rest := by simp
  rw [e]
  exact (takeWhile_dropWhile_append isTchar (bSP :: rest)
    (by intro x r h; cases h; exact sp_not_tchar) unit (tchars_of_token hu)).2

/-- A Content-Range value is a range-resp exactly when `rangeFormB` says so. -/
theorem rangeFormB_of {v : Bytes} {cr : ContentRange} (h : ContentRangeValue v cr) :
    rangeFormB v = true ↔ ∃ unit first last complete, cr = .range unit first last complete := by
  rcases h with ⟨unit, first, last, hu, hf, _, ⟨rfl, rfl⟩ | ⟨c, _, rfl, rfl⟩⟩ |
    ⟨unit, c, hu, _, rfl, rfl⟩
  · obtain ⟨x, t, rfl, hx⟩ := digits_of_length hf
    have e : unit ++ [bSP] ++ (x :: t) ++ str "-" ++ last ++ [bSlash, bStar] =
        unit ++ [bSP] ++ (x :: (t ++ str "-" ++ last ++ [bSlash, bStar])) := by simp
    rw [e]
    unfold rangeFormB
    rw [dropWhile_unit hu]
    exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => digit_not_star x hx⟩
  · obtain ⟨x, t, rfl, hx⟩ := digits_of_length hf
    have e : unit ++ [bSP] ++ (x :: t) ++ str "-" ++ last ++ [bSlash] ++ c =
        unit ++ [bSP] ++ (x :: (t ++ str "-" ++ last ++ [bSlash] ++ c)) := by simp
    rw [e]
    unfold rangeFormB
    rw [dropWhile_unit hu]
    exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => digit_not_star x hx⟩
  · have e : unit ++ [bSP, bStar, bSlash] ++ c = unit ++ [bSP] ++ (bStar :: bSlash :: c) := by
      simp
    rw [e]
    unfold rangeFormB
    rw [dropWhile_unit hu]
    constructor
    · intro hb
      simp at hb
    · rintro ⟨_, _, _, _, hc⟩
      cases hc

/-- One Content-Range line, a range-resp. -/
def singleRangeB (fs : List Field) : Bool :=
  match valuesOf fs (str "Content-Range") with
  | [v] => contentRangeB v && rangeFormB v
  | _ => false

/-- With every Content-Range value valid (`KnownFieldsGrammar`), `singleRangeB`
decides RFC 9110 15.3.7.1. -/
theorem singleRangeB_iff (fs : List Field)
    (hk : ∀ v ∈ valuesOf fs (str "Content-Range"), ∃ cr, ContentRangeValue v cr ∧ cr.Valid) :
    singleRangeB fs = true ↔
      ∃ v unit first last complete, valuesOf fs (str "Content-Range") = [v] ∧
        ContentRangeValue v (.range unit first last complete) := by
  unfold singleRangeB
  split
  · rename_i v hv
    rw [Bool.and_eq_true, contentRangeB_iff]
    constructor
    · rintro ⟨⟨cr, hcr, _⟩, hr⟩
      obtain ⟨unit, first, last, complete, rfl⟩ := (rangeFormB_of hcr).mp hr
      exact ⟨v, unit, first, last, complete, hv, hcr⟩
    · rintro ⟨v', unit, first, last, complete, hv', hcr⟩
      rw [hv] at hv'
      cases hv'
      exact ⟨hk v (by rw [hv]; exact List.mem_singleton_self v),
        (rangeFormB_of hcr).mpr ⟨_, _, _, _, rfl⟩⟩
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro v _ _ _ _ hv
    exact absurd hv (hn v)

/-! ## 206: multipart/byteranges (RFC 9110 15.3.7.2) -/

def multipartB (ctx : ServerSendCtx) (fs : List Field) : Bool :=
  !ctx.singleRangeRequest && decide (countOf fs (str "Content-Range") = 0) &&
    match valuesOf fs (str "Content-Type") with
    | [v] => isMultipartByteranges v && ctx.boundaryParam v
    | _ => false

theorem multipartB_iff (ctx : ServerSendCtx) (fs : List Field) :
    multipartB ctx fs = true ↔
      ctx.singleRangeRequest = false ∧ countOf fs (str "Content-Range") = 0 ∧
        ∃ v, valuesOf fs (str "Content-Type") = [v] ∧ isMultipartByteranges v = true ∧
          ctx.boundaryParam v = true := by
  unfold multipartB
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  split
  · rename_i v hv
    rw [Bool.and_eq_true]
    constructor
    · intro h
      exact ⟨v, hv, h⟩
    · rintro ⟨v', hv', h⟩
      rw [hv] at hv'
      cases hv'
      exact h
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro v hv
    exact absurd hv (hn v)

/-! ## PUT: no validators unless saved unchanged (RFC 9110 9.3.4) -/

def noValidatorsB (fs : List Field) : Bool :=
  decide (countOf fs (str "ETag") = 0) && decide (countOf fs (str "Last-Modified") = 0)

theorem noValidatorsB_iff (fs : List Field) :
    noValidatorsB fs = true ↔
      countOf fs (str "ETag") = 0 ∧ countOf fs (str "Last-Modified") = 0 := by
  simp [noValidatorsB]

/-- The rule's condition: a successful response to PUT whose data was not saved
unchanged. -/
def putValidatorRuleB (ctx : ServerSendCtx) (st : Nat) : Bool :=
  ctx.method == str "PUT" && isSuccessful st && !ctx.putSavedUnchanged

theorem putValidatorRuleB_iff (ctx : ServerSendCtx) (st : Nat) :
    putValidatorRuleB ctx st = true ↔
      ctx.method = str "PUT" ∧ isSuccessful st = true ∧ ctx.putSavedUnchanged = false := by
  simp [putValidatorRuleB, and_assoc]

/-- RFC 9110 9.3.4 over the header and trailer sections. -/
theorem putValidators_iff (ctx : ServerSendCtx) (st : Nat) (fs tr : List Field) :
    ((!putValidatorRuleB ctx st || noValidatorsB fs) = true ∧
      (!putValidatorRuleB ctx st || noValidatorsB tr) = true) ↔
      (ctx.method = str "PUT" → isSuccessful st = true → ctx.putSavedUnchanged = false →
        countOf (fs ++ tr) (str "ETag") = 0 ∧ countOf (fs ++ tr) (str "Last-Modified") = 0) := by
  rw [countOf_append, countOf_append]
  cases hr : putValidatorRuleB ctx st with
  | false =>
    simp only [Bool.not_false, Bool.true_or, and_self, true_iff]
    intro h1 h2 h3
    have := (putValidatorRuleB_iff ctx st).mpr ⟨h1, h2, h3⟩
    rw [hr] at this
    cases this
  | true =>
    obtain ⟨h1, h2, h3⟩ := (putValidatorRuleB_iff ctx st).mp hr
    simp only [Bool.not_true, Bool.false_or, noValidatorsB_iff, h1, h2, h3, forall_const]
    omega

/-! ## Chunked bodies a sender writes (RFC 9112 7.1) -/

/-- The chunk for one piece of content: size in hex, no extension, the
octets, CRLF. -/
def chunkOf (p : Bytes) : Bytes := renderChunkSize p.length ++ CRLF ++ p ++ CRLF

theorem chunks_each : ∀ pieces : List Bytes, (∀ p ∈ pieces, p ≠ []) →
    Each2 (ChunkStrict (lit [])) (pieces.map chunkOf)
      (pieces.map (fun p => (⟨[], p⟩ : Chunk)))
  | [], _ => .nil
  | p :: ps, h =>
    .cons ⟨renderChunkSize p.length, rfl, renderChunkSize_ok p.length, h p (by simp)⟩
      (chunks_each ps (fun q hq => h q (by simp [hq])))

theorem chunks_content (pieces : List Bytes) :
    concat ((pieces.map (fun p => (⟨[], p⟩ : Chunk))).map (·.data)) = concat pieces := by
  induction pieces with
  | nil => rfl
  | cons p ps ih =>
    show p ++ concat ((ps.map (fun p => (⟨[], p⟩ : Chunk))).map (·.data)) = p ++ concat ps
    rw [ih]

/-- The chunks of `chunkOf`, a last-chunk and a trailer section are a chunked
body a sender SHOULD write, carrying the pieces and the trailer fields. -/
theorem chunkedSend_of {own : Limits} {pieces : List Bytes} {tr : List Field}
    (hne : ∀ p ∈ pieces, p ≠ []) (htr : tr.all sendFieldB = true)
    (hw : trailerSectionWithinB own tr = true) :
    ∃ cb, ChunkedSend FieldLineSpare own (concat (pieces.map chunkOf) ++
        (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf tr) ++ CRLF)) cb ∧
      cb.content = concat pieces ∧ cb.trailers = tr :=
  ⟨⟨pieces.map (fun p => ⟨[], p⟩), [], tr⟩,
    ⟨pieces.map chunkOf, renderChunkSize 0, fieldLinesOf tr,
      by simp only [List.append_assoc], chunks_each pieces hne, renderChunkSize_last,
      sendFieldsSpare_canonical tr htr, (sectionWithinB_iff _ _ _ _).mp hw⟩,
    chunks_content pieces, rfl⟩

/-- The trailer fields of a chunked body a sender SHOULD write pass the line
check and fit the trailer limits. -/
theorem chunkedSend_trailers {own : Limits} {s : Bytes} {cb : ChunkedBody}
    (h : ChunkedSend FieldLineSpare own s cb) :
    cb.trailers.all sendFieldB = true ∧ trailerSectionWithinB own cb.trailers = true := by
  obtain ⟨_, _, tlines, _, _, _, ht, hw⟩ := h
  obtain ⟨rfl, hs⟩ := sendFieldsSpare_inv ht
  exact ⟨hs, (sectionWithinB_iff _ _ _ _).mpr hw⟩

/-! ## One Transfer-Encoding value, one list of codings (RFC 9112 6.1) -/

theorem sender_unique {tv : Bytes} {a b : List TransferCoding}
    (ha : SenderTransferEncoding tv a) (hb : SenderTransferEncoding tv b) : a = b := by
  rw [← parseSenderTransferEncoding_iff] at ha hb
  rw [ha] at hb
  exact Option.some.inj hb

theorem recv_unique {tv : Bytes} {a b : List TransferCoding}
    (ha : TransferEncodingValue tv a) (hb : TransferEncodingValue tv b) : a = b := by
  rw [← parseTransferEncoding_iff] at ha hb
  rw [ha] at hb
  exact Option.some.inj hb

end Http1Spec.Ref
