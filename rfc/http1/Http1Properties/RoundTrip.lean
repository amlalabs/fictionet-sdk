import Http1Properties.ListParts
import Http1Properties.Fields
import Http1Shared
import Http1Properties.ResponseMeaning

/-! # What a sender writes, a recipient reads as the same message

RFC 9112 2.1: a message is a start-line, field lines each ending in CRLF, an
empty line, and the body. The sender's rules (`RequestSendOk`,
`ResponseSendOk`) say which octets a sender may write for a message; the
recipient's rules (`RecvRequest`, `RecvResponse`) say how a recipient reads
octets. Here: whatever octets the sender's rules allow for a message, a
recipient with strict choices and limits at least the sender's own (RFC 9110
2.3: a sender keeps within what its own recipient would hold) reads as that
message, with what follows it on the connection left for the next one.
-/

namespace Http1Spec.Properties

open Http1Spec.Ref Http1Spec.Ref.HeadFacts

/-! ## Field lines -/

theorem fieldValue_shape {v : Bytes} (h : fieldValue v) :
    (v = [] ∨ (startsWs v = false ∧ startsWs v.reverse = false)) ∧
      v.all (fun x => isFieldVchar x || isWsp x) = true := by
  have hb := (fieldValueB_iff v).mpr h
  refine ⟨?_, fieldValueB_all hb⟩
  cases v with
  | nil => exact Or.inl rfl
  | cons _ _ => exact Or.inr ⟨fieldValueB_starts hb, fieldValueB_ends hb⟩

/-- A field line a sender writes (RFC 9112 5) is one a strict recipient reads
as the same field. -/
theorem fieldLine_recv {ch : Choices} (hS : StrictLines ch) {s : Bytes} {f : Field}
    (h : FieldLine s f) : RecvFieldLine ch s f := by
  obtain ⟨w1, w2, hs, hn, h1, hv, h2⟩ := h
  obtain ⟨hshape, hall⟩ := fieldValue_shape hv
  refine ⟨w1, f.value, w2, hs, hn, h1, h2, hshape, ?_⟩
  refine (recvFieldValue_reject ch hS.nul hS.ctl _ _).mpr ⟨?_, ?_, hv⟩
  · intro hm
    have := List.all_eq_true.mp hall _ hm
    rw [nul_not_value] at this
    cases this
  · simpa using (trim_of [] f.value [] rfl rfl hshape).symm

theorem tchar_not_line : ∀ x : Byte, isTchar x = true →
    x ≠ bCR ∧ x ≠ bLF ∧ isWsp x = false := by decide

theorem value_not_line : ∀ x : Byte, (isFieldVchar x || isWsp x) = true →
    x ≠ bCR ∧ x ≠ bLF := by decide

/-- The octets of a field line hold no CR or LF, are not empty, and do not
start with whitespace. -/
theorem fieldLine_octets {s : Bytes} {f : Field} (h : FieldLine s f) :
    bCR ∉ s ∧ bLF ∉ s ∧ s ≠ [] ∧ startsWs s = false := by
  obtain ⟨w1, w2, rfl, hn, h1, hv, h2⟩ := h
  obtain ⟨hne, hnall⟩ := (token_iff _).mp hn
  have hvall := (fieldValue_shape hv).2
  have hw1 := (ows_iff _).mp h1
  have hw2 := (ows_iff _).mp h2
  have hx : ∀ x ∈ f.name ++ [bColon] ++ w1 ++ f.value ++ w2, x ≠ bCR ∧ x ≠ bLF := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (((hx | rfl) | hx) | hx) | hx
    · exact ⟨(tchar_not_line x (List.all_eq_true.mp hnall x hx)).1,
        (tchar_not_line x (List.all_eq_true.mp hnall x hx)).2.1⟩
    · decide
    · have := List.all_eq_true.mp hw1 x hx
      exact value_not_line x (by simp [this])
    · exact value_not_line x (List.all_eq_true.mp hvall x hx)
    · have := List.all_eq_true.mp hw2 x hx
      exact value_not_line x (by simp [this])
  refine ⟨fun hm => (hx _ hm).1 rfl, fun hm => (hx _ hm).2 rfl, ?_, ?_⟩
  · intro he
    exact hne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp
      (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).1
  · cases hname : f.name with
    | nil => exact absurd hname hne
    | cons y r =>
      have hy := (tchar_not_line y (List.all_eq_true.mp hnall y (by rw [hname]; simp))).2.2
      simpa [startsWs] using hy

theorem each2_fieldLine_octets {lines : List Bytes} {fs : List Field} (h : Each2 FieldLine lines fs) :
    ∀ l ∈ lines, bCR ∉ l ∧ bLF ∉ l ∧ l ≠ [] ∧ startsWs l = false := by
  induction h with
  | nil => intro l hl; cases hl
  | cons hl _ ih =>
    intro l hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact fieldLine_octets hl
    · exact ih l hm

theorem unfold_mono {kept logical : List Bytes} (h : Unfold false kept logical) (f : Bool) :
    Unfold f kept logical := by
  induction h with
  | nil => exact .nil
  | line hl hc hr hf hk hks _ ih =>
    refine .line hl hc hr ?_ hk hks ih
    rcases hf with hf | hf
    · cases hf
    · exact Or.inr hf

/-- A field section a sender writes is read, line for line, as the same
fields, whether or not the recipient replaces obs-fold (there is none). -/
theorem sendFields_recv {ch : Choices} (hS : StrictLines ch) (a f : Bool) {lines : List Bytes}
    {fs : List Field} (h : SendFields FieldLine lines fs) :
    RecvFieldSectionL ch a f lines lines lines fs := by
  have ho := each2_fieldLine_octets h
  refine (recvFieldSectionL_lines ch hS a f lines lines lines fs).mpr
    ⟨rfl, fun l hl => ?_, unfold_mono ((unfold_false_iff lines lines).mpr
      ⟨rfl, fun l hl => (ho l hl).2.2.2⟩) f, ?_⟩
  · simpa using (ho l hl).1
  · exact (each2_recvFieldLine ch hS lines fs).mp (each2_imp (fun _ _ => fieldLine_recv hS) h)

theorem goodLines_of {lines : List Bytes} {fs : List Field} (h : Each2 FieldLine lines fs) :
    GoodLines lines :=
  fun l hl => ⟨(each2_fieldLine_octets h l hl).2.2.1, (each2_fieldLine_octets h l hl).2.1⟩

/-! ## Octets that hold no line end -/

/-- Octets with no CR and no LF. -/
def NoLineEnd (s : Bytes) : Prop := ∀ x ∈ s, x ≠ bCR ∧ x ≠ bLF

theorem noLineEnd_append {a b : Bytes} (ha : NoLineEnd a) (hb : NoLineEnd b) : NoLineEnd (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem noLineEnd_of_all {p : Byte → Bool} (hp : ∀ x, p x = true → x ≠ bCR ∧ x ≠ bLF) {s : Bytes}
    (h : s.all p = true) : NoLineEnd s :=
  fun x hx => hp x (List.all_eq_true.mp h x hx)

theorem noLineEnd_lit (y : Byte) (hy : y ≠ bCR ∧ y ≠ bLF) : NoLineEnd [y] := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact hy

theorem noLineEnd_token {s : Bytes} (h : token s) : NoLineEnd s :=
  noLineEnd_of_all (fun x hx => ⟨(tchar_not_line x hx).1, (tchar_not_line x hx).2.1⟩)
    ((token_iff s).mp h).2

theorem qdtext_not_line : ∀ x : Byte, isQdtext x = true → x ≠ bCR ∧ x ≠ bLF := by decide
theorem pairChar_not_line : ∀ x : Byte, isQuotedPairChar x = true → x ≠ bCR ∧ x ≠ bLF := by decide

theorem quotedBody_noLineEnd {b v : Bytes} (h : QuotedBody b v) : NoLineEnd b := by
  induction h with
  | nil => intro x hx; cases hx
  | qdtext hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact qdtext_not_line _ hx
    · exact ih y hy
  | pair hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · decide
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact pairChar_not_line _ hx
      · exact ih y hy

theorem tokenOrQuoted_noLineEnd {raw v : Bytes} (h : TokenOrQuoted raw v) : NoLineEnd raw := by
  rcases h with ⟨ht, _⟩ | ⟨b, rfl, hb⟩
  · exact noLineEnd_token ht
  · exact noLineEnd_append (noLineEnd_append (noLineEnd_lit _ (by decide)) (quotedBody_noLineEnd hb))
      (noLineEnd_lit _ (by decide))

/-! ## Chunk lines -/

theorem bws_nil : BWS [] := (ows_iff []).mpr rfl

/-- What a sender writes for a chunk extension (no BWS) a recipient reads the
same way (BWS allowed). -/
theorem chunkExtItem_recv {s : Bytes} {e : ChunkExt} (h : ChunkExtItem (lit []) s e) :
    ChunkExtItem BWS s e ∧ NoLineEnd s := by
  obtain ⟨w1, w2, vpart, rfl, rfl, rfl, hn, hv⟩ := h
  rcases hv with ⟨rfl, hnone⟩ | ⟨w3, w4, raw, v, rfl, rfl, rfl, hr, hsome⟩
  · refine ⟨⟨[], [], [], rfl, bws_nil, bws_nil, hn, Or.inl ⟨rfl, hnone⟩⟩, ?_⟩
    simp only [List.nil_append, List.append_nil]
    exact noLineEnd_append (noLineEnd_lit _ (by decide)) (noLineEnd_token hn)
  · refine ⟨⟨[], [], [] ++ [bEq] ++ [] ++ raw, rfl, bws_nil, bws_nil, hn,
      Or.inr ⟨[], [], raw, v, rfl, bws_nil, bws_nil, hr, hsome⟩⟩, ?_⟩
    simp only [List.nil_append]
    exact noLineEnd_append (noLineEnd_append (noLineEnd_lit _ (by decide)) (noLineEnd_token hn))
      (noLineEnd_append (noLineEnd_lit _ (by decide)) (tokenOrQuoted_noLineEnd hr))

theorem chunkExts_recv {s : Bytes} {es : List ChunkExt} (h : ChunkExts (lit []) s es) :
    ChunkExts BWS s es ∧ NoLineEnd s := by
  obtain ⟨parts, rfl, he⟩ := h
  induction he with
  | nil => exact ⟨⟨[], rfl, .nil⟩, fun x hx => by cases hx⟩
  | @cons a e rest es' ha _ ih =>
    obtain ⟨⟨ps, hps, hps'⟩, hn⟩ := ih
    obtain ⟨hi, hin⟩ := chunkExtItem_recv ha
    have hc : concat (a :: rest) = a ++ concat rest := rfl
    refine ⟨⟨a :: ps, by rw [hc, hps]; rfl, .cons hi hps'⟩, ?_⟩
    rw [hc]
    exact noLineEnd_append hin hn

theorem hexdig_not_line : ∀ x : Byte, isHexdig x = true → x ≠ bCR ∧ x ≠ bLF := by decide

theorem chunkSizeLine_recv {line : Bytes} {n : Nat} {es : List ChunkExt}
    (h : ChunkSizeLine (lit []) line n es) : ChunkSizeLine BWS line n es ∧ NoLineEnd line := by
  obtain ⟨sz, ext, rfl, hsz, hv, hext⟩ := h
  obtain ⟨hext', hn⟩ := chunkExts_recv hext
  refine ⟨⟨sz, ext, rfl, hsz, hv, hext'⟩, noLineEnd_append ?_ hn⟩
  have hall : sz.all isHexdig = true := by
    obtain ⟨k, _, hk⟩ := hsz
    exact rep_oneOf_all isHexdig k sz hk
  exact noLineEnd_of_all hexdig_not_line hall

theorem lastChunkLine_recv {line : Bytes} {es : List ChunkExt}
    (h : LastChunkLine (lit []) line es) : LastChunkLine BWS line es ∧ NoLineEnd line := by
  obtain ⟨zs, ext, rfl, hne, hz, hext⟩ := h
  obtain ⟨hext', hn⟩ := chunkExts_recv hext
  refine ⟨⟨zs, ext, rfl, hne, hz, hext'⟩, noLineEnd_append ?_ hn⟩
  exact noLineEnd_of_all (p := (· == bZero)) (by decide) hz

/-! ## Chunked bodies -/

theorem chunkStrict_recv {ch : Choices} (hS : StrictLines ch) {p : Bytes} {c : Chunk}
    (h : ChunkStrict (lit []) p c) : RecvChunk ch p c := by
  obtain ⟨line, rfl, hsz, hne⟩ := h
  obtain ⟨hsz', hn⟩ := chunkSizeLine_recv hsz
  exact ⟨line, line, rfl, fun hm => (hn _ hm).2 rfl,
    (Ref.normCR_reject hS.cr _ _).mpr ⟨fun hm => (hn _ hm).1 rfl, rfl⟩, hsz', hne⟩

/-- RFC 9112 7.1: a chunked body a sender writes is read by a strict recipient
as the same chunks, last-chunk extensions and trailer fields, with what
follows it left for the next message. -/
theorem chunkedSend_recv {ch : Choices} (hS : StrictLines ch) (f : Bool) {own : Limits} {s : Bytes}
    {cb : ChunkedBody} (h : ChunkedSend FieldLine own s cb) (more : Bytes) :
    ∃ tlines, RecvChunked ch f (s ++ more) cb more (joinLines tlines).length ∧
      ChunkedTrailerLines ch (s ++ more) tlines ∧
      RecvFieldSectionL ch false f tlines tlines tlines cb.trailers ∧
      SectionWithin own.maxTrailer own.maxFieldLine (joinLines tlines) tlines := by
  obtain ⟨parts, last, tlines, rfl, hp, hl, ht, hw⟩ := h
  have hparts : Each2 (RecvChunk ch) parts cb.chunks :=
    each2_imp (fun _ _ hc => chunkStrict_recv hS hc) hp
  obtain ⟨hlast, hn⟩ := lastChunkLine_recv hl
  have hlines := lines_joinLines ch tlines (goodLines_of ht)
  have hsec := sendFields_recv hS false f ht
  obtain ⟨norms, h1, h2, h3, h4⟩ := hsec
  have hnolf : bLF ∉ last := fun hm => (hn _ hm).2 rfl
  have hnorm : NormCR ch last last := (Ref.normCR_reject hS.cr _ _).mpr ⟨fun hm => (hn _ hm).1 rfl, rfl⟩
  have he : concat parts ++ last ++ CRLF ++ joinLines tlines ++ CRLF ++ more =
      concat parts ++ last ++ CRLF ++ joinLines tlines ++ CRLF ++ more := rfl
  refine ⟨tlines, ⟨parts, last, last, joinLines tlines, tlines, CRLF, he, hparts, hnolf, hnorm, hlast,
    hlines, Or.inl rfl, ⟨norms, tlines, tlines, h1, h2, h3, h4⟩, rfl⟩,
    ⟨parts, cb.chunks, last, last, cb.lastExts, joinLines tlines, CRLF, more, he, hparts, hnolf,
      hnorm, hlast, hlines, Or.inl rfl⟩, ⟨norms, h1, h2, h3, h4⟩, hw⟩

/-! ## The request head -/

theorem version_no_lf {v : Version} (hv : v.Valid) : bLF ∉ v.render := by
  rw [version_render]
  have h1 := (digit_enc (d := v.major) (Nat.lt_succ_of_le hv.1)).1
  have h2 := (digit_enc (d := v.minor) (Nat.lt_succ_of_le hv.2)).1
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  all_goals first
    | exact absurd h (by decide)
    | (rw [← h] at h1; exact absurd h1 (by decide))
    | (rw [← h] at h2; exact absurd h2 (by decide))

/-- A rendered request-line holds no LF. -/
theorem requestLine_no_lf {rl : RequestLine} (hv : rl.Valid) : bLF ∉ rl.render := by
  obtain ⟨m, tg, v⟩ := rl
  obtain ⟨hm, htv, hvv, _⟩ := hv
  have ht := target_render_avoids (Or.inr (Or.inr rfl)) tg htv
  intro h
  simp only [RequestLine.render, List.mem_append, List.mem_singleton] at h
  rcases h with (((h | h) | h) | h) | h
  · exact (noLineEnd_token hm _ h).2 rfl
  · exact absurd h (by decide)
  · exact ht h
  · exact absurd h (by decide)
  · exact version_no_lf hvv h

/-- The head a sender writes: start-line, CRLF, field lines with their CRLF,
CRLF. A strict recipient splits it into the same start-line and field lines. -/
theorem head_split {ch : Choices} (isServer : Bool) {start : Bytes}
    (hs : start ≠ []) (hlf : bLF ∉ start) {lines : List Bytes} {fs : List Field}
    (hl : Each2 FieldLine lines fs) (rest : Bytes) :
    HeadSplit ch isServer (start ++ CRLF ++ joinLines lines ++ CRLF ++ rest) start lines rest := by
  refine ⟨⟨[], 0, CRLF, joinLines lines, CRLF, ?_, rfl, Nat.zero_le _, ?_, ?_, hlf, Or.inl rfl,
    lines_joinLines ch lines (goodLines_of hl), Or.inl rfl⟩, hs⟩
  · simp [concat]
  · intro e he
    simp at he
  · intro h
    exact absurd h hs

/-- RFC 9112 2.1: the field section starts after the request-line's CRLF. -/
theorem headFieldBytes_of {ch : Choices} (hS : StrictLines ch) {start : Bytes} {y : Byte}
    {r : Bytes} (hs : start = y :: r) (hy : y ≠ bCR) (hlf : bLF ∉ start) (X : Bytes) :
    headFieldBytes ch (start ++ CRLF ++ X) = X := by
  unfold headFieldBytes
  have hstop : Stops ch (start ++ CRLF ++ X) := by
    refine ⟨?_, ?_⟩
    · subst hs
      cases r with
      | nil => simp [CRLF, hy]
      | cons z t => simp [CRLF, hy]
    · rw [hS.lf]
      rfl
  rw [dropEmptyLines_stops _ hstop]
  have e : start ++ CRLF ++ X = (start ++ [bCR]) ++ bLF :: X := by simp [CRLF]
  have hlf' : bLF ∉ start ++ [bCR] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hlf, by decide⟩
  rw [e, dropWhile_neLF_append X hlf']
  rfl

/-- RFC 9112 3.2: the Host value a client sends for a valid target URI is a
Host field value. -/
theorem hostValue_hostInfo {u : AbsUri} (hu : u.Valid) : hostValue u.hostInfo := by
  unfold AbsUri.hostInfo
  obtain ⟨_, hpa, _⟩ := hu
  cases ha : u.authority with
  | none =>
    exact (hostValue_iff []).mpr ⟨[], none, rfl, Or.inr (Or.inr (Or.inl (star_nil _))),
      fun _ h => by cases h⟩
  | some a =>
    rw [ha] at hpa
    obtain ⟨⟨_, hh, hp⟩, _⟩ := hpa
    refine (hostValue_iff _).mpr ⟨a.host, a.port, ?_, hh, fun d hd => ?_⟩
    · simp only [Option.map_some, Option.getD_some, Authority.withoutUserinfo]
      rw [render_authority]
      rfl
    · exact (star_oneOf_iff isDigit d).mp (hp d hd)

/-- The Content-Length a sender writes is read as its value. -/
theorem contentLengthF_of {ch : Choices} {fs : List Field} {v : Bytes}
    (hc : combinedValue fs (str "Content-Length") = some v) (hv : contentLengthValue v) :
    contentLengthF ch fs = .value (decValue v) := by
  unfold contentLengthF
  rw [hc]
  exact ((Fields.contentLengthOf_iff ch v _).mp (Or.inl ⟨hv, rfl⟩)).symm

/-- RFC 9112 2, 3, 5, 6, 7: the octets a client may write for a request
(`RequestSendOk`) are read by a server with strict choices and limits at
least the client's own (RFC 9110 2.3), and a request-target no longer than it
reads, as the same request: the same method, target, version, header fields,
content, codings and trailer fields, with the host information the server
derives from them (`hostInfoOf`), and with the octets after it left for the
next request. -/
theorem request_roundTrip {ctx : ClientSendCtx} {req : Request} {bytes : Bytes}
    (h : RequestSendOk ctx req bytes) {lim : Limits} {ch : Choices} (hS : StrictServer ch)
    (hline : ctx.ownLimits.maxFieldLine ≤ lim.maxFieldLine)
    (hhead : ctx.ownLimits.maxHeader ≤ lim.maxHeader)
    (htrail : ctx.ownLimits.maxTrailer ≤ lim.maxTrailer)
    (htarget : req.target.render.length ≤ lim.maxTarget) (conn : ConnEnd) (more : Bytes) :
    RecvRequest lim ch (bytes ++ more) conn
      { req with hostInfo := hostInfoOf req.target req.headers } more
      (closeRequired ch req.version req.headers) := by
  obtain ⟨lines, body, hb, hrv, _, huv, huh, hfs, _, _, hhost, _, htg, hte, hnte, _, _, _, _,
    hbody, _, _, _, _, _, _, _, hwithin⟩ := h
  subst hb
  have hSL := hS.toStrictLines
  have hfold := ServerOkFacts.foldAllowed_false hS
  have hm : token req.method := hrv.1
  obtain ⟨hmne, hmall⟩ := (token_iff _).mp hm
  obtain ⟨y, r, hmy⟩ : ∃ y r, req.method = y :: r := by
    cases hmeth : req.method with
    | nil => exact absurd hmeth hmne
    | cons y r => exact ⟨y, r, rfl⟩
  have hy : isTchar y = true := List.all_eq_true.mp hmall y (by rw [hmy]; simp)
  set rl : RequestLine := ⟨req.method, req.target, req.version⟩ with hrl
  have hstart : rl.render = y :: (r ++ [bSP] ++ req.target.render ++ [bSP] ++ req.version.render) := by
    simp [rl, RequestLine.render, hmy]
  have hne : rl.render ≠ [] := by rw [hstart]; simp
  have hnolf := requestLine_no_lf hrv
  have hinput : rl.render ++ CRLF ++ joinLines lines ++ CRLF ++ body ++ more =
      rl.render ++ CRLF ++ joinLines lines ++ CRLF ++ (body ++ more) := by simp
  -- the head
  have hsplit := head_split (ch := ch) true hne hnolf hfs (body ++ more)
  have hrecvRL : RecvRequestLine ch rl.render rl :=
    ⟨hrv, Or.inl ⟨rl.render, (Ref.normCR_reject hSL.cr _ _).mpr ⟨requestLine_no_cr hrv, rfl⟩, rfl⟩⟩
  have hsec := sendFields_recv hSL true false hfs
  have hlines : FieldLinesWithin lim.maxFieldLine lines lines := by
    intro l hl
    have hl' : l ∈ lines := by simpa using hl
    exact Nat.le_trans (hwithin.2 l hl') hline
  have hsize : (headFieldBytes ch (rl.render ++ CRLF ++ joinLines lines ++ CRLF ++ body ++ more)).length -
      (body ++ more).length ≤ lim.maxHeader := by
    rw [hinput, show rl.render ++ CRLF ++ joinLines lines ++ CRLF ++ (body ++ more) =
      rl.render ++ CRLF ++ (joinLines lines ++ CRLF ++ (body ++ more)) by simp,
      headFieldBytes_of hSL hstart (tchar_not_line y hy).1 hnolf]
    have := hwithin.1
    simp only [List.length_append] at this ⊢
    omega
  have hhostok : HostOk req.version req.headers := by
    refine ⟨fun _ => ?_, ?_, ?_⟩
    · unfold countOf
      rw [hhost]
      simp
    · unfold countOf
      rw [hhost]
      simp
    · intro v hv
      rw [hhost, List.mem_singleton] at hv
      subst hv
      exact hostValue_hostInfo huv
  have hport : ∀ hh p, rl.target = .authority hh p → connectPortValid p := by
    intro hh p ht
    simp only [rl] at ht
    rw [ht] at htg
    exact htg.2.1
  have hhttp : ∀ u, rl.target = .absolute u → u.httpHostOk := by
    intro u ht
    simp only [rl] at ht
    rw [ht] at htg
    obtain ⟨_, _, rfl, _⟩ := htg
    exact huh
  -- framing and body
  have key : ∃ kind tlen, Framing ch ⟨true, [], 0, req.headers⟩ (.ok kind) ∧
      ReadBody ch false conn kind (body ++ more) req.content req.trailers (some more) tlen ∧
      req.codings = codingsOf kind ∧ tlen ≤ lim.maxTrailer ∧
      (∀ others, kind = .chunked others → ∃ tlines kept logical,
        ChunkedTrailerLines ch (body ++ more) tlines ∧
        RecvFieldSectionL ch false false tlines kept logical req.trailers ∧
        FieldLinesWithin lim.maxFieldLine kept logical) := by
    have hbody' := hbody
    unfold SendBody at hbody'
    cases hte' : combinedValue req.headers (str "Transfer-Encoding") with
    | some tv =>
      obtain ⟨_, _, hcl0, tcs, hsend, _, hfin⟩ := hte tv hte'
      rw [hte'] at hbody'
      obtain ⟨tcs', hsend', hif⟩ := hbody'
      have := sender_unique hsend hsend'
      subst this
      rw [hfin] at hif
      simp only [↓reduceIte] at hif
      obtain ⟨hcod, cb, hcs, hcc, hct⟩ := hif
      obtain ⟨tlines, hrc, hctl, hts, hsw⟩ := chunkedSend_recv hSL false hcs more
      have hp : parseTransferEncoding tv = some tcs :=
        (parseTransferEncoding_iff tv tcs).mpr (senderTransferEncoding_recv hsend)
      refine ⟨.chunked tcs.dropLast, (joinLines tlines).length, ?_, ?_, hcod, ?_, ?_⟩
      · refine (framingF_iff _ _ _).mpr ?_
        unfold framingF
        simp [hte', hcl0, hp, hfin]
      · rw [← hcc, ← hct]
        exact ReadBody.chunked hrc
      · exact Nat.le_trans hsw.1 htrail
      · intro _ _
        refine ⟨tlines, tlines, tlines, hctl, hct ▸ hts, ?_⟩
        intro l hl
        have hl' : l ∈ tlines := by simpa using hl
        exact Nat.le_trans (hsw.2 l hl') hline
    | none =>
      obtain ⟨hcne, hclv⟩ := hnte hte'
      rw [hte'] at hbody'
      obtain ⟨hcod, hbc, htrl⟩ := hbody'
      cases hcl : combinedValue req.headers (str "Content-Length") with
      | some v =>
        obtain ⟨hv, hlen⟩ := hclv v hcl
        refine ⟨.length req.content.length, 0, ?_, ?_, hcod, Nat.zero_le _, fun _ h => by cases h⟩
        · refine (framingF_iff _ _ _).mpr ?_
          unfold framingF
          simp [hte', contentLengthF_of hcl hv, hlen]
        · rw [hbc, htrl]
          exact ReadBody.length rfl
      | none =>
        have hc0 : req.content = [] :=
          Classical.byContradiction fun hne' => hcne hne' hcl
        refine ⟨.none, 0, ?_, ?_, hcod, Nat.zero_le _, fun _ h => by cases h⟩
        · refine (framingF_iff _ _ _).mpr ?_
          unfold framingF
          simp [hte', contentLengthF, hcl]
        · rw [hbc, hc0, htrl]
          exact ReadBody.none
  obtain ⟨kind, tlen, hfr, hrb, hcod, htl, htr⟩ := key
  refine ⟨rl.render, lines, body ++ more, rl, kind, tlen, ?_, hrecvRL, ⟨lines, lines, ?_, hlines⟩,
    rfl, rfl, rfl, rfl, htarget, hsize, hhostok, hport, hhttp, hfr, ?_, hcod, htl, ?_, Iff.rfl⟩
  · rw [hinput]
    exact hsplit
  · rw [hfold]
    exact hsec
  · rw [hfold]
    exact hrb
  · rw [hfold]
    exact htr

/-! ## Responses -/

theorem reason_not_line : ∀ x : Byte, (isWsp x || isVchar x || isObsText x) = true →
    x ≠ bCR ∧ x ≠ bLF := by decide

theorem digit_not_line : ∀ x : Byte, isDigit x = true → x ≠ bCR ∧ x ≠ bLF := by decide

/-- A valid status-line holds no CR or LF. -/
theorem statusLine_noLineEnd {sl : StatusLine} (hv : sl.Valid) : bCR ∉ sl.render ∧ bLF ∉ sl.render := by
  obtain ⟨hver, hcode, hreason⟩ := hv
  obtain ⟨a, b, c, hc3, ha, hb, hc, _⟩ := code3_digits hcode
  have hr : NoLineEnd sl.reason := by
    rcases hreason with h | ⟨n, _, hn⟩
    · rw [h]
      intro x hx
      cases hx
    · exact noLineEnd_of_all reason_not_line (rep_oneOf_all _ n _ hn)
  have hx : ∀ x ∈ sl.render, x ≠ bCR ∧ x ≠ bLF := by
    intro x hx
    simp only [StatusLine.render, List.mem_append, List.mem_singleton, hc3] at hx
    rcases hx with (((h | h) | h) | h) | h
    · exact ⟨fun e => version_no_cr hver (e ▸ h), fun e => version_no_lf hver (e ▸ h)⟩
    · subst h; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact digit_not_line _ ha
      · exact digit_not_line _ hb
      · exact digit_not_line _ hc
    · subst h; decide
    · exact hr x h
  exact ⟨fun hm => (hx _ hm).1 rfl, fun hm => (hx _ hm).2 rfl⟩

theorem statusLine_ne (sl : StatusLine) : sl.render ≠ [] := by
  simp [StatusLine.render, Version.render, str]

/-- A response read from its parts, with the next state of the connection the
spec gives for them. -/
theorem recvResponse_of_parts {ch : Choices} {method input : Bytes} {conn : ConnEnd}
    {resp : Response} {start : Bytes} {fls : List Bytes} {ah : Bytes} {sl : StatusLine}
    {kind : BodyKind} {next : Option Bytes}
    (h1 : HeadSplit ch false input start fls ah) (h2 : RecvStatusLine ch start sl)
    (h3 : RecvFieldSection ch true true fls resp.headers) (hv : resp.version = sl.version)
    (hs : resp.status = sl.code) (hr : resp.reason = sl.reason)
    (hfr : Framing ch ⟨false, method, sl.code, resp.headers⟩ (.ok kind))
    (hrb : ∃ tlen, ReadBody ch true conn kind ah resp.content resp.trailers next tlen)
    (hcod : resp.codings = respCodingsOf kind) :
    ∃ after, RecvResponse ch method input conn resp after := by
  by_cases hc : sl.version = http10 ∧ countOf resp.headers (str "Transfer-Encoding") > 0
  · exact ⟨.close, start, fls, ah, sl, kind, next, h1, h2, h3, hv, hs, hr, hfr, hrb, hcod,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]⟩
  · have keepOr : ∀ r, ∃ after, ((persists ch sl.version resp.headers ∧
        ¬ (sl.version = http10 ∧ countOf resp.headers (str "Transfer-Encoding") > 0)) →
          after = After.next r) ∧
        (¬ (persists ch sl.version resp.headers ∧
          ¬ (sl.version = http10 ∧ countOf resp.headers (str "Transfer-Encoding") > 0)) →
          after = After.close) := by
      intro r
      by_cases hk : persists ch sl.version resp.headers ∧
          ¬ (sl.version = http10 ∧ countOf resp.headers (str "Transfer-Encoding") > 0)
      · exact ⟨.next r, fun _ => rfl, fun h => absurd hk h⟩
      · exact ⟨.close, fun h => absurd h hk, fun _ => rfl⟩
    cases next with
    | none =>
      refine ⟨.close, start, fls, ah, sl, kind, none, h1, h2, h3, hv, hs, hr, hfr, hrb, hcod, ?_⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      cases kind <;> rfl
    | some r =>
      cases kind with
      | tunnel =>
        refine ⟨.tunnel r, start, fls, ah, sl, .tunnel, some r, h1, h2, h3, hv, hs, hr, hfr, hrb, hcod, ?_⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      | switched =>
        refine ⟨.switched r, start, fls, ah, sl, .switched, some r, h1, h2, h3, hv, hs, hr, hfr, hrb,
          hcod, ?_⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      | _ =>
        obtain ⟨after, ha⟩ := keepOr r
        exact ⟨after, start, fls, ah, sl, _, some r, h1, h2, h3, hv, hs, hr, hfr, hrb, hcod,
          by rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact ha⟩

/-- RFC 9112 2, 4, 5, 6, 7: the octets an origin server may write for a
response (`ResponseSendOk`) are read by a client with strict choices, as the
answer to the request it sent, as the same response: the same version,
status, reason, header fields, content, codings and trailer fields. A response
the server closes the connection after (`closes`) is read when the client has
seen that close and nothing after it; any other response leaves what follows
it for the next one. -/
theorem response_roundTrip {ctx : ServerSendCtx} {resp : Response} {bytes : Bytes} {closes : Bool}
    (h : ResponseSendOk ctx resp bytes closes) {ch : Choices} (hS : StrictClient ch)
    (conn : ConnEnd) (more : Bytes) (hend : closes = true → conn = .closed ∧ more = []) :
    ∃ after, RecvResponse ch ctx.method (bytes ++ more) conn resp after := by
  obtain ⟨lines, body, hb, hslv, _, _, hfs, _, _, _, hte, _, _, hclv, hnb, _, hbody, _⟩ := h
  subst hb
  have hSL := hS.toStrictLines
  set sl : StatusLine := ⟨resp.version, resp.status, resp.reason⟩ with hsl
  obtain ⟨hnocr, hnolf⟩ := statusLine_noLineEnd hslv
  have hinput : sl.render ++ CRLF ++ joinLines lines ++ CRLF ++ body ++ more =
      sl.render ++ CRLF ++ joinLines lines ++ CRLF ++ (body ++ more) := by simp
  have hsplit := head_split (ch := ch) false (statusLine_ne sl) hnolf hfs (body ++ more)
  rw [← hinput] at hsplit
  have hrecvSL : RecvStatusLine ch sl.render sl :=
    ⟨hslv, Or.inl ⟨sl.render, (Ref.normCR_reject hSL.cr _ _).mpr ⟨hnocr, rfl⟩, rfl⟩⟩
  obtain ⟨norms, f1, f2, f3, f4⟩ := sendFields_recv hSL true true hfs
  have hsec : RecvFieldSection ch true true lines resp.headers := ⟨norms, lines, lines, f1, f2, f3, f4⟩
  have parts := fun kind next (hfr : Framing ch ⟨false, ctx.method, sl.code, resp.headers⟩ (.ok kind))
      (hrb : ∃ tlen, ReadBody ch true conn kind (body ++ more) resp.content resp.trailers next tlen)
      (hcod : resp.codings = respCodingsOf kind) =>
    recvResponse_of_parts (method := ctx.method) hsplit hrecvSL hsec rfl rfl rfl hfr hrb hcod
  by_cases hnbc : (ctx.method = str "HEAD" ∨ isInformational resp.status = true ∨
      resp.status = 204 ∨ resp.status = 304) ∨
      (ctx.method = str "CONNECT" ∧ isSuccessful resp.status = true)
  · obtain ⟨rfl, hc0, hcod0, ht0⟩ := hnb hnbc
    have hk : ∃ kind, Framing ch ⟨false, ctx.method, sl.code, resp.headers⟩ (.ok kind) ∧
        (kind = .none ∨ kind = .tunnel ∨ kind = .switched) := by
      rw [hsl]
      unfold Framing
      simp only [true_and]
      rcases hnbc with h1 | h2
      · by_cases h101 : resp.status = 101
        · refine ⟨.switched, ?_, Or.inr (Or.inr rfl)⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h101)]
        · by_cases hc : ctx.method = str "CONNECT" ∧ isSuccessful resp.status = true
          · refine ⟨.tunnel, ?_, Or.inr (Or.inl rfl)⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h101),
              ite_eq_left_of_eq_true _ _ (eq_true hc)]
          · refine ⟨.none, ?_, Or.inl rfl⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h101),
              ite_eq_right_of_eq_false _ _ (eq_false hc)]
      · have h101 : resp.status ≠ 101 := by
          have := h2.2
          simp only [isSuccessful, Bool.and_eq_true, decide_eq_true_eq] at this
          omega
        refine ⟨.tunnel, ?_, Or.inr (Or.inl rfl)⟩
        by_cases h1 : ctx.method = str "HEAD" ∨ isInformational resp.status = true ∨
            resp.status = 204 ∨ resp.status = 304
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h101),
            ite_eq_left_of_eq_true _ _ (eq_true h2)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    obtain ⟨kind, hfr, hkind⟩ := hk
    refine parts kind (some more) hfr ⟨0, ?_⟩ ?_
    · rw [hc0, ht0]
      rcases hkind with rfl | rfl | rfl
      · exact ReadBody.none
      · exact ReadBody.tunnel
      · exact ReadBody.switched
    · rw [hcod0]
      rcases hkind with rfl | rfl | rfl <;> rfl
  · have hnb1 : ¬ (ctx.method = str "HEAD" ∨ isInformational resp.status = true ∨
        resp.status = 204 ∨ resp.status = 304) := fun h => hnbc (Or.inl h)
    have hnb2 : ¬ (ctx.method = str "CONNECT" ∧ isSuccessful resp.status = true) :=
      fun h => hnbc (Or.inr h)
    obtain ⟨⟨cs, hcs, hsb⟩, hchk, hclose⟩ := hbody ⟨hnb1, hnb2⟩
    have hframe : ∀ kind, (match combinedValue resp.headers (str "Transfer-Encoding") with
        | some tv =>
          (countOf resp.headers (str "Content-Length") > 0 ∧ ch.bothClTe = .reject ∧
            (Except.ok kind : Except FramingError BodyKind) = .error .bothClTe) ∨
          ((¬ countOf resp.headers (str "Content-Length") > 0 ∨ ch.bothClTe = .useTransferEncoding) ∧
            ((¬ ∃ tcs, TransferEncodingValue tv tcs) ∧
              (if false = false ∧ ch.invalidTeUntilClose = true then
                (Except.ok kind : Except FramingError BodyKind) = .ok .untilCloseOpaque
               else (Except.ok kind : Except FramingError BodyKind) = .error .invalidTransferEncoding) ∨
             ∃ tcs, TransferEncodingValue tv tcs ∧
              (if chunkedFinal tcs then (Except.ok kind : Except FramingError BodyKind) = .ok (.chunked tcs.dropLast)
               else if false then (Except.ok kind : Except FramingError BodyKind) = .error .teNotChunkedFinal
               else (Except.ok kind : Except FramingError BodyKind) = .ok (.untilClose tcs))))
        | none =>
          ∃ cl, ContentLength ch resp.headers cl ∧
            match cl with
            | .invalid => (Except.ok kind : Except FramingError BodyKind) = .error .invalidContentLength
            | .rejected => (Except.ok kind : Except FramingError BodyKind) = .error .repeatedClRejected
            | .value n => (Except.ok kind : Except FramingError BodyKind) = .ok (.length n)
            | .absent => if false then (Except.ok kind : Except FramingError BodyKind) = .ok .none
                         else (Except.ok kind : Except FramingError BodyKind) = .ok (.untilClose [])) →
        Framing ch ⟨false, ctx.method, sl.code, resp.headers⟩ (.ok kind) := by
      intro kind hk
      rw [hsl]
      unfold Framing
      have c1 : ¬ (false = false ∧ (ctx.method = str "HEAD" ∨ isInformational resp.status = true ∨
          resp.status = 204 ∨ resp.status = 304)) := fun h => hnb1 h.2
      have c2 : ¬ (false = false ∧ ctx.method = str "CONNECT" ∧ isSuccessful resp.status = true) :=
        fun h => hnb2 h.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2)]
      exact hk
    have hbm : body ++ more = body ++ more := rfl
    unfold SendBody at hsb
    cases hte' : combinedValue resp.headers (str "Transfer-Encoding") with
    | some tv =>
      rw [hte'] at hsb hframe
      obtain ⟨tcs, hsend, hif⟩ := hsb
      have hnocl : ¬ countOf resp.headers (str "Content-Length") > 0 :=
        (hte (by rw [hte']; simp)).2.2.2.2.2
      have htev := senderTransferEncoding_recv hsend
      by_cases hfin : chunkedFinal tcs = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hfin)] at hif
        obtain ⟨hcd, cb, hcs', hcc, hct⟩ := hif
        obtain ⟨tlines, hrc, -, -, -⟩ := chunkedSend_recv hSL true hcs' more
        refine parts (.chunked tcs.dropLast) (some more) (hframe _ ?_) ⟨(joinLines tlines).length, ?_⟩ ?_
        · exact Or.inr ⟨Or.inl hnocl, Or.inr ⟨tcs, htev, by rw [ite_eq_left_of_eq_true _ _ (eq_true hfin)]⟩⟩
        · rw [← hcc, ← hct]
          exact ReadBody.chunked hrc
        · rw [hcs, hcd]
          rfl
      · have hfin' : chunkedFinal tcs = false := by simpa using hfin
        rw [ite_eq_right_of_eq_false _ _ (eq_false hfin)] at hif
        obtain ⟨hcd, hbc, htrl⟩ := hif
        obtain ⟨hconn, rfl⟩ := hend ((hchk tv tcs hte' hsend).2 hfin')
        refine parts (.untilClose tcs) none (hframe _ ?_) ⟨0, ?_⟩ ?_
        · refine Or.inr ⟨Or.inl hnocl, Or.inr ⟨tcs, htev, ?_⟩⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hfin)]
          rfl
        · rw [List.append_nil, hbc, htrl]
          exact ReadBody.untilClose hconn
        · rw [hcs, hcd]
          rfl
    | none =>
      rw [hte'] at hsb hframe
      obtain ⟨hcd, hbc, htrl⟩ := hsb
      cases hcl : combinedValue resp.headers (str "Content-Length") with
      | some v =>
        obtain ⟨hv, hlen⟩ := hclv v hcl
        have hnh : ¬ (ctx.method = str "HEAD" ∨ resp.status = 304) := by
          rintro (h | h)
          · exact hnb1 (Or.inl h)
          · exact hnb1 (Or.inr (Or.inr (Or.inr h)))
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnh)] at hlen
        refine parts (.length resp.content.length) (some more) (hframe _ ?_) ⟨0, ?_⟩ ?_
        · refine ⟨.value (decValue v), (contentLengthF_iff ch _ _).mpr ?_, by rw [hlen]⟩
          exact (contentLengthF_of hcl hv).symm
        · rw [hbc, htrl]
          exact ReadBody.length rfl
        · rw [hcs, hcd]
          rfl
      | none =>
        have hnocl : ¬ countOf resp.headers (str "Content-Length") > 0 := by
          rw [(combined_none_iff _ _).mp hcl]
          decide
        obtain ⟨hconn, rfl⟩ := hend (hclose ⟨hte', hnocl⟩)
        refine parts (.untilClose []) none (hframe _ ?_) ⟨0, ?_⟩ ?_
        · refine ⟨.absent, ?_, rfl⟩
          unfold ContentLength
          rw [hcl]
        · rw [List.append_nil, hbc, htrl]
          exact ReadBody.untilClose hconn
        · rw [hcs, hcd]
          rfl

/-- With `recvRequest_unique`: every reading a strict server makes of what a
client may write is the request the client wrote. -/
theorem request_roundTrip_only {ctx : ClientSendCtx} {req : Request} {bytes : Bytes}
    (h : RequestSendOk ctx req bytes) {lim : Limits} {ch : Choices} (hS : StrictServer ch)
    (hline : ctx.ownLimits.maxFieldLine ≤ lim.maxFieldLine)
    (hhead : ctx.ownLimits.maxHeader ≤ lim.maxHeader)
    (htrail : ctx.ownLimits.maxTrailer ≤ lim.maxTrailer)
    (htarget : req.target.render.length ≤ lim.maxTarget) {conn : ConnEnd} {more : Bytes}
    {req' : Request} {rest : Bytes} {mc : Prop}
    (hr : RecvRequest lim ch (bytes ++ more) conn req' rest mc) :
    req' = { req with hostInfo := hostInfoOf req.target req.headers } ∧ rest = more := by
  obtain ⟨h1, h2, _⟩ := recvRequest_unique hS hr
    (request_roundTrip h hS hline hhead htrail htarget conn more)
  exact ⟨h1, h2⟩

/-! ## The send rules on octets

A GET a client may write and a 204 a server may write. Each sender rule is
decided on the octets (`requestLineValidB_iff`, `absUriValidB_iff`,
`knownFields_iff`, `noForbiddenRepeatsB_iff`, `connectionOptionsOkB_iff`,
`sectionWithinB_iff`). -/

/-- A client that asks for "http://a/" directly, generating within the example
limits. -/
def getCtx : ClientSendCtx :=
  { peerIs11 := true, toProxy := false
    targetUri := ⟨str "http", some ⟨none, str "a", none⟩, str "/", none⟩
    serverWide := false, otherDefaultPort := fun _ => none, listBased := fun _ => false
    trailerAllowed := fun _ => false, persistent := true, connectionSpecific := fun _ => false
    endToEnd := fun _ => false, waitsFor100 := false, ownLimits := serverLimits }

/-- The GET it sends. -/
def getSent : Request :=
  ⟨str "GET", .origin (str "/") none, http11, [⟨str "Host", str "a"⟩], [], [], [], none⟩

/-- RFC 9112 2-7, RFC 9110 7.2: the client may send the GET as `getInput`. -/
theorem get_sendOk : RequestSendOk getCtx getSent getInput := by
  have hte : combinedValue getSent.headers (str "Transfer-Encoding") = none := by decide
  have hcl : combinedValue getSent.headers (str "Content-Length") = none := by decide
  have hTE : combinedValue getSent.headers (str "TE") = none := by decide
  have hUp : combinedValue getSent.headers (str "Upgrade") = none := by decide
  refine ⟨fieldLinesOf getSent.headers, [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rfl
    | decide
    | exact (requestLineValidB_iff _).mp (by decide)
    | exact (absUriValidB_iff _).mp (by decide)
    | exact fun _ => ⟨_, rfl, by decide⟩
    | exact sendFields_canonical _ (by decide)
    | exact (knownFields_iff _).mp (by decide)
    | exact (noForbiddenRepeatsB_iff _ _).mp (by decide)
    | exact (connectionOptionsOkB_iff _ _ _ _).mp (by decide)
    | exact (sectionWithinB_iff _ _ _ _).mp (by decide)
    | exact ⟨rfl, by decide, rfl, by decide, rfl⟩
    | exact fun h => absurd h (by decide)
    | (intro tv h; rw [hte] at h; cases h)
    | (intro tv ms h; rw [hTE] at h; cases h)
    | exact fun _ => ⟨fun h => absurd rfl h, fun v h => by rw [hcl] at h; cases h⟩
    | (unfold SendBody; rw [hte]; exact ⟨rfl, rfl, rfl⟩)

/-- A server answering a GET from an HTTP/1.1 client, with no clock, generating
within the example limits. -/
def noContentCtx : ServerSendCtx :=
  { method := str "GET", requestVersion := http11, requestFields := [], getLength := none
    listBased := fun _ => false, trailerAllowed := fun _ => false, persistent := true
    connectionSpecific := fun _ => false, endToEnd := fun _ => false
    layerBelow := fun _ _ => false, prefers := fun _ _ => false, upgradeAcceptable := []
    hasClock := false, clockNow := none, beforeContentRead := false
    ownLimits := serverLimits }

/-- A 204 (No Content) with no fields. -/
def noContent : Response := ⟨http11, 204, str "No Content", [], [], some [], []⟩

/-- Its octets. -/
def noContentInput : Bytes := str "HTTP/1.1 204 No Content\r\n\r\n"

/-- RFC 9112 4-6, RFC 9110 15.3.5: the server may send the 204 as
`noContentInput`, keeping the connection. -/
theorem noContent_sendOk : ResponseSendOk noContentCtx noContent noContentInput false := by
  have hte : combinedValue noContent.headers (str "Transfer-Encoding") = none := by decide
  have hcl : combinedValue noContent.headers (str "Content-Length") = none := by decide
  have hTE : combinedValue noContent.headers (str "TE") = none := by decide
  have hUp : combinedValue noContent.headers (str "Upgrade") = none := by decide
  refine ⟨[], [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rfl
    | decide
    | exact .nil
    | exact ⟨ServerFacts.http11_valid, by decide, (reasonB_iff _).mp (by decide)⟩
    | exact (knownFields_iff _).mp (by decide)
    | exact (noForbiddenRepeatsB_iff _ _).mp (by decide)
    | exact (connectionOptionsOkB_iff _ _ _ _).mp (by decide)
    | exact (sectionWithinB_iff _ _ _ _).mp (by decide)
    | exact fun h => absurd h (by decide)
    | (intro tv tcs h; rw [hte] at h; cases h)
    | (intro v h; rw [hcl] at h; cases h)
    | (intro _ _ ps hp; obtain ⟨v, hv, _⟩ := hp; rw [hUp] at hv; cases hv)

/-! ## The premises hold, with chunked content and a trailer field, and with a
body that runs to the close

A chunked POST in two chunks with a trailer field that a client may write,
read back by a strict server as that request; a 404 whose content runs to the
close that a server may write, read back by a strict client once it has seen
the close. Each sender rule is decided on the octets, the chunked body by
`chunkedSend_of`. -/

/-- A client that asks for "http://a/x" directly, with trailer fields allowed,
generating within the example limits. -/
def postCtx : ClientSendCtx :=
  { getCtx with targetUri := ⟨str "http", some ⟨none, str "a", none⟩, str "/x", none⟩
                trailerAllowed := fun _ => true }

/-- Its trailer field. -/
def helloTrailers : List Field := [⟨str "X-T", str "v"⟩]

/-- The POST it sends: content "hello world", chunked, with the trailer field. -/
def helloSent : Request :=
  ⟨str "POST", .origin (str "/x") none, http11,
    [⟨str "Host", str "a"⟩, ⟨str "Transfer-Encoding", str "chunked"⟩],
    str "hello world", [], helloTrailers, none⟩

/-- The content in two chunks. -/
def helloPieces : List Bytes := [str "hello", str " world"]

/-- Its chunked body: two chunks, the last chunk, the trailer section. -/
def helloBody : Bytes :=
  concat (helloPieces.map chunkOf) ++
    (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf helloTrailers) ++ CRLF)

/-- Its octets. -/
def helloInput : Bytes :=
  str "POST /x HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n" ++
    str "5\r\nhello\r\n6\r\n world\r\n0\r\nX-T: v\r\n\r\n"

theorem helloBody_eq : helloBody = str "5\r\nhello\r\n6\r\n world\r\n0\r\nX-T: v\r\n\r\n" := by
  decide

/-- RFC 9112 2-7, RFC 9110 6.5.1, 7.2: the client may send the chunked POST as
`helloInput`. -/
theorem hello_sendOk : RequestSendOk postCtx helloSent helloInput := by
  obtain ⟨cb, hcb, hcc, hct⟩ := chunkedSend_of (own := postCtx.ownLimits) (pieces := helloPieces)
    (tr := helloTrailers) (by decide) (by decide) (by decide)
  have hte : combinedValue helloSent.headers (str "Transfer-Encoding") = some (str "chunked") := by
    decide
  have hTE : combinedValue helloSent.headers (str "TE") = none := by decide
  have hcoding : SenderTransferEncoding (str "chunked") [⟨str "chunked", []⟩] :=
    (parseSenderTransferEncoding_iff _ _).mp (by decide +kernel)
  refine ⟨fieldLinesOf helloSent.headers, helloBody, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [helloBody_eq]; decide)
    | rfl
    | decide
    | exact (requestLineValidB_iff _).mp (by decide)
    | exact (absUriValidB_iff _).mp (by decide)
    | exact fun _ => ⟨_, rfl, by decide⟩
    | exact sendFields_canonical _ (by decide)
    | exact (knownFields_iff _).mp (by decide)
    | exact (noForbiddenRepeatsB_iff _ _).mp (by decide)
    | exact (connectionOptionsOkB_iff _ _ _ _).mp (by decide)
    | exact (sectionWithinB_iff _ _ _ _).mp (by decide)
    | exact ⟨rfl, by decide, rfl, by decide, rfl⟩
    | exact fun h => absurd h (by decide)
    | (intro tv h; rw [hte] at h; cases h
       exact ⟨rfl, rfl, by decide, _, hcoding, by decide, by decide⟩)
    | (intro tv ms h; rw [hTE] at h; cases h)
    | (unfold SendBody; rw [hte]
       refine ⟨_, hcoding, ?_⟩
       rw [ite_eq_left (by decide)]
       exact ⟨rfl, cb, hcb.mono fun _ _ => FieldLineSpare.fieldLine, hcc, hct⟩)

/-- What a server derives from it: the same request with its host information. -/
def helloReceived : Request :=
  { helloSent with hostInfo := hostInfoOf helloSent.target helloSent.headers }

/-- The chunked POST with a trailer field that a client may write, read back by
a strict server with the example limits as that request, content and trailer
field included. -/
theorem request_roundTrip_premise :
    ∃ bytes, RequestSendOk postCtx helloSent bytes ∧ StrictServer serverChoices ∧
      RecvRequest serverLimits serverChoices bytes .open helloReceived []
        (closeRequired serverChoices helloSent.version helloSent.headers) := by
  refine ⟨helloInput, hello_sendOk, serverChoices_strict, ?_⟩
  have := request_roundTrip hello_sendOk serverChoices_strict (lim := serverLimits)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide) .open []
  rw [List.append_nil] at this
  exact this

/-- A server answering a GET from an HTTP/1.1 client, with no clock, generating
within the example limits. -/
def notFoundCtx : ServerSendCtx := noContentCtx

/-- A 404 with "close", whose content runs to the close. -/
def notFound : Response :=
  ⟨http11, 404, str "Not Found", [⟨str "Connection", str "close"⟩], str "no such page",
    some [], []⟩

/-- Its octets. -/
def notFoundInput : Bytes :=
  str "HTTP/1.1 404 Not Found\r\nConnection: close\r\n\r\nno such page"

/-- RFC 9112 4-6, 9.6: the server may send the 404 as `notFoundInput` and close
after it. -/
theorem notFound_sendOk : ResponseSendOk notFoundCtx notFound notFoundInput true := by
  have hte : combinedValue notFound.headers (str "Transfer-Encoding") = none := by decide
  have hcl : combinedValue notFound.headers (str "Content-Length") = none := by decide
  have hUp : combinedValue notFound.headers (str "Upgrade") = none := by decide
  refine ⟨fieldLinesOf notFound.headers, notFound.content, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rfl
    | decide
    | exact ⟨ServerFacts.http11_valid, by decide, (reasonB_iff _).mp (by decide)⟩
    | exact sendFields_canonical _ (by decide)
    | exact (knownFields_iff _).mp (by decide)
    | exact (noForbiddenRepeatsB_iff _ _).mp (by decide)
    | exact (connectionOptionsOkB_iff _ _ _ _).mp (by decide)
    | exact (sectionWithinB_iff _ _ _ _).mp (by decide)
    | exact fun h => absurd h (by decide)
    | (intro tv tcs h; rw [hte] at h; cases h)
    | (intro v h; rw [hcl] at h; cases h)
    | (intro _ _ ps hp; obtain ⟨v, hv, _⟩ := hp; rw [hUp] at hv; cases hv)
    | (intro _
       refine ⟨⟨[], rfl, ?_⟩, ?_, fun _ => rfl⟩
       · unfold SendBody; rw [hte]
         exact ⟨rfl, rfl, rfl⟩
       · intro tv tcs h
         rw [hte] at h
         cases h)

/-- The 404 whose content runs to the close that a server may write, read back
by a strict client that has seen the close as that 404, content included. -/
theorem response_roundTrip_premise :
    ∃ bytes, ResponseSendOk notFoundCtx notFound bytes true ∧ StrictClient clientChoices ∧
      ∃ after, RecvResponse clientChoices notFoundCtx.method bytes .closed notFound after := by
  refine ⟨notFoundInput, notFound_sendOk, clientChoices_strict, ?_⟩
  have := response_roundTrip notFound_sendOk clientChoices_strict .closed [] (fun _ => ⟨rfl, rfl⟩)
  rw [List.append_nil] at this
  exact this

end Http1Spec.Properties
