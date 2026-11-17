import Http1Reference.Encoder

/-!
# Facts about the reference encoder used by `EncoderRequestOk`

The kinds a request can be framed as, the head check as a record of its
clauses, the request-target check against the spec's clause, and what the
`content` calls write under Content-Length and under chunked.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-! ## The kinds of a request (RFC 9112 6.3) -/

/-- A request is framed as no body, as Content-Length, or as chunked. -/
theorem framing_request {fs : List Field} {kind : BodyKind}
    (h : framingF strictChoices ⟨true, [], 0, fs⟩ = .ok kind) :
    (combinedValue fs (str "Transfer-Encoding") = none ∧
        combinedValue fs (str "Content-Length") = none ∧ kind = .none) ∨
    (combinedValue fs (str "Transfer-Encoding") = none ∧
        ∃ v, combinedValue fs (str "Content-Length") = some v ∧ contentLengthValue v ∧
          kind = .length (decValue v)) ∨
    (∃ tv tcs, combinedValue fs (str "Transfer-Encoding") = some tv ∧
        countOf fs (str "Content-Length") = 0 ∧ parseTransferEncoding tv = some tcs ∧
        chunkedFinal tcs = true ∧ kind = .chunked tcs.dropLast) := by
  unfold framingF at h
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] at h
  cases hte : combinedValue fs (str "Transfer-Encoding") with
  | none =>
    rw [hte] at h
    dsimp only at h
    have hc := (contentLengthF_iff strictChoices fs _).mpr rfl
    unfold ContentLength at hc
    cases hcl : combinedValue fs (str "Content-Length") with
    | none =>
      rw [hcl] at hc
      dsimp only at hc
      rw [hc] at h
      dsimp only at h
      left
      exact ⟨rfl, rfl, by simpa using h.symm⟩
    | some v =>
      rw [hcl] at hc
      dsimp only at hc
      right; left
      refine ⟨rfl, v, rfl, ?_⟩
      rcases hc with ⟨hv, hr⟩ | ⟨_, ⟨es, n, _, _, _, ⟨ha, _⟩ | ⟨_, hr⟩⟩ | ⟨_, hr⟩⟩
      · rw [hr] at h
        dsimp only at h
        exact ⟨hv, by simpa using h.symm⟩
      · simp [strictChoices] at ha
      · rw [hr] at h
        simp at h
      · rw [hr] at h
        simp at h
  | some tv =>
    rw [hte] at h
    dsimp only at h
    right; right
    by_cases hcl : countOf fs (str "Content-Length") > 0
    · simp [hcl, strictChoices] at h
    · cases hp : parseTransferEncoding tv with
      | none => simp [hcl, hp, strictChoices] at h
      | some tcs =>
        by_cases hcf : chunkedFinal tcs = true
        · simp [hcl, hp, hcf] at h
          exact ⟨tv, tcs, rfl, by omega, hp, hcf, h.symm⟩
        · simp [hcl, hp, hcf] at h

/-! ## The head check, clause by clause -/

/-- The clause of `requestHeadB` on the codings (RFC 9112 6.1). -/
def codingB (ctx : ClientSendCtx) (r : Request) (kind : BodyKind) : Bool :=
  match kind with
  | .chunked _ =>
    ctx.peerIs11 && r.version.atLeast11 &&
      decide (countOf r.headers (str "Content-Length") = 0) &&
      (match combinedValue r.headers (str "Transfer-Encoding") with
       | some tv =>
         (match parseSenderTransferEncoding tv with
          | some tcs =>
            decide ((tcs.filter isChunked).length ≤ 1) && r.codings == tcs.dropLast
          | none => false)
       | none => false)
  | _ => r.codings == []

/-- The kind is a Content-Length above 0. -/
def lengthPosB (kind : BodyKind) : Bool :=
  match kind with | .length n => decide (n > 0) | _ => false

/-- The kind says content follows. -/
def contentKindB (kind : BodyKind) : Bool :=
  match kind with | .chunked _ => true | .length n => decide (n > 0) | _ => false

/-- The clauses of `requestHeadB`. -/
structure HeadFacts (ctx : ClientSendCtx) (r : Request) (kind : BodyKind) : Prop where
  framingB : (match framingF strictChoices ⟨true, [], 0, r.headers⟩ with
    | .ok k => k == kind
    | .error _ => false) = true
  line : requestLineValidB ⟨r.method, r.target, r.version⟩ = true
  version : (r.version == http11 ||
    (r.version == http10 && ctx.serverRejectedHigherVersion)) = true
  uri : absUriValidB ctx.targetUri = true
  uriHost : httpHostOkB ctx.targetUri = true
  send : r.headers.all sendFieldB = true
  known : r.headers.all knownFieldB = true
  repeats : noForbiddenRepeatsB (listBasedKnown ctx.listBased) r.headers = true
  host : (valuesOf r.headers (str "Host") == [ctx.targetUri.hostInfo]) = true
  serverWide : (!ctx.serverWide || r.method == str "OPTIONS") = true
  target : requestTargetB ctx r = true
  coding : codingB ctx r kind = true
  connect : (r.method != str "CONNECT" || (headOnly kind &&
    (combinedValue r.headers (str "Transfer-Encoding")).isNone)) = true
  trace : (r.method != str "TRACE" || r.headers.all (traceFieldB ctx)) = true
  allows : (!lengthPosB kind || requestAllowsContentB r) = true
  te : teFieldOkB r.headers = true
  upgrade : (decide (countOf r.headers (str "Upgrade") = 0) ||
    hasConnOptB r.headers (str "Upgrade")) = true
  connOpts : connectionOptionsOkB ctx.connectionSpecific ctx.endToEnd r.headers [] = true
  persistent : (ctx.persistent || hasConnOptB r.headers (str "close")) = true
  expect : (!hasExpect100B r.headers || contentKindB kind) = true
  waits : (!ctx.waitsFor100 || hasExpect100B r.headers) = true

theorem requestHeadB_iff (ctx : ClientSendCtx) (r : Request) (kind : BodyKind) :
    requestHeadB ctx r kind = true ↔ HeadFacts ctx r kind := by
  simp only [requestHeadB, Bool.and_eq_true, and_assoc]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
        h21⟩,
    fun h => ⟨h.framingB, h.line, h.version, h.uri, h.uriHost, h.send, h.known, h.repeats, h.host,
      h.serverWide, h.target, h.coding, h.connect, h.trace, h.allows, h.te, h.upgrade, h.connOpts,
      h.persistent, h.expect, h.waits⟩⟩

theorem framingB_iff (fs : List Field) (kind : BodyKind) :
    (match framingF strictChoices ⟨true, [], 0, fs⟩ with
      | .ok k => k == kind
      | .error _ => false) = true ↔ framingF strictChoices ⟨true, [], 0, fs⟩ = .ok kind := by
  cases framingF strictChoices ⟨true, [], 0, fs⟩ <;> simp

theorem HeadFacts.framing {ctx : ClientSendCtx} {r : Request} {kind : BodyKind}
    (hf : HeadFacts ctx r kind) : framingF strictChoices ⟨true, [], 0, r.headers⟩ = .ok kind :=
  (framingB_iff _ _).mp hf.framingB

/-! ## The request-target (RFC 9112 3.2.1 - 3.2.4) -/

theorem requestTargetB_iff (ctx : ClientSendCtx) (r : Request) :
    requestTargetB ctx r = true ↔
      (match r.target with
       | .authority h p =>
           r.method = str "CONNECT" ∧ connectPortValid p ∧
           ∃ a, ctx.targetUri.authority = some a ∧ h = a.host ∧
             ((∃ ap, a.port = some ap ∧ ap ≠ [] ∧ p = ap) ∨
              ((a.port = none ∨ a.port = some []) ∧
                defaultPortOf ctx.otherDefaultPort ctx.targetUri.scheme = some p))
       | .asterisk => r.method = str "OPTIONS" ∧ ctx.serverWide = true
       | .absolute u =>
           ctx.toProxy = true ∧ r.method ≠ str "CONNECT" ∧ u = ctx.targetUri ∧
           (ctx.serverWide = true → u.path = [] ∧ u.query = none) ∧
           (u.isHttpOrHttps = true → ∃ a, u.authority = some a ∧ a.userinfo = none ∧ a.host ≠ [])
       | .origin p q =>
           ctx.toProxy = false ∧ r.method ≠ str "CONNECT" ∧ ctx.serverWide = false ∧
           p = (if ctx.targetUri.path = [] then [bSlash] else ctx.targetUri.path) ∧
           q = ctx.targetUri.query) := by
  unfold requestTargetB
  cases r.target with
  | authority h p =>
    simp only [Bool.and_eq_true, beq_iff_eq, connectPortValidB_iff]
    cases ha : ctx.targetUri.authority with
    | none => simp
    | some a =>
      cases hp : a.port with
      | none => simp [hp, and_assoc]
      | some ap => cases ap <;> simp [hp, and_assoc] <;> grind
  | asterisk => simp
  | absolute u =>
    cases hu : u.authority <;> cases u.isHttpOrHttps <;> cases ctx.serverWide <;>
      simp [hu, and_assoc] <;> grind
  | origin p q => simp [and_assoc]

/-! ## What the content calls write -/

theorem encContent_length {st : EncState} {p o : Bytes} {s1 : EncState} {n : Nat}
    (hr : st.remaining = some n) (h : encContent st p = some (o, s1)) :
    o = p ∧ p.length ≤ n ∧ s1.remaining = some (n - p.length) ∧ st.allowContent = true ∧
      p ≠ [] := by
  unfold encContent at h
  rw [hr] at h
  by_cases hg : (p.isEmpty || !st.allowContent) = true
  · simp [hg] at h
  · simp only [hg] at h
    by_cases hl : p.length ≤ n
    · simp [hl] at h
      obtain ⟨rfl, rfl⟩ := h
      simp at hg
      exact ⟨rfl, hl, rfl, hg.2, hg.1⟩
    · simp [hl] at h

theorem encContent_noLength {st : EncState} {p o : Bytes} {s1 : EncState}
    (hr : st.remaining = none) (h : encContent st p = some (o, s1)) :
    o = (if st.chunked then renderChunkSize p.length ++ CRLF ++ p ++ CRLF else p) ∧
      s1 = { st with sawContent := true } ∧ st.allowContent = true ∧ p ≠ [] := by
  obtain ⟨rem, ch, al, nc, sc, tk⟩ := st
  dsimp only at hr
  subst hr
  unfold encContent at h
  simp at h
  obtain ⟨⟨hp, ha⟩, rfl, rfl⟩ := h
  exact ⟨by simp, rfl, ha, hp⟩

theorem encContent_length_some {st : EncState} {p : Bytes} {n : Nat}
    (hr : st.remaining = some n) (ha : st.allowContent = true) (hp : p ≠ [])
    (hl : p.length ≤ n) :
    encContent st p =
      some (p, { st with remaining := some (n - p.length), sawContent := true }) := by
  unfold encContent
  rw [hr]
  simp [ha, hp, hl]

theorem encContent_noLength_some {st : EncState} {p : Bytes}
    (hr : st.remaining = none) (ha : st.allowContent = true) (hp : p ≠ []) :
    encContent st p =
      some (if st.chunked then renderChunkSize p.length ++ CRLF ++ p ++ CRLF else p,
        { st with sawContent := true }) := by
  obtain ⟨rem, ch, al, nc, sc, tk⟩ := st
  dsimp only at hr ha
  subst hr
  unfold encContent
  simp [ha, hp]

theorem contents_cons {st : EncState} {p : Bytes} {ps : List Bytes} {out : Bytes}
    {st' : EncState} (h : refEnc.contents st (p :: ps) = some (out, st')) :
    ∃ o s1 out', encContent st p = some (o, s1) ∧ refEnc.contents s1 ps = some (out', st') ∧
      out = o ++ out' := by
  unfold Encoder.contents at h
  have hrc : refEnc.content st p = encContent st p := rfl
  rw [hrc] at h
  cases hc : encContent st p with
  | none => rw [hc] at h; cases h
  | some os =>
    obtain ⟨o, s1⟩ := os
    rw [hc] at h
    dsimp only at h
    cases h2 : refEnc.contents s1 ps with
    | none => rw [h2] at h; cases h
    | some r =>
      obtain ⟨out', s2⟩ := r
      rw [h2] at h
      simp at h
      exact ⟨o, s1, out', rfl, by rw [← h.2]; exact h2, h.1.symm⟩

theorem contents_cons_some {st s1 st' : EncState} {p o out' : Bytes} {ps : List Bytes}
    (h1 : encContent st p = some (o, s1)) (h2 : refEnc.contents s1 ps = some (out', st')) :
    refEnc.contents st (p :: ps) = some (o ++ out', st') := by
  unfold Encoder.contents
  have hrc : refEnc.content st p = encContent st p := rfl
  rw [hrc, h1]
  dsimp only
  rw [h2]
  rfl

theorem contents_nil (st : EncState) : refEnc.contents st [] = some ([], st) := rfl

/-- Under Content-Length the pieces are written as they are and counted. -/
theorem contents_length : ∀ (pieces : List Bytes) (st : EncState) (n : Nat) (out : Bytes)
    (st' : EncState), st.remaining = some n → refEnc.contents st pieces = some (out, st') →
    out = concat pieces ∧ (concat pieces).length ≤ n ∧
      st'.remaining = some (n - (concat pieces).length) ∧
      (pieces ≠ [] → st.allowContent = true)
  | [], st, n, out, st', hr, h => by
    rw [contents_nil] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp [concat, hr]
  | p :: ps, st, n, out, st', hr, h => by
    obtain ⟨o, s1, out', hc, h2, rfl⟩ := contents_cons h
    obtain ⟨rfl, hl, hr1, ha, _⟩ := encContent_length hr hc
    obtain ⟨rfl, hl2, hr2, _⟩ := contents_length ps s1 _ out' st' hr1 h2
    refine ⟨rfl, ?_, ?_, fun _ => ha⟩
    · show (o ++ concat ps).length ≤ n
      rw [List.length_append]; omega
    · rw [hr2]
      show _ = some (n - (o ++ concat ps).length)
      rw [List.length_append, Nat.sub_sub]

theorem contents_length_some : ∀ (pieces : List Bytes) (st : EncState) (n : Nat),
    st.remaining = some n → (pieces ≠ [] → st.allowContent = true) → (∀ p ∈ pieces, p ≠ []) →
    (concat pieces).length ≤ n →
    ∃ out st', refEnc.contents st pieces = some (out, st') ∧
      st'.remaining = some (n - (concat pieces).length)
  | [], st, n, hr, _, _, _ => ⟨[], st, rfl, by simp [concat, hr]⟩
  | p :: ps, st, n, hr, ha, hne, hl => by
    have hl' : p.length + (concat ps).length ≤ n := by
      have : (concat (p :: ps)).length = p.length + (concat ps).length := by
        show (p ++ concat ps).length = _
        rw [List.length_append]
      omega
    have hc := encContent_length_some hr (ha (by simp)) (hne p (by simp)) (by omega : p.length ≤ n)
    obtain ⟨out', st', h2, hr2⟩ := contents_length_some ps
      { st with remaining := some (n - p.length), sawContent := true } (n - p.length) rfl
      (fun _ => ha (by simp)) (fun q hq => hne q (by simp [hq])) (by omega)
    refine ⟨_, st', contents_cons_some hc h2, ?_⟩
    rw [hr2]
    show _ = some (n - (p ++ concat ps).length)
    rw [List.length_append, Nat.sub_sub]

/-- The chunk the encoder writes for one piece (RFC 9112 7.1). -/
def chunkOf (p : Bytes) : Bytes := renderChunkSize p.length ++ CRLF ++ p ++ CRLF

/-- Under chunked each piece is written as one chunk. -/
theorem contents_chunked : ∀ (pieces : List Bytes) (st : EncState) (out : Bytes)
    (st' : EncState), st.remaining = none → st.chunked = true →
    refEnc.contents st pieces = some (out, st') →
    out = concat (pieces.map chunkOf) ∧ st'.remaining = none ∧ st'.chunked = true ∧
      st'.needContent = st.needContent ∧ st'.trailersOk = st.trailersOk ∧
      (pieces ≠ [] → st.allowContent = true ∧ st'.sawContent = true) ∧
      (pieces = [] → st'.sawContent = st.sawContent)
  | [], st, out, st', hr, hch, h => by
    rw [contents_nil] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp [concat, hr, hch]
  | p :: ps, st, out, st', hr, hch, h => by
    obtain ⟨o, s1, out', hc, h2, rfl⟩ := contents_cons h
    obtain ⟨rfl, rfl, ha, _⟩ := encContent_noLength hr hc
    obtain ⟨rfl, hr2, hch2, hn2, ht2, hs2, hs2'⟩ := contents_chunked ps
      { st with sawContent := true } out' st' hr hch h2
    refine ⟨?_, hr2, hch2, hn2, ht2, fun _ => ⟨ha, ?_⟩, fun hnil => by cases hnil⟩
    · rw [hch]; rfl
    · cases ps with
      | nil => exact hs2' rfl
      | cons q qs => exact (hs2 (by simp)).2

theorem contents_noLength_some : ∀ (pieces : List Bytes) (st : EncState),
    st.remaining = none → (pieces ≠ [] → st.allowContent = true) → (∀ p ∈ pieces, p ≠ []) →
    ∃ out st', refEnc.contents st pieces = some (out, st') ∧ st'.remaining = none ∧
      st'.chunked = st.chunked ∧ st'.needContent = st.needContent ∧
      st'.trailersOk = st.trailersOk ∧ (pieces ≠ [] → st'.sawContent = true) ∧
      (pieces = [] → st'.sawContent = st.sawContent)
  | [], st, hr, _, _ => ⟨[], st, rfl, hr, rfl, rfl, rfl, fun h => absurd rfl h, fun _ => rfl⟩
  | p :: ps, st, hr, ha, hne => by
    have hc := encContent_noLength_some hr (ha (by simp)) (hne p (by simp))
    obtain ⟨out', st', h2, hr2, hch2, hn2, ht2, hs2, hs2'⟩ := contents_noLength_some ps
      { st with sawContent := true } hr (fun _ => ha (by simp)) (fun q hq => hne q (by simp [hq]))
    refine ⟨_, st', contents_cons_some hc h2, hr2, hch2, hn2, ht2, fun _ => ?_,
      fun hnil => by cases hnil⟩
    cases ps with
    | nil => exact hs2' rfl
    | cons q qs => exact hs2 (by simp)

end Http1Spec.Ref
