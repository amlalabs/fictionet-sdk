import Http1Reference.EncoderRequestOk1

/-!
# The head check against `RequestSendOk`, in both directions

`requestSendOk_intro`: a head that passes the check, with content, trailers and
a body that fit its kind, is a request the spec lets a sender generate.
`headFacts_of_sendOk`: such a request passes the head check and the trailer
check.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-! ## Small facts -/

theorem countOf_append (a b : List Field) (n : Bytes) :
    countOf (a ++ b) n = countOf a n + countOf b n := by
  simp [countOf, valuesOf, List.filter_append]

theorem noForbiddenRepeats_left {lb : Bytes → Bool} {fs ts : List Field}
    (h : NoForbiddenRepeats lb (fs ++ ts)) : NoForbiddenRepeats lb fs := by
  intro f hf hc
  refine h f (List.mem_append_left _ hf) ?_
  rw [countOf_append]
  omega

theorem connectionOptionsOk_nil {cs ee : Bytes → Bool} {fs ts : List Field}
    (h : ConnectionOptionsOk cs ee fs ts) : ConnectionOptionsOk cs ee fs [] :=
  ⟨fun f hf => h.1 f (by
      rw [List.append_nil] at hf
      exact List.mem_append_left _ hf), h.2⟩

theorem concat_ne_nil {pieces : List Bytes} (hne : ∀ p ∈ pieces, p ≠ []) (h : pieces ≠ []) :
    concat pieces ≠ [] := by
  cases pieces with
  | nil => exact absurd rfl h
  | cons p ps =>
    intro hc
    have hc' : p ++ concat ps = [] := hc
    exact hne p (by simp) (List.append_eq_nil_iff.mp hc').1

theorem pieces_ne_nil {pieces : List Bytes} (h : concat pieces ≠ []) : pieces ≠ [] := by
  intro hp
  rw [hp] at h
  exact h rfl

theorem contentKind_not_headOnly {kind : BodyKind} (h : contentKindB kind = true) :
    headOnly kind = false := by
  cases kind with
  | length n =>
    cases n with
    | zero => simp [contentKindB] at h
    | succ n => rfl
  | chunked o => rfl
  | _ => simp [contentKindB] at h

theorem traceFieldB_iff (ctx : ClientSendCtx) (f : Field) :
    traceFieldB ctx f = true ↔
      ctx.sensitiveField f = false ∧ ciEq f.name (str "Authorization") = false ∧
        ciEq f.name (str "Proxy-Authorization") = false ∧ ciEq f.name (str "Cookie") = false := by
  simp [traceFieldB, and_assoc]

/-! ## What a passed head check says about the framing fields -/

theorem HeadFacts.noTe {ctx : ClientSendCtx} {r : Request} {kind : BodyKind}
    (hf : HeadFacts ctx r kind)
    (hte : combinedValue r.headers (str "Transfer-Encoding") = none) :
    r.codings = [] ∧
      ((combinedValue r.headers (str "Content-Length") = none ∧ kind = .none) ∨
        ∃ v, combinedValue r.headers (str "Content-Length") = some v ∧ contentLengthValue v ∧
          kind = .length (decValue v)) := by
  have hc := hf.coding
  rcases framing_request hf.framing with ⟨_, hcl, rfl⟩ | ⟨_, v, hcl, hv, rfl⟩ | ⟨tv, tcs, h, _⟩
  · exact ⟨by simpa [codingB] using hc, .inl ⟨hcl, rfl⟩⟩
  · exact ⟨by simpa [codingB] using hc, .inr ⟨v, hcl, hv, rfl⟩⟩
  · rw [hte] at h
    cases h

theorem HeadFacts.withTe {ctx : ClientSendCtx} {r : Request} {kind : BodyKind}
    (hf : HeadFacts ctx r kind) {tv : Bytes}
    (hte : combinedValue r.headers (str "Transfer-Encoding") = some tv) :
    ctx.peerIs11 = true ∧ r.version.atLeast11 = true ∧
      countOf r.headers (str "Content-Length") = 0 ∧
      ∃ tcs, SenderTransferEncoding tv tcs ∧ (tcs.filter isChunked).length ≤ 1 ∧
        chunkedFinal tcs = true ∧ r.codings = tcs.dropLast ∧ kind = .chunked tcs.dropLast := by
  have hc := hf.coding
  rcases framing_request hf.framing with ⟨h, _⟩ | ⟨h, _⟩ | ⟨tv', tcs, h, hcl, hp, hcf, rfl⟩
  · rw [hte] at h
    cases h
  · rw [hte] at h
    cases h
  · rw [hte] at h
    cases h
    simp only [codingB, hte, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h11, hv⟩, hcl0⟩, hm⟩ := hc
    cases hs : parseSenderTransferEncoding tv with
    | none =>
      rw [hs] at hm
      cases hm
    | some tcs' =>
      rw [hs] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      have hS := (parseSenderTransferEncoding_iff tv tcs').mp hs
      have hR := (parseTransferEncoding_iff tv tcs').mpr (senderTransferEncoding_recv hS)
      rw [hp] at hR
      cases hR
      exact ⟨h11, hv, hcl0, tcs, hS, hm.1, hcf, hm.2, rfl⟩

theorem requestTrailersB_nil {ctx : ClientSendCtx} {r : Request} {kind : BodyKind}
    (hf : HeadFacts ctx r kind) : requestTrailersB ctx r [] = true := by
  simp [requestTrailersB, hf.repeats, hf.connOpts]

/-! ## Soundness of the head check -/

theorem requestSendOk_intro {ctx : ClientSendCtx} {r : Request} {kind : BodyKind}
    (hf : HeadFacts ctx r kind) (content : Bytes) (trailers : List Field) (body : Bytes)
    (htr : requestTrailersB ctx r trailers = true)
    (hbody : SendBody r.headers content r.codings trailers body)
    (hlen : ∀ n, kind = .length n → content.length = n)
    (hhead : headOnly kind = true → content = [] ∧ trailers = [] ∧ body = [])
    (hallow : content ≠ [] → requestAllowsContentB r = true)
    (hexp : hasExpect100B r.headers = true → content ≠ []) :
    RequestSendOk ctx { r with content := content, trailers := trailers }
      (requestHeadBytes r ++ body) := by
  simp only [requestTrailersB, Bool.and_eq_true] at htr
  obtain ⟨⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩, ht5⟩, ht6⟩ := htr
  unfold RequestSendOk
  dsimp only
  refine ⟨fieldLinesOf r.headers, body, rfl, (requestLineValidB_iff _).mp hf.line, ?_,
    (absUriValidB_iff _).mp hf.uri, (httpHostOkB_iff _).mp hf.uriHost,
    sendFields_canonical _ hf.send, ?_, (noForbiddenRepeatsB_iff _ _).mp ht3, ?_, ?_,
    (requestTargetB_iff ctx r).mp hf.target, ?_, ?_, ?_, ?_, ?_, ?_, hbody,
    (teFieldOkB_iff _).mp hf.te, ?_, (connectionOptionsOkB_iff _ _ _ _).mp ht5, ?_, ?_, ?_⟩
  · simpa using hf.version
  · refine (knownFields_iff _).mp ?_
    rw [List.all_append, hf.known, ht2]
    rfl
  · simpa using hf.host
  · intro h
    have := hf.serverWide
    simpa [h] using this
  · intro tv hte
    obtain ⟨a, b, c, tcs, hS, hfl, hcf, _, _⟩ := hf.withTe hte
    exact ⟨a, b, c, tcs, hS, hfl, .inl hcf⟩
  · intro hte
    obtain ⟨_, ⟨hcl, hk⟩ | ⟨v, hcl, hv, hk⟩⟩ := hf.noTe hte
    · have hc := (hhead (by rw [hk]; rfl)).1
      refine ⟨fun h => absurd hc h, fun v hv => ?_⟩
      rw [hcl] at hv
      cases hv
    · refine ⟨fun _ => by rw [hcl]; simp, fun v' hv' => ?_⟩
      rw [hcl] at hv'
      cases hv'
      exact ⟨hv, (hlen _ hk).symm⟩
  · intro hm
    have hc := hf.connect
    simp [hm] at hc
    obtain ⟨a, b, c⟩ := hhead hc.1
    exact ⟨a, b, hc.2, c⟩
  · intro hm
    refine ⟨?_, ?_⟩
    · by_cases hc : content = []
      · exact hc
      · have := hallow hc
        simp [requestAllowsContentB, hm] at this
    · intro f hfm
      rcases List.mem_append.mp hfm with h | h
      · have := hf.trace
        simp [hm] at this
        exact (traceFieldB_iff ctx f).mp (this f h)
      · simp [hm] at ht6
        exact (traceFieldB_iff ctx f).mp (ht6 f h)
  · intro hm hc
    have := hallow hc
    simp only [requestAllowsContentB, Bool.and_eq_true, Bool.or_eq_true] at this
    rcases this.2 with h | h
    · simp [hm] at h
    · unfold contentTypeOkB at h
      split at h
      · next v heq => exact ⟨v, heq, (mediaTypeB_iff v).mp h⟩
      · cases h
  · intro f hfm
    have := List.all_eq_true.mp ht4 f hfm
    simpa using this
  · intro h
    have := hf.upgrade
    rcases Bool.or_eq_true_iff.mp this with h1 | h1
    · have := of_decide_eq_true h1
      omega
    · exact (hasConnOptB_iff _ _).mp h1
  · intro h
    have := hf.persistent
    rw [h] at this
    exact (hasConnOptB_iff _ _).mp (by simpa using this)
  · intro h
    exact hexp ((hasExpect100B_iff _).mpr h)
  · intro h
    have := hf.waits
    rw [h] at this
    exact (hasExpect100B_iff _).mp (by simpa using this)

/-! ## Completeness of the head check -/

theorem headFacts_of_sendOk {ctx : ClientSendCtx} {r : Request} {kind : BodyKind}
    {content : Bytes} {trailers : List Field} {bytes : Bytes}
    (hfr : framingF strictChoices ⟨true, [], 0, r.headers⟩ = .ok kind)
    (h : RequestSendOk ctx { r with content := content, trailers := trailers } bytes) :
    HeadFacts ctx r kind ∧ requestTrailersB ctx r trailers = true ∧
      (content ≠ [] → requestAllowsContentB r = true) ∧
      (hasExpect100B r.headers = true → content ≠ []) ∧
      (∀ n, kind = .length n → content.length = n ∧ trailers = []) := by
  unfold RequestSendOk at h
  dsimp only at h
  obtain ⟨lines, body, hb, hline, hver, huri, huh, hsend, hknown, hrep, hhost, hsw, htgt, hte,
    hnote, hconn, htrace, hopt, htrl, hbody, hteF, hupg, hco, hpers, hexp, hwait⟩ := h
  -- content needs the method to allow it
  have hallow : content ≠ [] → requestAllowsContentB r = true := by
    intro hc
    simp only [requestAllowsContentB, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨?_, ?_⟩
    · by_cases hm : r.method = str "TRACE"
      · exact absurd (htrace hm).1 hc
      · exact bne_iff_ne.mpr hm
    · by_cases hm : r.method = str "OPTIONS"
      · right
        obtain ⟨v, hv, hmt⟩ := hopt hm hc
        unfold contentTypeOkB
        rw [hv]
        exact (mediaTypeB_iff v).mpr hmt
      · left
        exact bne_iff_ne.mpr hm
  have hexpB : hasExpect100B r.headers = true → content ≠ [] :=
    fun he => hexp ((hasExpect100B_iff _).mp he)
  -- the trailer fields have lines
  have hTS : trailers.all sendFieldB = true := by
    unfold SendBody at hbody
    cases hte' : combinedValue r.headers (str "Transfer-Encoding") with
    | none =>
      rw [hte'] at hbody
      obtain ⟨_, _, rfl⟩ := hbody
      rfl
    | some tv =>
      rw [hte'] at hbody
      obtain ⟨tcs, _, hif⟩ := hbody
      by_cases hcf : chunkedFinal tcs = true
      · simp only [hcf, ↓reduceIte] at hif
        obtain ⟨_, cb, ⟨parts, last, tlines, _, _, _, hE⟩, _, rfl⟩ := hif
        exact (sendFields_iff _).mp ⟨tlines, hE⟩
      · simp only [hcf] at hif
        obtain ⟨_, _, rfl⟩ := hif
        rfl
  have hk := (knownFields_iff _).mpr hknown
  rw [List.all_append, Bool.and_eq_true] at hk
  have htraceB : ∀ fs : List Field, (∀ f ∈ fs, f ∈ r.headers ++ trailers) →
      (r.method != str "TRACE" || fs.all (traceFieldB ctx)) = true := by
    intro fs hsub
    by_cases hm : r.method = str "TRACE"
    · refine Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun f hfm => ?_))
      exact (traceFieldB_iff ctx f).mpr ((htrace hm).2 f (hsub f hfm))
    · exact Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr hm))
  have htrB : requestTrailersB ctx r trailers = true := by
    simp only [requestTrailersB, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨hTS, hk.2⟩, (noForbiddenRepeatsB_iff _ _).mpr hrep⟩, ?_⟩,
      (connectionOptionsOkB_iff _ _ _ _).mpr hco⟩,
      htraceB trailers (fun f hfm => List.mem_append_right _ hfm)⟩
    refine List.all_eq_true.mpr fun f hfm => ?_
    have := htrl f hfm
    simp [this.1, this.2]
  -- what the kind says
  have hkind : codingB ctx r kind = true ∧
      (r.method = str "CONNECT" → headOnly kind = true) ∧
      (lengthPosB kind = true → content ≠ []) ∧
      (content ≠ [] → contentKindB kind = true) ∧
      (∀ n, kind = .length n → content.length = n ∧ trailers = []) := by
    unfold SendBody at hbody
    rcases framing_request hfr with ⟨hte', hcl, rfl⟩ | ⟨hte', v, hcl, hv, rfl⟩ |
      ⟨tv, tcs, hte', hcl, hp, hcf, rfl⟩
    · rw [hte'] at hbody
      refine ⟨by simp [codingB, hbody.1], fun _ => rfl, fun hl => by simp [lengthPosB] at hl,
        fun hc => ?_, fun n hn => by cases hn⟩
      exact absurd hcl ((hnote hte').1 hc)
    · rw [hte'] at hbody
      have hlen := ((hnote hte').2 v hcl).2
      refine ⟨by simp [codingB, hbody.1], fun hm => ?_, fun hl => ?_, fun hc => ?_,
        fun n hn => ?_⟩
      · rw [(hconn hm).1] at hlen
        rw [hlen]
        rfl
      · simp only [lengthPosB, decide_eq_true_eq] at hl
        intro hc
        rw [hc] at hlen
        simp at hlen
        omega
      · simp only [contentKindB, decide_eq_true_eq]
        cases content with
        | nil => exact absurd rfl hc
        | cons x xs =>
          rw [hlen]
          simp
      · cases hn
        exact ⟨hlen.symm, hbody.2.2⟩
    · rw [hte'] at hbody
      obtain ⟨h11, hv, hcl0, tcs', hS, hfl, _⟩ := hte tv hte'
      obtain ⟨tcs2, hS2, hif⟩ := hbody
      have e1 := (parseTransferEncoding_iff tv tcs').mpr (senderTransferEncoding_recv hS)
      have e2 := (parseTransferEncoding_iff tv tcs2).mpr (senderTransferEncoding_recv hS2)
      rw [hp] at e1 e2
      cases e1
      cases e2
      simp only [hcf, ↓reduceIte] at hif
      have hs := (parseSenderTransferEncoding_iff tv tcs).mpr hS
      refine ⟨by simp [codingB, h11, hv, hcl0, hte', hs, hfl, hif.1], fun hm => ?_,
        fun hl => by simp [lengthPosB] at hl, fun _ => rfl, fun n hn => by cases hn⟩
      have := (hconn hm).2.2.1
      rw [hte'] at this
      cases this
  obtain ⟨hcod, hconnK, hposK, hcontK, hlenK⟩ := hkind
  refine ⟨?_, htrB, hallow, hexpB, hlenK⟩
  refine ⟨(framingB_iff _ _).mpr hfr, (requestLineValidB_iff _).mpr hline, ?_,
    (absUriValidB_iff _).mpr huri, (httpHostOkB_iff _).mpr huh,
    (sendFields_iff _).mp ⟨lines, hsend⟩, hk.1,
    (noForbiddenRepeatsB_iff _ _).mpr (noForbiddenRepeats_left hrep), ?_, ?_,
    (requestTargetB_iff ctx r).mpr htgt, hcod, ?_,
    htraceB r.headers (fun f hfm => List.mem_append_left _ hfm), ?_,
    (teFieldOkB_iff _).mpr hteF, ?_,
    (connectionOptionsOkB_iff _ _ _ _).mpr (connectionOptionsOk_nil hco), ?_, ?_, ?_⟩
  · simpa using hver
  · simpa using hhost
  · cases hs : ctx.serverWide with
    | false => rfl
    | true => simp [hsw hs]
  · by_cases hm : r.method = str "CONNECT"
    · simp [hm, hconnK hm, (hconn hm).2.2.1]
    · simp [hm]
  · cases hl : lengthPosB kind with
    | false => rfl
    | true => simp [hallow (hposK hl)]
  · by_cases h0 : countOf r.headers (str "Upgrade") = 0
    · simp [h0]
    · simp [h0, (hasConnOptB_iff _ _).mpr (hupg (by omega))]
  · cases hp : ctx.persistent with
    | false => simp [(hasConnOptB_iff _ _).mpr (hpers hp)]
    | true => rfl
  · cases he : hasExpect100B r.headers with
    | false => rfl
    | true => simp [hcontK (hexpB he)]
  · cases hw : ctx.waitsFor100 with
    | false => rfl
    | true => simp [(hasExpect100B_iff _).mpr (hwait hw)]

end Http1Spec.Ref
