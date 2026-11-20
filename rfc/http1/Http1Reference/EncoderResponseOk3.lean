import Http1Reference.EncoderResponseOk2

/-!
# The head's rules and a body make a response a server may send, and back

`sound_assemble`: what the head settles (`HeadOk`), what the trailer check
settles (`TrailersOk`) and a body of the head's kind give
`ResponseSendRecommended`. `spec_inv`: a response the spec lets a server
generate, framed as its kind says, passes both checks, and its content and
trailer fields fit the kind.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace EncResp

theorem countOf_append (a b : List Field) (n : Bytes) :
    countOf (a ++ b) n = countOf a n + countOf b n := by
  simp [countOf, valuesOf, List.filter_append]

theorem repeats_left {lb : Bytes → Bool} {fs tr : List Field}
    (h : NoForbiddenRepeats lb (fs ++ tr)) : NoForbiddenRepeats lb fs := by
  intro f hf hc
  exact h f (List.mem_append_left _ hf) (by rw [countOf_append]; omega)

theorem connOpts_left {cs ee : Bytes → Bool} {fs tr : List Field}
    (h : ConnectionOptionsOk cs ee fs tr) : ConnectionOptionsOk cs ee fs [] :=
  ⟨fun f hf => h.1 f (List.mem_append_left _ (by simpa using hf)), h.2⟩

theorem nb_headOnly {ctx : ServerSendCtx} {r : Response} {kind : BodyKind} {closes : Bool}
    (h : HeadOk ctx r kind closes) (hn : NB ctx.method r.status) : headOnly kind = true := by
  rcases framing_inv h.framing with ⟨_, hk⟩ | ⟨hnn, _⟩
  · exact hk
  · exact absurd hn hnn

/-- RFC 9112 6.1, 6.3: the body of a response that has one is the body the
framing fields call for. -/
theorem sendBody_of {ctx : ServerSendCtx} {r : Response} {kind : BodyKind} {closes : Bool}
    (h : HeadOk ctx r kind closes) (hnb : ¬ NB ctx.method r.status)
    {content body : Bytes} {tr : List Field}
    (hch : ∀ o, kind = .chunked o →
      ∃ cb, ChunkedStrict body cb ∧ cb.content = content ∧ cb.trailers = tr)
    (hnch : (∀ o, kind ≠ .chunked o) → body = content ∧ tr = []) :
    ∃ cs, r.codings = some cs ∧ SendBody r.headers content cs tr body := by
  have hc := h.codings.2 hnb
  rcases framing_inv h.framing with
    ⟨hn, _⟩ | ⟨_, ⟨tv, tcs, hte, _, htv, ⟨hcf, rfl⟩ | ⟨hcf, rfl⟩⟩ |
      ⟨hte, ⟨v, _, _, rfl⟩ | ⟨_, rfl⟩⟩⟩
  · exact absurd hn hnb
  · obtain ⟨tv', tcs', hte', hs, hcod⟩ := hc
    rw [hte] at hte'
    cases hte'
    have := recv_unique (senderTransferEncoding_recv hs) htv
    subst this
    refine ⟨_, hcod, ?_⟩
    unfold SendBody
    rw [hte]
    exact ⟨tcs', hs, by rw [ite_eq_left hcf]; exact ⟨rfl, hch _ rfl⟩⟩
  · obtain ⟨_, ⟨tv', tcs', hte', hs, hcod⟩ | ⟨hte', _⟩⟩ := hc
    · rw [hte] at hte'
      cases hte'
      have := recv_unique (senderTransferEncoding_recv hs) htv
      subst this
      obtain ⟨hb, ht⟩ := hnch (fun o ho => by cases ho)
      refine ⟨_, hcod, ?_⟩
      unfold SendBody
      rw [hte]
      exact ⟨tcs', hs, by rw [ite_eq_right (by simp [hcf])]; exact ⟨rfl, hb, ht⟩⟩
    · rw [hte] at hte'
      cases hte'
  · obtain ⟨hcod, _⟩ := hc
    obtain ⟨hb, ht⟩ := hnch (fun o ho => by cases ho)
    refine ⟨[], hcod, ?_⟩
    unfold SendBody
    rw [hte]
    exact ⟨rfl, hb, ht⟩
  · obtain ⟨_, ⟨tv', tcs', hte', _⟩ | ⟨_, hcod⟩⟩ := hc
    · rw [hte] at hte'
      cases hte'
    · obtain ⟨hb, ht⟩ := hnch (fun o ho => by cases ho)
      refine ⟨[], hcod, ?_⟩
      unfold SendBody
      rw [hte]
      exact ⟨rfl, hb, ht⟩

/-- RFC 9112 6.3: a response without a final chunked coding or a length ends by
closing the connection. -/
theorem closes_clauses {ctx : ServerSendCtx} {r : Response} {kind : BodyKind} {closes : Bool}
    (h : HeadOk ctx r kind closes) (hnb : ¬ NB ctx.method r.status) :
    (∀ tv tcs, combinedValue r.headers (str "Transfer-Encoding") = some tv →
      SenderTransferEncoding tv tcs →
        (tcs.filter isChunked).length ≤ 1 ∧ (chunkedFinal tcs = false → closes = true)) ∧
    (combinedValue r.headers (str "Transfer-Encoding") = none ∧
      ¬ countOf r.headers (str "Content-Length") > 0 → closes = true) := by
  have hc := h.codings.2 hnb
  rcases framing_inv h.framing with
    ⟨hn, _⟩ | ⟨_, ⟨tv, tcs, hte, _, htv, ⟨hcf, rfl⟩ | ⟨hcf, rfl⟩⟩ |
      ⟨hte, ⟨v, hv, _, rfl⟩ | ⟨_, rfl⟩⟩⟩
  · exact absurd hn hnb
  · refine ⟨fun tv' tcs' hte' hs => ⟨(h.acceptable tv' tcs' hte' hs).1, fun hcf' => ?_⟩,
      fun hx => ?_⟩
    · rw [hte] at hte'
      cases hte'
      have := recv_unique (senderTransferEncoding_recv hs) htv
      rw [this, hcf] at hcf'
      cases hcf'
    · rw [hte] at hx
      cases hx.1
  · have hcl : closes = true := by
      obtain ⟨x, _⟩ := hc
      exact x
    exact ⟨fun tv' tcs' hte' hs => ⟨(h.acceptable tv' tcs' hte' hs).1, fun _ => hcl⟩,
      fun _ => hcl⟩
  · refine ⟨fun tv' tcs' hte' hs => ?_, fun hx => absurd (combined_some_count hv) hx.2⟩
    rw [hte] at hte'
    cases hte'
  · have hcl : closes = true := by
      obtain ⟨x, _⟩ := hc
      exact x
    refine ⟨fun tv' tcs' hte' hs => ?_, fun _ => hcl⟩
    rw [hte] at hte'
    cases hte'

/-- The head's rules, the trailer rules and a body of the head's kind are a
response the spec lets a server generate. -/
theorem sound_assemble {ctx : ServerSendCtx} {r : Response} {kind : BodyKind} {closes : Bool}
    (h : HeadOk ctx r kind closes) {content body : Bytes} {tr : List Field}
    (htr : TrailersOk ctx r.headers tr)
    (hlen : ∀ n, kind = .length n → content.length = n)
    (hnobody : NB ctx.method r.status → body = [] ∧ content = [] ∧ tr = [])
    (h205 : r.status = 205 → content = [])
    (hch : ∀ o, kind = .chunked o →
      ∃ cb, ChunkedStrict body cb ∧ cb.content = content ∧ cb.trailers = tr)
    (hnch : (∀ o, kind ≠ .chunked o) → body = content ∧ tr = []) :
    ResponseSendRecommended ctx { r with content := content, trailers := tr }
      (responseHeadBytes r ++ body) closes := by
  have hknown : KnownFieldsGrammar (r.headers ++ tr) :=
    (knownFields_iff _).mp (by rw [List.all_append, h.known, htr.known]; rfl)
  have hclv : ∀ v, combinedValue r.headers (str "Content-Length") = some v →
      contentLengthValue v ∧
        (if ctx.method = str "HEAD" ∨ r.status = 304 then ctx.getLength = some (decValue v)
         else decValue v = content.length) := by
    intro v hv
    obtain ⟨hcv, hif⟩ := h.clValue v hv
    refine ⟨hcv, ?_⟩
    by_cases hh : ctx.method = str "HEAD" ∨ r.status = 304
    · rw [ite_eq_left hh] at hif ⊢
      exact hif
    · rw [ite_eq_right hh] at hif ⊢
      exact (hlen _ hif).symm
  have hnone : NB ctx.method r.status →
      body = [] ∧ content = [] ∧ r.codings = some [] ∧ tr = [] := by
    intro hn
    obtain ⟨hb, hc, ht⟩ := hnobody hn
    exact ⟨hb, hc, h.codings.1 hn, ht⟩
  have hbody : ¬ (ctx.method = str "HEAD" ∨ isInformational r.status = true ∨ r.status = 204 ∨
        r.status = 304) ∧ ¬ (ctx.method = str "CONNECT" ∧ isSuccessful r.status = true) →
      (∃ cs, r.codings = some cs ∧ SendBody r.headers content cs tr body) ∧
      (∀ tv tcs, combinedValue r.headers (str "Transfer-Encoding") = some tv →
        SenderTransferEncoding tv tcs →
          (tcs.filter isChunked).length ≤ 1 ∧ (chunkedFinal tcs = false → closes = true)) ∧
      (combinedValue r.headers (str "Transfer-Encoding") = none ∧
        ¬ countOf r.headers (str "Content-Length") > 0 → closes = true) := by
    rintro ⟨hn1, hn2⟩
    have hnb : ¬ NB ctx.method r.status := fun h' => h'.elim hn1 hn2
    obtain ⟨c1, c2⟩ := closes_clauses h hnb
    exact ⟨sendBody_of h hnb hch hnch, c1, c2⟩
  exact ⟨⟨fieldLinesOf r.headers, body, rfl, h.line, h.status, h.version,
    sendFields_canonical _ h.fields, hknown, htr.repeats, h.info, h.te, h.acceptable, h.cl,
    hclv, hnone, h205, hbody, htr.allowed, h.up101, h.up426, h.upOther, h.upConn,
    htr.connOpts, h.persistent, h.closeCloses, h.date,
    fun hc => ⟨h.noDate hc, htr.noDate hc⟩⟩, h.dateNow, h.announce⟩

/-- A response the spec lets a server generate, framed as `kind`, passes the
head check and the trailer check, and its content and trailer fields fit the
kind. -/
theorem spec_inv {ctx : ServerSendCtx} {r : Response} {kind : BodyKind} {closes : Bool}
    {content bytes : Bytes} {tr : List Field}
    (hf : Framing strictChoices ⟨false, ctx.method, r.status, r.headers⟩ (.ok kind))
    (h : ResponseSendRecommended ctx { r with content := content, trailers := tr } bytes
      closes) :
    HeadOk ctx r kind closes ∧ TrailersOk ctx r.headers tr ∧ (r.status = 205 → content = []) ∧
      (∀ n, kind = .length n → content.length = n) ∧ ((∀ o, kind ≠ .chunked o) → tr = []) := by
  obtain ⟨⟨lines, body, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16,
    s17, s18, s19, s20, s21, s22, s23, s24, s25⟩, r1, r2⟩ := h
  have s6' : KnownFieldsGrammar (r.headers ++ tr) := s6
  have s7' : NoForbiddenRepeats (listBasedKnown ctx.listBased) (r.headers ++ tr) := s7
  have s12' : ∀ v, combinedValue r.headers (str "Content-Length") = some v →
      contentLengthValue v ∧
        (if ctx.method = str "HEAD" ∨ r.status = 304 then ctx.getLength = some (decValue v)
         else decValue v = content.length) := s12
  have s13' : NB ctx.method r.status →
      body = [] ∧ content = [] ∧ r.codings = some [] ∧ tr = [] := s13
  have s14' : r.status = 205 → content = [] := s14
  have s15' : ¬ (ctx.method = str "HEAD" ∨ isInformational r.status = true ∨ r.status = 204 ∨
        r.status = 304) ∧ ¬ (ctx.method = str "CONNECT" ∧ isSuccessful r.status = true) →
      (∃ cs, r.codings = some cs ∧ SendBody r.headers content cs tr body) ∧
      (∀ tv tcs, combinedValue r.headers (str "Transfer-Encoding") = some tv →
        SenderTransferEncoding tv tcs →
          (tcs.filter isChunked).length ≤ 1 ∧ (chunkedFinal tcs = false → closes = true)) ∧
      (combinedValue r.headers (str "Transfer-Encoding") = none ∧
        ¬ countOf r.headers (str "Content-Length") > 0 → closes = true) := s15
  have s16' : ∀ f ∈ tr, headerOnlyField f.name = false ∧ ctx.trailerAllowed f.name = true := s16
  have s21' : ConnectionOptionsOk ctx.connectionSpecific ctx.endToEnd r.headers tr := s21
  have s25' : ctx.hasClock = false →
      countOf r.headers (str "Date") = 0 ∧ countOf tr (str "Date") = 0 := s25
  have hknown : r.headers.all knownFieldB = true ∧ tr.all knownFieldB = true := by
    have := (knownFields_iff _).mpr s6'
    rw [List.all_append, Bool.and_eq_true] at this
    exact this
  have key : (∀ v, combinedValue r.headers (str "Content-Length") = some v →
        ¬ (ctx.method = str "HEAD" ∨ r.status = 304) → kind = .length (decValue v)) ∧
      CodingsOk (NB ctx.method r.status) (combinedValue r.headers (str "Transfer-Encoding"))
        r.codings r.status kind closes ∧
      tr.all sendFieldB = true ∧ (∀ n, kind = .length n → content.length = n) ∧
      ((∀ o, kind ≠ .chunked o) → tr = []) := by
    rcases framing_inv hf with ⟨hn, hk⟩ | ⟨hnb, hB⟩
    · obtain ⟨_, hc, hcod, ht⟩ := s13' hn
      subst hc ht
      refine ⟨fun v hv hnh => ?_, ⟨fun _ => hcod, fun hnn => absurd hn hnn⟩, rfl,
        fun n hn' => ?_, fun _ => rfl⟩
      · obtain ⟨hi, h204, hcon⟩ := s11 (combined_some_count hv)
        rcases hn with (hh | hi' | h4 | h3) | hcn
        · exact absurd (Or.inl hh) hnh
        · rw [hi] at hi'
          cases hi'
        · exact absurd h4 h204
        · exact absurd (Or.inr h3) hnh
        · exact absurd hcn hcon
      · subst hn'
        exact (headOnly_length hk).symm
    · obtain ⟨⟨cs, hcod, hsb⟩, c1, c2⟩ :=
        s15' ⟨fun a => hnb (Or.inl a), fun a => hnb (Or.inr a)⟩
      unfold SendBody at hsb
      rcases hB with ⟨tv, tcs, hte, hcl0, htv, ⟨hcf, rfl⟩ | ⟨hcf, rfl⟩⟩ |
        ⟨hte, ⟨v, hv, hcv, rfl⟩ | ⟨hv, rfl⟩⟩
      · rw [hte] at hsb
        obtain ⟨tcs', hs, hif⟩ := hsb
        have := recv_unique (senderTransferEncoding_recv hs) htv
        subst this
        rw [ite_eq_left hcf] at hif
        obtain ⟨hcs, cb, hcb, _, hcbt⟩ := hif
        obtain ⟨_, _, tlines, _, _, _, htl⟩ := hcb
        have hco : CodingsOk (NB ctx.method r.status)
            (combinedValue r.headers (str "Transfer-Encoding")) r.codings r.status
            (.chunked tcs'.dropLast) closes := by
          refine ⟨fun hn => absurd hn hnb, fun _ => ?_⟩
          show ∃ tv tcs, combinedValue r.headers (str "Transfer-Encoding") = some tv ∧
            SenderTransferEncoding tv tcs ∧ r.codings = some tcs.dropLast
          exact ⟨tv, tcs', hte, hs, by rw [hcod, hcs]⟩
        refine ⟨fun v hv _ => absurd (combined_some_count hv) (by omega), hco, ?_,
          fun n hn' => (by cases hn'), fun hx => absurd rfl (hx _)⟩
        rw [← hcbt]
        exact (sendFields_iff _).mp ⟨tlines, htl⟩
      · rw [hte] at hsb
        obtain ⟨tcs', hs, hif⟩ := hsb
        have := recv_unique (senderTransferEncoding_recv hs) htv
        subst this
        rw [ite_eq_right (by simp [hcf])] at hif
        obtain ⟨hcs, _, htr⟩ := hif
        have hco : CodingsOk (NB ctx.method r.status)
            (combinedValue r.headers (str "Transfer-Encoding")) r.codings r.status
            (.untilClose tcs') closes := by
          refine ⟨fun hn => absurd hn hnb, fun _ => ?_⟩
          show closes = true ∧
            ((∃ tv tcs, combinedValue r.headers (str "Transfer-Encoding") = some tv ∧
                SenderTransferEncoding tv tcs ∧ r.codings = some tcs) ∨
              (combinedValue r.headers (str "Transfer-Encoding") = none ∧ r.codings = some []))
          exact ⟨(c1 tv tcs' hte hs).2 hcf, Or.inl ⟨tv, tcs', hte, hs, by rw [hcod, hcs]⟩⟩
        exact ⟨fun v hv _ => absurd (combined_some_count hv) (by omega), hco,
          (by rw [htr]; rfl), fun n hn' => (by cases hn'), fun _ => htr⟩
      · rw [hte] at hsb
        obtain ⟨hcs, _, htr⟩ := hsb
        have hnh : ¬ (ctx.method = str "HEAD" ∨ r.status = 304) := fun hh =>
          hnb (Or.inl (hh.elim Or.inl (fun x => Or.inr (Or.inr (Or.inr x)))))
        have hlen : decValue v = content.length := by
          have := (s12' v hv).2
          rw [ite_eq_right hnh] at this
          exact this
        have hco : CodingsOk (NB ctx.method r.status)
            (combinedValue r.headers (str "Transfer-Encoding")) r.codings r.status
            (.length (decValue v)) closes := by
          refine ⟨fun hn => absurd hn hnb, fun _ => ?_⟩
          show r.codings = some [] ∧ (r.status = 205 → decValue v = 0)
          exact ⟨by rw [hcod, hcs], fun h5 => by rw [hlen, s14' h5]; rfl⟩
        refine ⟨fun v' hv' _ => ?_, hco, (by rw [htr]; rfl), fun n hn' => ?_, fun _ => htr⟩
        · rw [hv] at hv'
          cases hv'
          rfl
        · cases hn'
          exact hlen.symm
      · rw [hte] at hsb
        obtain ⟨hcs, _, htr⟩ := hsb
        have hco : CodingsOk (NB ctx.method r.status)
            (combinedValue r.headers (str "Transfer-Encoding")) r.codings r.status
            (.untilClose []) closes := by
          refine ⟨fun hn => absurd hn hnb, fun _ => ?_⟩
          show closes = true ∧
            ((∃ tv tcs, combinedValue r.headers (str "Transfer-Encoding") = some tv ∧
                SenderTransferEncoding tv tcs ∧ r.codings = some tcs) ∨
              (combinedValue r.headers (str "Transfer-Encoding") = none ∧ r.codings = some []))
          exact ⟨c2 ⟨hte, by rw [(combined_none_iff _ _).mp hv]; omega⟩,
            Or.inr ⟨hte, by rw [hcod, hcs]⟩⟩
        refine ⟨fun v' hv' _ => ?_, hco, (by rw [htr]; rfl), fun n hn' => (by cases hn'),
          fun _ => htr⟩
        rw [hv] at hv'
        cases hv'
  obtain ⟨kcl, kcod, ktr, klen, knotr⟩ := key
  have hclv : ∀ v, combinedValue r.headers (str "Content-Length") = some v →
      contentLengthValue v ∧
        (if ctx.method = str "HEAD" ∨ r.status = 304 then ctx.getLength = some (decValue v)
         else kind = .length (decValue v)) := by
    intro v hv
    obtain ⟨hcv, hif⟩ := s12' v hv
    refine ⟨hcv, ?_⟩
    by_cases hh : ctx.method = str "HEAD" ∨ r.status = 304
    · rw [ite_eq_left hh] at hif ⊢
      exact hif
    · rw [ite_eq_right hh]
      exact kcl v hv hh
  have hhead : HeadOk ctx r kind closes := {
    framing := hf
    line := s2
    status := s3
    version := s4
    fields := (sendFields_iff _).mp ⟨lines, s5⟩
    known := hknown.1
    repeats := repeats_left s7'
    info := s8
    te := s9
    acceptable := s10
    cl := s11
    clValue := hclv
    codings := kcod
    up101 := s17
    up426 := s18
    upOther := s19
    upConn := s20
    connOpts := connOpts_left s21'
    persistent := s22
    closeCloses := s23
    date := s24
    noDate := fun hc => (s25' hc).1
    dateNow := r1
    announce := r2 }
  exact ⟨hhead, ⟨ktr, hknown.2, s7', s16', s21', fun hc => (s25' hc).2⟩, s14', klen, knotr⟩

end EncResp

end Http1Spec.Ref
