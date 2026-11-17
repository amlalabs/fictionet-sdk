import Http1Reference.ClientOk1
import Http1Reference.ClientOk4

/-!
# Each report of the client decoder is one the spec allows

The proofs behind `responseOpen_ok` and `responseEnd_ok` of `ClientOk.lean`,
by report shape: an unfinished head, a rejected head, the head-only kinds,
Content-Length, chunked, and a body that runs to the close.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-! ## The forms of `ResponseReportOk` -/

section Forms

variable {cfg : DecoderConfig} {method : Bytes} {rf : List Field} {input : Bytes} {conn : ConnEnd}

theorem reportOk_wait (h : ClientOk cfg method rf input conn .wait) :
    ResponseReportOk cfg method rf input conn ⟨[], none⟩ :=
  Or.inl ⟨rfl, h⟩

theorem reportOk_ended (hc : conn ≠ .open) (h : ClientOk cfg method rf input conn .incomplete) :
    ResponseReportOk cfg method rf input conn ⟨[], some .close⟩ :=
  Or.inr ⟨hc, rfl, h⟩

theorem reportOk_rejected {framing : Option FramingError}
    (h : ClientOk cfg method rf input conn .discard ∨
      (framing = none ∧ ClientOk cfg method rf input conn .abort))
    (hx : ∀ x, framing = some x → ∃ sl fs ah, respHeadDecodes cfg.choices input sl fs ah ∧
      Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.error x)) :
    ResponseReportOk cfg method rf input conn ⟨[.rejectedResponse framing], some .close⟩ :=
  ⟨rfl, rfl, h, hx⟩

theorem reportOk_complete {r : Response} {kind : BodyKind} {evs : List Event} {a : After}
    {content : Bytes} {trailers : List Field} (h0 : r.content = []) (h1 : r.trailers = [])
    (hh : ResponseHeadOk cfg method rf input r kind) (hb : BodyEvents kind content trailers evs)
    (hc : ∃ t, ClientOk cfg method rf input conn (.response { r with content, trailers } t a)) :
    ResponseReportOk cfg method rf input conn ⟨.responseHead r kind :: evs, some a⟩ :=
  ⟨h0, h1, hh, Or.inl ⟨content, trailers, a, hb, rfl, hc⟩⟩

theorem reportOk_partial {r : Response} {kind : BodyKind} {evs : List Event} {c : Bytes}
    (h0 : r.content = []) (h1 : r.trailers = [])
    (hh : ResponseHeadOk cfg method rf input r kind) (hce : ContentEvents c evs)
    (hp : ResponseContentPrefix cfg method input kind c)
    (hw : ClientOk cfg method rf input conn .wait) :
    ResponseReportOk cfg method rf input conn ⟨.responseHead r kind :: evs, none⟩ :=
  ⟨h0, h1, hh, Or.inr (Or.inl ⟨c, hce, hp, rfl, hw⟩)⟩

theorem reportOk_incomplete {r : Response} {kind : BodyKind} {evs : List Event} {c : Bytes}
    (h0 : r.content = []) (h1 : r.trailers = [])
    (hh : ResponseHeadOk cfg method rf input r kind)
    (hp : ResponseContentPrefix cfg method input kind c)
    (hev : ContentEvents c evs ∨
      ∃ pre, ContentEvents c pre ∧ evs = pre ++ [.brokenBody .badChunked])
    (hi : ClientOk cfg method rf input conn .incomplete)
    (hc : toClose kind = true → conn ≠ .open) :
    ResponseReportOk cfg method rf input conn ⟨.responseHead r kind :: evs, some .close⟩ :=
  ⟨h0, h1, hh, Or.inr (Or.inr (Or.inl ⟨⟨c, hp, hev⟩, rfl, hi, hc⟩))⟩

theorem reportOk_giveUp {r : Response} {kind : BodyKind} {evs : List Event} {c : Bytes}
    (h0 : r.content = []) (h1 : r.trailers = [])
    (hh : ResponseHeadOk cfg method rf input r kind) (hce : ContentEvents c evs)
    (hp : ResponseContentPrefix cfg method input kind c)
    (ha : ClientOk cfg method rf input conn .abort) (hk : toClose kind = false) :
    ResponseReportOk cfg method rf input conn ⟨.responseHead r kind :: evs, some .close⟩ :=
  ⟨h0, h1, hh, Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hce, hp, rfl, ha, hk⟩)))⟩

end Forms

/-! ## Events and bodies -/

theorem contentEvents_ok (c : Bytes) : ContentEvents c (contentEvents c) := by
  cases c with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons x c => exact ⟨[x :: c], by simp, by simp [concat], rfl⟩

theorem bodyEvents_headOnly {kind : BodyKind} (h : headOnly kind = true) :
    BodyEvents kind [] [] [] := by
  unfold BodyEvents
  simp [h]

theorem bodyEvents_end {kind : BodyKind} (h1 : headOnly kind = false) (h2 : toClose kind = false)
    (c : Bytes) (ts : List Field) : BodyEvents kind c ts (contentEvents c ++ [.endBody ts]) := by
  unfold BodyEvents
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, contentEvents_ok c, rfl⟩

theorem bodyEvents_toClose {kind : BodyKind} (h1 : headOnly kind = false)
    (h2 : toClose kind = true) (c : Bytes) : BodyEvents kind c [] (contentEvents c) := by
  unfold BodyEvents
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, contentEvents_ok c⟩

theorem readBody_length_inv {ch : Choices} {f : Bool} {conn : ConnEnd} {n : Nat} {s c : Bytes}
    {t : List Field} {next : Option Bytes} {tlen : Nat}
    (h : ReadBody ch f conn (.length n) s c t next tlen) : n ≤ s.length := by
  cases h with
  | length hb => simp [← hb]

theorem readBody_chunked_inv {ch : Choices} {f : Bool} {conn : ConnEnd}
    {o : List TransferCoding} {s c : Bytes} {t : List Field} {next : Option Bytes} {tlen : Nat}
    (h : ReadBody ch f conn (.chunked o) s c t next tlen) :
    ∃ cb rest tlen', RecvChunked ch f s cb rest tlen' := by
  cases h with
  | chunked hc => exact ⟨_, _, _, hc⟩

theorem readBody_untilClose_inv {ch : Choices} {f : Bool} {conn : ConnEnd}
    {tcs : List TransferCoding} {s c : Bytes} {t : List Field} {next : Option Bytes} {tlen : Nat}
    (h : ReadBody ch f conn (.untilClose tcs) s c t next tlen) : conn = .closed := by
  cases h with
  | untilClose hc => exact hc

theorem readBody_opaque_inv {ch : Choices} {f : Bool} {conn : ConnEnd}
    {s c : Bytes} {t : List Field} {next : Option Bytes} {tlen : Nat}
    (h : ReadBody ch f conn .untilCloseOpaque s c t next tlen) : conn = .closed := by
  cases h with
  | untilCloseOpaque hc => exact hc

/-- The trailer fields of a chunked body a strict recipient reads are safe. -/
theorem recvChunked_safe (ch : Choices) (h : StrictLines ch) (defs : FieldDefs) {f : Bool}
    {s rest : Bytes} {cb : ChunkedBody} {tlen : Nat} (hr : RecvChunked ch f s cb rest tlen) :
    FieldsSafe defs cb.trailers := by
  obtain ⟨parts, lastRaw, lastLine, tsect, tlines, endT, -, -, -, -, -, -, -, hfs, -⟩ := hr
  obtain ⟨-, logical, -, hpl⟩ := (recvFieldSection_lines ch h false f tlines cb.trailers).mp hfs
  exact parseFieldLines_safe defs logical cb.trailers hpl

/-! ## The body of a head the function decodes -/

section Decoded

variable {cfg : DecoderConfig} {method p start : Bytes} {fls : List Bytes} {ah : Bytes}
  {sl : StatusLine} {fs : List Field} {kind : BodyKind}

/-- No kind of the shape of `length n` reads a body from fewer than `n` octets. -/
theorem no_read_length {ch : Choices} {conn : ConnEnd} {n : Nat} {ah : Bytes}
    (hn : ¬ n ≤ ah.length) :
    ∀ k', kindShape (.length n) = kindShape k' → ∀ c t next tlen,
      ¬ ReadBody ch true conn k' ah c t next tlen := by
  intro k' hk c t next tlen hrb
  cases k' <;> simp [kindShape] at hk
  subst hk
  exact hn (readBody_length_inv hrb)

/-- No kind of the shape of chunked reads a body where no chunked body is. -/
theorem no_read_chunked {ch : Choices} {conn : ConnEnd} {o : List TransferCoding} {ah : Bytes}
    (hnot : ¬ ∃ cb rest tlen, RecvChunked ch true ah cb rest tlen) :
    ∀ k', kindShape (.chunked o) = kindShape k' → ∀ c t next tlen,
      ¬ ReadBody ch true conn k' ah c t next tlen := by
  intro k' hk c t next tlen hrb
  cases k' <;> simp [kindShape] at hk
  exact hnot (readBody_chunked_inv hrb)

/-- A body to the close is read only after a clean close. -/
theorem no_read_toClose {ch : Choices} {conn : ConnEnd} {kind : BodyKind} {ah : Bytes}
    (hk : toClose kind = true) (hc : conn ≠ .closed) :
    ∀ k', kindShape kind = kindShape k' → ∀ c t next tlen,
      ¬ ReadBody ch true conn k' ah c t next tlen := by
  intro k' hs c t next tlen hrb
  cases kind <;> simp [toClose] at hk <;> cases k' <;> simp [kindShape] at hs
  · exact hc (readBody_untilClose_inv hrb)
  · exact hc (readBody_opaque_inv hrb)

/-- A client that stops reading a chunked body after the content it reported,
with no `brokenBody` event, is right however the stream then ends: the response
is incomplete when the body is malformed or the stream ended before its end,
and else the client gave up on it (RFC 9112 8, 9.5). -/
theorem Decoded.stopped_chunked {o : List TransferCoding}
    (d : Decoded cfg method p start fls ah sl fs (.chunked o)) (rf : List Field) (conn : ConnEnd)
    {c : Bytes} (hpre : ChunkContentPrefix cfg.choices ah c) :
    ResponseReportOk cfg method rf p conn
      ⟨.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o) :: contentEvents c,
        some .close⟩ := by
  by_cases hb : ChunkedBroken cfg.choices true ah
  · exact reportOk_incomplete rfl rfl (d.headOk rf) (d.contentPrefix hpre)
      (Or.inl (contentEvents_ok c))
      (allowed_incomplete_broken d.prof.fold d.prof.noRequestLines d.decodes d.framing hb)
      (by simp [toClose])
  · by_cases hr : ∃ r a, RecvResponse cfg.choices method p conn r a
    · exact reportOk_giveUp rfl rfl (d.headOk rf) (contentEvents_ok c) (d.contentPrefix hpre)
        (allowed_abort d.prof.fold d.prof.noRequestLines d.no_error (d.no_broken (fun _ => hb))
          (Or.inr hr)) rfl
    · by_cases hc : conn = .open
      · exact reportOk_giveUp rfl rfl (d.headOk rf) (contentEvents_ok c) (d.contentPrefix hpre)
          (allowed_abort d.prof.fold d.prof.noRequestLines d.no_error (d.no_broken (fun _ => hb))
            (Or.inl hc)) rfl
      · exact reportOk_incomplete rfl rfl (d.headOk rf) (d.contentPrefix hpre)
          (Or.inl (contentEvents_ok c))
          (allowed_incomplete_closed d.prof.fold d.prof.noRequestLines hc hr d.no_error
            d.headComplete) (by simp [toClose])

/-- The report on the body of a decoded head: one that waits is right while the
connection is open; one that stops is right however the stream then ends. -/
theorem Decoded.body_ok (d : Decoded cfg method p start fls ah sl fs kind) (rf : List Field) :
    match (responseBody cfg sl fs (.responseHead (deliverResponse sl fs kind) kind)
      kind ah).stop with
    | none => ResponseReportOk cfg method rf p .open
        (responseBody cfg sl fs (.responseHead (deliverResponse sl fs kind) kind) kind ah)
    | some _ => ∀ conn, ResponseReportOk cfg method rf p conn
        (responseBody cfg sl fs (.responseHead (deliverResponse sl fs kind) kind)
          kind ah) := by
  have lines := d.prof.lines
  cases kind with
  | none =>
    intro conn
    exact reportOk_complete rfl rfl (d.headOk rf) (bodyEvents_headOnly rfl)
      (d.clientOk_response rf conn ReadBody.none
        (afterOk_message _ _ _ _ _ (by simp) (by simp)) (fieldsSafe_nil _))
  | tunnel =>
    intro conn
    exact reportOk_complete rfl rfl (d.headOk rf) (bodyEvents_headOnly rfl)
      (d.clientOk_response rf conn ReadBody.tunnel (afterOk_tunnel _ _ _ _) (fieldsSafe_nil _))
  | switched =>
    intro conn
    exact reportOk_complete rfl rfl (d.headOk rf) (bodyEvents_headOnly rfl)
      (d.clientOk_response rf conn ReadBody.switched (afterOk_switched _ _ _ _) (fieldsSafe_nil _))
  | length n =>
    cases n with
    | zero =>
      intro conn
      exact reportOk_complete rfl rfl (d.headOk rf) (bodyEvents_headOnly rfl)
        (d.clientOk_response rf conn (ReadBody.length (body := []) (rest := ah) rfl)
          (afterOk_message _ _ _ _ _ (by simp) (by simp)) (fieldsSafe_nil _))
    | succ m =>
      by_cases hn : m + 1 ≤ ah.length
      · have e : responseBody cfg sl fs
            (.responseHead (deliverResponse sl fs (.length (m + 1))) (.length (m + 1)))
            (.length (m + 1)) ah =
            ⟨[.responseHead (deliverResponse sl fs (.length (m + 1))) (.length (m + 1)),
                .content (ah.take (m + 1)), .endBody []],
              some (afterMessage cfg.choices sl fs (ah.drop (m + 1)))⟩ := by
          simp [responseBody, hn]
        rw [e]
        intro conn
        have hne : ah.take (m + 1) ≠ [] := by
          intro he
          have hl := congrArg List.length he
          simp only [List.length_take, List.length_nil] at hl
          omega
        have hrb : ReadBody cfg.choices true conn (.length (m + 1)) ah (ah.take (m + 1)) []
            (some (ah.drop (m + 1))) 0 := by
          have := ReadBody.length (ch := cfg.choices) (allowFold := true) (conn := conn)
            (n := m + 1) (body := ah.take (m + 1)) (rest := ah.drop (m + 1))
            (by simp only [List.length_take]; omega)
          rwa [List.take_append_drop] at this
        have hbe := bodyEvents_end (kind := .length (m + 1)) rfl rfl (ah.take (m + 1)) []
        rw [contentEvents_ne hne] at hbe
        exact reportOk_complete rfl rfl (d.headOk rf) hbe
          (d.clientOk_response rf conn hrb (afterOk_message _ _ _ _ _ (by simp) (by simp))
            (fieldsSafe_nil _))
      · have e : responseBody cfg sl fs
            (.responseHead (deliverResponse sl fs (.length (m + 1))) (.length (m + 1)))
            (.length (m + 1)) ah =
            ⟨.responseHead (deliverResponse sl fs (.length (m + 1))) (.length (m + 1)) ::
              contentEvents ah, none⟩ := by
          simp [responseBody, hn]
        rw [e]
        have hpre : BodyContentPrefix cfg.choices (.length (m + 1)) ah ah := by
          show ah <+: ah.take (m + 1)
          rw [List.take_of_length_le (by omega)]
          exact List.prefix_refl ah
        exact reportOk_partial rfl rfl (d.headOk rf) (contentEvents_ok ah) (d.contentPrefix hpre)
          (d.clientOk_wait rf (no_read_length hn) (fun ⟨_, h⟩ => by cases h))
  | chunked o =>
    cases hr : chunkedRun false (clientBodyLimits cfg) ah with
    | done c ts rest =>
      have e : responseBody cfg sl fs
          (.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o)) (.chunked o) ah =
          ⟨.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o) ::
            (contentEvents c ++ [.endBody ts]), some (afterMessage cfg.choices sl fs rest)⟩ := by
        simp [responseBody, hr]
      rw [e]
      intro conn
      obtain ⟨cb, tlen, hrc, rfl, rfl⟩ := chunkedRun_done_client cfg.choices lines (clientBodyLimits cfg) ah c rest ts hr
      exact reportOk_complete rfl rfl (d.headOk rf) (bodyEvents_end rfl rfl _ _)
        (d.clientOk_response rf conn (ReadBody.chunked hrc)
          (afterOk_message _ _ _ _ _ (by simp) (by simp))
          (recvChunked_safe cfg.choices lines cfg.defs hrc))
    | more c =>
      have e : responseBody cfg sl fs
          (.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o)) (.chunked o) ah =
          ⟨.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o) :: contentEvents c,
            none⟩ := by
        simp [responseBody, hr]
      rw [e]
      obtain ⟨hnot, hext, hpre⟩ := chunkedRun_more cfg.choices lines false (clientBodyLimits cfg) ah c hr
      exact reportOk_partial rfl rfl (d.headOk rf) (contentEvents_ok c) (d.contentPrefix hpre)
        (d.clientOk_wait rf (no_read_chunked hnot) (fun _ hb => by
          unfold ChunkedBroken at hb
          exact hb hext))
    | broken c e' =>
      obtain ⟨hpre, hcase⟩ :=
        chunkedRun_broken_client cfg.choices lines (clientBodyLimits cfg) ah c e' hr
      by_cases he : e' = .badChunked
      · have e : responseBody cfg sl fs
            (.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o)) (.chunked o) ah =
            ⟨.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o) ::
              (contentEvents c ++ [.brokenBody .badChunked]), some .close⟩ := by
          simp [responseBody, hr, he]
        rw [e]
        intro conn
        have hb : ChunkedBroken cfg.choices true ah := by
          rcases hcase with ⟨-, hb⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact hb
          · rw [he] at h; cases h
          · rw [he] at h; cases h
        exact reportOk_incomplete rfl rfl (d.headOk rf) (d.contentPrefix hpre)
          (Or.inr ⟨contentEvents c, contentEvents_ok c, rfl⟩)
          (allowed_incomplete_broken d.prof.fold d.prof.noRequestLines d.decodes d.framing hb)
          (by simp [toClose])
      · have e : responseBody cfg sl fs
            (.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o)) (.chunked o) ah =
            ⟨.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o) :: contentEvents c,
              some .close⟩ := by
          simp [responseBody, hr, he]
        rw [e]
        intro conn
        exact d.stopped_chunked rf conn hpre
  | untilClose tcs =>
    exact reportOk_partial rfl rfl (d.headOk rf) (contentEvents_ok ah)
      (d.contentPrefix (kind := .untilClose tcs) (List.prefix_refl ah))
      (d.clientOk_wait rf (no_read_toClose rfl (by simp)) (fun ⟨_, h⟩ => by cases h))
  | untilCloseOpaque =>
    exact reportOk_partial rfl rfl (d.headOk rf) (contentEvents_ok ah)
      (d.contentPrefix (kind := .untilCloseOpaque) (List.prefix_refl ah))
      (d.clientOk_wait rf (no_read_toClose rfl (by simp)) (fun ⟨_, h⟩ => by cases h))

/-- The report at the end of the stream, on a body that was still waiting. -/
theorem Decoded.end_ok (d : Decoded cfg method p start fls ah sl fs kind) (rf : List Field)
    (conn : ConnEnd) (hc : conn ≠ .open)
    (hw : (responseBody cfg sl fs (.responseHead (deliverResponse sl fs kind) kind)
      kind ah).stop = none) :
    ResponseReportOk cfg method rf p conn
      ⟨(responseBody cfg sl fs (.responseHead (deliverResponse sl fs kind) kind)
        kind ah).events, some .close⟩ := by
  have lines := d.prof.lines
  cases kind with
  | none => simp [responseBody] at hw
  | tunnel => simp [responseBody] at hw
  | switched => simp [responseBody] at hw
  | length n =>
    cases n with
    | zero => simp [responseBody] at hw
    | succ m =>
      by_cases hn : m + 1 ≤ ah.length
      · simp [responseBody, hn] at hw
      · have e : responseBody cfg sl fs
            (.responseHead (deliverResponse sl fs (.length (m + 1))) (.length (m + 1)))
            (.length (m + 1)) ah =
            ⟨.responseHead (deliverResponse sl fs (.length (m + 1))) (.length (m + 1)) ::
              contentEvents ah, none⟩ := by
          simp [responseBody, hn]
        rw [e]
        have hpre : BodyContentPrefix cfg.choices (.length (m + 1)) ah ah := by
          show ah <+: ah.take (m + 1)
          rw [List.take_of_length_le (by omega)]
          exact List.prefix_refl ah
        exact reportOk_incomplete rfl rfl (d.headOk rf) (d.contentPrefix hpre)
          (Or.inl (contentEvents_ok ah)) (d.clientOk_incomplete rf conn hc (no_read_length hn))
          (by simp [toClose])
  | chunked o =>
    cases hr : chunkedRun false (clientBodyLimits cfg) ah with
    | done c ts rest => simp [responseBody, hr] at hw
    | broken c e' => by_cases he : e' = .badChunked <;> simp [responseBody, hr, he] at hw
    | more c =>
      have e : responseBody cfg sl fs
          (.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o)) (.chunked o) ah =
          ⟨.responseHead (deliverResponse sl fs (.chunked o)) (.chunked o) :: contentEvents c,
            none⟩ := by
        simp [responseBody, hr]
      rw [e]
      obtain ⟨hnot, -, hpre⟩ := chunkedRun_more cfg.choices lines false (clientBodyLimits cfg) ah c hr
      exact reportOk_incomplete rfl rfl (d.headOk rf) (d.contentPrefix hpre)
        (Or.inl (contentEvents_ok c)) (d.clientOk_incomplete rf conn hc (no_read_chunked hnot))
        (by simp [toClose])
  | untilClose tcs =>
    cases conn with
    | «open» => exact absurd rfl hc
    | closed =>
      exact reportOk_complete rfl rfl (d.headOk rf) (bodyEvents_toClose rfl rfl ah)
        (d.clientOk_response rf .closed (ReadBody.untilClose rfl) (afterOk_none _ _ _ _)
          (fieldsSafe_nil _))
    | closedWithError =>
      exact reportOk_incomplete rfl rfl (d.headOk rf)
        (d.contentPrefix (kind := .untilClose tcs) (List.prefix_refl ah))
        (Or.inl (contentEvents_ok ah))
        (d.clientOk_incomplete rf .closedWithError hc (no_read_toClose rfl (by simp)))
        (by simp)
  | untilCloseOpaque =>
    cases conn with
    | «open» => exact absurd rfl hc
    | closed =>
      exact reportOk_complete rfl rfl (d.headOk rf) (bodyEvents_toClose rfl rfl ah)
        (d.clientOk_response rf .closed (ReadBody.untilCloseOpaque rfl) (afterOk_none _ _ _ _)
          (fieldsSafe_nil _))
    | closedWithError =>
      exact reportOk_incomplete rfl rfl (d.headOk rf)
        (d.contentPrefix (kind := .untilCloseOpaque) (List.prefix_refl ah))
        (Or.inl (contentEvents_ok ah))
        (d.clientOk_incomplete rf .closedWithError hc (no_read_toClose rfl (by simp)))
        (by simp)

end Decoded

/-! ## An unfinished head -/

/-- On an unfinished head nothing decodes, no response is complete, and the
client may wait, give up while the connection is open, or record the response
as incomplete when the stream ends. -/
theorem unfinished_facts (cfg : DecoderConfig) (prof : Profile cfg.choices) (method : Bytes)
    (rf : List Field) (p : Bytes)
    (hnc : ∀ start fls ah, headOf cfg.choices false p ≠ .complete start fls ah) :
    ClientOk cfg method rf p .open .wait ∧ ClientOk cfg method rf p .open .abort ∧
      ∀ conn, conn ≠ .open → ClientOk cfg method rf p conn .incomplete := by
  have hnd := not_decodes_of_unfinished cfg.choices prof.lines prof.lenient p hnc
  have hne : ¬ ∃ sl fs ah e, respHeadDecodes cfg.choices p sl fs ah ∧
      Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.error e) :=
    fun ⟨sl, fs, ah, _, hd, _⟩ => hnd ⟨sl, fs, ah, hd⟩
  have hnb : ¬ ∃ sl fs ah others, respHeadDecodes cfg.choices p sl fs ah ∧
      Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.ok (.chunked others)) ∧
      ChunkedBroken cfg.choices true ah :=
    fun ⟨sl, fs, ah, _, hd, _⟩ => hnd ⟨sl, fs, ah, hd⟩
  have hnr : ∀ conn, ¬ ∃ r a, RecvResponse cfg.choices method p conn r a := by
    rintro conn ⟨r, a, start, fls, ah, sl, kind, next, hsplit, hsl, hfs, -⟩
    exact hnd ⟨sl, r.headers, ah, start, fls, hsplit, hsl, hfs⟩
  have hd : ClientAllowedUnder.headCompleteResp cfg.choices p →
      ∃ sl fs ah, respHeadDecodes cfg.choices p sl fs ah := by
    intro hc
    obtain ⟨start, fls, ah, hh⟩ := (headCompleteResp_iff cfg.choices prof.lines p).mp hc
    exact absurd hh (hnc start fls ah)
  exact ⟨allowed_wait prof.fold prof.noRequestLines rfl (hnr .open) hnb hne hd,
    allowed_abort prof.fold prof.noRequestLines hne hnb (Or.inl rfl),
    fun conn hc => allowed_incomplete_closed prof.fold prof.noRequestLines hc (hnr conn) hne hd⟩

/-! ## Giving up -/

/-- No octets: the start-line is unfinished. -/
theorem headOf_nil (ch : Choices) (isServer : Bool) : headOf ch isServer [] = .inStart [] := by
  unfold headOf
  obtain ⟨es, he, -, -, -⟩ := HeadFacts.dropEmptyLines_split ch (ch.emptyLinesBefore isServer) []
  have hD : dropEmptyLines ch (ch.emptyLinesBefore isServer) [] = [] :=
    (List.append_eq_nil_iff.mp he.symm).2
  rw [hD]
  rfl

/-- The give-up report is right for the octets before the last one read, with
the connection open, when the octets hold no complete head. -/
theorem gaveUp_unfinished (cfg : DecoderConfig) (prof : Profile cfg.choices) (method : Bytes)
    (rf : List Field) (p : Bytes)
    (hnc : ∀ start fls ah, headOf cfg.choices false p ≠ .complete start fls ah) (hne : p ≠ []) :
    ∃ seen more, more ≠ [] ∧ p = seen ++ more ∧
      ResponseReportOk cfg method rf seen .open gaveUp := by
  rcases List.eq_nil_or_concat p with rfl | ⟨seen, x, hp⟩
  · exact absurd rfl hne
  · rw [List.concat_eq_append] at hp
    subst hp
    have hnc' : ∀ start fls ah, headOf cfg.choices false seen ≠ .complete start fls ah :=
      fun start fls ah h => hnc start fls (ah ++ [x])
        (headOf_complete_append cfg.choices false seen [x] start fls ah h)
    exact ⟨seen, [x], by simp, rfl, reportOk_rejected
      (Or.inr ⟨rfl, (unfinished_facts cfg prof method rf seen hnc').2.1⟩)
      (fun x hx => by cases hx)⟩

/-- The give-up report is right for the octets before the last one read, with
the connection open, when the head frames a length the client cannot count:
on those octets the head is unfinished, or it is the same head, with no framing
error and no chunked body. -/
theorem gaveUp_overCount (cfg : DecoderConfig) (prof : Profile cfg.choices) (method : Bytes)
    (rf : List Field) (p start : Bytes) (fls : List Bytes) (ah : Bytes) (sl : StatusLine)
    (fs : List Field) (kind : BodyKind)
    (hh : headOf cfg.choices false p = .complete start fls ah)
    (hs : parseStatusLine start = some sl) (hf : parseFieldsFold fls = some fs)
    (hk : framingF cfg.choices ⟨false, method, sl.code, fs⟩ = .ok kind)
    (ho : overCountB kind = true) :
    ∃ seen more, more ≠ [] ∧ p = seen ++ more ∧
      ResponseReportOk cfg method rf seen .open gaveUp := by
  rcases List.eq_nil_or_concat p with rfl | ⟨seen, x, hp⟩
  · rw [headOf_nil] at hh
    cases hh
  · rw [List.concat_eq_append] at hp
    subst hp
    refine ⟨seen, [x], by simp, rfl, reportOk_rejected (Or.inr ⟨rfl, ?_⟩)
      (fun x hx => by cases hx)⟩
    by_cases hc : ∃ start' fls' ah', headOf cfg.choices false seen = .complete start' fls' ah'
    · obtain ⟨start', fls', ah', hh'⟩ := hc
      have h2 := headOf_complete_append cfg.choices false seen [x] start' fls' ah' hh'
      obtain ⟨rfl, rfl, rfl⟩ := HeadScan.complete.inj (hh.symm.trans h2)
      have d : Decoded cfg method seen _ _ ah' sl fs kind := ⟨prof, hh', hs, hf, hk⟩
      exact allowed_abort prof.fold prof.noRequestLines d.no_error
        (d.no_broken (fun ⟨o, e⟩ => by subst e; simp [overCountB] at ho)) (Or.inl rfl)
    · exact (unfinished_facts cfg prof method rf seen
        (fun start' fls' ah' h => hc ⟨start', fls', ah', h⟩)).2.1

/-! ## The reports -/

/-- Each report is right, in the form `ReadTo` asks for. One that waits: for its
octets, while the connection is open. One that ends the response: for its
octets, however the stream then ends. One that stops and closes: for its
octets, however the stream then ends; or, when the client gave up (an
unfinished head it will not hold, an LF with no CR before it, a length it
cannot count), for the octets before the last one, with the connection open. -/
theorem responseOpen_ok_readTo (cfg : DecoderConfig) (prof : Profile cfg.choices)
    (method : Bytes) (rf : List Field) (p : Bytes) :
    match (responseOpen cfg method p).stop with
    | none => ResponseReportOk cfg method rf p .open (responseOpen cfg method p)
    | some .close =>
      (∀ conn, ResponseReportOk cfg method rf p conn (responseOpen cfg method p)) ∨
      (∃ seen more, more ≠ [] ∧ p = seen ++ more ∧
        ResponseReportOk cfg method rf seen .open (responseOpen cfg method p))
    | some _ => ∀ conn, ResponseReportOk cfg method rf p conn (responseOpen cfg method p) := by
  rcases responseOpen_cases cfg method p with
    ⟨start, fls, ah, sl, fs, kind, hh, hs, hf, hk, -, hr⟩ |
    ⟨start, fls, ah, sl, fs, e, hh, hs, hf, hk, hr⟩ | ⟨start, fls, ah, hh, hn, hr⟩ | ⟨hnc, hr⟩ |
    ⟨start, fls, ah, sl, fs, kind, hh, hs, hf, hk, ho, hr⟩
  · have hb := (Decoded.mk prof hh hs hf hk).body_ok rf
    rw [hr]
    generalize responseBody cfg sl fs (.responseHead (deliverResponse sl fs kind) kind)
      kind ah = rep at hb ⊢
    obtain ⟨evs, stop⟩ := rep
    cases stop with
    | none => exact hb
    | some a => cases a <;> first | exact hb | exact Or.inl hb
  · rw [hr]
    have hdec := respHeadDecodes_of' cfg.choices prof.lines prof.lenient p start fls ah sl fs
      hh hs hf
    have hF : Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.error e) :=
      (framingF_iff _ _ _).mpr hk.symm
    exact Or.inl (fun conn => reportOk_rejected
      (Or.inl (allowed_discard_framing prof.fold prof.noRequestLines hdec hF))
      (fun x hx => by cases hx; exact ⟨sl, fs, ah, hdec, hF⟩))
  · rw [hr]
    exact Or.inl (fun conn => reportOk_rejected
      (Or.inl (allowed_discard_malformed prof.fold prof.noRequestLines
        ((headCompleteResp_iff cfg.choices prof.lines p).mpr ⟨start, fls, ah, hh⟩)
        ((not_decodes_iff cfg.choices prof.lines prof.lenient p start fls ah hh).mpr hn)))
      (fun x hx => by cases hx))
  · rw [hr]
    by_cases hl : headOf cfg.choices false p = .bareLF ∨ p.length > cfg.limits.maxHeader
    · simp only [hl, ↓reduceIte]
      have hne : p ≠ [] := by
        rintro rfl
        rcases hl with h | h
        · rw [headOf_nil] at h
          cases h
        · simp at h
      exact Or.inr (gaveUp_unfinished cfg prof method rf p hnc hne)
    · simp only [hl, ↓reduceIte]
      exact reportOk_wait (unfinished_facts cfg prof method rf p hnc).1
  · rw [hr]
    exact Or.inr (gaveUp_overCount cfg prof method rf p start fls ah sl fs kind hh hs hf hk ho)

/-- The report at the end of the stream is right. -/
theorem responseEnd_ok' (cfg : DecoderConfig) (prof : Profile cfg.choices) (method : Bytes)
    (rf : List Field) (p : Bytes) (conn : ConnEnd) (hc : conn ≠ .open)
    (hw : (responseOpen cfg method p).stop = none) :
    ResponseReportOk cfg method rf p conn (responseEnd cfg method p) := by
  unfold responseEnd
  rcases responseOpen_cases cfg method p with
    ⟨start, fls, ah, sl, fs, kind, hh, hs, hf, hk, -, hr⟩ |
    ⟨start, fls, ah, sl, fs, e, hh, hs, hf, hk, hr⟩ | ⟨start, fls, ah, hh, hn, hr⟩ | ⟨hnc, hr⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hr⟩
  · rw [hr] at hw ⊢
    exact (Decoded.mk prof hh hs hf hk).end_ok rf conn hc hw
  · rw [hr] at hw; simp at hw
  · rw [hr] at hw; simp at hw
  · rw [hr] at hw ⊢
    by_cases hl : headOf cfg.choices false p = .bareLF ∨ p.length > cfg.limits.maxHeader
    · simp [hl, gaveUp_stop] at hw
    · simp only [hl, ↓reduceIte]
      exact reportOk_ended hc ((unfinished_facts cfg prof method rf p hnc).2.2 conn hc)
  · rw [hr, gaveUp_stop] at hw; simp at hw

/-- A client that gave up on an unfinished head is not covered once the stream
has ended on those octets: `abort` needs an open connection or a complete
response, `discard` a complete head. This is why `responseOpen_ok_readTo` judges
that report on the octets before the last one read, with the connection open. -/
theorem giveUp_not_ok (cfg : DecoderConfig) (prof : Profile cfg.choices) (method : Bytes)
    (rf : List Field) (seen : Bytes)
    (hnc : ∀ start fls ah, headOf cfg.choices false seen ≠ .complete start fls ah)
    (conn : ConnEnd) (hc : conn ≠ .open) :
    ¬ ResponseReportOk cfg method rf seen conn ⟨[.rejectedResponse none], some .close⟩ := by
  intro h
  have h' : ([] : List Event) = [] ∧ some After.close = some .close ∧
      (ClientAllowedUnder cfg.choices cfg.knownStatus cfg.fieldLimit cfg.defs method rf seen conn
          .discard ∨
        ((none : Option FramingError) = none ∧
          ClientAllowedUnder cfg.choices cfg.knownStatus cfg.fieldLimit cfg.defs method rf seen
            conn .abort)) ∧ _ := h
  have hnd := not_decodes_of_unfinished cfg.choices prof.lines prof.lenient seen hnc
  have hnr : ¬ ∃ r a, RecvResponse cfg.choices method seen conn r a := by
    rintro ⟨r, a, start, fls, ah, sl, kind, next, hsplit, hsl, hfs, -⟩
    exact hnd ⟨sl, r.headers, ah, start, fls, hsplit, hsl, hfs⟩
  have hnh : ¬ ClientAllowedUnder.headCompleteResp cfg.choices seen := by
    intro hcomp
    obtain ⟨start, fls, ah, hh⟩ := (headCompleteResp_iff cfg.choices prof.lines seen).mp hcomp
    exact hnc start fls ah hh
  rcases h'.2.2.1 with hd | ⟨-, ha⟩
  · unfold ClientAllowedUnder at hd
    obtain ⟨-, -, h8⟩ := hd
    rcases h8 with ⟨_, _, _, _, _, he, _⟩ | ⟨he, _⟩ | ⟨sl, fs, ah, _, hdec, _⟩ | ⟨r, a, hr, _⟩ |
      ⟨_, _, _, _, _, _, _, he⟩ | ⟨hcomp, _⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩
    · cases he
    · cases he
    · exact hnd ⟨sl, fs, ah, hdec⟩
    · exact hnr ⟨r, a, hr⟩
    · cases he
    · exact hnh hcomp
    · cases he
    · cases he
  · unfold ClientAllowedUnder at ha
    obtain ⟨-, -, h8⟩ := ha
    rcases h8 with ⟨_, _, _, _, _, he, _⟩ | ⟨_, _, _, ho | hr⟩ | ⟨_, _, _, _, _, _, he⟩ |
      ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, _, _, he⟩ |
      ⟨_, _, _, _, _, he⟩
    · cases he
    · exact hc ho
    · exact hnr hr
    · cases he
    · cases he
    · cases he
    · cases he
    · cases he
    · cases he

end ClientFacts

end Http1Spec.Ref
