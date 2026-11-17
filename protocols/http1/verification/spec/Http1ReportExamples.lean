import Http1PrefixExamples
import Http1ReportClosure

/-! RFC 9112 6.3 and 8: an incomplete response can retain received content,
but a terminal report cannot invent content. These checks use the complete
response report contract, including its parsing and framing witnesses. -/

namespace Http1Spec.Interface

theorem strict_line_unique {a b x y : Bytes}
    (ha : bLF ∉ a) (hb : bLF ∉ b)
    (h : a ++ CRLF ++ x = b ++ CRLF ++ y) : a = b ∧ x = y := by
  have positive (l : Bytes) (hl : bLF ∉ l) :
      ∀ c ∈ l, (c != bLF) = true := by
    intro c hc
    exact bne_iff_ne.mpr (fun he => hl (he ▸ hc))
  have ht := congrArg (List.takeWhile (· != bLF)) h
  simp only [List.append_assoc] at ht
  rw [List.takeWhile_append_of_pos (positive a ha),
    List.takeWhile_append_of_pos (positive b hb)] at ht
  simp [CRLF, bCR, bLF] at ht
  have hab : a = b := ht
  subst hab
  exact ⟨rfl, by simpa [List.append_assoc] using h⟩

theorem strict_line_end {ch : Choices} {l t : Bytes} (hlf : ch.lfAlone = false)
    (h : LineEnd ch l t) : t = CRLF := by
  rcases h with h | ⟨h, _, _⟩
  · exact h
  · rw [hlf] at h
    cases h

theorem strict_section_unique {ch : Choices} {a b x y : Bytes} {fs gs : List Bytes}
    (hlf : ch.lfAlone = false) (ha : Lines ch a fs) (hb : Lines ch b gs)
    (h : a ++ CRLF ++ x = b ++ CRLF ++ y) : a = b ∧ fs = gs ∧ x = y := by
  induction ha generalizing b gs y with
  | nil =>
    cases hb with
    | nil => exact ⟨rfl, rfl, List.append_cancel_left h⟩
    | @cons l t rest ls hn hf ht hl =>
      have hte := strict_line_end hlf ht
      subst hte
      have hh : [] ++ CRLF ++ x = l ++ CRLF ++ (rest ++ CRLF ++ y) := by
        simpa [List.append_assoc] using h
      have hs := strict_line_unique (by simp) hf hh
      exact False.elim (hn hs.1.symm)
  | @cons l t rest ls hn hf ht hl ih =>
    have hte := strict_line_end hlf ht
    subst hte
    cases hb with
    | nil =>
      have hh : l ++ CRLF ++ (rest ++ CRLF ++ x) = [] ++ CRLF ++ y := by
        simpa [List.append_assoc] using h
      exact False.elim (hn (strict_line_unique hf (by simp) hh).1)
    | @cons l' t' rest' ls' hn' hf' ht' hl' =>
      have hte' := strict_line_end hlf ht'
      subst hte'
      have hh : l ++ CRLF ++ (rest ++ CRLF ++ x) =
          l' ++ CRLF ++ (rest' ++ CRLF ++ y) := by
        simpa [List.append_assoc] using h
      have heq := strict_line_unique hf hf' hh
      obtain ⟨hr, hls, hxy⟩ := ih hl' heq.2
      exact ⟨by rw [heq.1, hr], by rw [heq.1, hls], hxy⟩

theorem strict_response_parts {ch : Choices} {input start rest : Bytes} {fls : List Bytes}
    (hlf : ch.lfAlone = false) (hEmpty : ch.emptyLinesBeforeResponse = 0)
    (h : HeadSplit ch false input start fls rest) :
    ∃ lines, input = start ++ CRLF ++ lines ++ CRLF ++ rest ∧
      bLF ∉ start ∧ Lines ch lines fls := by
  obtain ⟨⟨empties, ts, startT, lines, endT, heq, hlen, hts,
    _, _, hnoLf, ht, hl, he⟩, _⟩ := h
  have hz : ts = 0 := by simpa [Choices.emptyLinesBefore, hEmpty] using hts
  have hem : empties = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
  have hst := strict_line_end hlf ht
  have hend := strict_line_end hlf he
  subst hem
  subst hst
  subst hend
  exact ⟨lines, heq, hnoLf, hl⟩

theorem strict_response_head_unique {ch : Choices} {input a b x y : Bytes} {fs gs : List Bytes}
    (hlf : ch.lfAlone = false) (hEmpty : ch.emptyLinesBeforeResponse = 0)
    (ha : HeadSplit ch false input a fs x)
    (hb : HeadSplit ch false input b gs y) : a = b ∧ fs = gs ∧ x = y := by
  obtain ⟨la, hea, hfa, hla⟩ := strict_response_parts hlf hEmpty ha
  obtain ⟨lb, heb, hfb, hlb⟩ := strict_response_parts hlf hEmpty hb
  have hh : a ++ CRLF ++ (la ++ CRLF ++ x) = b ++ CRLF ++ (lb ++ CRLF ++ y) := by
    simpa [List.append_assoc] using hea.symm.trans heb
  have hline := strict_line_unique hfa hfb hh
  have hsect := strict_section_unique hlf hla hlb hline.2
  exact ⟨hline.1, hsect.2.1, hsect.2.2⟩

private def clientChoices : Choices :=
  { strictChoices with obsFold := .replaceWithSP, emptyLinesBeforeRequest := 0 }

private def clientConfig : DecoderConfig :=
  { limits := bigLimits, choices := clientChoices, understood := fun _ => true,
    defs := { listBased := fun _ => false
              mergeable := fun _ => false
              merge := fun _ _ _ _ => False }, knownStatus := fun _ => true,
    fieldLimit := { maxFieldLine := 8192, ignorable := fun _ => false } }

private def responseWire : Bytes := str "HTTP/1.1 200 OK\r\n\r\nabc"

private def responseValue : Response := ⟨http11, 200, str "OK", [], [], some [], []⟩

private theorem response_split :
    HeadSplit clientChoices false responseWire (str "HTTP/1.1 200 OK") [] (str "abc") := by
  exact ⟨⟨[], 0, CRLF, [], CRLF, rfl, rfl, Nat.zero_le _, by simp,
    fun h => False.elim ((by decide : str "HTTP/1.1 200 OK" ≠ []) h),
    by decide, Or.inl rfl, Lines.nil, Or.inl rfl⟩, by decide⟩

private theorem response_fields : RecvFieldSection clientChoices true true [] [] := by
  exact ⟨[], [], [], Each2.nil, ⟨[], rfl, rfl, by simp, Or.inr rfl⟩,
    Unfold.nil, Each2.nil⟩

private theorem response_status :
    RecvStatusLine clientChoices (str "HTTP/1.1 200 OK") ⟨http11, 200, str "OK"⟩ := by
  refine ⟨⟨⟨by decide, by decide⟩, by decide, Or.inr ?_⟩,
    Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
  exact repMin1_oneOf _ _ (by decide) (by decide)

private theorem empty_fields_unique {ch : Choices} {fs : List Field}
    (h : RecvFieldSection ch true true [] fs) : fs = [] := by
  obtain ⟨norms, kept, logical, hn, hd, hu, hf⟩ := h
  cases hn
  obtain ⟨pre, heq, _, _, _⟩ := hd
  have hh := List.append_eq_nil_iff.mp heq.symm
  rcases hh with ⟨_, hk⟩
  subst kept
  cases hu
  cases hf
  rfl

private theorem response_status_code {sl : StatusLine}
    (h : RecvStatusLine clientChoices (str "HTTP/1.1 200 OK") sl) : sl.code = 200 := by
  obtain ⟨hv, ⟨norm, ⟨_, hnorm⟩, heq⟩ | ⟨hbad, _⟩⟩ := h
  · subst hnorm
    have he := congrArg (fun l : Bytes => ((l.drop 9).take 3).map UInt8.toNat) heq
    simp [StatusLine.render, Version.render, code3, str, chr, bSP, bDot,
      UInt8.toNat_ofNat] at he
    have hc := hv.2.1
    omega
  · contradiction

private theorem response_head_shape {sl : StatusLine} {fs : List Field} {ah : Bytes}
    (h : respHeadDecodes clientChoices responseWire sl fs ah) :
    sl.code = 200 ∧ fs = [] ∧ ah = str "abc" := by
  obtain ⟨start, fls, hh, hs, hf⟩ := h
  have he := strict_response_head_unique rfl rfl hh response_split
  rcases he with ⟨he, hfls, hah⟩
  subst start
  subst fls
  exact ⟨response_status_code hs, empty_fields_unique hf, hah⟩

private theorem no_complete_response :
    ¬ ∃ r a, RecvResponse clientChoices (str "GET") responseWire .closedWithError r a := by
  rintro ⟨⟨version, status, reason, headers, content, codings, trailers⟩,
    a, start, fls, ah, sl, kind, next, hh, hs, hf,
    _, _, _, hfr, ⟨tlen, hbody⟩, _⟩
  obtain ⟨hc, hfs, hah⟩ := response_head_shape ⟨_, _, hh, hs, hf⟩
  rw [hfs, hc] at hfr
  have hk : kind = .untilClose [] := by
    simpa [Framing, ContentLength, combinedValue, valuesOf, countOf, isInformational,
      isSuccessful, str, chr] using hfr
  subst hk
  have hend : (ConnEnd.closedWithError : ConnEnd) = .closed := by
    cases hbody with
    | untilClose hc => exact hc
  cases hend

private theorem response_incomplete :
    ClientOk clientConfig (str "GET") [] responseWire .closedWithError .incomplete := by
  refine ⟨rfl, rfl, ?_⟩
  right; right; right; right; right; right; left
  refine ⟨by decide, no_complete_response, ?_, ?_, rfl⟩
  · rintro ⟨sl, fs, ah, e, hh, hf⟩
    obtain ⟨hc, hfs, _⟩ := response_head_shape hh
    rw [hfs, hc] at hf
    simp [Framing, ContentLength, combinedValue, valuesOf, isInformational,
      isSuccessful, str, chr] at hf
  · intro _
    exact ⟨_, _, _, _, _, response_split, response_status, response_fields⟩

private theorem response_delivered :
    DeliversResponse clientConfig.fieldLimit clientConfig.defs (str "GET") []
      responseValue responseValue := by
  refine ⟨by simp [responseValue, FieldsSafe], rfl, rfl, rfl,
    ⟨[], [], [], [], ?_, Or.inl rfl, .nil, .nil, ?_⟩, rfl, rfl⟩
  · exact Or.inl ⟨by simp [responseValue, NeedsClNormalization, combinedValue, valuesOf], rfl⟩
  · exact ⟨[], [], .nil, by simp [responseValue, FieldsEquiv, valuesOf], by simp,
      by simp [responseValue, FieldsEquiv, valuesOf], by simp [responseValue, valuesOf]⟩

private theorem response_head_ok :
    ResponseHeadOk clientConfig (str "GET") [] responseWire responseValue (.untilClose []) := by
  refine ⟨⟨http11, 200, str "OK"⟩, [], str "abc",
    ⟨_, _, response_split, response_status, response_fields⟩, ?_, response_delivered⟩
  simp [Framing, ContentLength, combinedValue, valuesOf, isInformational,
    isSuccessful, str, chr]

private theorem response_content_prefix :
    ResponseContentPrefix clientConfig (str "GET") responseWire (.untilClose []) (str "abc") := by
  exact ⟨⟨http11, 200, str "OK"⟩, [], str "abc",
    ⟨_, _, response_split, response_status, response_fields⟩,
    by simp [Framing, ContentLength, combinedValue, valuesOf, isInformational,
      isSuccessful, str, chr], List.prefix_rfl⟩

theorem failed_response_preserves_content :
    ResponseReportOk clientConfig (str "GET") [] responseWire .closedWithError
      ⟨[.responseHead responseValue (.untilClose []), .content (str "abc")], some .close⟩ := by
  refine ⟨rfl, rfl, response_head_ok, ?_⟩
  right; right; left
  refine ⟨⟨str "abc", response_content_prefix, Or.inl ?_⟩, rfl, response_incomplete,
    by simp⟩
  exact ⟨[str "abc"], by simp; decide, rfl, rfl⟩

private theorem content_events_singleton {content data : Bytes}
    (h : ContentEvents content [.content data]) : content = data := by
  obtain ⟨pieces, _, hc, he⟩ := h
  cases pieces with
  | nil => simp at he
  | cons p ps =>
    simp only [List.map_cons, List.cons.injEq, Event.content.injEq] at he
    rcases he with ⟨rfl, hps⟩
    have hnil := List.map_eq_nil_iff.mp hps.symm
    subst ps
    simpa [concat] using hc.symm

private theorem response_cannot_complete {r : Response} {t : Nat} {a : After}
    (h : ClientOk clientConfig (str "GET") [] responseWire .closedWithError
      (.response r t a)) : False := by
  rcases h.2.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r, a, _, _, hr, _⟩ := h
    exact no_complete_response ⟨r, a, hr⟩
  · cases h.1
  · obtain ⟨_, _, _, _, _, _, he⟩ := h; cases he
  · obtain ⟨_, _, _, _, he⟩ := h; cases he
  · obtain ⟨_, _, _, _, _, _, _, he⟩ := h; cases he
  · cases h.2.2
  · cases h.2.2.2.2
  · cases h.2.2.2.2.2

private theorem no_open_response :
    ¬ ∃ r a, RecvResponse clientChoices (str "GET") responseWire .open r a := by
  rintro ⟨⟨version, status, reason, headers, content, codings, trailers⟩,
    a, start, fls, ah, sl, kind, next, hh, hs, hf,
    _, _, _, hfr, ⟨tlen, hbody⟩, _⟩
  obtain ⟨hc, hfs, _⟩ := response_head_shape ⟨_, _, hh, hs, hf⟩
  rw [hfs, hc] at hfr
  have hk : kind = .untilClose [] := by
    simpa [Framing, ContentLength, combinedValue, valuesOf, countOf, isInformational,
      isSuccessful, str, chr] using hfr
  subst hk
  cases hbody with
  | untilClose hc => cases hc

private theorem open_response_abort :
    ClientOk clientConfig (str "GET") [] responseWire .open .abort := by
  refine ⟨rfl, rfl, .inr (.inl ⟨rfl, ?_, ?_, .inl rfl⟩)⟩
  · rintro ⟨sl, fs, ah, e, hh, hf⟩
    obtain ⟨hc, hfs, _⟩ := response_head_shape hh
    rw [hfs, hc] at hf
    simp [Framing, ContentLength, combinedValue, valuesOf, isInformational,
      isSuccessful, str, chr] at hf
  · rintro ⟨sl, fs, ah, others, hh, hf, _⟩
    obtain ⟨hc, hfs, _⟩ := response_head_shape hh
    rw [hfs, hc] at hf
    simp [Framing, ContentLength, combinedValue, valuesOf, isInformational,
      isSuccessful, str, chr] at hf

private def abandonedCloseReport : Report :=
  ⟨[.responseHead responseValue (.untilClose [])], some .close⟩

/-- The old report could discard the entire close-delimited content, stop on a
proper prefix and then observe a clean transport close. Its events were the
same shape as an ordinary complete close-delimited response. -/
theorem old_prefix_abandons_close_body :
    ResponseReportOkOld clientConfig (str "GET") [] responseWire .open abandonedCloseReport ∧
    ReadTo (responseWire ++ [100]) .closed abandonedCloseReport responseWire .open := by
  constructor
  · refine ⟨rfl, rfl, response_head_ok, .inr (.inr (.inr (.inr ?_)))⟩
    refine ⟨[], ⟨[], by simp, rfl, rfl⟩, ?_, rfl, open_response_abort⟩
    obtain ⟨sl, fs, ah, hd, hf, _⟩ := response_content_prefix
    exact ⟨sl, fs, ah, hd, hf, List.nil_prefix⟩
  · exact .inr ⟨rfl, rfl, [100], by simp, rfl⟩

/-- The fixed report excludes that silent abandonment; application closure
still records an incomplete response through the engine. -/
theorem fixed_rejects_abandoned_close_body :
    ¬ ResponseReportOk clientConfig (str "GET") [] responseWire .open abandonedCloseReport := by
  intro h
  obtain ⟨_, _, _, _, hc⟩ := closeDelimited_stop_is_complete rfl (by simp) h
  rcases hc.2.2 with hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨r, a, _, _, hr, _⟩ := hc
    exact no_open_response ⟨r, a, hr⟩
  · cases hc.1
  · obtain ⟨_, _, _, _, _, _, he⟩ := hc; cases he
  · obtain ⟨_, _, _, _, he⟩ := hc; cases he
  · obtain ⟨_, _, _, _, _, _, _, he⟩ := hc; cases he
  · cases hc.2.2
  · cases hc.2.2.2.2
  · cases hc.2.2.2.2.2

private theorem fabricated_response_prefix :
    ¬ ResponseContentPrefix clientConfig (str "GET") responseWire (.untilClose [])
      (str "xyz") := by
  rintro ⟨sl, fs, ah, hh, _, hc⟩
  have hah := (response_head_shape hh).2.2
  rw [hah] at hc
  exact (by decide : ¬ str "xyz" <+: str "abc") hc

theorem failed_response_rejects_fabricated_content :
    ¬ ResponseReportOk clientConfig (str "GET") [] responseWire .closedWithError
      ⟨[.responseHead responseValue (.untilClose []), .content (str "xyz")], some .close⟩ := by
  rintro ⟨_, _, _, h⟩
  rcases h with h | h | h | h | h
  · obtain ⟨_, _, _, _, _, _, hc⟩ := h
    exact response_cannot_complete hc
  · obtain ⟨_, _, _, hs, _⟩ := h
    cases hs
  · obtain ⟨⟨c, hp, he | ⟨pre, he, hev⟩⟩, _⟩ := h
    · rw [content_events_singleton he] at hp
      exact fabricated_response_prefix hp
    · have hlast := congrArg List.getLast? hev
      simp at hlast
  · obtain ⟨_, _, _, _, _, hev, _⟩ := h
    have hlast := congrArg List.getLast? hev
    simp at hlast
  · obtain ⟨c, he, hp, _⟩ := h
    rw [content_events_singleton he] at hp
    exact fabricated_response_prefix hp

private def requestConfig : DecoderConfig :=
  { clientConfig with choices := strictChoices }

private def requestFields : List Field :=
  [⟨str "Host", str "a"⟩, ⟨str "Content-Length", str "5"⟩]

private def requestWire : Bytes :=
  str "GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nabc"

private def requestLine : RequestLine := ⟨str "GET", .origin (str "/") none, http11⟩

private theorem request_frames :
    headFrames strictChoices requestWire requestLine requestFields (str "abc") := by
  let ls := [str "Host: a", str "Content-Length: 5"]
  refine ⟨str "GET / HTTP/1.1", ls, ls, ls, ls, ?_,
    ⟨ex_requestLine_valid, Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩,
    Each2.cons ⟨by decide, rfl⟩ (Each2.cons ⟨by decide, rfl⟩ .nil),
    ⟨[], rfl, rfl, ?_, Or.inr rfl⟩, ?_, ?_⟩
  · refine ⟨⟨[], 0, CRLF, str "Host: a\r\nContent-Length: 5\r\n", CRLF,
      rfl, rfl, by decide, by simp, ?_, by decide, Or.inl rfl, ?_, Or.inl rfl⟩,
      by decide⟩
    · intro h; cases h
    · exact Lines.cons (l := str "Host: a") (t := CRLF)
        (rest := str "Content-Length: 5\r\n") (by decide) (by decide) (Or.inl rfl)
        (Lines.cons (l := str "Content-Length: 5") (t := CRLF) (rest := [])
          (by decide) (by decide) (Or.inl rfl) Lines.nil)
  · intro r hr
    have : r = str "Host: a" := by simpa [ls] using hr.symm
    subst r; decide
  · exact Unfold.line (conts := []) (rest := [str "Content-Length: 5"]) (ks := [])
      (by decide) rfl (by intro r hr; cases hr; decide) (Or.inl rfl) rfl rfl
      (Unfold.line (conts := []) (rest := []) (ks := []) (by decide) rfl
        (by simp) (Or.inl rfl) rfl rfl .nil)
  · refine Each2.cons (Or.inl ?_) (Each2.cons (Or.inl ?_) .nil)
    · exact ⟨[bSP], str "a", [], rfl, token_of _ (by decide) (by decide),
        star_oneOf _ _ (by decide), ⟨0, rfl⟩, Or.inr ⟨rfl, rfl⟩, rfl, Or.inl ex_fieldValue⟩
    · refine ⟨[bSP], str "5", [], rfl, token_of _ (by decide) (by decide),
        star_oneOf _ _ (by decide), ⟨0, rfl⟩, Or.inr ⟨rfl, rfl⟩, rfl, Or.inl ?_⟩
      exact ⟨1, str "5", [], rfl,
        ⟨str "5", [], rfl, ⟨chr '5', rfl, by decide⟩, Or.inl rfl⟩, rfl⟩

private theorem request_framing :
    Framing strictChoices ⟨true, [], 0, requestFields⟩ (.ok (.length 5)) := by
  have hte : combinedValue requestFields (str "Transfer-Encoding") = none := by decide
  have hcl : combinedValue requestFields (str "Content-Length") = some (str "5") := by decide
  simp only [Framing, hte]
  exact ⟨.value 5, Or.inl ⟨repMin1_oneOf _ _ (by decide) (by decide), rfl⟩, rfl⟩

private theorem fixed_length_fits {ch : Choices} {allowFold : Bool} {conn : ConnEnd}
    {n : Nat} {input content : Bytes} {trailers : List Field} {after : Option Bytes} {tlen : Nat}
    (h : ReadBody ch allowFold conn (.length n) input content trailers after tlen) :
    n ≤ input.length := by
  cases h with
  | length hn => simp [List.length_append, hn]

private theorem request_pending : bodyPending strictChoices requestWire .open := by
  refine ⟨requestLine, requestFields, str "abc", .length 5, request_frames, request_framing,
    ?_, str "de", str "abcde", [], [], 0, ?_⟩
  · rintro ⟨_, _, _, _, h⟩
    have := fixed_length_fits h
    have : 5 ≤ 3 := this
    omega
  · rw [show str "abc" ++ str "de" = str "abcde" from by decide]
    simpa using (ReadBody.length (ch := strictChoices) (allowFold := true) (conn := .open)
      (body := str "abcde") (rest := []) (by decide))

private def partialRequestReport (data : Bytes) : Report :=
  ⟨[.requestHead (headRequest requestLine requestFields (.length 5)) (.length 5),
    .content data], none⟩

theorem partial_request_preserves_content :
    RequestBodyOk requestConfig requestWire .open (.length 5) (fun _ _ _ => False)
      (partialRequestReport (str "abc")) [.content (str "abc")] := by
  right; left
  exact ⟨str "abc", ⟨[str "abc"], by simp; decide, rfl, rfl⟩,
    ⟨requestLine, requestFields, str "abc", request_frames, request_framing, List.prefix_rfl⟩,
    rfl, rfl, request_pending⟩

theorem partial_request_rejects_fabricated_content :
    ¬ RequestBodyOk requestConfig requestWire .open (.length 5) (fun _ _ _ => False)
      (partialRequestReport (str "xyz")) [.content (str "xyz")] := by
  rintro (⟨_, _, _, _, _, h⟩ | ⟨c, he, hp, _⟩ | ⟨_, _, _, _, _, _, _, hs, _⟩ |
    ⟨_, _, _, hc, _⟩)
  · exact h
  · rw [content_events_singleton he] at hp
    exact (by decide : chr 'x' ∉ requestWire)
      (hp.sublist.subset (by decide : chr 'x' ∈ str "xyz"))
  · cases hs
  · exact hc rfl

#print axioms failed_response_preserves_content
#print axioms old_prefix_abandons_close_body
#print axioms fixed_rejects_abandoned_close_body
#print axioms failed_response_rejects_fabricated_content
#print axioms partial_request_preserves_content
#print axioms partial_request_rejects_fabricated_content

end Http1Spec.Interface
