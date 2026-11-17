import Http1Reference.ServerOk4

/-!
# Server reports: the body after a delivered head

Step 4 of the proof of `ServerOk.lean`, second part. The three ways
`requestBody` answers (the body ended, it waits, it is broken), each in the
spec's terms, and the report on a complete head that passed
(`delivered_report`).
-/

namespace Http1Spec.Ref

open Interface HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

/-! ## Reading a body, inverted -/

theorem readBody_length_inv {ch : Choices} {f : Bool} {conn : ConnEnd} {n : Nat}
    {s c : Bytes} {t : List Field} {r : Option Bytes} {tl : Nat}
    (h : ReadBody ch f conn (.length n) s c t r tl) :
    ∃ rest, s = c ++ rest ∧ c.length = n ∧ r = some rest := by
  generalize hk : BodyKind.length n = k at h
  cases h with
  | length hl => cases hk; exact ⟨_, rfl, hl, rfl⟩
  | _ => cases hk

theorem readBody_chunked_inv {ch : Choices} {f : Bool} {conn : ConnEnd}
    {o : List TransferCoding} {s c : Bytes} {t : List Field} {r : Option Bytes} {tl : Nat}
    (h : ReadBody ch f conn (.chunked o) s c t r tl) :
    ∃ cb rest, RecvChunked ch f s cb rest tl ∧ c = cb.content ∧ t = cb.trailers ∧ r = some rest := by
  generalize hk : BodyKind.chunked o = k at h
  cases h with
  | chunked hrc => cases hk; exact ⟨_, _, hrc, rfl, rfl, rfl⟩
  | _ => cases hk

theorem unfold_mono {kept logical : List Bytes} (h : Unfold false kept logical) :
    Unfold true kept logical := by
  induction h with
  | nil => exact .nil
  | line h1 h2 h3 _ h5 h6 _ ih => exact .line h1 h2 h3 (Or.inl rfl) h5 h6 ih

/-- A chunked body read with no obs-fold allowed is one with obs-fold allowed. -/
theorem recvChunked_fold {ch : Choices} {s rest : Bytes} {cb : ChunkedBody} {tl : Nat}
    (h : RecvChunked ch false s cb rest tl) : RecvChunked ch true s cb rest tl := by
  obtain ⟨parts, lastRaw, lastLine, tsect, tlines, endT, e, h1, h2, h3, h4, h5, h6,
    ⟨norms, kept, logical, a, b, c, d⟩, h8⟩ := h
  exact ⟨parts, lastRaw, lastLine, tsect, tlines, endT, e, h1, h2, h3, h4, h5, h6,
    ⟨norms, kept, logical, a, b, unfold_mono c, d⟩, h8⟩

theorem contentEvents_ok (c : Bytes) : ContentEvents c (contentEvents c) := by
  unfold contentEvents
  cases c with
  | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩
  | cons x c =>
    exact ⟨[x :: c], fun q hq => by rw [List.mem_singleton.mp hq]; simp, by simp [concat], rfl⟩

/-- `requestBody` ends a request with the next one, or closes, or waits. -/
theorem requestBody_stop (cfg : DecoderConfig) (h : Event) (kind : BodyKind) (ah r : Bytes) :
    (requestBody cfg h kind ah).stop ≠ some (.tunnel r) ∧
      (requestBody cfg h kind ah).stop ≠ some (.switched r) := by
  unfold requestBody
  constructor <;> (repeat' split) <;> simp

/-! ## The body of a head that passed -/

section Passed

variable {cfg : DecoderConfig} {p start : Bytes} {fls : List Bytes} {ah : Bytes}
  {rl : RequestLine} {fs : List Field} {kind : BodyKind}

/-- A report that starts with a delivered head. -/
theorem reportOk_head {q : Bytes} {conn : ConnEnd} {rep : Report} {evs : List Event}
    (hhead : RequestHeadOk cfg q conn (deliverRequest rl fs kind) kind)
    (hev : rep.events = .requestHead (deliverRequest rl fs kind) kind :: evs)
    (hbody : RequestBodyOk cfg q conn kind
      (fun content trailers rest => ∃ close, ServerOk cfg q conn
        (.accept { deliverRequest rl fs kind with content, trailers } rest close)) rep evs) :
    RequestReportOk cfg q conn rep := by
  unfold RequestReportOk
  rw [hev]
  exact ⟨rfl, rfl, hhead, hbody⟩

/-- The body waits: the content so far is in the octets, the body cannot end on
them however it is read, and more octets can end it. -/
theorem waiting_body (hS : StrictServer cfg.choices)
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hP : Passed cfg (headerTooLargeB cfg.limits cfg.choices p) start fls rl fs kind)
    (h : Event) (hw : (requestBody cfg h kind ah).stop = none) :
    ∃ c, (requestBody cfg h kind ah).events = h :: contentEvents c ∧
      RequestContentPrefix cfg p kind c ∧
      (∀ f conn, ¬ ∃ c t r tl, ReadBody cfg.choices f conn kind ah c t (some r) tl) ∧
      ∃ ext c t r tl, ReadBody cfg.choices true .open kind (ah ++ ext) c t (some r) tl := by
  have hfr : Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok kind) :=
    (framingF_iff _ _ _).mpr hP.framing.symm
  have hf := headFrames_passed hS hc hP.decode
  rcases (framing_request hS.repeated hfr).1 with ⟨o, rfl⟩ | ⟨n, rfl⟩ | rfl
  · simp only [requestBody] at hw ⊢
    cases hr : chunkedRun (some (bodyLimits cfg)) ah with
    | done c ts rest => rw [hr] at hw; simp at hw
    | broken c e => rw [hr] at hw; simp at hw
    | more c =>
      obtain ⟨h1, ⟨ext, cb, rest, tlen, h2⟩, h3⟩ :=
        chunkedRun_more cfg.choices hS.toStrictLines _ ah c hr
      refine ⟨c, rfl, ⟨rl, fs, ah, hf, hfr, h3⟩, ?_, ⟨ext, _, _, rest, tlen, ReadBody.chunked h2⟩⟩
      rintro f conn ⟨c', t, r, tl, hrb⟩
      obtain ⟨cb', rest', hrc, _, _, _⟩ := readBody_chunked_inv hrb
      cases f with
      | false => exact h1 ⟨cb', rest', tl, recvChunked_fold hrc⟩
      | true => exact h1 ⟨cb', rest', tl, hrc⟩
  · simp only [requestBody] at hw ⊢
    by_cases h0 : (n == 0) = true
    · simp [h0] at hw
    by_cases hn : n ≤ ah.length
    · simp [h0, hn] at hw
    simp only [h0, hn, Bool.false_eq_true, ↓reduceIte]
    refine ⟨ah, rfl, ⟨rl, fs, ah, hf, hfr, ?_⟩, ?_, ?_⟩
    · show ah <+: ah.take n
      rw [List.take_of_length_le (by omega)]
      exact List.prefix_refl _
    · rintro f conn ⟨c', t, r, tl, hrb⟩
      obtain ⟨rest, he, hl, _⟩ := readBody_length_inv hrb
      have := congrArg List.length he
      simp only [List.length_append] at this
      omega
    · have hl : ((ah ++ List.replicate n (0 : Byte)).take n).length = n := by
        rw [List.length_take, List.length_append, List.length_replicate]; omega
      have := ReadBody.length (ch := cfg.choices) (allowFold := true)
        (conn := .open) (rest := (ah ++ List.replicate n (0 : Byte)).drop n) hl
      rw [List.take_append_drop] at this
      exact ⟨_, _, _, _, _, this⟩
  · simp [requestBody] at hw

/-- The body ended: its events, how the spec reads it, and that no body error
applies. -/
theorem ended_body (hS : StrictServer cfg.choices)
    (hP : Passed cfg (headerTooLargeB cfg.limits cfg.choices p) start fls rl fs kind)
    (h : Event) {rest : Bytes} (hstop : (requestBody cfg h kind ah).stop = some (.next rest)) :
    ∃ content ts tlen evs, (requestBody cfg h kind ah).events = h :: evs ∧
      BodyEvents kind content ts evs ∧
      (∀ conn, ReadBody cfg.choices cfg.choices.foldAllowed conn kind ah content ts (some rest) tlen) ∧
      tlen ≤ cfg.limits.maxTrailer ∧
      (∀ others, kind = .chunked others → ∃ tlines, ChunkedTrailerLines cfg.choices ah tlines ∧
        parseFieldsStrict tlines = some ts ∧ ∀ l ∈ tlines, l.length ≤ cfg.limits.maxFieldLine) ∧
      FieldsSafe cfg.defs ts ∧
      (∀ others, kind = .chunked others →
        ¬ TrailerFold cfg.choices ah ∧ ¬ TrailerOver cfg.limits cfg.choices ah ∧
          ¬ ChunkedBroken cfg.choices false ah) := by
  have hfr : Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok kind) :=
    (framingF_iff _ _ _).mpr hP.framing.symm
  have hnil : FieldsSafe cfg.defs [] := fun f hf => absurd hf List.not_mem_nil
  rcases (framing_request hS.repeated hfr).1 with ⟨o, rfl⟩ | ⟨n, rfl⟩ | rfl
  · simp only [requestBody] at hstop ⊢
    cases hr : chunkedRun (some (bodyLimits cfg)) ah with
    | more c => rw [hr] at hstop; simp at hstop
    | broken c e => rw [hr] at hstop; simp at hstop
    | done c ts r =>
      rw [hr] at hstop
      have hr2 : r = rest := by simpa using hstop
      subst hr2
      obtain ⟨⟨cb, tlen, tlines, hrc, rfl, rfl, htl, hctl, hpf, hlen⟩, hnb, hnf, hnt⟩ :=
        chunkedRun_done_server cfg.choices hS.toStrictLines (bodyLimits cfg) ah c r ts hr
      refine ⟨cb.content, cb.trailers, tlen, _, rfl, ?_, fun conn => ?_, htl,
        fun _ _ => ⟨tlines, hctl, hpf, hlen⟩, parseFieldsStrict_safe cfg.defs tlines _ hpf,
        fun _ _ => ⟨hnf, fun ht => hnt hS.fold
          ((trailerTooLarge_congr rfl rfl cfg.choices ah).mp ht), hnb⟩⟩
      · exact ⟨contentEvents cb.content, contentEvents_ok _, rfl⟩
      · rw [foldAllowed_false hS]
        exact ReadBody.chunked hrc
  · simp only [requestBody] at hstop ⊢
    by_cases h0 : (n == 0) = true
    · simp only [h0, ↓reduceIte] at hstop ⊢
      have hn0 : n = 0 := by simpa using h0
      subst hn0
      have hr2 : ah = rest := by simpa using hstop
      subst hr2
      exact ⟨[], [], 0, [], rfl, ⟨rfl, rfl, rfl⟩, fun conn => ReadBody.length (body := []) rfl,
        Nat.zero_le _, fun _ hk => (by cases hk), hnil, fun _ hk => (by cases hk)⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hstop ⊢
      by_cases hn : n ≤ ah.length
      · simp only [hn, ↓reduceIte] at hstop ⊢
        have hr2 : ah.drop n = rest := by simpa using hstop
        subst hr2
        have hn0 : n ≠ 0 := fun e => h0 (by simp [e])
        have hne : ah.take n ≠ [] := by
          intro e
          have := congrArg List.length e
          rw [List.length_take] at this
          simp only [List.length_nil] at this
          omega
        have hbe : BodyEvents (.length n) (ah.take n) [] [.content (ah.take n), .endBody []] := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          exact ⟨[.content (ah.take (k + 1))],
            ⟨[ah.take (k + 1)], fun q hq => by rw [List.mem_singleton.mp hq]; exact hne,
              by simp [concat], rfl⟩, rfl⟩
        refine ⟨ah.take n, [], 0, _, rfl, hbe, fun conn => ?_, Nat.zero_le _,
          fun _ hk => (by cases hk), hnil, fun _ hk => (by cases hk)⟩
        have := ReadBody.length (ch := cfg.choices) (allowFold := cfg.choices.foldAllowed)
          (conn := conn) (n := n) (body := ah.take n) (rest := ah.drop n) (by
            rw [List.length_take]; omega)
        rw [List.take_append_drop] at this
        exact this
      · simp [hn] at hstop
  · simp only [requestBody] at hstop ⊢
    have hr2 : ah = rest := by simpa using hstop
    subst hr2
    exact ⟨[], [], 0, [], rfl, ⟨rfl, rfl, rfl⟩, fun conn => ReadBody.none, Nat.zero_le _,
      fun _ hk => (by cases hk), hnil, fun _ hk => (by cases hk)⟩

/-- The report closes after a delivered head only on a broken chunked body. -/
theorem broken_body (hS : StrictServer cfg.choices)
    (hP : Passed cfg (headerTooLargeB cfg.limits cfg.choices p) start fls rl fs kind)
    (h : Event) (hstop : (requestBody cfg h kind ah).stop = some .close) :
    ∃ o c e, kind = .chunked o ∧ chunkedRun (some (bodyLimits cfg)) ah = .broken c e := by
  have hfr : Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok kind) :=
    (framingF_iff _ _ _).mpr hP.framing.symm
  rcases (framing_request hS.repeated hfr).1 with ⟨o, rfl⟩ | ⟨n, rfl⟩ | rfl
  · simp only [requestBody] at hstop
    cases hr : chunkedRun (some (bodyLimits cfg)) ah with
    | more c => rw [hr] at hstop; simp at hstop
    | done c ts r => rw [hr] at hstop; simp at hstop
    | broken c e => exact ⟨o, c, e, rfl, rfl⟩
  · simp only [requestBody] at hstop
    by_cases h0 : (n == 0) = true
    · simp [h0] at hstop
    · by_cases hn : n ≤ ah.length <;> simp [h0, hn] at hstop
  · simp [requestBody] at hstop

/-- A broken chunked body after a head that passed: the error applies to the
octets read, and every status it allows is an answer the spec allows. -/
theorem broken_stop (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    {o : List TransferCoding}
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hP : Passed cfg (headerTooLargeB cfg.limits cfg.choices p) start fls rl fs (.chunked o))
    {e : RequestError}
    (hcase : (e = .obsFold ∧ TrailerFold cfg.choices ah) ∨
      (e = .trailerTooLarge ∧ TrailerTooLarge (bodyLimits cfg) cfg.choices ah ∧
        ¬ TrailerFold cfg.choices ah) ∨
      (e = .badChunked ∧ ChunkedBroken cfg.choices false ah ∧ ¬ TrailerFold cfg.choices ah ∧
        ¬ TrailerTooLarge (bodyLimits cfg) cfg.choices ah) ∨
      (e = .contentTooLarge ∧ ContentOver cfg.choices false (bodyLimits cfg).maxContent ah ∧
        ¬ ChunkedBroken cfg.choices false ah ∧ ¬ TrailerFold cfg.choices ah ∧
        ¬ TrailerTooLarge (bodyLimits cfg) cfg.choices ah))
    (conn : ConnEnd) : RequestStopOk cfg p conn (.brokenBody e) := by
  have hfr : Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok (.chunked o)) :=
    (framingF_iff _ _ _).mpr hP.framing.symm
  have hdec := decodes_intro hS hc hP.decode
  have hover : ∀ {x : Prop}, (TrailerTooLarge (bodyLimits cfg) cfg.choices ah → x) →
      TrailerOver cfg.limits cfg.choices ah → x :=
    fun f ht => f ((trailerTooLarge_congr rfl rfl cfg.choices ah).mpr ht)
  have hne : ∀ fe, framingF cfg.choices ⟨true, [], 0, fs⟩ = .error fe → framingExact fe = false :=
    fun fe h => by rw [hP.framing] at h; cases h
  rcases hcase with ⟨rfl, htf⟩ | ⟨rfl, htl, hnf⟩ | ⟨rfl, hbr, hnf, hnt⟩ | ⟨rfl, hov, hnb, hnf, hnt⟩
  · have he : ErrAt cfg p conn .obsFold := ⟨hS.fold, Or.inr ⟨rl, fs, ah, o, hdec, hfr, htf⟩⟩
    exact ⟨he, fun s hs => reject_exact cfg p conn _ he (by simp [ErrorExactStatus]) hs⟩
  · have he : ErrAt cfg p conn .trailerTooLarge :=
      ⟨rl, fs, ah, o, hdec, hfr, (trailerTooLarge_congr rfl rfl cfg.choices ah).mp htl⟩
    exact ⟨he, fun s hs => reject_required cfg p conn _ he rfl
      (noExact_decode hS hpos hc conn hP.target hP.ws hP.fold hP.decode hP.host hne
        (fun _ _ => hnf)) hs⟩
  · have he : ErrAt cfg p conn .badChunked := by
      refine ⟨rl, fs, ah, o, hdec, hfr, by rw [foldAllowed_false hS]; exact hbr, ?_⟩
      rintro ⟨_, h | ⟨rl', fs', ah', o', hd', _, htf⟩⟩
      · have h' := (fold_complete hS hc).mp h
        rw [hP.fold] at h'
        cases h'
      · obtain ⟨_, _, rfl⟩ := decodes_inj hS hc hP.decode hd'
        exact hnf htf
    exact ⟨he, fun s hs => reject_plain cfg p conn _ he (Or.inl rfl)
      (noRequired_decode hS hpos hc conn hP.target hP.ws hP.fold hP.decode hP.host hne hP.large
        (fun _ _ => ⟨hnf, hover hnt⟩)) hs⟩
  · have hno := noMandatory_passed hS hpos hc conn hP
      (fun _ _ => ⟨hnf, hover hnt, hnb⟩)
    have he : ErrAt cfg p conn .contentTooLarge := by
      obtain ⟨⟨ext, cb, rest, tlen, hrc⟩, hall⟩ := hov
      refine ⟨rl, fs, ah, .chunked o, hdec, hfr, ⟨ext, _, _, rest, tlen, by
        rw [foldAllowed_false hS]; exact ReadBody.chunked hrc⟩, ?_⟩
      intro ext' c t r tl hrb
      rw [foldAllowed_false hS] at hrb
      obtain ⟨cb', rest', hrc', rfl, _, _⟩ := readBody_chunked_inv hrb
      exact hall ext' cb' rest' tl hrc'
    exact ⟨he, fun s hs => reject_plain cfg p conn _ he (Or.inr hno)
      (fun ⟨e', he', hr⟩ => hno ⟨e', he', required_mandatory hr⟩) hs⟩

end Passed

/-! ## The report on a complete head that passed -/

/-- A head `judgeHead` lets through passed every mandatory check. -/
theorem passed_of_ok {cfg : DecoderConfig} {T : Bool} {start : Bytes} {fls : List Bytes}
    {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (hj : judgeHead cfg T start fls = .ok (rl, fs, kind)) : Passed cfg T start fls rl fs kind := by
  have J := judgeHead_judged cfg T start fls
  rw [hj] at J
  cases J with
  | ok _ _ _ hP => exact hP

/-- `requestOpen` on a complete head that passes: the head event, then the body. -/
theorem requestOpen_ok_eq {cfg : DecoderConfig} {p start : Bytes} {fls : List Bytes} {ah : Bytes}
    {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hj : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices p) start fls = .ok (rl, fs, kind)) :
    requestOpen cfg p =
      requestBody cfg (.requestHead (deliverRequest rl fs kind) kind) kind ah := by
  rw [requestOpen_complete cfg p start fls ah hc, hj]

/-- The report on octets whose head is complete and passes `judgeHead`. -/
theorem delivered_report {cfg : DecoderConfig} (hS : StrictServer cfg.choices)
    (hpos : 0 < cfg.limits.maxTarget) {p start : Bytes} {fls : List Bytes} {ah : Bytes}
    {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hj : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices p) start fls = .ok (rl, fs, kind)) :
    match (requestOpen cfg p).stop with
    | none => RequestReportOk cfg p .open (requestOpen cfg p)
    | some .close => ∃ seen, seen <+: p ∧ requestOpen cfg seen = requestOpen cfg p ∧
        ∀ conn, RequestReportOk cfg seen conn (requestOpen cfg p)
    | some _ => ∀ conn, RequestReportOk cfg p conn (requestOpen cfg p) := by
  have hP := passed_of_ok hj
  have hro := requestOpen_ok_eq hc hj
  have hfr : Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok kind) :=
    (framingF_iff _ _ _).mpr hP.framing.symm
  have hf := headFrames_passed hS hc hP.decode
  rw [hro]
  cases hstop : (requestBody cfg (.requestHead (deliverRequest rl fs kind) kind) kind ah).stop with
  | none =>
    obtain ⟨c, hev, hpre, hno, hext⟩ := waiting_body hS hc hP _ hstop
    exact reportOk_head (requestHeadOk_passed hS hpos hc hP .open) hev
      (Or.inr (Or.inl ⟨c, contentEvents_ok c, hpre, hstop, rfl,
        ⟨rl, fs, ah, kind, hf, hfr, hno true .open, hext⟩⟩))
  | some a =>
    cases a with
    | next rest =>
      intro conn
      obtain ⟨content, ts, tlen, evs, hev, hbe, hrb, htl, hch, hts, hb⟩ :=
        ended_body hS hP _ hstop
      exact reportOk_head (requestHeadOk_passed hS hpos hc hP conn) hev
        (Or.inl ⟨content, ts, rest, hbe, hstop,
          accept_passed hS hpos hc hP conn (hrb conn) htl hch hts hb⟩)
    | tunnel r => exact absurd hstop (requestBody_stop cfg _ kind ah r).1
    | switched r => exact absurd hstop (requestBody_stop cfg _ kind ah r).2
    | close =>
      obtain ⟨o, c, e, rfl, hr⟩ := broken_body hS hP _ hstop
      obtain ⟨sb, hpre, hrun, hccp, hcase⟩ := chunkedRun_broken_server cfg.choices
        hS.toStrictLines hS.fold (bodyLimits cfg) ah c e hr
      obtain ⟨H, rfl, hH⟩ := headOf_complete_length cfg.choices true p start fls ah hc
      have hseen : headOf cfg.choices true (H ++ sb) = .complete start fls sb := by
        have := headOf_complete_append cfg.choices true H sb start fls [] hH
        simpa using this
      have hT1 := headerTooLargeB_complete_append cfg.limits cfg.choices H ah start fls [] hH
      have hT2 := headerTooLargeB_complete_append cfg.limits cfg.choices H sb start fls [] hH
      have hj' : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices (H ++ sb)) start fls =
          .ok (rl, fs, .chunked o) := by rw [hT2, ← hT1]; exact hj
      have hP' := passed_of_ok hj'
      have hrep : requestBody cfg (.requestHead (deliverRequest rl fs (.chunked o)) (.chunked o))
          (.chunked o) ah =
          ⟨.requestHead (deliverRequest rl fs (.chunked o)) (.chunked o) ::
            (contentEvents c ++ [.brokenBody e]), some .close⟩ := by
        simp only [requestBody, hr, List.cons_append]
      have hseenrep : requestOpen cfg (H ++ sb) =
          ⟨.requestHead (deliverRequest rl fs (.chunked o)) (.chunked o) ::
            (contentEvents c ++ [.brokenBody e]), some .close⟩ := by
        rw [requestOpen_ok_eq hseen hj']
        simp only [requestBody, hrun, List.cons_append]
      refine ⟨H ++ sb, (List.prefix_append_right_inj H).mpr hpre, by rw [hseenrep, hrep],
        fun conn => ?_⟩
      rw [hrep]
      exact reportOk_head (requestHeadOk_passed hS hpos hseen hP' conn) rfl
        (Or.inr (Or.inr (Or.inl ⟨c, contentEvents c, .brokenBody e, rfl, contentEvents_ok c,
          ⟨rl, fs, sb, headFrames_passed hS hseen hP'.decode, hfr, hccp⟩, rfl, rfl,
          broken_stop hS hpos hseen hP' hcase conn⟩)))

end ServerOkFacts

end Http1Spec.Ref
