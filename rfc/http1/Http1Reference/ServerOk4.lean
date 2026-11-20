import Http1Reference.ServerOk3b

/-!
# Server reports: the delivered head

Step 4 of the proof of `ServerOk.lean`, first part. A head that passes
`judgeHead` is one the decoder may deliver (`requestHeadOk_passed`), and once
its body has been read to the end the request is one the server may accept
(`accept_passed`).
-/

namespace Http1Spec.Ref

open Interface HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

/-! ## Framing of a request -/

/-- A request is framed as chunked, by Content-Length, or with no body; and a
strict server never has a Content-Length list to normalize (it rejects one). -/
theorem framing_request {ch : Choices} {fs : List Field} {kind : BodyKind}
    (hrep : ch.repeatedCl = .reject) (h : Framing ch ⟨true, [], 0, fs⟩ (.ok kind)) :
    ((∃ o, kind = .chunked o) ∨ (∃ n, kind = .length n) ∨ kind = .none) ∧
      ¬ ∃ n, NeedsClNormalization True fs n := by
  unfold Framing at h
  simp only [Bool.true_eq_false, false_and, ↓reduceIte] at h
  cases hte : combinedValue fs (str "Transfer-Encoding") with
  | some tv =>
    rw [hte] at h
    refine ⟨?_, fun ⟨n, _, h0, _⟩ => by rw [hte] at h0; cases h0⟩
    simp only at h
    rcases h with ⟨_, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨tcs, _, h⟩⟩
    · cases h
    · cases h
    · split at h
      · exact Or.inl ⟨_, by simpa using h⟩
      · cases h
  | none =>
    rw [hte] at h
    simp only at h
    obtain ⟨cl, hcl, h⟩ := h
    have hno : cl ≠ .rejected ∧ cl ≠ .invalid := by
      constructor <;> (rintro rfl; cases h)
    refine ⟨?_, ?_⟩
    · cases cl with
      | invalid => cases h
      | rejected => cases h
      | value n => exact Or.inr (Or.inl ⟨n, by simpa using h⟩)
      | absent => exact Or.inr (Or.inr (by simpa using h))
    · rintro ⟨n', _, _, v, es, hcv, hnv, hrl, hne, hall⟩
      unfold ContentLength at hcl
      rw [hcv] at hcl
      rcases hcl with ⟨hv, _⟩ | ⟨_, ⟨es', n'', _, _, _, ⟨ha, _⟩ | ⟨_, hr⟩⟩ | ⟨hx, hr⟩⟩
      · exact hnv hv
      · rw [hrep] at ha; cases ha
      · exact hno.1 hr
      · exact hno.2 hr

/-! ## Delivery -/

theorem trailerPartition_keep (P : Prop) : ∀ ts : List Field, TrailerPartition P ts ts []
  | [] => .nil
  | _ :: ts => .keep (trailerPartition_keep P ts)

theorem joinRel_exists : ∀ vs : List Bytes, vs ≠ [] → ∃ c, JoinRel vs c
  | [], h => absurd rfl h
  | [v], _ => ⟨v, .one v⟩
  | v :: w :: r, _ => by
    obtain ⟨c, hc⟩ := joinRel_exists (w :: r) (by simp)
    exact ⟨_, .more (w := []) (star_oneOf isWsp [] rfl) hc⟩

/-- Fields with the same values under every compared name are equivalent. -/
theorem fieldsEquiv_of_values {lb skip : Bytes → Bool} {a d : List Field}
    (h : ∀ n, skip n = false → valuesOf d n = valuesOf a n) : FieldsEquiv lb skip a d := by
  intro n hn
  rw [h n hn]
  exact ⟨Iff.rfl, fun hne => ⟨fun _ => by
    obtain ⟨c, hc⟩ := joinRel_exists _ hne
    exact ⟨c, hc, hc⟩, fun _ => rfl⟩⟩

theorem valuesOf_filter_other (fs : List Field) (H n : Bytes) (hn : ciEq n H = false) :
    valuesOf (fs.filter (fun f => !ciEq f.name H)) n = valuesOf fs n := by
  unfold valuesOf
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro f _
  cases h1 : ciEq f.name n with
  | false => rfl
  | true =>
    cases h2 : ciEq f.name H with
    | false => rfl
    | true =>
      exfalso
      simp only [ciEq, beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at h1 h2 hn
      exact hn (h1.symm.trans h2)

theorem valuesOf_filter_self (fs : List Field) (H : Bytes) :
    valuesOf (fs.filter (fun f => !ciEq f.name H)) H = [] := by
  unfold valuesOf
  rw [List.filter_filter, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro f _
  simp

/-- The decoder's delivery of a request is one the spec allows: the fields as
received, the Host lines dropped for an absolute-form target, every trailer
kept. -/
theorem delivers_request {cfg : DecoderConfig} (hS : StrictServer cfg.choices) {start : Bytes}
    {fls : List Bytes} {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (hd : decodeHead start fls = some (rl, fs))
    (hf : framingF cfg.choices ⟨true, [], 0, fs⟩ = .ok kind) (content : Bytes) (ts : List Field)
    (hts : FieldsSafe cfg.defs ts) :
    Delivers cfg.defs
      ⟨rl.method, rl.target, rl.version, fs, content, codingsOf kind, ts, hostInfoOf rl.target fs⟩
      { deliverRequest rl fs kind with content := content, trailers := ts } := by
  have hfs := parseFieldsStrict_safe cfg.defs fls fs (decodeHead_some hd).2
  have hncl := (framing_request hS.repeated ((framingF_iff _ _ _).mpr hf.symm)).2
  have hkeep := trailerPartition_keep False ts
  have hmerged : ∀ f ∈ ([] : List Field),
      headerOnlyField f.name = false ∧ cfg.defs.mergeable f.name = true :=
    fun f hf => absurd hf List.not_mem_nil
  refine ⟨fun f hf => (List.mem_append.mp hf).elim (hfs f) (hts f), rfl, rfl, rfl, rfl,
    ⟨fs, Or.inl ⟨hncl, rfl⟩, ?_⟩, rfl, rfl⟩
  obtain ⟨m, tg, v⟩ := rl
  cases tg with
  | absolute u =>
    exact ⟨⟨ts, [], hkeep, fieldsEquiv_of_values (fun _ _ => rfl), hmerged,
      fieldsEquiv_of_values (fun n hn => valuesOf_filter_other fs _ n (by
        have hn' := hn; simp at hn'; exact hn'.1)),
      fun n _ h => absurd rfl h⟩, Or.inl (valuesOf_filter_self fs _)⟩
  | origin _ _ =>
    exact ⟨ts, [], hkeep, fieldsEquiv_of_values (fun _ _ => rfl), hmerged,
      fieldsEquiv_of_values (fun _ _ => rfl), fun n _ h => absurd rfl h⟩
  | authority _ _ =>
    exact ⟨ts, [], hkeep, fieldsEquiv_of_values (fun _ _ => rfl), hmerged,
      fieldsEquiv_of_values (fun _ _ => rfl), fun n _ h => absurd rfl h⟩
  | asterisk =>
    exact ⟨ts, [], hkeep, fieldsEquiv_of_values (fun _ _ => rfl), hmerged,
      fieldsEquiv_of_values (fun _ _ => rfl), fun n _ h => absurd rfl h⟩

/-! ## A head that passed -/

section Passed

variable {cfg : DecoderConfig} {p start : Bytes} {fls : List Bytes} {ah : Bytes}
  {rl : RequestLine} {fs : List Field} {kind : BodyKind}

/-- A head that passed frames the request, as the spec reads it to frame. -/
theorem headFrames_passed (hS : StrictServer cfg.choices)
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hd : decodeHead start fls = some (rl, fs)) : headFrames cfg.choices p rl fs ah :=
  (headFrames_iff_of_decodes cfg.choices hS p rl fs ah (decodes_intro hS hc hd) rl fs ah).mpr
    ⟨rfl, rfl, rfl⟩

/-- The head frames the request in one way only. -/
theorem headFrames_inj (hS : StrictServer cfg.choices)
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hd : decodeHead start fls = some (rl, fs)) {rl' : RequestLine} {fs' : List Field}
    {ah' : Bytes} (h : headFrames cfg.choices p rl' fs' ah') : rl' = rl ∧ fs' = fs ∧ ah' = ah :=
  (headFrames_iff_of_decodes cfg.choices hS p rl fs ah (decodes_intro hS hc hd) rl' fs' ah').mp h

/-- The field lines of a head that passed are within the limit. -/
theorem lines_within (hS : StrictServer cfg.choices)
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hd : decodeHead start fls = some (rl, fs))
    (hT : headerTooLargeB cfg.limits cfg.choices p = false) :
    FieldLinesWithin cfg.limits.maxFieldLine fls fls := by
  have hdec : RecvFieldSectionL cfg.choices true cfg.choices.foldAllowed fls fls fls fs := by
    rw [foldAllowed_false hS]
    exact (parseFieldsStrict_iff cfg.choices hS.toStrictLines true fls fls fls fs).mpr
      ⟨rfl, rfl, (decodeHead_some hd).2⟩
  apply Classical.byContradiction
  intro hno
  have hlarge : headerTooLargeAt cfg.limits cfg.choices p :=
    Or.inr (Or.inr ⟨start, fls, ah, headSplitAny_of_complete hS hc, ⟨fls, fls, fs, hdec⟩,
      fun kept logical fs' h => by
        rw [foldAllowed_false hS] at h
        obtain ⟨rfl, rfl, _⟩ :=
          (parseFieldsStrict_iff cfg.choices hS.toStrictLines true fls kept logical fs').mp h
        exact hno⟩)
  rw [(headerTooLargeB_iff cfg.limits cfg.choices hS.lf hS.cr hS.ws hS.fold hS.nul hS.ctl p).mpr
    hlarge] at hT
  cases hT

/-- The request of a head that passed, once its body has been read to the end. -/
theorem recvRequest_passed (hS : StrictServer cfg.choices)
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hP : Passed cfg (headerTooLargeB cfg.limits cfg.choices p) start fls rl fs kind)
    (conn : ConnEnd) {content : Bytes} {ts : List Field} {rest : Bytes} {tlen : Nat}
    (hrb : ReadBody cfg.choices cfg.choices.foldAllowed conn kind ah content ts (some rest) tlen)
    (htl : tlen ≤ cfg.limits.maxTrailer)
    (hch : ∀ others, kind = .chunked others → ∃ tlines, ChunkedTrailerLines cfg.choices ah tlines ∧
      parseFieldsStrict tlines = some ts ∧ ∀ l ∈ tlines, l.length ≤ cfg.limits.maxFieldLine) :
    RecvRequest cfg.limits cfg.choices p conn
      ⟨rl.method, rl.target, rl.version, fs, content, codingsOf kind, ts, hostInfoOf rl.target fs⟩
      rest (closeRequired cfg.choices rl.version fs) := by
  have hd := hP.decode
  have hw := words_of_decode hS hd
  have htarget : rl.target.render.length ≤ cfg.limits.maxTarget := by
    have ht := hP.target
    unfold targetLongB at ht
    rw [(recvRequestWords_iff cfg.choices hS.cr hS.lenient _ _ _ _).mp hw] at ht
    simpa using ht
  have hheader : (headFieldBytes cfg.choices p).length - ah.length ≤ cfg.limits.maxHeader := by
    have hT := hP.large
    rw [headerTooLargeB_eq, Bool.or_eq_false_iff, headSectionLen_complete hc] at hT
    simpa using hT.1
  have hsec : RecvFieldSectionL cfg.choices true cfg.choices.foldAllowed fls fls fls fs := by
    rw [foldAllowed_false hS]
    exact (parseFieldsStrict_iff cfg.choices hS.toStrictLines true fls fls fls fs).mpr
      ⟨rfl, rfl, (decodeHead_some hd).2⟩
  refine ⟨start, fls, ah, rl, kind, tlen,
    ⟨headSplitAny_of_complete hS hc, start_ne_nil hS hw⟩,
    (recvRequestLine_iff cfg.choices hS.cr hS.lenient _ _).mpr (decodeHead_some hd).1,
    ⟨fls, fls, hsec, lines_within hS hc hd hP.large⟩, rfl, rfl, rfl, rfl, htarget, hheader,
    (hostOkB_iff _ _).mp hP.host,
    fun h q ht => (connectPortValidB_iff q).mp (hP.connect h q ht),
    fun u ht => (httpHostOkB_iff u).mp (hP.http u ht),
    (framingF_iff _ _ _).mpr hP.framing.symm, hrb, rfl, htl, ?_, Iff.rfl⟩
  intro others hk
  obtain ⟨tl, h1, h2, h3⟩ := hch others hk
  refine ⟨tl, tl, tl, h1, ?_, fun l hl => h3 l ((List.mem_append.mp hl).elim id id)⟩
  rw [foldAllowed_false hS]
  exact (parseFieldsStrict_iff cfg.choices hS.toStrictLines false tl tl tl ts).mpr ⟨rfl, rfl, h2⟩

/-- A head that passed is one the decoder may deliver: no mandatory error
applies to the head's own octets. -/
theorem requestHeadOk_passed (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hP : Passed cfg (headerTooLargeB cfg.limits cfg.choices p) start fls rl fs kind)
    (conn : ConnEnd) : RequestHeadOk cfg p conn (deliverRequest rl fs kind) kind := by
  refine ⟨rl, fs, ah, decodes_intro hS hc hP.decode, (framingF_iff _ _ _).mpr hP.framing.symm,
    delivers_request hS hP.decode hP.framing [] [] (fun f hf => absurd hf List.not_mem_nil), ?_⟩
  obtain ⟨H, rfl, hH⟩ := headOf_complete_length cfg.choices true p start fls ah hc
  have hT := headerTooLargeB_complete_append cfg.limits cfg.choices H ah start fls [] hH
  have hP' : Passed cfg (headerTooLargeB cfg.limits cfg.choices H) start fls rl fs kind := by
    rw [← hT]; exact hP
  have e : (H ++ ah).take ((H ++ ah).length - ah.length) = H := by
    rw [List.length_append, Nat.add_sub_cancel, List.take_left']
    rfl
  rw [e]
  exact noMandatory_passed hS hpos hH conn hP'
    (fun _ _ => ⟨trailerFold_nil _, trailerTooLarge_nil _ _, notBroken_nil hS.cr⟩)

/-- A head that passed, with its body read to the end and no body error: the
server may accept the request as the decoder delivers it. -/
theorem accept_passed (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hP : Passed cfg (headerTooLargeB cfg.limits cfg.choices p) start fls rl fs kind)
    (conn : ConnEnd) {content : Bytes} {ts : List Field} {rest : Bytes} {tlen : Nat}
    (hrb : ReadBody cfg.choices cfg.choices.foldAllowed conn kind ah content ts (some rest) tlen)
    (htl : tlen ≤ cfg.limits.maxTrailer)
    (hch : ∀ others, kind = .chunked others → ∃ tlines, ChunkedTrailerLines cfg.choices ah tlines ∧
      parseFieldsStrict tlines = some ts ∧ ∀ l ∈ tlines, l.length ≤ cfg.limits.maxFieldLine)
    (hts : FieldsSafe cfg.defs ts)
    (hb : ∀ others, kind = .chunked others →
      ¬ TrailerFold cfg.choices ah ∧ ¬ TrailerOver cfg.limits cfg.choices ah ∧
        ¬ ChunkedBroken cfg.choices false ah) :
    ∃ close, ServerOk cfg p conn
      (.accept { deliverRequest rl fs kind with content := content, trailers := ts } rest close) :=
  ⟨true, Or.inl ⟨_, rest, _, _, true, recvRequest_passed hS hc hP conn hrb htl hch,
    noMandatory_passed hS hpos hc conn hP hb, rfl,
    delivers_request hS hP.decode hP.framing content ts hts, fun _ => rfl⟩⟩

end Passed

end ServerOkFacts

end Http1Spec.Ref
