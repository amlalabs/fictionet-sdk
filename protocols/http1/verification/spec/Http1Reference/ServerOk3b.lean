import Http1Reference.ServerOk3

/-!
# Server reports: the rejected head is a report the spec allows

Step 3 of the proof of `ServerOk.lean`, second part. Which errors can apply at
each stage of `judgeHead`, the optional errors `judgeHead` answers, and the two
rejected-head reports: on a complete head (`rejected_complete_report`, judged
on the head's own octets) and on an unfinished one
(`rejected_unfinished_report`).
-/

namespace Http1Spec.Ref

open Interface HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

/-! ## A body with no octets yet has no body error -/

theorem trailerLines_nil (ch : Choices) (tl : List Bytes) : ¬ ChunkedTrailerLines ch [] tl := by
  rintro ⟨parts, chunks, lastRaw, lastLine, exts, tsect, endT, rest, he, _⟩
  have := congrArg List.length he
  simp only [List.length_append, List.length_nil, CRLF, List.length_cons] at this
  omega

theorem trailerFold_nil (ch : Choices) : ¬ TrailerFold ch [] := by
  rintro ⟨tl, norms, h, _⟩
  exact trailerLines_nil ch tl h

theorem trailerTooLarge_nil (b : BodyLimits) (ch : Choices) : ¬ TrailerTooLarge b ch [] := by
  rintro (⟨part, ⟨parts, chunks, lastRaw, lastLine, exts, trailer, he, _⟩, _⟩ | ⟨tl, h, _⟩)
  · have := congrArg List.length he
    simp only [List.length_append, List.length_nil, CRLF, List.length_cons] at this
    omega
  · exact trailerLines_nil ch tl h

/-- The empty octets can still become a chunked body. -/
theorem notBroken_nil {ch : Choices} (hcr : ch.bareCR = .reject) : ¬ ChunkedBroken ch false [] := by
  intro h
  apply h
  refine ⟨[bZero, bCR, bLF, bCR, bLF], ⟨[], [], []⟩, [], 0, [], [bZero], [bZero], [], [], CRLF, rfl,
    Each2.nil, by decide, (HeadFacts.normCR_reject hcr _ _).mpr ⟨by decide, rfl⟩,
    ⟨[bZero], [], rfl, by simp, rfl, [], rfl, Each2.nil⟩, Lines.nil, Or.inl rfl,
    ⟨[], [], [], Each2.nil, rfl, Unfold.nil, Each2.nil⟩, rfl⟩

/-! ## Which errors can apply at each stage of `judgeHead` -/

section Complete

variable {cfg : DecoderConfig} {input start : Bytes} {fls : List Bytes} {ah : Bytes}

theorem noExact_noDecode (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hc : headOf cfg.choices true input = .complete start fls ah) (conn : ConnEnd)
    (h1 : targetLongB cfg.limits.maxTarget start = false)
    (h2 : (!start.isEmpty && fls.any wsColonLine) = false)
    (h3 : (!start.isEmpty && hasFoldB fls) = false) (hd : decodeHead start fls = none) :
    ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorExactStatus e' ≠ none := by
  rintro ⟨e', he', hx⟩
  rcases required_complete hS hc _ hpos _ conn he' (exact_required hx) with
    h | h | h | ⟨rfl, _⟩ | ⟨rl', fs', hd', _⟩
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h
  · rw [h3] at h; cases h
  · exact hx rfl
  · rw [hd] at hd'; cases hd'

theorem noRequired_noDecode (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hc : headOf cfg.choices true input = .complete start fls ah) (conn : ConnEnd)
    (h1 : targetLongB cfg.limits.maxTarget start = false)
    (h2 : (!start.isEmpty && fls.any wsColonLine) = false)
    (h3 : (!start.isEmpty && hasFoldB fls) = false) (hd : decodeHead start fls = none)
    (hT : headerTooLargeB cfg.limits cfg.choices input = false) :
    ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorHasRequiredStatus e' = true := by
  rintro ⟨e', he', hr⟩
  rcases required_complete hS hc _ hpos _ conn he' hr with h | h | h | ⟨_, h⟩ | ⟨rl', fs', hd', _⟩
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h
  · rw [h3] at h; cases h
  · rw [hT] at h; cases h
  · rw [hd] at hd'; cases hd'

theorem noExact_decode (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hc : headOf cfg.choices true input = .complete start fls ah) (conn : ConnEnd)
    {rl : RequestLine} {fs : List Field}
    (h1 : targetLongB cfg.limits.maxTarget start = false)
    (h2 : (!start.isEmpty && fls.any wsColonLine) = false)
    (h3 : (!start.isEmpty && hasFoldB fls) = false) (hd : decodeHead start fls = some (rl, fs))
    (h4 : hostOkB rl.version fs = true)
    (hfe : ∀ fe, framingF cfg.choices ⟨true, [], 0, fs⟩ = .error fe → framingExact fe = false)
    (hb : ∀ others, framingF cfg.choices ⟨true, [], 0, fs⟩ = .ok (.chunked others) →
      ¬ TrailerFold cfg.choices ah) :
    ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorExactStatus e' ≠ none := by
  rintro ⟨e', he', hx⟩
  rcases required_complete hS hc _ hpos _ conn he' (exact_required hx) with
    h | h | h | ⟨rfl, _⟩ | ⟨rl', fs', hd', h⟩
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h
  · rw [h3] at h; cases h
  · exact hx rfl
  · rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨rfl, rfl⟩ := hd'
    rcases h with h | ⟨fe, h, hfx⟩ | ⟨others, h, h' | ⟨rfl, _⟩⟩
    · rw [h4] at h; cases h
    · rw [hfe fe h] at hfx; cases hfx
    · exact hb others h h'
    · exact hx rfl

theorem noRequired_decode (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hc : headOf cfg.choices true input = .complete start fls ah) (conn : ConnEnd)
    {rl : RequestLine} {fs : List Field}
    (h1 : targetLongB cfg.limits.maxTarget start = false)
    (h2 : (!start.isEmpty && fls.any wsColonLine) = false)
    (h3 : (!start.isEmpty && hasFoldB fls) = false) (hd : decodeHead start fls = some (rl, fs))
    (h4 : hostOkB rl.version fs = true)
    (hfe : ∀ fe, framingF cfg.choices ⟨true, [], 0, fs⟩ = .error fe → framingExact fe = false)
    (hT : headerTooLargeB cfg.limits cfg.choices input = false)
    (hb : ∀ others, framingF cfg.choices ⟨true, [], 0, fs⟩ = .ok (.chunked others) →
      ¬ TrailerFold cfg.choices ah ∧ ¬ TrailerOver cfg.limits cfg.choices ah) :
    ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorHasRequiredStatus e' = true := by
  rintro ⟨e', he', hr⟩
  rcases required_complete hS hc _ hpos _ conn he' hr with h | h | h | ⟨_, h⟩ | ⟨rl', fs', hd', h⟩
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h
  · rw [h3] at h; cases h
  · rw [hT] at h; cases h
  · rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨rfl, rfl⟩ := hd'
    rcases h with h | ⟨fe, h, hfx⟩ | ⟨others, h, h' | ⟨_, h'⟩⟩
    · rw [h4] at h; cases h
    · rw [hfe fe h] at hfx; cases hfx
    · exact (hb others h).1 h'
    · exact (hb others h).2 h'

/-- No mandatory error applies to a head that passed, when the body has none. -/
theorem noMandatory_passed (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hc : headOf cfg.choices true input = .complete start fls ah) (conn : ConnEnd)
    {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (hP : Passed cfg (headerTooLargeB cfg.limits cfg.choices input) start fls rl fs kind)
    (hb : ∀ others, kind = .chunked others →
      ¬ TrailerFold cfg.choices ah ∧ ¬ TrailerOver cfg.limits cfg.choices ah ∧
        ¬ ChunkedBroken cfg.choices false ah) :
    ¬ ∃ e, ErrAt cfg input conn e ∧ ErrorOptional e = false :=
  noMandatory_complete hS hc cfg.limits hpos cfg.understood conn hP.target hP.ws hP.fold hP.decode
    hP.host hP.framing hP.large hP.connect hP.http hb

/-! ## The errors of a head that decodes -/

theorem decodes_intro (hS : StrictServer cfg.choices)
    (hc : headOf cfg.choices true input = .complete start fls ah) {rl : RequestLine}
    {fs : List Field} (hd : decodeHead start fls = some (rl, fs)) :
    headDecodes cfg.choices input rl fs ah :=
  (headDecodes_complete hS hc rl fs ah).mpr ⟨rfl, hd⟩

/-- The three words of a request-line that parses. -/
theorem words_of_decode (hS : StrictServer cfg.choices) {rl : RequestLine} {fs : List Field}
    (hd : decodeHead start fls = some (rl, fs)) :
    RecvRequestWords cfg.choices start rl.method rl.target.render rl.version :=
  recvRequestLine_words cfg.choices start rl
    ((recvRequestLine_iff cfg.choices hS.cr hS.lenient _ _).mpr (decodeHead_some hd).1) hS.lenient

theorem start_ne_nil (hS : StrictServer cfg.choices) {m t : Bytes} {v : Version}
    (hw : RecvRequestWords cfg.choices start m t v) : start ≠ [] := by
  have h := (parseRequestWords_iff _ _ _ _).mp
    ((recvRequestWords_iff cfg.choices hS.cr hS.lenient _ _ _ _).mp hw)
  intro h0
  rw [h0] at h
  simp at h

theorem readBody_length_content {ch : Choices} {f : Bool} {conn : ConnEnd} {n : Nat}
    {s c : Bytes} {t : List Field} {r : Option Bytes} {tl : Nat}
    (h : ReadBody ch f conn (.length n) s c t r tl) : c.length = n := by
  generalize hk : BodyKind.length n = k at h
  cases h with
  | length hl => cases hk; exact hl
  | _ => cases hk

theorem userinfo_of {t : Target} (h : targetUserinfoB t = true) :
    ∃ u a ui, t = .absolute u ∧ u.isHttpOrHttps = true ∧ u.authority = some a ∧
      a.userinfo = some ui := by
  cases t with
  | absolute u =>
    simp only [targetUserinfoB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases ha : u.authority with
    | none => rw [ha] at h2; cases h2
    | some a =>
      rw [ha] at h2
      cases hu : a.userinfo with
      | none => simp [hu] at h2
      | some ui => exact ⟨u, a, ui, rfl, h1, ha, hu⟩
  | origin _ _ => simp [targetUserinfoB] at h
  | authority _ _ => simp [targetUserinfoB] at h
  | asterisk => simp [targetUserinfoB] at h

/-- Each optional error `judgeHead` answers applies. -/
theorem optional_intro (hS : StrictServer cfg.choices)
    (hc : headOf cfg.choices true input = .complete start fls ah) (conn : ConnEnd)
    {T : Bool} {rl : RequestLine} {fs : List Field} {kind : BodyKind} {e : RequestError}
    (hP : Passed cfg T start fls rl fs kind) (ho : OptionalErr cfg rl fs kind e) :
    ErrAt cfg input conn e := by
  have hdec := decodes_intro hS hc hP.decode
  have hfr : Framing cfg.choices ⟨true, [], 0, fs⟩ (.ok kind) :=
    (framingF_iff _ _ _).mpr hP.framing.symm
  cases e with
  | versionNotSupported => exact ⟨rl, fs, ah, hdec, ho⟩
  | methodTooLong =>
    have hw := words_of_decode hS hP.decode
    refine ⟨⟨[], start, fls, ah, _, _, _, ⟨by
      rw [List.append_nil]; exact headSplitAny_of_complete hS hc, start_ne_nil hS hw⟩, hw⟩, ?_⟩
    intro ext s' f' r' m t v hsp hw'
    obtain ⟨e1, _, _⟩ := headSplitAny_complete hS
      (headOf_complete_append cfg.choices true input ext start fls ah hc) hsp.1
    rw [e1] at hw'
    have a := (recvRequestWords_iff cfg.choices hS.cr hS.lenient _ _ _ _).mp hw
    have b := (recvRequestWords_iff cfg.choices hS.cr hS.lenient _ _ _ _).mp hw'
    rw [a] at b
    simp only [Option.some.injEq, Prod.mk.injEq] at b
    rw [← b.1]
    exact ho
  | userinfo =>
    obtain ⟨u, a, ui, h1, h2, h3, h4⟩ := userinfo_of ho
    exact ⟨rl, fs, ah, u, a, ui, hdec, h1, h2, h3, h4⟩
  | chunkedParams => exact ⟨rl, fs, ah, hdec, (chunkedHasParamsB_iff fs).mp ho⟩
  | compressionParams => exact ⟨rl, fs, ah, hdec, (compressionHasParamsB_iff fs).mp ho⟩
  | unknownCoding =>
    obtain ⟨tc, htc, hu⟩ := List.any_eq_true.mp ho
    exact ⟨rl, fs, ah, kind, hdec, hfr, tc, htc, by simpa using hu⟩
  | contentTooLarge =>
    obtain ⟨n, rfl, hn⟩ := ho
    refine ⟨rl, fs, ah, .length n, hdec, hfr, ?_, ?_⟩
    · have hl : ((ah ++ List.replicate n (0 : Byte)).take n).length = n := by
        rw [List.length_take, List.length_append, List.length_replicate]; omega
      have := ReadBody.length (ch := cfg.choices) (allowFold := cfg.choices.foldAllowed)
        (conn := .open) (rest := (ah ++ List.replicate n (0 : Byte)).drop n) hl
      rw [List.take_append_drop] at this
      exact ⟨_, _, _, _, _, this⟩
    · intro ext c t r tl hrb
      exact readBody_length_content hrb ▸ hn
  | _ => exact ho.elim

end Complete

/-! ## The rejected head, complete -/

/-- A complete head that `judgeHead` rejects, with no body octets read: every
status the error allows is an answer the spec allows. -/
theorem rejected_complete_ok {cfg : DecoderConfig} (hS : StrictServer cfg.choices)
    (hpos : 0 < cfg.limits.maxTarget) {input start : Bytes}
    {fls : List Bytes} (hc : headOf cfg.choices true input = .complete start fls [])
    {e : RequestError}
    (hj : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices input) start fls = .error e)
    (conn : ConnEnd) (s : Nat) (hs : ErrorStatusOk e s) :
    ServerOk cfg input conn (.reject s none) := by
  have J := judgeHead_judged cfg (headerTooLargeB cfg.limits cfg.choices input) start fls
  rw [hj] at J
  have hbody : ∀ others : List TransferCoding,
      ¬ TrailerFold cfg.choices [] ∧ ¬ TrailerOver cfg.limits cfg.choices [] ∧
        ¬ ChunkedBroken cfg.choices false [] :=
    fun _ => ⟨trailerFold_nil _, trailerTooLarge_nil _ _, notBroken_nil hS.cr⟩
  cases J with
  | target h =>
    exact reject_exact cfg input conn _ ((target_complete hS hc _ hpos _ conn).mpr h)
      (by simp [ErrorExactStatus]) hs
  | ws h =>
    exact reject_exact cfg input conn _ ((ws_complete hS hc _ _ conn).mpr h)
      (by simp [ErrorExactStatus]) hs
  | fold h =>
    exact reject_exact cfg input conn .obsFold ⟨hS.fold, Or.inl ((fold_complete hS hc).mpr h)⟩
      (by simp [ErrorExactStatus]) hs
  | noDecode _ h1 h2 h3 hd hcase =>
    rcases hcase with ⟨rfl, hT⟩ | ⟨hT, rfl, hp⟩ | ⟨hT, rfl, hp⟩
    · exact reject_required cfg input conn _ ((large_iff hS _ _ input conn).mpr hT) rfl
        (noExact_noDecode hS hpos hc conn h1 h2 h3 hd) hs
    · exact reject_plain cfg input conn .badRequestLine
        ((badRL_complete hS hc).mpr (by simpa using hp)) (Or.inl rfl)
        (noRequired_noDecode hS hpos hc conn h1 h2 h3 hd hT) hs
    · exact reject_plain cfg input conn _ (malformed_intro hS hc _ _ conn hd h2 h3 hp) (Or.inl rfl)
        (noRequired_noDecode hS hpos hc conn h1 h2 h3 hd hT) hs
  | host rl fs h1 h2 h3 hd h4 =>
    exact reject_exact cfg input conn .host ⟨rl, fs, [], decodes_intro hS hc hd, fun hh => by
      rw [(hostOkB_iff _ _).mpr hh] at h4; cases h4⟩ (by simp [ErrorExactStatus]) hs
  | framingExact rl fs fe h1 h2 h3 hd h4 hfr hfx =>
    refine reject_exact cfg input conn (.framing fe)
      ⟨rl, fs, [], decodes_intro hS hc hd, (framingF_iff _ _ _).mpr hfr.symm⟩ ?_ hs
    cases fe <;> first | (simp [framingExact] at hfx; done) | simp [ErrorExactStatus]
  | large rl fs h1 h2 h3 hd h4 hfe hT =>
    exact reject_required cfg input conn _ ((large_iff hS _ _ input conn).mpr hT) rfl
      (noExact_decode hS hpos hc conn h1 h2 h3 hd h4 hfe (fun _ _ => trailerFold_nil _)) hs
  | framingOther rl fs fe h1 h2 h3 hd h4 hfr hfx hT =>
    exact reject_plain cfg input conn (.framing fe)
      ⟨rl, fs, [], decodes_intro hS hc hd, (framingF_iff _ _ _).mpr hfr.symm⟩ (Or.inl rfl)
      (noRequired_decode hS hpos hc conn h1 h2 h3 hd h4
        (fun fe' h => by rw [hfr] at h; cases h; exact hfx) hT
        (fun o _ => ⟨(hbody o).1, (hbody o).2.1⟩)) hs
  | connect rl fs kind h p h1 h2 h3 hd h4 hfr hT ht hcp =>
    exact reject_plain cfg input conn .connectPort
      ⟨rl, fs, [], h, p, decodes_intro hS hc hd, ht, fun hv => by
        rw [(connectPortValidB_iff p).mpr hv] at hcp; cases hcp⟩ (Or.inl rfl)
      (noRequired_decode hS hpos hc conn h1 h2 h3 hd h4 (fun fe' h => by rw [hfr] at h; cases h) hT
        (fun o _ => ⟨(hbody o).1, (hbody o).2.1⟩)) hs
  | http rl fs kind a h1 h2 h3 hd h4 hfr hT ht hcp =>
    exact reject_plain cfg input conn .httpEmptyHost
      ⟨rl, fs, [], a, decodes_intro hS hc hd, ht, fun hv => by
        rw [(httpHostOkB_iff a).mpr hv] at hcp; cases hcp⟩ (Or.inl rfl)
      (noRequired_decode hS hpos hc conn h1 h2 h3 hd h4 (fun fe' h => by rw [hfr] at h; cases h) hT
        (fun o _ => ⟨(hbody o).1, (hbody o).2.1⟩)) hs
  | optional rl fs kind _ hP ho =>
    have hno := noMandatory_passed hS hpos hc conn hP (fun o _ => hbody o)
    exact reject_plain cfg input conn _ (optional_intro hS hc conn hP ho) (Or.inr hno)
      (fun ⟨e', he', hr⟩ => hno ⟨e', he', required_mandatory hr⟩) hs

/-! ## The reports -/

theorem rejected_reportOk {cfg : DecoderConfig} (hS : StrictServer cfg.choices)
    (input p : Bytes)
    (conn : ConnEnd) (e : RequestError) (hm : methodRead cfg.choices p = methodRead cfg.choices input)
    (h : ∀ s, ErrorStatusOk e s → ServerOk cfg input conn (.reject s none)) :
    RequestReportOk cfg input conn (rejected cfg p e) := by
  show MethodRead cfg.choices input (methodRead cfg.choices p) ∧ ([] : List Event) = [] ∧
    some After.close = some After.close ∧ _
  rw [hm]
  exact ⟨methodRead_ok cfg.choices hS.lf hS.cr hS.lenient input, rfl, rfl, h⟩

/-- The method read does not depend on what follows the request-line. -/
theorem methodRead_complete_eq {ch : Choices} {input input' start : Bytes} {fls fls' : List Bytes}
    {ah ah' : Bytes} (hc : headOf ch true input = .complete start fls ah)
    (hc' : headOf ch true input' = .complete start fls' ah') :
    methodRead ch input = methodRead ch input' := by
  obtain ⟨hst, _, hD⟩ := (scanHead_complete_iff _ _ _ _).mp hc
  obtain ⟨_, _, hD'⟩ := (scanHead_complete_iff _ _ _ _).mp hc'
  unfold methodRead
  rw [hD, hD', readLine_crlf _ hst, readLine_crlf _ hst]

/-- A complete head that `judgeHead` rejects: the report is right for the
head's own octets, and it is the report on them. -/
theorem rejected_complete_report {cfg : DecoderConfig} (hS : StrictServer cfg.choices)
    (hpos : 0 < cfg.limits.maxTarget) {p start : Bytes}
    {fls : List Bytes} {ah : Bytes} (hc : headOf cfg.choices true p = .complete start fls ah)
    {e : RequestError}
    (hj : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices p) start fls = .error e) :
    requestOpen cfg p = rejected cfg p e ∧
    ∃ seen, seen <+: p ∧ requestOpen cfg seen = requestOpen cfg p ∧
      ∀ conn, RequestReportOk cfg seen conn (requestOpen cfg p) := by
  have hp : requestOpen cfg p = rejected cfg p e := by
    rw [requestOpen_complete cfg p start fls ah hc, hj]
  refine ⟨hp, ?_⟩
  obtain ⟨H, rfl, hH⟩ := headOf_complete_length cfg.choices true p start fls ah hc
  have hT := headerTooLargeB_complete_append cfg.limits cfg.choices H ah start fls [] hH
  rw [hT] at hj
  have hm := methodRead_complete_eq hc hH
  have hH' : requestOpen cfg H = rejected cfg H e := by
    rw [requestOpen_complete cfg H start fls [] hH, hj]
  refine ⟨H, List.prefix_append _ _, ?_, fun conn => ?_⟩
  · rw [hp, hH']; simp only [rejected, hm]
  · rw [hp]
    exact rejected_reportOk hS H _ conn e hm (rejected_complete_ok hS hpos hH hj conn)

/-! ## The rejected head, unfinished -/

theorem rejected_inj {cfg : DecoderConfig} {p : Bytes} {a b : RequestError}
    (h : rejected cfg p a = rejected cfg p b) : a = b := by
  simp only [rejected, Report.mk.injEq, List.cons.injEq, Event.rejectedHead.injEq, and_true] at h
  exact h

theorem noRequired_unfinished {cfg : DecoderConfig} {input : Bytes}
    (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hu : ∀ s f a, headOf cfg.choices true input ≠ .complete s f a) (conn : ConnEnd)
    (ht : targetTooLongB cfg.limits cfg.choices input = false)
    (hw : wsBeforeColonB cfg.choices input = false)
    (hT : headerTooLargeB cfg.limits cfg.choices input = false) :
    ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorHasRequiredStatus e' = true := by
  rintro ⟨e', he', hr⟩
  rcases required_unfinished hS hu _ hpos _ conn he' hr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · rw [ht] at h; cases h
  · rw [hw] at h; cases h
  · rw [hT] at h; cases h

theorem noExact_unfinished {cfg : DecoderConfig} {input : Bytes}
    (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hu : ∀ s f a, headOf cfg.choices true input ≠ .complete s f a) (conn : ConnEnd)
    (ht : targetTooLongB cfg.limits cfg.choices input = false)
    (hw : wsBeforeColonB cfg.choices input = false) :
    ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorExactStatus e' ≠ none := by
  rintro ⟨e', he', hx⟩
  rcases required_unfinished hS hu _ hpos _ conn he' (exact_required hx) with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
  · rw [ht] at h; cases h
  · rw [hw] at h; cases h
  · exact hx rfl

/-- An unfinished head that `requestOpen` rejects: every status the error
allows is an answer the spec allows. -/
theorem rejected_unfinished_ok {cfg : DecoderConfig} (hS : StrictServer cfg.choices)
    (hpos : 0 < cfg.limits.maxTarget) {input : Bytes}
    (hu : ∀ s f a, headOf cfg.choices true input ≠ .complete s f a) {e : RequestError}
    (hr : requestOpen cfg input = rejected cfg input e) (conn : ConnEnd) (s : Nat)
    (hs : ErrorStatusOk e s) : ServerOk cfg input conn (.reject s none) := by
  rw [requestOpen_unfinished cfg input hu] at hr
  cases ht : targetTooLongB cfg.limits cfg.choices input with
  | true =>
    simp only [ht, ↓reduceIte] at hr
    cases rejected_inj hr
    exact reject_exact cfg input conn _ (targetTooLongB_sound _ _ hS _ input conn ht)
      (by simp [ErrorExactStatus]) hs
  | false =>
  cases hT : headerTooLargeB cfg.limits cfg.choices input with
  | true =>
    cases hw : wsBeforeColonB cfg.choices input with
    | true =>
      simp only [ht, hT, hw, Bool.false_eq_true, ↓reduceIte] at hr
      cases rejected_inj hr
      exact reject_exact cfg input conn _ ((wsBeforeColonB_iff _ _ hS _ input conn).mp hw)
        (by simp [ErrorExactStatus]) hs
    | false =>
      simp only [ht, hT, hw, Bool.false_eq_true, ↓reduceIte] at hr
      cases rejected_inj hr
      exact reject_required cfg input conn _ ((large_iff hS _ _ input conn).mpr hT) rfl
        (noExact_unfinished hS hpos hu conn ht hw) hs
  | false =>
    simp only [ht, hT, Bool.false_eq_true, ↓reduceIte] at hr
    cases hsc : headOf cfg.choices true input with
    | inStart tail =>
      rw [hsc] at hr
      simp only [startReport] at hr
      have hw : wsBeforeColonB cfg.choices input = false := by
        unfold wsBeforeColonB; rw [hsc]
      have hnr := noRequired_unfinished hS hpos hu conn ht hw hT
      cases hm : methodLongPartialB cfg.limits.maxMethod tail with
      | true =>
        simp only [hm, ↓reduceIte] at hr
        cases rejected_inj hr
        exact reject_any cfg input conn .methodTooLong
          (fun hno => methodLongPartialB_ok _ _ hS _ input tail conn hsc hm hno) hnr hs hs
      | false =>
        cases h2w : secondWordLongB cfg.limits.maxTarget tail with
        | true =>
          simp only [hm, h2w, Bool.false_eq_true, ↓reduceIte] at hr
          cases rejected_inj hr
          exact reject_plain cfg input conn .badRequestLine
            (secondWordLongB_ok _ _ hS input tail hsc ht h2w) (Or.inl rfl) hnr hs
        | false =>
        cases ho : startLineOverB tail with
        | true =>
          simp only [hm, h2w, ho, Bool.false_eq_true, ↓reduceIte] at hr
          cases rejected_inj hr
          exact reject_plain cfg input conn .badRequestLine
            (startLineOverB_ok _ hS input tail hsc ho) (Or.inl rfl) hnr hs
        | false =>
          simp only [hm, h2w, ho, Bool.false_eq_true, ↓reduceIte] at hr
          simp [rejected] at hr
    | complete a b c => exact absurd hsc (hu a b c)
    | inFields _ _ _ => rw [hsc] at hr; simp [rejected] at hr
    | bareLF =>
      rw [hsc] at hr
      cases rejected_inj hr
      have hw : wsBeforeColonB cfg.choices input = false := by
        unfold wsBeforeColonB; rw [hsc]
      have hnc : ¬ ∃ ext, headComplete cfg.choices (input ++ ext) := fun ⟨ext, s, f, r, h⟩ =>
        (headOf_completable_iff cfg.choices hS.lf true input).mp ⟨ext, s, f, r, h⟩ hsc
      have he : ErrAt cfg input conn .malformed := by
        refine ⟨?_, fun h => hnc h.1, fun h => hnc h.2.1, fun h => hnc h.1⟩
        rintro ⟨ext, rl, fs, ah, s, f, hsp, _⟩
        exact hnc ⟨ext, s, f, ah, hsp.1⟩
      exact reject_plain cfg input conn .malformed he (Or.inl rfl)
        (noRequired_unfinished hS hpos hu conn ht hw hT) hs

/-- An unfinished head that `requestOpen` rejects: the report is right. -/
theorem rejected_unfinished_report {cfg : DecoderConfig} (hS : StrictServer cfg.choices)
    (hpos : 0 < cfg.limits.maxTarget) {p : Bytes}
    (hu : ∀ s f a, headOf cfg.choices true p ≠ .complete s f a) {e : RequestError}
    (hr : requestOpen cfg p = rejected cfg p e) (conn : ConnEnd) :
    RequestReportOk cfg p conn (requestOpen cfg p) := by
  rw [hr]
  exact rejected_reportOk hS p p conn e rfl (rejected_unfinished_ok hS hpos hu hr conn)

end ServerOkFacts

end Http1Spec.Ref
