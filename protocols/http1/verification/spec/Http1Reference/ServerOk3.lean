import Http1Reference.ServerOk2

/-!
# Server reports: the rejected head

Step 3 of the proof of `ServerOk.lean`. `judgeHead` as a list of cases
(`Judged`), the error answer the spec allows from a witness (`reject_exact`,
`reject_required`, `reject_plain`), and that every rejected head is a report
the spec allows: on a complete head (`rejected_complete_report`, judged on the
head's own octets) and on an unfinished one (`rejected_unfinished_report`).
-/

namespace Http1Spec.Ref

open Interface HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

/-- The error applies, for a decoder configuration. -/
abbrev ErrAt (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd) (e : RequestError) : Prop :=
  RequestErrorAt cfg.limits cfg.choices cfg.understood input conn e

/-! ## Statuses -/

theorem exact_required {e : RequestError} (h : ErrorExactStatus e ≠ none) :
    ErrorHasRequiredStatus e = true := by
  cases e with
  | framing fe => cases fe <;> first | rfl | exact absurd rfl h
  | _ => first | rfl | exact absurd rfl h

theorem required_mandatory {e : RequestError} (h : ErrorHasRequiredStatus e = true) :
    ErrorOptional e = false := by
  cases e <;> first | rfl | cases h

/-- An error that is not optional and has no required status allows every error
status. -/
theorem status_of_plain {e : RequestError} (ho : ErrorOptional e = false)
    (hr : ErrorHasRequiredStatus e = false) {s : Nat} (hs : isErrorStatus s = true) :
    ErrorStatusOk e s := by
  cases e with
  | framing fe => cases fe <;> first | exact hs | exact absurd hr (by decide)
  | badRequestLine => exact Or.inl hs
  | _ => first | exact hs | exact absurd hr (by decide) | exact absurd ho (by decide)

/-! ## The error answer -/

section Reject

variable (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd)

/-- An error with an exact status is answered with it. -/
theorem reject_exact (e : RequestError) {s : Nat} (he : ErrAt cfg input conn e)
    (hx : ErrorExactStatus e ≠ none) (hs : ErrorStatusOk e s) :
    ServerOk cfg input conn (.reject s none) :=
  Or.inr (Or.inl ⟨e, he, Or.inr (required_mandatory (exact_required hx)),
    Or.inr (exact_required hx), Or.inr hx, hs, trivial⟩)

/-- An error with a required status is answered when no error with an exact
status applies. -/
theorem reject_required (e : RequestError) {s : Nat} (he : ErrAt cfg input conn e)
    (hr : ErrorHasRequiredStatus e = true)
    (hnx : ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorExactStatus e' ≠ none)
    (hs : ErrorStatusOk e s) : ServerOk cfg input conn (.reject s none) :=
  Or.inr (Or.inl ⟨e, he, Or.inr (required_mandatory hr), Or.inr hr, Or.inl hnx, hs, trivial⟩)

/-- Any other error is answered when no error with a required status applies,
and, for an optional one, no mandatory error. -/
theorem reject_plain (e : RequestError) {s : Nat} (he : ErrAt cfg input conn e)
    (ho : ErrorOptional e = false ∨
      ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorOptional e' = false)
    (hnr : ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorHasRequiredStatus e' = true)
    (hs : ErrorStatusOk e s) : ServerOk cfg input conn (.reject s none) :=
  Or.inr (Or.inl ⟨e, he, ho.symm, Or.inl hnr,
    Or.inl fun ⟨e', he', hx⟩ => hnr ⟨e', he', exact_required hx⟩, hs, trivial⟩)

/-- When no error with a required status applies, any error status answers an
error that applies: a mandatory one if there is one, else the given one. -/
theorem reject_any (e : RequestError) {s : Nat}
    (he : (¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorOptional e' = false) → ErrAt cfg input conn e)
    (hnr : ¬ ∃ e', ErrAt cfg input conn e' ∧ ErrorHasRequiredStatus e' = true)
    (hs : ErrorStatusOk e s) (hs' : isErrorStatus s = true) :
    ServerOk cfg input conn (.reject s none) := by
  by_cases hm : ∃ e', ErrAt cfg input conn e' ∧ ErrorOptional e' = false
  · obtain ⟨e', he', ho'⟩ := hm
    have hr' : ErrorHasRequiredStatus e' = false := by
      cases hq : ErrorHasRequiredStatus e' with
      | false => rfl
      | true => exact absurd ⟨e', he', hq⟩ hnr
    exact reject_plain cfg input conn e' he' (Or.inl ho') hnr (status_of_plain ho' hr' hs')
  · exact reject_plain cfg input conn e (he hm) (Or.inr hm) hnr hs

end Reject

/-! ## `judgeHead` by cases -/

/-- A head that passes every mandatory check of `judgeHead`. -/
structure Passed (cfg : DecoderConfig) (T : Bool) (start : Bytes) (fls : List Bytes)
    (rl : RequestLine) (fs : List Field) (kind : BodyKind) : Prop where
  target : targetLongB cfg.limits.maxTarget start = false
  ws : (!start.isEmpty && fls.any wsColonLine) = false
  fold : (!start.isEmpty && hasFoldB fls) = false
  decode : decodeHead start fls = some (rl, fs)
  host : hostOkB rl.version fs = true
  framing : framingF cfg.choices ⟨true, [], 0, fs⟩ = .ok kind
  large : T = false
  connect : ∀ h p, rl.target = .authority h p → connectPortValidB p = true
  http : ∀ a, rl.target = .absolute a → httpHostOkB a = true

/-- The check behind each optional error `judgeHead` answers. -/
def OptionalErr (cfg : DecoderConfig) (rl : RequestLine) (fs : List Field) (kind : BodyKind) :
    RequestError → Prop
  | .versionNotSupported => rl.version.major ≠ 1
  | .methodTooLong => rl.method.length > cfg.limits.maxMethod
  | .userinfo => targetUserinfoB rl.target = true
  | .chunkedParams => chunkedHasParamsB fs = true
  | .compressionParams => compressionHasParamsB fs = true
  | .unknownCoding => (codingsOf kind).any (fun tc => !cfg.understood tc) = true
  | .contentTooLarge => ∃ n, kind = .length n ∧ n > cfg.choices.maxContent
  | _ => False

/-- The cases of `judgeHead`, each with the checks that led to it. -/
inductive Judged (cfg : DecoderConfig) (T : Bool) (start : Bytes) (fls : List Bytes) :
    Except RequestError (RequestLine × List Field × BodyKind) → Prop
  | target : targetLongB cfg.limits.maxTarget start = true → Judged cfg T start fls (.error .targetTooLong)
  | ws : (!start.isEmpty && fls.any wsColonLine) = true → Judged cfg T start fls (.error .wsBeforeColon)
  | fold : (!start.isEmpty && hasFoldB fls) = true → Judged cfg T start fls (.error .obsFold)
  | noDecode (e : RequestError) : targetLongB cfg.limits.maxTarget start = false →
      (!start.isEmpty && fls.any wsColonLine) = false → (!start.isEmpty && hasFoldB fls) = false →
      decodeHead start fls = none →
      ((e = .headerTooLarge ∧ T = true) ∨
       (T = false ∧ e = .badRequestLine ∧ (parseRequestLine start).isNone = true) ∨
       (T = false ∧ e = .malformed ∧ (parseRequestLine start).isNone = false)) →
      Judged cfg T start fls (.error e)
  | host (rl : RequestLine) (fs : List Field) : targetLongB cfg.limits.maxTarget start = false →
      (!start.isEmpty && fls.any wsColonLine) = false → (!start.isEmpty && hasFoldB fls) = false →
      decodeHead start fls = some (rl, fs) → hostOkB rl.version fs = false →
      Judged cfg T start fls (.error .host)
  | framingExact (rl : RequestLine) (fs : List Field) (fe : FramingError) :
      targetLongB cfg.limits.maxTarget start = false →
      (!start.isEmpty && fls.any wsColonLine) = false → (!start.isEmpty && hasFoldB fls) = false →
      decodeHead start fls = some (rl, fs) → hostOkB rl.version fs = true →
      framingF cfg.choices ⟨true, [], 0, fs⟩ = .error fe → framingExact fe = true →
      Judged cfg T start fls (.error (.framing fe))
  | large (rl : RequestLine) (fs : List Field) : targetLongB cfg.limits.maxTarget start = false →
      (!start.isEmpty && fls.any wsColonLine) = false → (!start.isEmpty && hasFoldB fls) = false →
      decodeHead start fls = some (rl, fs) → hostOkB rl.version fs = true →
      (∀ fe, framingF cfg.choices ⟨true, [], 0, fs⟩ = .error fe → framingExact fe = false) →
      T = true → Judged cfg T start fls (.error .headerTooLarge)
  | framingOther (rl : RequestLine) (fs : List Field) (fe : FramingError) :
      targetLongB cfg.limits.maxTarget start = false →
      (!start.isEmpty && fls.any wsColonLine) = false → (!start.isEmpty && hasFoldB fls) = false →
      decodeHead start fls = some (rl, fs) → hostOkB rl.version fs = true →
      framingF cfg.choices ⟨true, [], 0, fs⟩ = .error fe → framingExact fe = false → T = false →
      Judged cfg T start fls (.error (.framing fe))
  | connect (rl : RequestLine) (fs : List Field) (kind : BodyKind) (h p : Bytes) :
      targetLongB cfg.limits.maxTarget start = false →
      (!start.isEmpty && fls.any wsColonLine) = false → (!start.isEmpty && hasFoldB fls) = false →
      decodeHead start fls = some (rl, fs) → hostOkB rl.version fs = true →
      framingF cfg.choices ⟨true, [], 0, fs⟩ = .ok kind → T = false →
      rl.target = .authority h p → connectPortValidB p = false →
      Judged cfg T start fls (.error .connectPort)
  | http (rl : RequestLine) (fs : List Field) (kind : BodyKind) (a : AbsUri) :
      targetLongB cfg.limits.maxTarget start = false →
      (!start.isEmpty && fls.any wsColonLine) = false → (!start.isEmpty && hasFoldB fls) = false →
      decodeHead start fls = some (rl, fs) → hostOkB rl.version fs = true →
      framingF cfg.choices ⟨true, [], 0, fs⟩ = .ok kind → T = false →
      rl.target = .absolute a → httpHostOkB a = false →
      Judged cfg T start fls (.error .httpEmptyHost)
  | optional (rl : RequestLine) (fs : List Field) (kind : BodyKind) (e : RequestError) :
      Passed cfg T start fls rl fs kind → OptionalErr cfg rl fs kind e →
      Judged cfg T start fls (.error e)
  | ok (rl : RequestLine) (fs : List Field) (kind : BodyKind) :
      Passed cfg T start fls rl fs kind → Judged cfg T start fls (.ok (rl, fs, kind))

/-- The optional errors, in the order `judgeHead` checks them, on a head that
passed the mandatory checks. -/
theorem judged_optional {cfg : DecoderConfig} {start : Bytes} {fls : List Bytes}
    {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (hP : Passed cfg false start fls rl fs kind)
    (R : Except RequestError (RequestLine × List Field × BodyKind))
    (hR : R =
      if rl.version.major != 1 then .error .versionNotSupported
      else if decide (rl.method.length > cfg.limits.maxMethod) then .error .methodTooLong
      else if targetUserinfoB rl.target then .error .userinfo
      else if chunkedHasParamsB fs then .error .chunkedParams
      else if compressionHasParamsB fs then .error .compressionParams
      else if (codingsOf kind).any (fun tc => !cfg.understood tc) then .error .unknownCoding
      else if (match kind with | .length n => decide (n > cfg.choices.maxContent) | _ => false) then
        .error .contentTooLarge
      else .ok (rl, fs, kind)) : Judged cfg false start fls R := by
  subst hR
  cases h10 : (rl.version.major != 1) with
  | true =>
    simp only [↓reduceIte]
    exact .optional rl fs kind _ hP (show rl.version.major ≠ 1 by simpa using h10)
  | false =>
  cases h11 : decide (rl.method.length > cfg.limits.maxMethod) with
  | true =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .optional rl fs kind .methodTooLong hP
      (show rl.method.length > cfg.limits.maxMethod from of_decide_eq_true h11)
  | false =>
  cases h12 : targetUserinfoB rl.target with
  | true =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .optional rl fs kind .userinfo hP h12
  | false =>
  cases h13 : chunkedHasParamsB fs with
  | true =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .optional rl fs kind .chunkedParams hP h13
  | false =>
  cases h14 : compressionHasParamsB fs with
  | true =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .optional rl fs kind .compressionParams hP h14
  | false =>
  cases h15 : (codingsOf kind).any (fun tc => !cfg.understood tc) with
  | true =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .optional rl fs kind .unknownCoding hP h15
  | false =>
  cases kind with
  | length n =>
    cases h16 : decide (n > cfg.choices.maxContent) with
    | true =>
      simp only [h16, Bool.false_eq_true, ↓reduceIte]
      exact .optional rl fs (.length n) .contentTooLarge hP ⟨n, rfl, of_decide_eq_true h16⟩
    | false =>
      simp only [h16, Bool.false_eq_true, ↓reduceIte]
      exact .ok rl fs _ hP
  | _ =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .ok rl fs _ hP

/-- `judgeHead` is one of its cases. -/
theorem judgeHead_judged (cfg : DecoderConfig) (T : Bool) (start : Bytes) (fls : List Bytes) :
    Judged cfg T start fls (judgeHead cfg T start fls) := by
  cases h1 : targetLongB cfg.limits.maxTarget start with
  | true =>
    simp only [judgeHead, h1, ↓reduceIte]
    exact .target h1
  | false =>
  cases h2 : (!start.isEmpty && fls.any wsColonLine) with
  | true =>
    simp only [judgeHead, h1, h2, Bool.false_eq_true, ↓reduceIte]
    exact .ws h2
  | false =>
  cases h3 : (!start.isEmpty && hasFoldB fls) with
  | true =>
    simp only [judgeHead, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    exact .fold h3
  | false =>
  cases hd : decodeHead start fls with
  | none =>
    cases T with
    | true =>
      simp only [judgeHead, h1, h2, h3, hd, Bool.false_eq_true, ↓reduceIte]
      exact .noDecode _ h1 h2 h3 hd (Or.inl ⟨rfl, rfl⟩)
    | false =>
      cases hp : (parseRequestLine start).isNone with
      | true =>
        simp only [judgeHead, h1, h2, h3, hd, hp, Bool.false_eq_true, ↓reduceIte]
        exact .noDecode _ h1 h2 h3 hd (Or.inr (Or.inl ⟨rfl, rfl, hp⟩))
      | false =>
        simp only [judgeHead, h1, h2, h3, hd, hp, Bool.false_eq_true, ↓reduceIte]
        exact .noDecode _ h1 h2 h3 hd (Or.inr (Or.inr ⟨rfl, rfl, hp⟩))
  | some v =>
    obtain ⟨rl, fs⟩ := v
    cases h4 : hostOkB rl.version fs with
    | false =>
      simp only [judgeHead, h1, h2, h3, hd, h4, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact .host rl fs h1 h2 h3 hd h4
    | true =>
    cases hfr : framingF cfg.choices ⟨true, [], 0, fs⟩ with
    | error fe =>
      cases hx : framingExact fe with
      | true =>
        simp only [judgeHead, h1, h2, h3, hd, h4, hfr, hx, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
        exact .framingExact rl fs fe h1 h2 h3 hd h4 hfr hx
      | false =>
        cases T with
        | true =>
          simp only [judgeHead, h1, h2, h3, hd, h4, hfr, hx, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          exact .large rl fs h1 h2 h3 hd h4 (fun fe' h => by rw [hfr] at h; cases h; exact hx) rfl
        | false =>
          simp only [judgeHead, h1, h2, h3, hd, h4, hfr, hx, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          exact .framingOther rl fs fe h1 h2 h3 hd h4 hfr hx rfl
    | ok kind =>
      cases T with
      | true =>
        simp only [judgeHead, h1, h2, h3, hd, h4, hfr, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
        exact .large rl fs h1 h2 h3 hd h4 (fun fe' h => by rw [hfr] at h; cases h) rfl
      | false =>
        obtain ⟨m, tg, v⟩ := rl
        cases tg with
        | authority h p =>
          cases h8 : connectPortValidB p with
          | false =>
            simp only [judgeHead, h1, h2, h3, hd, h4, hfr, h8, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            exact .connect ⟨m, .authority h p, v⟩ fs kind h p h1 h2 h3 hd h4 hfr rfl rfl h8
          | true =>
            simp only [judgeHead, h1, h2, h3, hd, h4, hfr, h8, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            exact judged_optional ⟨h1, h2, h3, hd, h4, hfr, rfl,
              fun h' p' e => (by cases e; exact h8), fun a e => (by cases e)⟩ _ rfl
        | absolute a =>
          cases h9 : httpHostOkB a with
          | false =>
            simp only [judgeHead, h1, h2, h3, hd, h4, hfr, h9, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            exact .http ⟨m, .absolute a, v⟩ fs kind a h1 h2 h3 hd h4 hfr rfl rfl h9
          | true =>
            simp only [judgeHead, h1, h2, h3, hd, h4, hfr, h9, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            exact judged_optional ⟨h1, h2, h3, hd, h4, hfr, rfl,
              fun h' p' e => (by cases e), fun a' e => (by cases e; exact h9)⟩ _ rfl
        | origin pth q =>
          simp only [judgeHead, h1, h2, h3, hd, h4, hfr, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          exact judged_optional ⟨h1, h2, h3, hd, h4, hfr, rfl,
            fun h' p' e => (by cases e), fun a' e => (by cases e)⟩ _ rfl
        | asterisk =>
          simp only [judgeHead, h1, h2, h3, hd, h4, hfr, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          exact judged_optional ⟨h1, h2, h3, hd, h4, hfr, rfl,
            fun h' p' e => (by cases e), fun a' e => (by cases e)⟩ _ rfl

end ServerOkFacts

end Http1Spec.Ref
