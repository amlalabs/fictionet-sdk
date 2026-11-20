import Http1Reference.ServerOk4b

/-!
# Server reports: the unfinished head, and the end of the stream

Step 5 of the proof of `ServerOk.lean`. Waiting on an unfinished head is
allowed (`wait_unfinished`), and so is each report `requestEnd` makes when the
stream ends: on an unfinished head (`end_unfinished`) and in a body that has
not ended (`end_delivered`).
-/

namespace Http1Spec.Ref

open Interface HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

section Unfinished

variable {cfg : DecoderConfig} {p : Bytes}

/-- A report that waits on an unfinished head passed neither limit. -/
theorem wait_limits (hu : ∀ s f a, headOf cfg.choices true p ≠ .complete s f a)
    (hw : requestOpen cfg p = ⟨[], none⟩) :
    targetTooLongB cfg.limits cfg.choices p = false ∧
      headerTooLargeB cfg.limits cfg.choices p = false := by
  rw [requestOpen_unfinished cfg p hu] at hw
  cases ht : targetTooLongB cfg.limits cfg.choices p with
  | true => simp [ht, rejected] at hw
  | false =>
    cases hT : headerTooLargeB cfg.limits cfg.choices p with
    | true => cases hws : wsBeforeColonB cfg.choices p <;> simp [ht, hT, hws, rejected] at hw
    | false => exact ⟨rfl, rfl⟩

/-- An unfinished head is not a request, and is not yet too large to wait on. -/
theorem undecided_unfinished (hS : StrictServer cfg.choices)
    (hu : ∀ s f a, headOf cfg.choices true p ≠ .complete s f a)
    (hT : headerTooLargeB cfg.limits cfg.choices p = false) (conn : ConnEnd) :
    (¬ ∃ req rest mc, RecvRequest cfg.limits cfg.choices p conn req rest mc) ∧
      headPending cfg.limits cfg.choices p := by
  have hnc := not_headComplete_unfinished hS hu
  refine ⟨?_, hnc, ?_⟩
  · rintro ⟨req, rest, mc, start, fls, ah, rl, kind, tlen, hsp, _⟩
    exact hnc ⟨start, fls, ah, hsp.1⟩
  · intro hl
    rw [(headerTooLargeB_iff cfg.limits cfg.choices hS.lf hS.cr hS.ws hS.fold hS.nul hS.ctl p).mpr
      hl] at hT
    cases hT

/-- Waiting on an unfinished head within the limits is allowed. -/
theorem wait_unfinished (hS : StrictServer cfg.choices)
    (hu : ∀ s f a, headOf cfg.choices true p ≠ .complete s f a)
    (hw : requestOpen cfg p = ⟨[], none⟩) : RequestReportOk cfg p .open ⟨[], none⟩ := by
  obtain ⟨hnr, hpend⟩ := undecided_unfinished hS hu (wait_limits hu hw).2 .open
  have hnow : ¬ ((Progress.fresh = Progress.fresh) ∧ expectsContinue cfg.choices p) := by
    rintro ⟨_, rl, fs, ah, kind, ⟨start, fls, norms, kept, logical, hsp, _⟩, _⟩
    exact not_headComplete_unfinished hS hu ⟨start, fls, ah, hsp.1⟩
  exact Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨rfl, ⟨hnr, Or.inr (Or.inr hpend)⟩, hnow, rfl⟩)))))⟩

/-- The stream ends on an unfinished head the decoder was waiting on. -/
theorem end_unfinished (hS : StrictServer cfg.choices) (hpos : 0 < cfg.limits.maxTarget)
    (hu : ∀ s f a, headOf cfg.choices true p ≠ .complete s f a)
    (hw : requestOpen cfg p = ⟨[], none⟩) (conn : ConnEnd) (hcn : conn ≠ .open) :
    RequestReportOk cfg p conn (requestEnd cfg p) := by
  obtain ⟨ht, hT⟩ := wait_limits hu hw
  cases hws : wsBeforeColonB cfg.choices p with
  | true =>
    have he : requestEnd cfg p = rejected cfg p .wsBeforeColon := by
      simp only [requestEnd, hw, ht, hws, Bool.false_eq_true, ↓reduceIte, rejected]
    rw [he]
    exact rejected_reportOk hS p p conn _ rfl (fun s hs =>
      reject_exact cfg p conn _ ((wsBeforeColonB_iff _ _ hS _ p conn).mp hws)
        (by simp [ErrorExactStatus]) hs)
  | false =>
    have he : requestEnd cfg p = ⟨[], some .close⟩ := by
      simp only [requestEnd, hw, ht, hws, Bool.false_eq_true, ↓reduceIte]
    rw [he]
    refine Or.inr ⟨hcn, rfl, fun _ s hs => ?_⟩
    have hnr := noRequired_unfinished hS hpos hu conn ht hws hT
    by_cases hm : ∃ e', ErrAt cfg p conn e' ∧ ErrorOptional e' = false
    · obtain ⟨e', he', ho'⟩ := hm
      have hr' : ErrorHasRequiredStatus e' = false := by
        cases hq : ErrorHasRequiredStatus e' with
        | false => rfl
        | true => exact absurd ⟨e', he', hq⟩ hnr
      exact reject_plain cfg p conn e' he' (Or.inl ho') hnr (status_of_plain ho' hr' hs)
    · obtain ⟨hnreq, hpend⟩ := undecided_unfinished hS hu hT conn
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hcn, ⟨hnreq, Or.inr (Or.inr hpend)⟩, hm, s, hs, rfl⟩))))

end Unfinished

/-- The stream ends in a body that has not ended. -/
theorem end_delivered {cfg : DecoderConfig} (hS : StrictServer cfg.choices)
    (hpos : 0 < cfg.limits.maxTarget) {p start : Bytes} {fls : List Bytes} {ah : Bytes}
    {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (hc : headOf cfg.choices true p = .complete start fls ah)
    (hj : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices p) start fls = .ok (rl, fs, kind))
    (hw : (requestOpen cfg p).stop = none) (conn : ConnEnd) (hcn : conn ≠ .open) :
    RequestReportOk cfg p conn (requestEnd cfg p) := by
  have hP := passed_of_ok hj
  have hro := requestOpen_ok_eq hc hj
  rw [hro] at hw
  obtain ⟨c, hev, hpre, hno, _⟩ := waiting_body hS hc hP _ hw
  have he : requestEnd cfg p =
      ⟨.requestHead (deliverRequest rl fs kind) kind :: contentEvents c, some .close⟩ := by
    simp only [requestEnd, hro, hev]
  rw [he]
  refine reportOk_head (requestHeadOk_passed hS hpos hc hP conn) rfl
    (Or.inr (Or.inr (Or.inr ⟨c, contentEvents_ok c, hpre, hcn, rfl, ?_⟩)))
  rintro ⟨rl', fs', ah', kind', hf', hfr', c', t, r, tl, hrb⟩
  obtain ⟨rfl, rfl, rfl⟩ := headFrames_inj hS hc hP.decode hf'
  have hk := (framingF_iff _ _ _).mp hfr'
  rw [hP.framing] at hk
  cases hk
  exact hno _ conn ⟨c', t, r, tl, hrb⟩

end ServerOkFacts

end Http1Spec.Ref
