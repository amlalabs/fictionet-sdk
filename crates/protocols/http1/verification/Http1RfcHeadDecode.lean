import Http1DecoderHeadRun
import Http1Decode

import Http1Decode.DecodeFacts
/-! # The head a strict server accepts, as `Http1Decode` reads it

`acceptedHead` of `rfc/http1/Http1Decode.lean` is the head a strict server
accepts at the front of the octets (the reference the whole decoder is read
against). It is the head `ServerAccepts` describes (`acceptedHead_iff`), so
the decoder theorems stated with `ServerAccepts` read in its terms too. -/

open Http1Spec Http1Spec.Ref Http1Spec.Ref.ServerOkFacts Http1Spec.Ref.HeadFacts
open Http1Spec.Ref.ServerFacts

set_option autoImplicit false

namespace Http1Rfc

/-- With no chunked coding with parameters, the codings left on a request's
content are chunked exactly when they are chunked without parameters. -/
theorem codings_chunkedOnly (ch : Choices) (fs : List Field) (kind : BodyKind)
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind) (hp : chunkedHasParamsB fs = false) :
    (codingsOf kind).all chunkedOnly = (codingsOf kind).all isChunked := by
  unfold framingF at hf
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hf
  unfold chunkedHasParamsB transferCodingsOf at hp
  cases hc : combinedValue fs (str "Transfer-Encoding") with
  | none =>
    rw [hc] at hf
    simp only at hf
    split at hf <;> simp only [Except.ok.injEq, reduceCtorEq] at hf <;> subst hf <;> rfl
  | some tv =>
    rw [hc] at hf hp
    simp only at hf hp
    split at hf
    · cases hf
    · split at hf
      · simp at hf
      · rename_i tcs htcs
        rw [htcs] at hp
        simp only at hp
        split at hf
        · simp only [Except.ok.injEq] at hf
          subst hf
          simp only [codingsOf]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          constructor
          · intro h x hx
            have := h x hx
            unfold chunkedOnly at this
            simp only [Bool.and_eq_true] at this
            exact this.1
          · intro h x hx
            unfold chunkedOnly
            have hx' : x ∈ tcs := List.dropLast_subset _ hx
            have := List.any_eq_false.mp hp x hx'
            have hc := h x hx
            simp only [hc, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at this ⊢
            simpa using this
        · cases hf

theorem acceptedHead_iff {lim : Limits} {ch : Choices} (hS : StrictServer ch) (w : Bytes)
    (rl : RequestLine) (fs : List Field) (kind : BodyKind) (ah : Bytes) :
    acceptedHead lim ch w = some (rl, fs, kind, ah) ↔
      ∃ start fls, ServerAccepts lim ch w start fls ah rl fs kind := by
  constructor
  · intro h
    obtain ⟨start, fls, hc, hd, hf, hM, hO⟩ := DecodeFacts.acceptedHead_some h
    refine ⟨start, fls, (headVerdict_accepts_iff hS hc rl fs kind).mp ?_⟩
    unfold headMandatoryB at hM
    unfold headOptionalB at hO
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      decide_eq_false_iff_not, Nat.not_lt] at hM hO
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hM
    obtain ⟨⟨⟨⟨⟨⟨h7, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := hO
    rw [headVerdict_ok_iff]
    refine ⟨h1, h2, h3, hd, h4, hf, h5, ?_, ?_, h8, h7, h9, h10, h11, ?_, ?_⟩
    · intro x p ht; rw [ht] at h6; exact h6
    · intro a ht; rw [ht] at h6; exact h6
    · rw [codings_chunkedOnly ch fs kind hf h10]
      simpa using h12
    · intro n hn; rw [hn] at h13; simpa using h13
  · rintro ⟨start, fls, ha⟩
    have hc := ha.1
    have hv := (headVerdict_accepts_iff hS hc rl fs kind).mpr ha
    rw [headVerdict_ok_iff] at hv
    obtain ⟨h1, h2, h3, hd, h4, hf, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hv
    unfold acceptedHead
    rw [hc]
    simp only [hd, hf]
    have hM : headMandatoryB lim ch w start fls rl fs = true := by
      unfold headMandatoryB
      simp only [h1, h2, h3, h4, h5, Bool.not_false, Bool.and_self, Bool.true_and]
      cases ht : rl.target with
      | authority x p => exact h6 x p ht
      | absolute a => exact h7 a ht
      | _ => rfl
    have hO : headOptionalB lim ch rl fs kind = false := by
      unfold headOptionalB
      rw [← codings_chunkedOnly ch fs kind hf h11, h13]
      have hm : decide (rl.method.length > lim.maxMethod) = false := by simp; omega
      have hv : (rl.version.major != 1) = false := by simp [h8]
      rw [hm, hv, h10, h11, h12]
      cases kind with
      | length n =>
        have := h14 n rfl
        simp; omega
      | _ => rfl
    simp [hM, hO]

open Aeneas Aeneas.Std Result fictionet_proto_http1 Http1BridgeLinesFacts Http1Rfc.Lines in
/-- `run_request_head` in the words of `Http1Decode`: a run of a request
decoder answers `RequestHead` first exactly when the stream begins with the
head `acceptedHead` reads. -/
theorem run_request_head_decode {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hS : StrictServer ch) (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true) {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (srvLB lim) bd)
    (hfits : lim.maxMethod + lim.maxTarget + lim.maxHeader + 19 ≤ HEAD.val)
    (hu32 : HEAD.val ≤ 4294967295) (hHu : HEAD.val < Usize.max)
    (d0 d : http1.decoder.Decoder HEAD LINES) (hreq : http1.decoder.Decoder.impl.request d0 = ok d)
    (hsrv : d0.server = true) (hbd : d0.head_bounds = bd)
    (hT : d0.config.limits.max_target.val = lim.maxTarget)
    (hM : d0.config.limits.max_method.val = lim.maxMethod)
    (hmc : d0.config.max_content.val = ch.maxContent)
    {segs : List (List U8)} (hsegs : ∀ x ∈ segs, x.length < Usize.max)
    {outs : List (List U8 × http1.decoder.Step × http1.decoder.Decoder HEAD LINES)}
    {d' : http1.decoder.Decoder HEAD LINES}
    (hrun : Http1DecoderRun.Runs d false [] segs outs d') :
    (∃ (i : Nat) (x : List U8) (o : http1.decoder.Step) (s : http1.decoder.Decoder HEAD LINES),
      outs[i]? = some (x, o, s) ∧
      (∀ j y o' s', j < i → outs[j]? = some (y, o', s') → Quiet o') ∧
      o.event = some .RequestHead) ↔
    ∃ rl fs kind ah, acceptedHead lim ch (Http1ChunkLine.specBytes segs.flatten) =
      some (rl, fs, kind, ah) := by
  obtain ⟨hA, hB, -⟩ := run_request_head lim ch hS hinv hka S hfits hu32 hHu d0 d hreq hsrv hbd hT
    hM hmc hsegs hrun
  constructor
  · rintro ⟨i, x, o, s, hx, hpre, hev⟩
    obtain ⟨start, fls, ah, rl, fs, kind, ha, -⟩ := hA i x o s hx hpre hev
    exact ⟨rl, fs, kind, ah, (acceptedHead_iff hS _ rl fs kind ah).mpr ⟨start, fls, ha⟩⟩
  · rintro ⟨rl, fs, kind, ah, h⟩
    obtain ⟨start, fls, ha⟩ := (acceptedHead_iff hS _ rl fs kind ah).mp h
    obtain ⟨i, o, ⟨⟨x, s, hx⟩, hpre⟩, hev⟩ := hB ⟨start, fls, ah, rl, fs, kind, ha⟩
    exact ⟨i, x, o, s, hx, hpre, hev⟩

end Http1Rfc

#print axioms Http1Rfc.acceptedHead_iff
#print axioms Http1Rfc.run_request_head_decode
