import Http1RfcHeadVerdict
import Http1Reference

/-! # A request head the strict server accepts, in the RFC spec's words

`Http1Bridge.Head.headVerdict` is what `head::request_head` gives a head the
scanner read to its end (`request_head_verdict`). Here its one outcome that
delivers a head is put in the words of the RFC package, for a complete head
(`headOf ch true w = .complete start fls ah`):

* `headVerdict_ok_iff`: the head is delivered exactly when every check passes,
  each check one function of the reference;
* `head_accepted_iff`: those checks are `ServerOkFacts.Passed` (the mandatory
  checks of RFC 9112 2-7 and RFC 9110 5.4, 9.3.6, 4.2), less the one about a
  misdirected request, which needs the connection's `TargetContext` the
  decoder does not have, and none of the optional errors the decoder raises
  applies, each as the spec's `RequestErrorAt` clause for it: `methodTooLong`,
  `versionNotSupported`, `userinfo`, `chunkedParams`, `compressionParams`,
  `unknownCoding`, and `contentTooLarge` for a body of a known length. -/

open Http1Spec Http1Spec.Ref Http1Spec.Ref.ServerOkFacts Http1Spec.Ref.HeadFacts Http1Spec.Ref.ServerFacts

set_option autoImplicit false

namespace Http1Rfc

/-! ## The checks of `headVerdict`, one by one -/

theorem methodLongB_iff (max : Nat) (start : Bytes) :
    methodLongB max start = true ↔ ∃ m t v, Words start m t v ∧ m.length > max := by
  unfold methodLongB
  cases hp : parseRequestWords start with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨m, t, v, hw, _⟩
    rw [(words_iff _ _ _ _).mpr hw] at hp
    cases hp
  | some r =>
    obtain ⟨m, t, v⟩ := r
    simp only [decide_eq_true_eq]
    constructor
    · intro hl
      exact ⟨m, t, v, (words_iff _ _ _ _).mp hp, hl⟩
    · rintro ⟨m', t', v', hw, hl⟩
      rw [(words_iff _ _ _ _).mpr hw] at hp
      cases hp
      exact hl

/-- `headVerdict` delivers the head exactly when every check it makes passes. -/
theorem headVerdict_ok_iff (ch : Choices) (maxT maxM : Nat) (u : TransferCoding → Bool)
    (T : Bool) (start : Bytes) (fls : List Bytes) (rl : RequestLine) (fs : List Field)
    (kind : BodyKind) :
    Http1Bridge.Head.headVerdict ch maxT maxM u T start fls = .ok (rl, fs, kind) ↔
      targetLongB maxT start = false ∧
      (!start.isEmpty && fls.any wsColonLine) = false ∧
      (!start.isEmpty && hasFoldB fls) = false ∧
      decodeHead start fls = some (rl, fs) ∧
      hostOkB rl.version fs = true ∧
      framingF ch ⟨true, [], 0, fs⟩ = .ok kind ∧
      T = false ∧
      (∀ h p, rl.target = .authority h p → connectPortValidB p = true) ∧
      (∀ a, rl.target = .absolute a → httpHostOkB a = true) ∧
      rl.version.major = 1 ∧
      rl.method.length ≤ maxM ∧
      targetUserinfoB rl.target = false ∧
      chunkedHasParamsB fs = false ∧
      compressionHasParamsB fs = false ∧
      (codingsOf kind).all u = true ∧
      (∀ n, kind = .length n → n ≤ ch.maxContent) := by
  have hcp : ∀ t : Target, (∀ h p, t = .authority h p → connectPortValidB p = true) ↔
      (match t with | .authority _ p => !connectPortValidB p | _ => false) = false := by
    intro t
    cases t <;> simp
  have hhp : ∀ t : Target, (∀ a, t = .absolute a → httpHostOkB a = true) ↔
      (match t with | .absolute u => !httpHostOkB u | _ => false) = false := by
    intro t
    cases t <;> simp
  have hall : (codingsOf kind).all u = true ↔ (codingsOf kind).any (fun tc => !u tc) = false := by
    rw [List.all_eq_not_any_not]
    cases (codingsOf kind).any (fun tc => !u tc) <;> simp
  have hlen : (∀ n, kind = .length n → n ≤ ch.maxContent) ↔
      (match kind with | .length n => decide (n > ch.maxContent) | _ => false) = false := by
    cases kind <;> simp
  constructor
  · intro h
    unfold Http1Bridge.Head.headVerdict at h
    have e1 : targetLongB maxT start = false := by
      cases e : targetLongB maxT start
      · rfl
      · simp [e] at h
    have e2 : (!start.isEmpty && fls.any wsColonLine) = false := by
      cases e : (!start.isEmpty && fls.any wsColonLine)
      · rfl
      · simp [e1, e] at h
    have e3 : (!start.isEmpty && hasFoldB fls) = false := by
      cases e : (!start.isEmpty && hasFoldB fls)
      · rfl
      · simp [e1, e2, e] at h
    simp only [e1, e2, e3, Bool.false_eq_true, ↓reduceIte] at h
    cases hd : decodeHead start fls with
    | none =>
      rw [hd] at h
      simp only at h
      split at h
      · cases h
      · split at h <;> cases h
    | some p =>
      obtain ⟨rl', fs'⟩ := p
      rw [hd] at h
      simp only at h
      cases hh : hostOkB rl'.version fs'
      · simp [hh] at h
      simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : framingF ch ⟨true, [], 0, fs'⟩ with
      | error e =>
        rw [hf] at h
        simp only at h
        split at h
        · cases h
        · split at h <;> cases h
      | ok k =>
        rw [hf] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hT : T
        · rw [hT] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          split_ifs at h with hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨e1, e2, e3, rfl, hh, hf, rfl, ?_, ?_, by simpa using hc3, by simpa using hc4,
            by simpa using hc5, by simpa using hc6, by simpa using hc7,
            hall.mpr (by simpa using hc8), ?_⟩
          · intro x p ht
            rw [ht] at hc1
            simpa using hc1
          · intro a ht
            rw [ht] at hc2
            simpa using hc2
          · intro n hn
            rw [hn] at hc9
            simp at hc9
            omega
        · rw [hT] at h
          simp at h
  · rintro ⟨h1, h2, h3, hd, h4, hf, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    unfold Http1Bridge.Head.headVerdict
    have h9' : decide (rl.method.length > maxM) = false := by simp; omega
    have h13' := hall.mp h13
    simp only [h1, h2, h3, hd, h4, hf, h5, h8, h9', h10, h11, h12, h13',
      Bool.false_eq_true, ↓reduceIte, Bool.not_true, bne_self_eq_false]
    split_ifs with c1 c2 c3
    · exfalso
      revert c1
      cases ht : rl.target with
      | authority x p => simp [h6 x p ht]
      | _ => simp
    · exfalso
      revert c2
      cases ht : rl.target with
      | absolute a => simp [h7 a ht]
      | _ => simp
    · exfalso
      revert c3
      cases kind with
      | length n =>
        have := h14 n rfl
        simp
        omega
      | _ => simp
    · rfl

/-! ## The optional errors, as the spec's `RequestErrorAt` says them -/

section Complete

variable {ch : Choices} {w start : Bytes} {fls : List Bytes} {ah : Bytes}
  {tctx : TargetContext} {lim : Limits} {u : TransferCoding → Bool} {conn : ConnEnd}

theorem method_complete (hS : StrictServer ch) (hc : headOf ch true w = .complete start fls ah) :
    RequestErrorAt lim ch u tctx w conn .methodTooLong ↔ methodLongB lim.maxMethod start = true := by
  simp only [RequestErrorAt]
  rw [wordsAll_iff ch hS w (fun m _ => m.length > lim.maxMethod),
    wordsAll_complete ch w start fls ah _ hc, methodLongB_iff]

theorem version_complete (hS : StrictServer ch) (hc : headOf ch true w = .complete start fls ah)
    {rl : RequestLine} {fs : List Field} (hd : decodeHead start fls = some (rl, fs)) :
    RequestErrorAt lim ch u tctx w conn .versionNotSupported ↔ rl.version.major ≠ 1 := by
  simp only [RequestErrorAt]
  constructor
  · rintro ⟨rl', fs', ah', hd', hv⟩
    obtain ⟨rfl, -, -⟩ := decodes_inj hS hc hd hd'
    exact hv
  · intro hv
    exact ⟨rl, fs, ah, decodes_intro hS hc hd, hv⟩

theorem userinfo_complete (hS : StrictServer ch) (hc : headOf ch true w = .complete start fls ah)
    {rl : RequestLine} {fs : List Field} (hd : decodeHead start fls = some (rl, fs)) :
    RequestErrorAt lim ch u tctx w conn .userinfo ↔ targetUserinfoB rl.target = true := by
  simp only [RequestErrorAt]
  constructor
  · rintro ⟨rl', fs', ah', uu, a, ui, hd', ht, hh, ha, hu⟩
    obtain ⟨rfl, -, -⟩ := decodes_inj hS hc hd hd'
    rw [ht]
    simp [targetUserinfoB, hh, ha, hu]
  · intro h
    obtain ⟨uu, a, ui, ht, hh, ha, hu⟩ := userinfo_of h
    exact ⟨rl, fs, ah, uu, a, ui, decodes_intro hS hc hd, ht, hh, ha, hu⟩

theorem chunkedParams_complete (hS : StrictServer ch)
    (hc : headOf ch true w = .complete start fls ah)
    {rl : RequestLine} {fs : List Field} (hd : decodeHead start fls = some (rl, fs)) :
    RequestErrorAt lim ch u tctx w conn .chunkedParams ↔ chunkedHasParamsB fs = true := by
  simp only [RequestErrorAt]
  rw [chunkedHasParamsB_iff]
  constructor
  · rintro ⟨rl', fs', ah', hd', h⟩
    obtain ⟨-, rfl, -⟩ := decodes_inj hS hc hd hd'
    exact h
  · intro h
    exact ⟨rl, fs, ah, decodes_intro hS hc hd, h⟩

theorem compressionParams_complete (hS : StrictServer ch)
    (hc : headOf ch true w = .complete start fls ah)
    {rl : RequestLine} {fs : List Field} (hd : decodeHead start fls = some (rl, fs)) :
    RequestErrorAt lim ch u tctx w conn .compressionParams ↔ compressionHasParamsB fs = true := by
  simp only [RequestErrorAt]
  rw [compressionHasParamsB_iff]
  constructor
  · rintro ⟨rl', fs', ah', hd', h⟩
    obtain ⟨-, rfl, -⟩ := decodes_inj hS hc hd hd'
    exact h
  · intro h
    exact ⟨rl, fs, ah, decodes_intro hS hc hd, h⟩

theorem unknownCoding_complete (hS : StrictServer ch)
    (hc : headOf ch true w = .complete start fls ah)
    {rl : RequestLine} {fs : List Field} (hd : decodeHead start fls = some (rl, fs))
    {kind : BodyKind} (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind) :
    RequestErrorAt lim ch u tctx w conn .unknownCoding ↔ (codingsOf kind).all u = false := by
  simp only [RequestErrorAt]
  constructor
  · rintro ⟨rl', fs', ah', k, hd', hk, tc, htc, hu⟩
    obtain ⟨-, rfl, -⟩ := decodes_inj hS hc hd hd'
    rw [← (framingF_iff _ _ _).mp hk] at hf
    cases hf
    rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
    intro hall
    rw [hall tc htc] at hu
    cases hu
  · intro h
    rw [Bool.eq_false_iff, ne_eq, List.all_eq_true] at h
    simp only [not_forall] at h
    obtain ⟨tc, htc, hu⟩ := h
    exact ⟨rl, fs, ah, kind, decodes_intro hS hc hd, (framingF_iff _ _ _).mpr hf.symm, tc, htc,
      by simpa using hu⟩

theorem contentTooLarge_length (hS : StrictServer ch)
    (hc : headOf ch true w = .complete start fls ah)
    {rl : RequestLine} {fs : List Field} (hd : decodeHead start fls = some (rl, fs))
    {n : Nat} (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok (.length n)) :
    RequestErrorAt lim ch u tctx w conn .contentTooLarge ↔ n > ch.maxContent := by
  simp only [RequestErrorAt]
  constructor
  · rintro ⟨rl', fs', ah', k, hd', hk, ⟨ext, c, t, r, tl, hrb⟩, hall⟩
    obtain ⟨-, rfl, rfl⟩ := decodes_inj hS hc hd hd'
    rw [← (framingF_iff _ _ _).mp hk] at hf
    cases hf
    have := hall ext c t r tl hrb
    rw [readBody_length_content hrb] at this
    exact this
  · intro hn
    have hrb : ∀ ext : Bytes, n ≤ (ah ++ ext).length →
        ReadBody ch ch.foldAllowed .open (.length n) (ah ++ ext) ((ah ++ ext).take n) []
          (some ((ah ++ ext).drop n)) 0 := by
      intro ext hle
      have h := ReadBody.length (ch := ch) (allowFold := ch.foldAllowed) (conn := .open)
        (n := n) (body := (ah ++ ext).take n) (rest := (ah ++ ext).drop n)
        (by rw [List.length_take]; omega)
      rw [List.take_append_drop] at h
      exact h
    refine ⟨rl, fs, ah, .length n, decodes_intro hS hc hd, (framingF_iff _ _ _).mpr hf.symm,
      ⟨List.replicate n 0, _, _, _, _, hrb _ (by simp)⟩, ?_⟩
    intro ext c t r tl h
    rw [readBody_length_content h]
    exact hn

/-- A complete head is delivered by `headVerdict` and is not misdirected for
the context `tctx` exactly when it passes every mandatory check (`Passed`,
with `T` whether the header section is over the limits) and none of the
optional errors the decoder raises applies. -/
theorem head_accepted_iff (hS : StrictServer ch) (hc : headOf ch true w = .complete start fls ah)
    (T : Bool) (rl : RequestLine) (fs : List Field) (kind : BodyKind) :
    (Http1Bridge.Head.headVerdict ch lim.maxTarget lim.maxMethod chunkedOnly T start fls =
        .ok (rl, fs, kind) ∧ misdirectedB tctx rl fs = false) ↔
      Passed lim ch tctx T start fls rl fs kind ∧
      ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .methodTooLong ∧
      ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .versionNotSupported ∧
      ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .userinfo ∧
      ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .chunkedParams ∧
      ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .compressionParams ∧
      ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .unknownCoding ∧
      (∀ n, kind = .length n →
        ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .contentTooLarge) := by
  rw [headVerdict_ok_iff, method_complete hS hc]
  constructor
  · rintro ⟨⟨h1, h2, h3, hd, h4, hf, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, hm⟩
    refine ⟨⟨h1, h2, h3, hd, h4, hf, h5, h6, h7, hm⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hw := (recvRequestWords_iff ch hS.cr hS.lenient _ _ _ _).mp (words_of_decode hS hd)
      unfold methodLongB
      rw [hw]
      simp only [decide_eq_true_eq]
      omega
    · rw [version_complete hS hc hd]; exact fun h => h h8
    · rw [userinfo_complete hS hc hd, h10]; exact Bool.false_ne_true
    · rw [chunkedParams_complete hS hc hd, h11]; exact Bool.false_ne_true
    · rw [compressionParams_complete hS hc hd, h12]; exact Bool.false_ne_true
    · rw [unknownCoding_complete hS hc hd hf, h13]; exact fun h => Bool.noConfusion h
    · intro n hn
      subst hn
      rw [contentTooLarge_length hS hc hd hf]
      have := h14 n rfl
      omega
  · rintro ⟨hP, hm, hv, hu, hc1, hc2, hk, hl⟩
    have hd := hP.decode
    have hw := (recvRequestWords_iff ch hS.cr hS.lenient _ _ _ _).mp (words_of_decode hS hd)
    refine ⟨⟨hP.target, hP.ws, hP.fold, hd, hP.host, hP.framing, hP.large, hP.connect, hP.http,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hP.misdirected⟩
    · rw [version_complete hS hc hd] at hv
      exact Classical.not_not.mp hv
    · unfold methodLongB at hm
      rw [hw] at hm
      simp only [decide_eq_true_eq] at hm
      omega
    · rw [userinfo_complete hS hc hd] at hu
      simpa using hu
    · rw [chunkedParams_complete hS hc hd] at hc1
      simpa using hc1
    · rw [compressionParams_complete hS hc hd] at hc2
      simpa using hc2
    · rw [unknownCoding_complete hS hc hd hP.framing] at hk
      simpa using hk
    · intro n hn
      subst hn
      have := hl n rfl
      rw [contentTooLarge_length hS hc hd hP.framing] at this
      omega

/-- `w` begins with a complete request head (`start`, `fls`, then `ah`) that
the strict server accepts, read as `rl` and `fs` with the body `kind`: the
mandatory checks of `Passed` hold under every target context the request is
not misdirected in (the decoder has no target context; misdirection, RFC
9110 7.4, is judged where it is known), with `T` the spec's header size
check of `w`, and no optional error the decoder raises applies. -/
def ServerAccepts (lim : Limits) (ch : Choices) (w start : Bytes) (fls : List Bytes) (ah : Bytes)
    (rl : RequestLine) (fs : List Field) (kind : BodyKind) : Prop :=
  headOf ch true w = .complete start fls ah ∧
  (∀ tctx, misdirectedB tctx rl fs = false →
    Passed lim ch tctx (headerTooLargeB lim ch w) start fls rl fs kind) ∧
  ∀ tctx conn,
    ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .methodTooLong ∧
    ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .versionNotSupported ∧
    ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .userinfo ∧
    ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .chunkedParams ∧
    ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .compressionParams ∧
    ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .unknownCoding ∧
    (∀ n, kind = .length n → ¬ RequestErrorAt lim ch chunkedOnly tctx w conn .contentTooLarge)

/-- A context no request is misdirected in: a trusted gateway (RFC 9110 7.4). -/
def trustedContext : TargetContext :=
  { fixedScheme := none, secured := false, defaultAuthority := none, trustedGateway := true }

theorem trusted_not_misdirected (rl : RequestLine) (fs : List Field) :
    misdirectedB trustedContext rl fs = false := by
  simp [misdirectedB, trustedContext]

/-- `headVerdict` delivers the complete head exactly when the server accepts
it (`ServerAccepts`), with `T` the spec's header size check of `w`. -/
theorem headVerdict_accepts_iff (hS : StrictServer ch)
    (hc : headOf ch true w = .complete start fls ah) (rl : RequestLine) (fs : List Field)
    (kind : BodyKind) :
    Http1Bridge.Head.headVerdict ch lim.maxTarget lim.maxMethod chunkedOnly
        (headerTooLargeB lim ch w) start fls = .ok (rl, fs, kind) ↔
      ServerAccepts lim ch w start fls ah rl fs kind := by
  constructor
  · intro h
    refine ⟨hc, fun tctx hm => ((head_accepted_iff (conn := .open) hS hc _ rl fs kind).mp
      ⟨h, hm⟩).1, fun tctx conn => ?_⟩
    -- the optional errors do not depend on the context or on how the connection ends
    obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := (head_accepted_iff (tctx := trustedContext)
      (conn := .open) hS hc _ rl fs kind).mp ⟨h, trusted_not_misdirected rl fs⟩
    exact ⟨fun e => h1 e, fun e => h2 e, fun e => h3 e, fun e => h4 e, fun e => h5 e,
      fun e => h6 e, fun n hn e => h7 n hn e⟩
  · rintro ⟨-, hP, hopt⟩
    have hm := trusted_not_misdirected rl fs
    exact ((head_accepted_iff (tctx := trustedContext) (conn := .open) hS hc _ rl fs kind).mpr
      ⟨hP _ hm, hopt trustedContext .open⟩).1

end Complete

end Http1Rfc

#print axioms Http1Rfc.headVerdict_ok_iff
#print axioms Http1Rfc.head_accepted_iff
#print axioms Http1Rfc.headVerdict_accepts_iff
