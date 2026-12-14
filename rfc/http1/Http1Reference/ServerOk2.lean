import Http1Reference.Server

import Http1Reference.Server.Theorems
/-!
# Which request errors apply to a head

For a strict server and octets whose head is complete
(`headOf … = .complete start fls ah`), each `RequestErrorAt … e` that the head
decides is the matching decision of `Server.lean`, and with none of them no
mandatory error applies (`noMandatory_complete`). For octets whose head is
unfinished, the errors with a required status are the three decided there.
-/

namespace Http1Spec.Ref

open HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

/-- The trailer section of the chunked body `s` is over the server's limits. -/
abbrev TrailerOver (lim : Limits) (ch : Choices) (s : Bytes) : Prop :=
  TrailerTooLarge ⟨0, lim.maxTrailer, lim.maxFieldLine⟩ ch s

theorem trailerTooLarge_congr {b b' : BodyLimits} (h1 : b.maxTrailer = b'.maxTrailer)
    (h2 : b.maxFieldLine = b'.maxFieldLine) (ch : Choices) (s : Bytes) :
    TrailerTooLarge b ch s ↔ TrailerTooLarge b' ch s := by
  unfold TrailerTooLarge
  rw [h1, h2]

theorem foldAllowed_false {ch : Choices} (hS : StrictServer ch) : ch.foldAllowed = false := by
  simp [Choices.foldAllowed, hS.fold]

theorem decodeHead_some {start : Bytes} {fls : List Bytes} {rl : RequestLine} {fs : List Field}
    (h : decodeHead start fls = some (rl, fs)) :
    parseRequestLine start = some rl ∧ parseFieldsStrict fls = some fs := by
  unfold decodeHead at h
  cases hp : parseRequestLine start with
  | none => rw [hp] at h; cases h
  | some rl' =>
    rw [hp] at h
    cases hf : parseFieldsStrict fls with
    | none => rw [hf] at h; cases h
    | some fs' =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1, h.2]
      exact ⟨rfl, rfl⟩

theorem not_hostOk {v : Version} {fs : List Field} (h : ¬ HostOk v fs) : hostOkB v fs = false := by
  cases hb : hostOkB v fs with
  | false => rfl
  | true => exact absurd ((hostOkB_iff v fs).mp hb) h

/-! ## A complete head -/

section Complete

variable {tctx : TargetContext} {ch : Choices} {input start : Bytes} {fls : List Bytes} {ah : Bytes}

theorem headSplitAny_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) {s' : Bytes} {f' : List Bytes}
    {r' : Bytes} (h : HeadSplitAny ch true input s' f' r') : s' = start ∧ f' = fls ∧ r' = ah := by
  have h' := (headOf_complete_iff ch hS.lf true input s' f' r').mpr h
  rw [hc] at h'
  cases h'
  exact ⟨rfl, rfl, rfl⟩

theorem headSplitAny_of_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) : HeadSplitAny ch true input start fls ah :=
  (headOf_complete_iff ch hS.lf true input start fls ah).mp hc

theorem headComplete_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) : headComplete ch input :=
  ⟨start, fls, ah, headSplitAny_of_complete hS hc⟩

/-- The head decodes exactly as `decodeHead` reads it. -/
theorem headDecodes_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) (rl : RequestLine) (fs : List Field)
    (ah' : Bytes) :
    headDecodes ch input rl fs ah' ↔ ah' = ah ∧ decodeHead start fls = some (rl, fs) := by
  rw [headDecodes_iff ch hS]
  constructor
  · rintro ⟨s', f', h1, h2⟩
    rw [hc] at h1
    cases h1
    exact ⟨rfl, h2⟩
  · rintro ⟨rfl, h2⟩
    exact ⟨start, fls, hc, h2⟩

theorem decodes_inj (hS : StrictServer ch) (hc : headOf ch true input = .complete start fls ah)
    {rl rl' : RequestLine} {fs fs' : List Field} {ah' : Bytes}
    (hd : decodeHead start fls = some (rl, fs)) (h : headDecodes ch input rl' fs' ah') :
    rl' = rl ∧ fs' = fs ∧ ah' = ah := by
  obtain ⟨e, h'⟩ := (headDecodes_complete hS hc rl' fs' ah').mp h
  rw [hd] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  exact ⟨h'.1.symm, h'.2.symm, e⟩

/-- On a complete head, what is inevitable is what holds in every extension. -/
theorem inevitably_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) (P : Bytes → Prop) :
    Inevitably ch input P ↔ ∀ ext, P (input ++ ext) := by
  constructor
  · rintro ⟨_, h⟩ ext
    exact h ext (headComplete_complete hS (headOf_complete_append ch true input ext start fls ah hc))
  · intro h
    exact ⟨⟨[], by rw [List.append_nil]; exact headComplete_complete hS hc⟩, fun ext _ => h ext⟩

theorem target_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) (lim : Limits) (hpos : 0 < lim.maxTarget)
    (u : TransferCoding → Bool) (conn : ConnEnd) :
    RequestErrorAt lim ch u tctx input conn .targetTooLong ↔ targetLongB lim.maxTarget start = true := by
  rw [← targetTooLongB_iff_of_pos lim ch hS u input conn hpos]
  unfold targetTooLongB
  rw [hc]

theorem ws_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) (lim : Limits)
    (u : TransferCoding → Bool) (conn : ConnEnd) :
    RequestErrorAt lim ch u tctx input conn .wsBeforeColon ↔
      (!start.isEmpty && fls.any wsColonLine) = true := by
  rw [← wsBeforeColonB_iff lim ch hS u input conn]
  unfold wsBeforeColonB
  rw [hc]

theorem fold_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) :
    Inevitably ch input (hasObsFold ch) ↔ (!start.isEmpty && hasFoldB fls) = true := by
  rw [← headObsFoldB_iff ch hS input]
  unfold headObsFoldB
  rw [hc]

theorem large_iff (hS : StrictServer ch) (lim : Limits) (u : TransferCoding → Bool)
    (inp : Bytes) (conn : ConnEnd) :
    RequestErrorAt lim ch u tctx inp conn .headerTooLarge ↔ headerTooLargeB lim ch inp = true :=
  (headerTooLargeB_iff lim ch hS.lf hS.cr hS.ws hS.fold hS.nul hS.ctl inp).symm

theorem badRL_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) :
    Inevitably ch input (badRequestLineIn ch) ↔ parseRequestLine start = none := by
  rw [inevitably_complete hS hc]
  constructor
  · intro h
    obtain ⟨s', f', r', hsp, hno⟩ := h []
    rw [List.append_nil] at hsp
    obtain ⟨e, _, _⟩ := headSplitAny_complete hS hc hsp
    rw [e] at hno
    cases hp : parseRequestLine start with
    | none => rfl
    | some rl => exact absurd ⟨rl, (recvRequestLine_iff ch hS.cr hS.lenient _ _).mpr hp⟩ hno
  · intro hp ext
    refine ⟨start, fls, ah ++ ext,
      headSplitAny_of_complete hS (headOf_complete_append ch true input ext start fls ah hc), ?_⟩
    rintro ⟨rl, hrl⟩
    rw [(recvRequestLine_iff ch hS.cr hS.lenient _ _).mp hrl] at hp
    cases hp

/-- A head that does not decode is malformed, unless one of the errors with a
rule of its own applies. -/
theorem malformed_intro (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) (lim : Limits)
    (u : TransferCoding → Bool) (conn : ConnEnd) (hd : decodeHead start fls = none)
    (hws : (!start.isEmpty && fls.any wsColonLine) = false)
    (hfold : (!start.isEmpty && hasFoldB fls) = false)
    (hrl : (parseRequestLine start).isNone = false) :
    RequestErrorAt lim ch u tctx input conn .malformed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨ext, rl, fs, ah', h⟩
    have h' := (headDecodes_complete hS (headOf_complete_append ch true input ext start fls ah hc)
      rl fs ah').mp h
    rw [hd] at h'
    cases h'.2
  · intro h
    have h' := (ws_complete (tctx := tctx) hS hc lim u conn).mp h
    rw [hws] at h'
    cases h'
  · rintro ⟨_, h⟩
    have h' := (fold_complete hS hc).mp h
    rw [hfold] at h'
    cases h'
  · intro h
    rw [(badRL_complete hS hc).mp h] at hrl
    cases hrl

/-- The errors with a required status that apply to octets with a complete
head, by the check of `judgeHead` each one is. The two that are not exact carry
their name. -/
theorem required_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) (lim : Limits) (hpos : 0 < lim.maxTarget)
    (u : TransferCoding → Bool) (conn : ConnEnd) {e : RequestError}
    (he : RequestErrorAt lim ch u tctx input conn e) (hr : ErrorHasRequiredStatus e = true) :
    targetLongB lim.maxTarget start = true ∨
    (!start.isEmpty && fls.any wsColonLine) = true ∨
    (!start.isEmpty && hasFoldB fls) = true ∨
    (e = .headerTooLarge ∧ headerTooLargeB lim ch input = true) ∨
    ∃ rl fs, decodeHead start fls = some (rl, fs) ∧
      (hostOkB rl.version fs = false ∨
       (∃ fe, framingF ch ⟨true, [], 0, fs⟩ = .error fe ∧ framingExact fe = true) ∨
       ∃ others, framingF ch ⟨true, [], 0, fs⟩ = .ok (.chunked others) ∧
         (TrailerFold ch ah ∨ (e = .trailerTooLarge ∧ TrailerOver lim ch ah))) := by
  cases e with
  | wsBeforeColon => exact Or.inr (Or.inl ((ws_complete hS hc lim u conn).mp he))
  | obsFold =>
    obtain ⟨_, h | ⟨rl, fs, ah', others, hd, hf, htl⟩⟩ := he
    · exact Or.inr (Or.inr (Or.inl ((fold_complete hS hc).mp h)))
    · obtain ⟨rfl, hd'⟩ := (headDecodes_complete hS hc rl fs ah').mp hd
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rl, fs, hd', Or.inr (Or.inr
        ⟨others, ((framingF_iff _ _ _).mp hf).symm, Or.inl htl⟩)⟩)))
  | host =>
    obtain ⟨rl, fs, ah', hd, hh⟩ := he
    obtain ⟨rfl, hd'⟩ := (headDecodes_complete hS hc rl fs ah').mp hd
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rl, fs, hd', Or.inl (not_hostOk hh)⟩)))
  | targetTooLong => exact Or.inl ((target_complete hS hc lim hpos u conn).mp he)
  | headerTooLarge =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (large_iff hS lim u input conn).mp he⟩)))
  | trailerTooLarge =>
    obtain ⟨rl, fs, ah', others, hd, hf, htl⟩ := he
    obtain ⟨rfl, hd'⟩ := (headDecodes_complete hS hc rl fs ah').mp hd
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rl, fs, hd', Or.inr (Or.inr
      ⟨others, ((framingF_iff _ _ _).mp hf).symm, Or.inr ⟨rfl, htl⟩⟩)⟩)))
  | framing fe =>
    obtain ⟨rl, fs, ah', hd, hf⟩ := he
    obtain ⟨rfl, hd'⟩ := (headDecodes_complete hS hc rl fs ah').mp hd
    have hx : framingExact fe = true := by
      cases fe <;> first | rfl | (simp [ErrorHasRequiredStatus] at hr)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rl, fs, hd', Or.inr (Or.inl
      ⟨fe, ((framingF_iff _ _ _).mp hf).symm, hx⟩)⟩)))
  | _ => simp [ErrorHasRequiredStatus] at hr

/-- No mandatory error applies to octets whose head passes every mandatory
check of `judgeHead` and whose body, when chunked, has none of the body errors. -/
theorem noMandatory_complete (hS : StrictServer ch)
    (hc : headOf ch true input = .complete start fls ah) (lim : Limits) (hpos : 0 < lim.maxTarget)
    (u : TransferCoding → Bool) (conn : ConnEnd) {rl : RequestLine} {fs : List Field}
    {kind : BodyKind}
    (h1 : targetLongB lim.maxTarget start = false)
    (h2 : (!start.isEmpty && fls.any wsColonLine) = false)
    (h3 : (!start.isEmpty && hasFoldB fls) = false)
    (hd : decodeHead start fls = some (rl, fs)) (h4 : hostOkB rl.version fs = true)
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (h5 : headerTooLargeB lim ch input = false)
    (h6 : ∀ h p, rl.target = .authority h p → connectPortValidB p = true)
    (h7 : ∀ a, rl.target = .absolute a → httpHostOkB a = true)
    (hm : misdirectedB tctx rl fs = false)
    (hb : ∀ others, kind = .chunked others →
      ¬ TrailerFold ch ah ∧ ¬ TrailerOver lim ch ah ∧ ¬ ChunkedBroken ch false ah ∧
        ¬ ∃ n, ChunkExtReceived ch ah n ∧ n > lim.maxChunkExt) :
    ¬ ∃ e, RequestErrorAt lim ch u tctx input conn e ∧ ErrorOptional e = false := by
  rintro ⟨e, he, ho⟩
  by_cases hr : ErrorHasRequiredStatus e = true
  · rcases required_complete hS hc lim hpos u conn he hr with h | h | h | ⟨_, h⟩ | ⟨rl', fs', hd', h⟩
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · rw [h3] at h; cases h
    · rw [h5] at h; cases h
    · rw [hd] at hd'
      simp only [Option.some.injEq, Prod.mk.injEq] at hd'
      obtain ⟨rfl, rfl⟩ := hd'
      rcases h with h | ⟨fe, h, _⟩ | ⟨others, h, h'⟩
      · rw [h4] at h; cases h
      · rw [hf] at h; cases h
      · rw [hf] at h
        simp only [Except.ok.injEq] at h
        obtain ⟨n1, n2, _, _⟩ := hb others h
        rcases h' with h' | ⟨_, h'⟩
        · exact n1 h'
        · exact n2 h'
  · cases e with
    | connectPort =>
      obtain ⟨rl', fs', ah', h, p, hd', ht, hnp⟩ := he
      obtain ⟨rfl, _, _⟩ := decodes_inj hS hc hd hd'
      exact hnp ((connectPortValidB_iff p).mp (h6 h p ht))
    | httpEmptyHost =>
      obtain ⟨rl', fs', ah', a, hd', ht, hnp⟩ := he
      obtain ⟨rfl, _, _⟩ := decodes_inj hS hc hd hd'
      exact hnp ((httpHostOkB_iff a).mp (h7 a ht))
    | framing fe =>
      obtain ⟨rl', fs', ah', hd', hfr⟩ := he
      obtain ⟨_, rfl, _⟩ := decodes_inj hS hc hd hd'
      have := (framingF_iff _ _ _).mp hfr
      rw [hf] at this
      cases this
    | badChunked =>
      obtain ⟨rl', fs', ah', others, hd', hfr, hbr, _⟩ := he
      obtain ⟨_, rfl, rfl⟩ := decodes_inj hS hc hd hd'
      have := (framingF_iff _ _ _).mp hfr
      rw [hf] at this
      simp only [Except.ok.injEq] at this
      rw [foldAllowed_false hS] at hbr
      exact (hb others this.symm).2.2.1 hbr
    | chunkExtTooLarge =>
      obtain ⟨rl', fs', ah', others, n, hd', hfr, hx, hn⟩ := he
      obtain ⟨_, rfl, rfl⟩ := decodes_inj hS hc hd hd'
      have := (framingF_iff _ _ _).mp hfr
      rw [hf] at this
      simp only [Except.ok.injEq] at this
      exact (hb others this.symm).2.2.2 ⟨n, hx, hn⟩
    | misdirected =>
      obtain ⟨rl', fs', ah', hd', hmis⟩ := he
      obtain ⟨rfl, rfl, _⟩ := decodes_inj hS hc hd hd'
      rw [(misdirectedB_iff _ _ _).mpr hmis] at hm
      cases hm
    | badRequestLine =>
      have := (badRL_complete hS hc).mp he
      rw [(decodeHead_some hd).1] at this
      cases this
    | malformed =>
      exact he.1 ⟨[], rl, fs, ah, by
        rw [List.append_nil]; exact (headDecodes_complete hS hc rl fs ah).mpr ⟨rfl, hd⟩⟩
    | wsBeforeColon | obsFold | host | targetTooLong | headerTooLarge | trailerTooLarge =>
      exact hr rfl
    | _ => cases ho

end Complete

/-! ## An unfinished head -/

theorem no_decode_unfinished {ch : Choices} {input : Bytes} (hS : StrictServer ch)
    (hu : ∀ s f a, headOf ch true input ≠ .complete s f a) {rl : RequestLine} {fs : List Field}
    {ah : Bytes} (h : headDecodes ch input rl fs ah) : False := by
  obtain ⟨s, f, hc, _⟩ := (headDecodes_iff ch hS input rl fs ah).mp h
  exact hu s f ah hc

theorem not_headComplete_unfinished {ch : Choices} {input : Bytes} (hS : StrictServer ch)
    (hu : ∀ s f a, headOf ch true input ≠ .complete s f a) : ¬ headComplete ch input := by
  rintro ⟨s, f, a, h⟩
  exact hu s f a ((headOf_complete_iff ch hS.lf true input s f a).mpr h)

/-- The errors with a required status that apply to octets with an unfinished
head are the three `requestOpen` checks there. -/
theorem required_unfinished {tctx : TargetContext} {ch : Choices} {input : Bytes}
    (hS : StrictServer ch)
    (hu : ∀ s f a, headOf ch true input ≠ .complete s f a) (lim : Limits) (hpos : 0 < lim.maxTarget)
    (u : TransferCoding → Bool) (conn : ConnEnd) {e : RequestError}
    (he : RequestErrorAt lim ch u tctx input conn e) (hr : ErrorHasRequiredStatus e = true) :
    (e = .targetTooLong ∧ targetTooLongB lim ch input = true) ∨
    (e = .wsBeforeColon ∧ wsBeforeColonB ch input = true) ∨
    (e = .headerTooLarge ∧ headerTooLargeB lim ch input = true) := by
  cases e with
  | wsBeforeColon => exact Or.inr (Or.inl ⟨rfl, (wsBeforeColonB_iff lim ch hS u input conn).mpr he⟩)
  | obsFold =>
    exfalso
    obtain ⟨_, h | ⟨rl, fs, ah', others, hd, _⟩⟩ := he
    · have h' := (headObsFoldB_iff ch hS input).mpr h
      unfold headObsFoldB at h'
      cases hs : headOf ch true input with
      | complete a b c => exact hu a b c hs
      | inFields _ _ _ => rw [hs] at h'; cases h'
      | inStart _ => rw [hs] at h'; cases h'
      | bareLF => rw [hs] at h'; cases h'
    · exact no_decode_unfinished hS hu hd
  | host =>
    obtain ⟨rl, fs, ah', hd, _⟩ := he
    exact (no_decode_unfinished hS hu hd).elim
  | targetTooLong => exact Or.inl ⟨rfl, targetTooLongB_complete lim ch hS u input conn hpos he⟩
  | headerTooLarge => exact Or.inr (Or.inr ⟨rfl, (large_iff hS lim u input conn).mp he⟩)
  | trailerTooLarge =>
    obtain ⟨rl, fs, ah', others, hd, _⟩ := he
    exact (no_decode_unfinished hS hu hd).elim
  | framing fe =>
    obtain ⟨rl, fs, ah', hd, _⟩ := he
    exact (no_decode_unfinished hS hu hd).elim
  | _ => simp [ErrorHasRequiredStatus] at hr

end ServerOkFacts

end Http1Spec.Ref
