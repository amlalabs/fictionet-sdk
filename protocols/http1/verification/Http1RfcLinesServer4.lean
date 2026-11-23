import Http1RfcLinesServer3

/-! # The lines of a request head, in the words of the RFC spec: request-lines the server will not read

When `ref (srvLB lim)` stops at a request-line the server will not read, what
RFC 9112 3 says of the octets read: a request-target over the limit
(`targetTooLong` of `RequestErrorAt`), a method over the limit (`methodTooLong`),
or a request-line that is invalid whatever follows (`badRequestLine`). -/

namespace Http1Rfc.Lines

open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts Http1Spec.Ref.ServerFacts
  Http1BridgeLinesFacts

set_option autoImplicit false

/-! ## A request-target over the limit (item 7) -/

/-- The reference stops at a request-target over the limit: every request-line
the octets read can still become has a target over the limit, and they can
still become one (the `.targetTooLong` case of `RequestErrorAt`). -/
theorem srv_target (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (h : (ref (srvLB lim) w).out = .start .target) :
    (∃ ext start fls rest m t v,
        HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest ∧
        RecvRequestWords ch start m t v) ∧
      ∀ ext start fls rest m t v,
        HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest →
        RecvRequestWords ch start m t v → t.length > lim.maxTarget := by
  obtain ⟨t, x, hh, hf, ht, _, _⟩ := start_facts lim ch hS w .target h
  obtain ⟨a, r, hT, ha, htok, hr, hrl, hc⟩ := target_shape lim hf ht
  obtain ⟨hlfT, hleft⟩ := inStart_left ch hh (flaw_ne_nil lim hf)
  have hlast : (a ++ bSP :: r).getLast? ≠ some bCR := by
    intro hl
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    exact hc (by rw [hys]; simp)
  have hcont : (a ++ bSP :: r).contains bCR = false := by simpa using hc
  have htl : targetLongPartialB lim.maxTarget (t ++ [x]) = true := by
    rw [hT, targetLongPartialB_cut _ r ha hlast, htok, hcont, nosp_takeWhile hr,
      nosp_dropWhile hr]
    simp [hrl]
  exact (wordsAll_iff ch hS _ (fun _ t => t.length > lim.maxTarget)).mpr
    ((wordsAll_inStart ch _ _ _ hleft).mpr (targetLongPartialB_sound _ _ hlfT htl))

/-! ## A request-line that is invalid whatever follows (item 9) -/

/-- No head the octets read grow into has a request-line of three words. -/
theorem srv_bad_words (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (h : (ref (srvLB lim) w).out = .start .bad) :
    ∀ ext start fls rest m t v,
      HeadSplitAny ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest →
      ¬ RecvRequestWords ch start m t v := by
  obtain ⟨t, x, hh, hf, _, _, _⟩ := start_facts lim ch hS w .bad h
  intro ext S fls rest m tt v hsa hw
  obtain ⟨e, rfl⟩ := start_ext ch hS hh (flaw_ne_nil lim hf) hsa
  exact flaw_bad_words lim hf ((recvWords_iff ch hS _ _ _ _).mp hw)

/-- The reference stops at a request-line no octets can make valid: a bad
request-line is inevitable, and no request-target is over the limit (there is
no request-line of three words to have one). -/
theorem srv_bad (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (h : (ref (srvLB lim) w).out = .start .bad) :
    Inevitably ch (w.take (settledAt (srvLB lim) w)) (badRequestLineIn ch) ∧
      ¬ ((∃ ext start fls rest m t v,
          HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest ∧
          RecvRequestWords ch start m t v) ∧
        ∀ ext start fls rest m t v,
          HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest →
          RecvRequestWords ch start m t v → t.length > lim.maxTarget) := by
  have hno := srv_bad_words lim ch hS w h
  obtain ⟨t, x, hh, _, _, _, _⟩ := start_facts lim ch hS w .bad h
  refine ⟨⟨completable_of ch hS (by rw [hh]; simp), ?_⟩, ?_⟩
  · rintro ext ⟨S, fls, rest, hsa⟩
    exact ⟨S, fls, rest, hsa, fun ⟨rl, hrl⟩ =>
      hno ext S fls rest _ _ _ hsa (recvRequestLine_words ch S rl hrl hS.lenient)⟩
  · rintro ⟨⟨ext, S, fls, rest, m, tt, v, hsp, hw⟩, _⟩
    exact hno ext S fls rest m tt v hsp.1 hw

/-! ## A method over the limit (item 8) -/

/-- What a method over the limit leaves: the start-line read so far is a
token of `maxMethod + 1` octets, and the RFC reference reads the octets as
it. -/
theorem method_facts (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (h : (ref (srvLB lim) w).out = .start .method) :
    ∃ T, token T ∧ T.all (· != bSP) = true ∧ T.length = lim.maxMethod + 1 ∧
      bLF ∉ T ∧ bCR ∉ T ∧
      ∀ ext, headOf ch true (w.take (settledAt (srvLB lim) w) ++ ext) = scanHead (T ++ ext) := by
  obtain ⟨t, x, hh, hf, ht, _, _⟩ := start_facts lim ch hS w .method h
  obtain ⟨hall, hlen⟩ := method_shape lim hf ht
  obtain ⟨hlfT, hleft⟩ := inStart_left ch hh (flaw_ne_nil lim hf)
  have hne : t ++ [x] ≠ [] := by simp
  have hno : ∀ y, isTchar y = false → (t ++ [x]).all (· != y) = true := by
    intro y hy
    rw [List.all_eq_true] at hall ⊢
    intro z hz
    have := hall z hz
    simp only [bne_iff_ne, ne_eq]
    intro e; rw [e, hy] at this; cases this
  exact ⟨t ++ [x], token_of_all hne hall, hno _ tchar_not_sp, hlen, hlfT,
    notMem_of_allNe (hno _ tchar_not_cr), hleft⟩

/-- A request-line with the method `T` and the target `/`. -/
theorem slash_head (ch : Choices) {p T : Bytes} (hT : token T)
    (hleft : ∀ ext, headOf ch true (p ++ ext) = scanHead (T ++ ext)) :
    headOf ch true (p ++ (([bSP, bSlash, bSP] ++ http11.render) ++ [bCR, bLF, bCR, bLF])) =
        .complete (T ++ ([bSP, bSlash, bSP] ++ http11.render)) [] [] ∧
      Words (T ++ ([bSP, bSlash, bSP] ++ http11.render)) T [bSlash] http11 := by
  obtain ⟨hw, hn⟩ := words_slash hT http11_valid
  have e : T ++ [bSP] ++ [bSlash] ++ [bSP] ++ http11.render =
      T ++ ([bSP, bSlash, bSP] ++ http11.render) := by simp
  rw [e] at hw hn
  rw [hleft]
  exact ⟨scanHead_cand hn, hw⟩

theorem connect_target :
    parseTarget (str "CONNECT") (str "a:1") = some (.authority (str "a") (str "1")) := by decide

/-- A valid request-line with the method `T`: the target `/`, or `a:1` for
CONNECT (RFC 9112 3.2.1, 3.2.3). -/
theorem valid_line (T : Bytes) (hT : token T) :
    ∃ tg tgt, tg ≠ [] ∧ tg.all (· != bSP) = true ∧ bCR ∉ tg ∧ bLF ∉ tg ∧
      parseTarget T tg = some tgt := by
  by_cases hc : T = str "CONNECT"
  · subst hc
    exact ⟨str "a:1", _, by decide, by decide, by decide, by decide, connect_target⟩
  · rw [← Ne] at hc
    obtain ⟨pq, hpq⟩ : ∃ pq, scanPathQuery [bSlash] = some pq := ⟨_, rfl⟩
    refine ⟨[bSlash], .origin pq.1 pq.2, by decide, by decide, by decide, by decide, ?_⟩
    rw [parseTarget_cons hc bSlash []]
    simp [hpq]

/-- The reference stops at a method over the limit: every request-line the
octets read can still become has a method over the limit, and they can still
become one (the `.methodTooLong` case of `RequestErrorAt`); a valid
request-line can still follow, so a bad request-line is not inevitable; and,
when the target limit is above zero, a request-line with a target within it can
still follow, so the request-target is not too long. -/
theorem srv_method (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (h : (ref (srvLB lim) w).out = .start .method) :
    ((∃ ext start fls rest m t v,
        HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest ∧
        RecvRequestWords ch start m t v) ∧
      ∀ ext start fls rest m t v,
        HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest →
        RecvRequestWords ch start m t v → m.length > lim.maxMethod) ∧
    ¬ Inevitably ch (w.take (settledAt (srvLB lim) w)) (badRequestLineIn ch) ∧
    (0 < lim.maxTarget →
      ¬ ((∃ ext start fls rest m t v,
          HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest ∧
          RecvRequestWords ch start m t v) ∧
        ∀ ext start fls rest m t v,
          HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest →
          RecvRequestWords ch start m t v → t.length > lim.maxTarget)) := by
  obtain ⟨T, hT, hTsp, hlen, hlfT, hcrT, hleft⟩ := method_facts lim ch hS w h
  obtain ⟨hcs, hws⟩ := slash_head ch hT hleft
  have hsne : T ++ ([bSP, bSlash, bSP] ++ http11.render) ≠ [] := words_ne_nil hws
  refine ⟨?_, ?_, ?_⟩
  · refine (wordsAll_iff ch hS _ (fun m _ => m.length > lim.maxMethod)).mpr
      ((wordsAll_inStart ch _ _ _ hleft).mpr ⟨?_, ?_⟩)
    · refine ⟨([bSP, bSlash, bSP] ++ http11.render) ++ [bCR, bLF, bCR, bLF], _, [], [], T,
        [bSlash], http11, ?_, hws⟩
      rw [← hleft]
      exact hcs
    · intro ext S fls rest m t v hsc hw
      show m.length > lim.maxMethod
      rcases scanHead_ext hlfT hsc with ⟨e, rfl⟩ | he
      · have := words_takeWhile hw
        rw [nosp_takeWhile hTsp] at this
        omega
      · exact absurd (by rw [he]; simp) hcrT
  · obtain ⟨tg, tgt, hne, hsp, hcr, hlf, hpt⟩ := valid_line T hT
    have hlfe : bLF ∉ T ++ ([bSP] ++ tg ++ [bSP] ++ http11.render) := by
      have h1 : bLF ≠ bSP := by decide
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hlfT, ⟨⟨h1, hlf⟩, h1⟩, (version_no http11_valid).2.2⟩
    have hc : headOf ch true (w.take (settledAt (srvLB lim) w) ++
        (([bSP] ++ tg ++ [bSP] ++ http11.render) ++ [bCR, bLF, bCR, bLF])) =
        .complete (T ++ ([bSP] ++ tg ++ [bSP] ++ http11.render)) [] [] := by
      rw [hleft]
      exact scanHead_cand hlfe
    refine not_inevitably ch hS hc (badRequestLineIn ch) ?_
    rintro ⟨S, fls, rest, hsa, hno⟩
    have hc' := (headOf_complete_iff ch hS.lf true _ _ _ _).mpr hsa
    rw [hc] at hc'
    cases hc'
    apply hno
    refine ⟨⟨T, tgt, http11⟩, (recvRequestLine_iff ch hS.cr hS.lenient _ _).mpr ?_⟩
    unfold parseRequestLine
    rw [(parseRequestWords_iff _ T tg http11).mpr
      ⟨hT, hne, http11_valid, hsp, hcr, by simp⟩]
    simp [hpt]
  · intro hpos
    rintro ⟨_, hall⟩
    have hsp : HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++
        (([bSP, bSlash, bSP] ++ http11.render) ++ [bCR, bLF, bCR, bLF]))
        (T ++ ([bSP, bSlash, bSP] ++ http11.render)) [] [] :=
      ⟨(headOf_complete_iff ch hS.lf true _ _ _ _).mp hcs, hsne⟩
    have := hall _ _ _ _ _ _ _ hsp ((recvWords_iff ch hS _ _ _ _).mpr hws)
    simp at this
    omega

/-! ## Why item 8 asks for a target limit above zero -/

/-- With a target limit of zero, a method over the limit also has every
request-target over the limit: every request-target has an octet. -/
theorem srv_method_target_zero (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (h : (ref (srvLB lim) w).out = .start .method) (hz : lim.maxTarget = 0) :
    (∃ ext start fls rest m t v,
        HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest ∧
        RecvRequestWords ch start m t v) ∧
      ∀ ext start fls rest m t v,
        HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++ ext) start fls rest →
        RecvRequestWords ch start m t v → t.length > lim.maxTarget := by
  refine ⟨(srv_method lim ch hS w h).1.1, ?_⟩
  intro ext start fls rest m t v _ hw
  rw [hz]
  have hne := ((recvWords_iff ch hS _ _ _ _).mp hw).2.1
  cases t with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

/-- The limits of the counterexample to item 8 as first stated: methods of at
most one octet, request-targets of none. -/
def limZero : Limits := ⟨0, 12, 1, 10, 6, 10, 0⟩

theorem strict_server : StrictServer strictChoices :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The counterexample: on `GE` with `limZero` the reference stops at the
method over the limit, and the request-target is too long as well. -/
theorem srv_method_counterexample :
    (ref (srvLB limZero) [0x47, 0x45]).out = .start .method ∧
      settledAt (srvLB limZero) [0x47, 0x45] = 2 ∧
      ((∃ ext start fls rest m t v,
          HeadSplit strictChoices true ([0x47, 0x45] ++ ext) start fls rest ∧
          RecvRequestWords strictChoices start m t v) ∧
        ∀ ext start fls rest m t v,
          HeadSplit strictChoices true ([0x47, 0x45] ++ ext) start fls rest →
          RecvRequestWords strictChoices start m t v → t.length > limZero.maxTarget) := by
  have hr : (ref (srvLB limZero) [0x47, 0x45]).out = .start .method := by decide
  have hs : settledAt (srvLB limZero) [0x47, 0x45] = 2 := by decide
  refine ⟨hr, hs, ?_⟩
  have := srv_method_target_zero limZero strictChoices strict_server [0x47, 0x45] hr rfl
  rw [hs] at this
  exact this

end Http1Rfc.Lines

#print axioms Http1Rfc.Lines.srv_target
#print axioms Http1Rfc.Lines.srv_method
#print axioms Http1Rfc.Lines.srv_bad
#print axioms Http1Rfc.Lines.srv_bad_words
#print axioms Http1Rfc.Lines.srv_method_target_zero
#print axioms Http1Rfc.Lines.srv_method_counterexample
