import Http1RfcLinesServer2

/-! # The lines of a request head, in the words of the RFC spec: request-lines

What a flaw the reference finds in an unfinished request-line (`flaw` of
`Http1BridgeLinesFacts`) says of the request-lines (RFC 9112 3) the octets
can still become: the three words (`Words`, which `RecvRequestWords` is for a
strict server) and the valid request-lines (`RecvRequestLine`). -/

namespace Http1Rfc.Lines

open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts Http1Spec.Ref.ServerFacts
  Http1BridgeLinesFacts

set_option autoImplicit false

/-! ## What `flaw` finds -/

/-- The flaws of a request-line's first octets, case by case. -/
theorem flaw_cases (lim : Limits) {y : Bytes} {f : Flaw} (h : flaw (srvLB lim) y = some f) :
    ((y.takeWhile (· != bSP)).length > lim.maxMethod ∧
      ((f = .method ∧ (y.take (lim.maxMethod + 1)).all isTchar = true) ∨
        (f = .bad ∧ (y.take (lim.maxMethod + 1)).all isTchar = false))) ∨
    (∃ a r1, y = a ++ bSP :: r1 ∧ a.all (· != bSP) = true ∧ a.length ≤ lim.maxMethod ∧
      (r1.takeWhile (· != bSP)).length > lim.maxTarget ∧
      ((f = .target ∧ tokenB a = true ∧
          (y.take (a.length + lim.maxTarget + 2)).contains bCR = false) ∨
        (f = .bad ∧ (tokenB a && !(y.take (a.length + lim.maxTarget + 2)).contains bCR) = false))) ∨
    (∃ a b vv, y = a ++ bSP :: (b ++ bSP :: vv) ∧ a.all (· != bSP) = true ∧
      b.all (· != bSP) = true ∧ a.length ≤ lim.maxMethod ∧ b.length ≤ lim.maxTarget ∧
      vv.length > 8 ∧ f = .bad) := by
  unfold flaw at h
  simp only at h
  have eM : (srvLB lim).maxMethod = lim.maxMethod := rfl
  have eT : (srvLB lim).maxTarget = lim.maxTarget := rfl
  by_cases hM : (y.takeWhile (· != bSP)).length > (srvLB lim).maxMethod
  · left
    rw [ite_t hM] at h
    rw [eM] at hM
    refine ⟨hM, ?_⟩
    cases ha : (y.take ((srvLB lim).maxMethod + 1)).all isTchar
    · rw [ha] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨h.symm, ha⟩
    · rw [ha] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      exact Or.inl ⟨h.symm, ha⟩
  · right
    rw [ite_f hM] at h
    rw [eM] at hM
    rcases cut_cases y with ha | ⟨a, r1, rfl, ha⟩
    · rw [nosp_dropWhile ha] at h; cases h
    · rw [sp_dropWhile r1 ha] at h
      rw [sp_takeWhile r1 ha] at hM
      simp only at h
      by_cases hT : (r1.takeWhile (· != bSP)).length > (srvLB lim).maxTarget
      · left
        rw [ite_t hT] at h
        rw [sp_takeWhile r1 ha] at h
        rw [eT] at hT
        refine ⟨a, r1, rfl, ha, by omega, hT, ?_⟩
        cases hc : (tokenB a &&
            !((a ++ bSP :: r1).take (a.length + (srvLB lim).maxTarget + 2)).contains bCR)
        · rw [hc] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          exact Or.inr ⟨h.symm, hc⟩
        · rw [hc] at h
          simp only [↓reduceIte, Option.some.injEq] at h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact Or.inl ⟨h.symm, hc.1, hc.2⟩
      · right
        rw [ite_f hT] at h
        rw [eT] at hT
        rcases cut_cases r1 with hb | ⟨b, vv, rfl, hb⟩
        · rw [nosp_dropWhile hb] at h; cases h
        · rw [sp_dropWhile vv hb] at h
          rw [sp_takeWhile vv hb] at hT
          simp only at h
          by_cases hv : vv.length > 8
          · rw [ite_t hv] at h
            simp only [Option.some.injEq] at h
            exact ⟨a, b, vv, rfl, ha, hb, by omega, by omega, hv, h.symm⟩
          · rw [ite_f hv] at h; cases h

theorem flaw_ne_nil (lim : Limits) {y : Bytes} {f : Flaw} (h : flaw (srvLB lim) y = some f) :
    y ≠ [] := by
  rintro rfl
  rw [flaw_nil] at h
  cases h

/-! ## Flaws and the three words of a request-line -/

theorem words_takeWhile {a e m t : Bytes} {v : Version} (hw : Words (a ++ e) m t v) :
    (a.takeWhile (· != bSP)).length ≤ m.length := by
  have hm := token_no tchar_not_sp hw.1
  have e1 : (a ++ e).takeWhile (· != bSP) = m := by
    rw [hw.2.2.2.2.2]
    have : m ++ [bSP] ++ t ++ [bSP] ++ v.render = m ++ bSP :: (t ++ [bSP] ++ v.render) := by simp
    rw [this, sp_takeWhile _ hm]
  have := takeWhile_append_length_ge (· != bSP) a e
  rw [e1] at this
  exact this

/-- A first word over the method limit: every request-line the octets become
has a method over the limit. -/
theorem flaw_method_words (lim : Limits) {y e m t : Bytes} {v : Version}
    (h : flaw (srvLB lim) y = some .method) (hw : Words (y ++ e) m t v) :
    m.length > lim.maxMethod := by
  rcases flaw_cases lim h with ⟨hM, _⟩ | ⟨_, _, _, _, _, _, ⟨e1, _⟩ | ⟨e1, _⟩⟩ |
      ⟨_, _, _, _, _, _, _, _, _, e1⟩
  · have := words_takeWhile hw; omega
  · cases e1
  · cases e1
  · cases e1

/-- A second word over the target limit after a method: every request-line the
octets become has a target over the limit. -/
theorem flaw_target_words (lim : Limits) {y e m t : Bytes} {v : Version}
    (h : flaw (srvLB lim) y = some .target) (hw : Words (y ++ e) m t v) :
    t.length > lim.maxTarget := by
  rcases flaw_cases lim h with ⟨_, ⟨e1, _⟩ | ⟨e1, _⟩⟩ | ⟨a, r1, rfl, ha, _, hT, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, e1⟩
  · cases e1
  · cases e1
  · have hw' : Words (a ++ bSP :: (r1 ++ e)) m t v := by simpa using hw
    obtain ⟨_, hr⟩ := words_method ha hw'
    have h1 := takeWhile_append_length_ge (· != bSP) r1 e
    rw [hr, sp_takeWhile _ hw.2.2.2.1] at h1
    omega
  · cases e1

/-- A request-line with this flaw has no three words, whatever follows. -/
theorem flaw_bad_words (lim : Limits) {y e m t : Bytes} {v : Version}
    (h : flaw (srvLB lim) y = some .bad) : ¬ Words (y ++ e) m t v := by
  intro hw
  have hm := token_no tchar_not_sp hw.1
  have hmall := (token_all hw.1).2
  rcases flaw_cases lim h with ⟨hM, ⟨e1, _⟩ | ⟨_, hall⟩⟩ | ⟨a, r1, rfl, ha, _, _, ⟨e1, _⟩ | ⟨_, hc⟩⟩ |
      ⟨a, b, vv, rfl, ha, hb, _, _, hv, _⟩
  · cases e1
  · -- the first octets of the method are not all tchars
    have e1 : (y ++ e).takeWhile (· != bSP) = m := by
      rw [hw.2.2.2.2.2]
      have : m ++ [bSP] ++ t ++ [bSP] ++ v.render = m ++ bSP :: (t ++ [bSP] ++ v.render) := by
        simp
      rw [this, sp_takeWhile _ hm]
    have hpre : y.take (lim.maxMethod + 1) = (y.takeWhile (· != bSP)).take (lim.maxMethod + 1) := by
      conv => lhs; rw [← List.takeWhile_append_dropWhile (p := (· != bSP)) (l := y)]
      rw [List.take_append_of_le_length (by omega)]
    have hsub : ∀ x ∈ y.takeWhile (· != bSP), x ∈ m := by
      intro x hx
      rw [← e1, List.takeWhile_append]
      split
      · exact List.mem_append_left _ ((List.takeWhile_prefix _).subset hx)
      · exact hx
    have : (y.take (lim.maxMethod + 1)).all isTchar = true := by
      rw [List.all_eq_true]
      intro x hx
      rw [hpre] at hx
      exact List.all_eq_true.mp hmall x (hsub x (List.mem_of_mem_take hx))
    rw [this] at hall
    cases hall
  · cases e1
  · -- the method is a token, so a CR came before the target limit was passed
    have hw' : Words (a ++ bSP :: (r1 ++ e)) m t v := by simpa using hw
    obtain ⟨rfl, _⟩ := words_method ha hw'
    rw [(tokenB_iff m).mpr hw.1, Bool.true_and, Bool.not_eq_false'] at hc
    have hcr : bCR ∈ (m ++ bSP :: r1) ++ e :=
      List.mem_append_left _ (List.mem_of_mem_take (List.contains_iff_mem.mp hc))
    exact words_noCR hw hcr
  · -- more than an HTTP-version after the second SP
    have hw' : Words (a ++ bSP :: (b ++ bSP :: (vv ++ e))) m t v := by simpa using hw
    have h3 := (words_cut ha hb hw').2.2
    have h8 := version_length (v := v)
    rw [h3] at h8
    simp at h8
    omega

/-! ## The settled prefix of a request-line the server will not read -/

/-- The reference stops at a request-line the server will not read: the RFC
reference reads the octets as an unfinished start-line `t ++ [x]`, whose first
octets have the flaw, and the octets before the last have none. -/
theorem start_facts (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes) (f : Flaw)
    (h : (ref (srvLB lim) w).out = .start f) :
    ∃ t x, headOf ch true (w.take (settledAt (srvLB lim) w)) = .inStart (t ++ [x]) ∧
      flaw (srvLB lim) (open_ (t ++ [x])) = some f ∧ flaw (srvLB lim) (open_ t) = none ∧
      x ≠ bLF ∧ bLF ∉ t := by
  cases hf : first (srvLB lim) w with
  | none =>
    rw [ref_none hf] at h
    rcases endVerdict_cases (srvLB lim) w with e | e <;> rw [e] at h <;> cases h
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ref_some hf] at h
    simp only at h
    subst h
    rw [settledAt_some hf]
    obtain ⟨q, x, hp, _, _, ⟨ls, t, hsp, hfl, _⟩, hqn, hv⟩ := settled lim w k _ hf
    rw [hp]
    rcases step lim hsp hqn hv with
      ⟨_, _, e, _⟩ | ⟨hx, hs, f', e, hf1, hf2⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, _, e, _⟩ |
        ⟨_, _, _, e⟩ | ⟨_, _, _, _, hv2⟩
    · cases e
    · cases e
      have hsp' : split (q ++ [x]) = some (ls, t ++ [x]) := by
        rw [split_snoc, hsp, splitStep_other _ _ _ hx]
      have hfl' : ∀ l ∈ fieldLines (srvLB lim) ls, l ≠ [] := by
        rw [not_started_fieldLines lim ls hs]; simp
      exact ⟨t, x, ((bridge_open lim ch hS hsp' hfl').1 hs).1, hf1, hf2, hx,
        (split_shape q ls t hsp).2.1⟩
    · rcases hd with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e
    · cases e
    · cases e
    · rcases hv2 with e | e <;> cases e

theorem open_prefix (T : Bytes) : open_ T <+: T := by
  unfold open_
  split
  · exact List.dropLast_prefix T
  · exact List.prefix_refl T

/-- The start-line of every head the octets grow into: the unfinished line
read so far, without a last CR, and more. -/
theorem start_ext (ch : Choices) (hS : StrictServer ch) {p T : Bytes}
    (hh : headOf ch true p = .inStart T) (hne : open_ T ≠ []) {ext S : Bytes}
    {fls : List Bytes} {rest : Bytes} (hsa : HeadSplitAny ch true (p ++ ext) S fls rest) :
    ∃ e, S = open_ T ++ e := by
  have hc := (headOf_complete_iff ch hS.lf true _ _ _ _).mpr hsa
  obtain ⟨hlf, hleft | ⟨ht, _⟩⟩ := inStart_ext ch true p T hh
  · rw [hleft ext] at hc
    rcases scanHead_ext hlf hc with ⟨e, rfl⟩ | he
    · by_cases hc' : T.getLast? = some bCR
      · rw [open_crlf hc']
        obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hc'
        exact ⟨bCR :: e, by simp⟩
      · rw [open_other hc']
        exact ⟨e, rfl⟩
    · rw [he, open_crlf (by simp)]
      exact ⟨[], by simp⟩
  · exfalso
    apply hne
    rcases ht with rfl | rfl <;> rfl

theorem inStart_left (ch : Choices) {p T : Bytes} (hh : headOf ch true p = .inStart T)
    (hne : open_ T ≠ []) :
    bLF ∉ T ∧ ∀ ext, headOf ch true (p ++ ext) = scanHead (T ++ ext) := by
  obtain ⟨hlf, hleft | ⟨ht, _⟩⟩ := inStart_ext ch true p T hh
  · exact ⟨hlf, hleft⟩
  · exfalso
    apply hne
    rcases ht with rfl | rfl <;> rfl

/-- The octets before the settled one have no flaw: a flawed prefix `z` of the
request-line with no CR is all of it. -/
theorem minimal (lim : Limits) {t z : Bytes} {x : Byte} (hz : z <+: open_ (t ++ [x]))
    (hzf : flaw (srvLB lim) z ≠ none) (hzc : bCR ∉ z) (ht : flaw (srvLB lim) (open_ t) = none) :
    t ++ [x] = z := by
  have hzT : z <+: t ++ [x] := hz.trans (open_prefix _)
  have hzne : z ≠ [] := by
    rintro rfl; exact hzf (flaw_nil lim)
  have hzl := hzT.length_le
  simp only [List.length_append, List.length_singleton] at hzl
  by_cases hle : z.length ≤ t.length
  · have hzt : z <+: t := by
      rw [List.prefix_iff_eq_take] at hzT ⊢
      rw [hzT, List.take_append_of_le_length hle, List.length_take, Nat.min_eq_left hle]
    exfalso
    by_cases hlt : z.length < t.length
    · have hzd : z <+: t.dropLast := by
        rw [List.prefix_iff_eq_take] at hzt ⊢
        rw [hzt, List.length_take, Nat.min_eq_left hle, List.dropLast_eq_take,
          List.take_take, Nat.min_eq_left (by omega)]
      have hdo : t.dropLast <+: open_ t := by
        unfold open_
        split
        · exact List.prefix_refl _
        · exact List.dropLast_prefix t
      obtain ⟨u, hu⟩ := hzd.trans hdo
      cases hzf' : flaw (srvLB lim) z with
      | none => exact hzf hzf'
      | some g =>
        have := flaw_append (srvLB lim) z u g hzf'
        rw [hu, ht] at this
        cases this
    · have e : z = t := hzt.eq_of_length (by omega)
      subst e
      have hc : z.getLast? ≠ some bCR := by
        intro hc
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hc
        exact hzc (by rw [hys]; simp)
      rw [open_other hc] at ht
      exact hzf ht
  · exact (hzT.eq_of_length (by simp; omega)).symm

/-! ## What the flaw makes of the request-lines -/

theorem flaw_target_of (lim : Limits) {a r : Bytes} (ha : a.all (· != bSP) = true)
    (hm : a.length ≤ lim.maxMethod) (hr : r.all (· != bSP) = true) (hl : r.length > lim.maxTarget)
    (htok : tokenB a = true) (hc : bCR ∉ a ++ bSP :: r) :
    flaw (srvLB lim) (a ++ bSP :: r) = some .target := by
  unfold flaw
  simp only
  have eM : (srvLB lim).maxMethod = lim.maxMethod := rfl
  have eT : (srvLB lim).maxTarget = lim.maxTarget := rfl
  rw [sp_takeWhile r ha, ite_f (by rw [eM]; omega), sp_dropWhile r ha]
  simp only
  rw [nosp_takeWhile hr, ite_t (by rw [eT]; omega)]
  have hc' : ((a ++ bSP :: r).take (a.length + (srvLB lim).maxTarget + 2)).contains bCR = false := by
    simp only [List.contains_eq_mem, decide_eq_false_iff_not]
    exact fun hm' => hc (List.mem_of_mem_take hm')
  rw [htok, hc']
  rfl

theorem flaw_method_of (lim : Limits) {z : Bytes} (hall : z.all isTchar = true)
    (hl : z.length = lim.maxMethod + 1) : flaw (srvLB lim) z = some .method := by
  have hsp : z.all (· != bSP) = true := by
    rw [List.all_eq_true] at hall ⊢
    intro y hy
    have := hall y hy
    simp only [bne_iff_ne, ne_eq]
    intro e; rw [e, tchar_not_sp] at this; cases this
  unfold flaw
  simp only
  have eM : (srvLB lim).maxMethod = lim.maxMethod := rfl
  rw [nosp_takeWhile hsp, ite_t (by rw [eM]; omega), List.take_of_length_le (by rw [eM]; omega),
    hall]
  rfl

theorem take_takeWhile {p : Byte → Bool} {y : Bytes} {n : Nat}
    (h : n ≤ (y.takeWhile p).length) : y.take n = (y.takeWhile p).take n := by
  conv => lhs; rw [← List.takeWhile_append_dropWhile (p := p) (l := y)]
  rw [List.take_append_of_le_length h]

/-- A method over the limit at the settled prefix: the start-line read so far
is that many tchars and one more. -/
theorem method_shape (lim : Limits) {t : Bytes} {x : Byte}
    (hf : flaw (srvLB lim) (open_ (t ++ [x])) = some .method)
    (ht : flaw (srvLB lim) (open_ t) = none) :
    (t ++ [x]).all isTchar = true ∧ (t ++ [x]).length = lim.maxMethod + 1 := by
  rcases flaw_cases lim hf with ⟨hM, ⟨_, hall⟩ | ⟨e1, _⟩⟩ | ⟨_, _, _, _, _, _, ⟨e1, _⟩ | ⟨e1, _⟩⟩ |
      ⟨_, _, _, _, _, _, _, _, _, e1⟩
  · have hlen : (open_ (t ++ [x])).length ≥ lim.maxMethod + 1 :=
      Nat.le_trans hM (takeWhile_length_le _ _)
    have hzl : ((open_ (t ++ [x])).take (lim.maxMethod + 1)).length = lim.maxMethod + 1 := by
      rw [List.length_take]; omega
    have hzc : bCR ∉ (open_ (t ++ [x])).take (lim.maxMethod + 1) := by
      intro hm
      have := List.all_eq_true.mp hall _ hm
      rw [tchar_not_cr] at this
      cases this
    have e := minimal lim (List.take_prefix _ _)
      (by rw [flaw_method_of lim hall hzl]; simp) hzc ht
    rw [e]
    exact ⟨hall, hzl⟩
  · cases e1
  · cases e1
  · cases e1
  · cases e1

/-- A target over the limit at the settled prefix: the start-line read so far
is a token, SP, and that many octets with no SP and one more, with no CR. -/
theorem target_shape (lim : Limits) {t : Bytes} {x : Byte}
    (hf : flaw (srvLB lim) (open_ (t ++ [x])) = some .target)
    (ht : flaw (srvLB lim) (open_ t) = none) :
    ∃ a r, t ++ [x] = a ++ bSP :: r ∧ a.all (· != bSP) = true ∧ tokenB a = true ∧
      r.all (· != bSP) = true ∧ r.length > lim.maxTarget ∧ bCR ∉ a ++ bSP :: r := by
  rcases flaw_cases lim hf with ⟨_, ⟨e1, _⟩ | ⟨e1, _⟩⟩ |
      ⟨a, r1, hy, ha, hm, hT, ⟨_, htok, hc⟩ | ⟨e1, _⟩⟩ | ⟨_, _, _, _, _, _, _, _, _, e1⟩
  · cases e1
  · cases e1
  · have hz : (open_ (t ++ [x])).take (a.length + lim.maxTarget + 2) =
        a ++ bSP :: r1.take (lim.maxTarget + 1) := by
      rw [hy, show a.length + lim.maxTarget + 2 = a.length + (lim.maxTarget + 2) by omega,
        List.take_length_add_append]
      rfl
    have hr : (r1.take (lim.maxTarget + 1)).all (· != bSP) = true := by
      rw [take_takeWhile (p := (· != bSP)) (by omega)]
      rw [List.all_eq_true]
      intro y hy
      exact List.all_eq_true.mp (takeWhile_all_self _ r1) y (List.mem_of_mem_take hy)
    have hrl : (r1.take (lim.maxTarget + 1)).length = lim.maxTarget + 1 := by
      rw [List.length_take]
      have := takeWhile_length_le (· != bSP) r1
      omega
    have hzc : bCR ∉ a ++ bSP :: r1.take (lim.maxTarget + 1) := by
      rw [← hz]
      simpa using hc
    have e := minimal lim (z := a ++ bSP :: r1.take (lim.maxTarget + 1))
      (by rw [← hz]; exact List.take_prefix _ _)
      (by rw [flaw_target_of lim ha hm hr (by omega) htok hzc]; simp) hzc ht
    exact ⟨a, _, e, ha, htok, hr, by omega, hzc⟩
  · cases e1
  · cases e1

end Http1Rfc.Lines

#print axioms Http1Rfc.Lines.flaw_cases
#print axioms Http1Rfc.Lines.flaw_method_words
#print axioms Http1Rfc.Lines.flaw_target_words
#print axioms Http1Rfc.Lines.flaw_bad_words
#print axioms Http1Rfc.Lines.start_facts
#print axioms Http1Rfc.Lines.start_ext
#print axioms Http1Rfc.Lines.minimal
#print axioms Http1Rfc.Lines.method_shape
#print axioms Http1Rfc.Lines.target_shape
