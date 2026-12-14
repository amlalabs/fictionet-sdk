import Http1BridgeLinesRefJudge.Prefix

namespace Http1BridgeLinesModel

open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts
open Http1Bridge (fieldByte)

set_option autoImplicit false

/-! ## The window used up -/

/-- What the loop's last turn gives when the window is used up. -/
def Judged (B : LB) (w : Bytes) (s : MS) (r : Out × MS) : Prop :=
  (Final B w r ∧ r.1 ≠ .bareLF ∧ r.2.pos = s.pos) ∨
    (r.1 = .more ∧ first B w = none ∧ Ready B w r.2 ∧ r.2.pos = w.length ∧
      foundOf B r = refRows B w)

/-- `judge` of a head counted whole before its start-line ends, or of a
field section. -/
theorem judge_limit (B : LB) (hB : Shape B) (w : Bytes) (s : MS) (hinv : Inv B w s)
    (hsw : s.started = true ∨ B.whole = true) (hJ : ¬ (s.started = false ∧ B.words = true))
    (hge : window B w s ≤ s.pos) :
    Judged B w s (judge B w s (window B w s)) := by
  have hinv0 := hinv.1
  obtain ⟨hle, habs, _, _, _, _, hlast⟩ := hinv0
  rw [abs_iff] at habs
  obtain ⟨ls, t, hsplit, hp, hl, hph, hlso, _⟩ := habs
  have htl : (w.take s.pos).length = s.pos := by simp; omega
  have hlen := split_length _ _ _ hsplit
  rw [htl] at hl hlen
  have hc : ¬ (!s.started && B.words) = true := by
    intro h; simp at h; exact hJ h
  unfold judge
  rw [ite_f hc]
  -- the three outcomes of `judge` on these octets
  have hres : ∀ r : Out × MS, r.2 = s →
      (r.1 = .tooLarge → (s.sect + B.maxSection + 1 ≤ s.pos ∧
          ¬ (B.countsEnd = false ∧ s.phase = .cr ∧ s.line + 1 = s.pos ∧ s.bare = false ∧
            s.sect + B.maxSection + 1 = s.pos)) ∨
        Http1BridgeLinesModel.lineOver B s (length s) (octet w s.line) = true) →
      ((r.1 = .tooLarge ∧ (first B (w.take s.pos) = some (s.pos, .tooLarge) ∨
          (s.pos < w.length ∧ first B (w.take (s.pos + 1)) = some (s.pos + 1, .tooLarge) ∧
            ∃ ls' u, split (w.take (s.pos + 1)) = some (ls', u) ∧ u ≠ [] ∧ LsOk B ls' s))) ∨
        (s.pos = w.length ∧ NoDec B w w.length ∧
          r.1 = (if started B ls && Http1BridgeLinesFacts.lineOver B ls t then .tooLarge else .more))) →
      Judged B w s r := by
    intro r hr2 hwhy hcase
    obtain ⟨o, s'⟩ := r
    simp only at hr2 hcase hwhy
    rw [hr2]
    have hhalt : Halt B w (o, s) := by
      refine ⟨fun n hn => ?_, fun _ ho => ⟨hinv.1, fun hb hlc => Or.inr (hinv.2 hb hlc).2,
        fun hb => ?_, hwhy⟩⟩
      · rcases hcase with ⟨ho, -⟩ | ⟨-, -, ho⟩
        · rw [ho] at hn; simp at hn
        · rw [ho] at hn; split at hn <;> simp at hn
      · rcases hcase with ⟨ho', -⟩ | ⟨-, -, ho'⟩
        · rw [ho'] at hb; simp at hb
        · rw [ho'] at hb; split at hb <;> simp at hb
    rcases hcase with ⟨ho, hA | ⟨hpw, hf, ls', u, hs', hu, hls'⟩⟩ | ⟨hpw, hn, ho⟩
    · subst ho
      left
      refine ⟨⟨by simp, ?_, fun n hn => by simp at hn, hhalt⟩, by simp, rfl⟩
      rw [refRows_of_first B w _ _ (first_w B w _ _ _ hA), found_eq B ls _ s hlso,
        linesAt_placed B _ ls t _ hsplit (Or.inr rfl) hlast (Or.inr (verdict_first B _ _
          (by rw [htl]; exact hA)))]
    · subst ho
      left
      refine ⟨⟨by simp, ?_, fun n hn => by simp at hn, hhalt⟩, by simp, rfl⟩
      have hlp : (w.take (s.pos + 1)).length = s.pos + 1 := by simp; omega
      rw [refRows_of_first B w _ _ (first_w B w _ _ _ hf), found_eq B ls' _ s hls',
        linesAt_placed B _ ls' _ _ hs' (Or.inr rfl)
          (lastOk_of_open B _ ls' _ hs' hu)
          (Or.inr (verdict_first B _ _ (by rw [hlp]; exact hf)))]
    · have hw : w.take s.pos = w := by rw [hpw]; exact List.take_length
      have hfn : first B w = none := (first_none_iff B w).mpr hn
      have hend : endVerdict B w = (if started B ls && Http1BridgeLinesFacts.lineOver B ls t then
          .tooLarge else .more) := by
        unfold endVerdict; rw [← hw, hsplit]
      have hrr : refRows B w = foundOf B (o, s) := by
        rw [refRows_of_none B w hfn, found_eq B ls _ s hlso, hend, ← ho]
        have hlast' : LastOk B w := by rw [← hw]; exact hlast
        have hsplit' : split w = some (ls, t) := by rw [← hw]; exact hsplit
        rw [linesAt_placed B w ls t _ hsplit' (by rw [ho]; split <;> simp) hlast'
          (Or.inl (verdict_none_of_noDec B w hn))]
      by_cases hm : o = .more
      · subst hm
        right
        refine ⟨rfl, hfn, ?_, hpw, hrr.symm⟩
        apply ready_of B w s hinv.1 hpw hn
        · intro h1 h2; exact absurd ⟨h1, h2⟩ hJ
        · intro hbp hlc
          rw [← hw] at hlc
          have := (hinv.2 hbp hlc).2
          obtain ⟨x, hx, _⟩ := this
          rw [List.getElem?_eq_none (by omega)] at hx; cases hx
      · left
        refine ⟨⟨hm, hrr.symm, fun n hn' => ?_, hhalt⟩, ?_, rfl⟩
        · rw [ho] at hn'; split at hn' <;> simp at hn'
        · rw [ho]; split <;> simp
  have hncr : ¬ (!s.started) = true ↔ s.started = true := by simp
  rcases limit_cases B hB w s hinv hsw hge with ⟨hA, hso⟩ | ⟨hpw, hn, hso⟩ |
    ⟨hpw, hf, hso, ls', hs', x, hx, hxlf⟩
  · by_cases hs : s.started = true
    · rw [ite_f (hncr.mpr hs), ite_t hso]
      exact hres _ rfl (fun _ => Or.inl (sectionOver_halt B s _ hso hge))
        (Or.inl ⟨rfl, Or.inl hA⟩)
    · rw [ite_t (by simpa using hs), ite_t hso]
      exact hres _ rfl (fun _ => Or.inl (sectionOver_halt B s _ hso hge))
        (Or.inl ⟨rfl, Or.inl hA⟩)
  · by_cases hs : s.started = true
    · have hlo := lineOver_open B w s ls t hsplit hle hl hph hlso.2.2.2.1 (by omega)
      rw [ite_f (hncr.mpr hs), ite_f (by simp [hso]), hlo]
      have hstl : started B ls = true := by rw [← hlso.2.1]; exact hs
      split
      · rename_i ho
        exact hres _ rfl (fun _ => Or.inr (by rw [hlo]; exact ho))
          (Or.inr ⟨hpw, hn, by simp [hstl, ho]⟩)
      · rename_i ho
        exact hres _ rfl (fun h => by simp at h) (Or.inr ⟨hpw, hn, by simp [hstl, ho]⟩)
    · have hstl : started B ls = false := by rw [← hlso.2.1]; simpa using hs
      rw [ite_t (by simpa using hs), ite_f (by simp [hso])]
      exact hres _ rfl (fun h => by simp at h) (Or.inr ⟨hpw, hn, by simp [hstl]⟩)
  · have hls' : ls' = ls := by
      rw [hsplit] at hs'; simp only [Option.some.injEq, Prod.mk.injEq] at hs'; exact hs'.1.symm
    subst hls'
    have hsp : split (w.take (s.pos + 1)) = some (ls', [bCR] ++ [x]) := by
      rw [take_succ_of w _ x hx, split_snoc, hs', splitStep_other _ _ _ hxlf]
    have hC : first B (w.take s.pos) = some (s.pos, .tooLarge) ∨
        (s.pos < w.length ∧ first B (w.take (s.pos + 1)) = some (s.pos + 1, .tooLarge) ∧
          ∃ ls' u, split (w.take (s.pos + 1)) = some (ls', u) ∧ u ≠ [] ∧ LsOk B ls' s) :=
      Or.inr ⟨hpw, hf, ls', _, hsp, by simp, hlso⟩
    by_cases hs : s.started = true
    · rw [ite_f (hncr.mpr hs), ite_t hso]
      exact hres _ rfl (fun _ => Or.inl (sectionOver_halt B s _ hso hge))
        (Or.inl ⟨rfl, hC⟩)
    · rw [ite_t (by simpa using hs), ite_t hso]
      exact hres _ rfl (fun _ => Or.inl (sectionOver_halt B s _ hso hge))
        (Or.inl ⟨rfl, hC⟩)

theorem crOk_first (y : Bytes) (line : Nat) : CrOk y line (some (line + (beforeCr y).length)) := by
  simp only [CrOk]
  refine ⟨by omega, ?_, fun h => ?_⟩
  · rw [show line + (beforeCr y).length - line = (beforeCr y).length by omega]
    have : y.take (beforeCr y).length = beforeCr y := by
      unfold beforeCr; exact take_length_takeWhile' _ _
    rw [this]; exact beforeCr_not_mem y
  · rw [show line + (beforeCr y).length - line = (beforeCr y).length by omega] at h ⊢
    by_cases hm : bCR ∈ y
    · exact beforeCr_at y hm
    · rw [beforeCr_of_not_mem y hm] at h; omega

theorem beforeCr_snoc_cr (l : Bytes) : beforeCr (l ++ [bCR]) = beforeCr l := by
  by_cases hm : bCR ∈ l
  · exact beforeCr_append l _ hm
  · rw [beforeCr_cr l hm, beforeCr_of_not_mem l hm]

/-- Where the first CR of the unfinished line is, as `crAt` says. -/
theorem crOk_crAt (t : Bytes) (s : MS) (hph : PhaseOk t s) (y : Bytes) (hy : y <+: t)
    (hyc : s.phase = .cr → y = t.dropLast) (hyb : s.phase = .bare → y = t) :
    CrOk y s.line (crAt s) := by
  unfold PhaseOk at hph
  unfold crAt
  cases hp : s.phase <;> rw [hp] at hph <;> simp only [CrOk]
  · intro hm
    have := List.all_eq_true.mp hph.1 bCR (hy.subset hm)
    rw [fieldByte_cr] at this; cases this
  · exact fun hm => hph.1 (hy.subset hm)
  · obtain ⟨hlast, hfc, _, _⟩ := hph
    obtain ⟨l, rfl⟩ : ∃ l, t = l ++ [bCR] := List.getLast?_eq_some_iff.mp hlast
    rw [hyc hp, List.dropLast_concat, hfc, beforeCr_snoc_cr]
    exact crOk_first l s.line
  · obtain ⟨_, _, hfc, _⟩ := hph
    rw [hyb hp, hfc]
    exact crOk_first t s.line

theorem split_take_some (w : Bytes) (n k : Nat) (x : List Bytes × Bytes)
    (h : split (w.take n) = some x) (hk : k ≤ n) : ∃ y, split (w.take k) = some y := by
  have hpre : w.take n = w.take k ++ (w.take n).drop k := by
    have := List.take_append_drop (i := k) (l := w.take n)
    rw [List.take_take, Nat.min_eq_left hk] at this
    exact this.symm
  rw [hpre] at h
  obtain ⟨a, b, hab⟩ := split_some_of_append _ _ _ _ h
  exact ⟨_, hab⟩

/-- A request-line flaw that settled a prefix: what the reference reports. -/
theorem refRows_start (B : LB) (w : Bytes) (n k : Nat) (f : Flaw) (x : List Bytes × Bytes)
    (hn : split (w.take n) = some x) (hf : first B (w.take n) = some (k, .start f)) :
    refRows B w = (.start f, none, []) := by
  have hk := ((first_some_iff B _ k _).mp hf).2.1
  simp only [List.length_take] at hk
  obtain ⟨y, hy⟩ := split_take_some w n k x hn (by omega)
  rw [refRows_of_first B w _ _ (first_w B w _ _ _ hf), linesAt_start_of_some B _ _ _ hy]
  rfl

theorem take_startLength (t : Bytes) (s : MS)
    (hsl : startLength s = (if s.phase = .cr then t.length - 1 else t.length)) :
    t.take (startLength s) = (if s.phase = .cr then t.dropLast else t) := by
  rw [hsl]
  split
  · rw [List.dropLast_eq_take]
  · exact List.take_length

/-- `judge` of a request-line before it ends: its words. -/
theorem judge_words (B : LB) (hB : Shape B) (w : Bytes) (s : MS) (hinv : Inv B w s)
    (hJ : s.started = false ∧ B.words = true) (hge : window B w s ≤ s.pos) :
    Judged B w s (judge B w s (window B w s)) := by
  obtain ⟨hns, hwd⟩ := hJ
  have hinv0 := hinv.1
  obtain ⟨hle, habs, hpend, hsp2, _, hrw, hlast⟩ := hinv0
  have habs' := habs
  rw [abs_iff] at habs'
  obtain ⟨ls, t, hsplit, hp, hl, hph, hlso, hwo⟩ := habs'
  have htl : (w.take s.pos).length = s.pos := by simp; omega
  have hlen := split_length _ _ _ hsplit
  rw [htl] at hl hlen
  have hstl : started B ls = false := by rw [← hlso.2.1]; exact hns
  obtain ⟨hsl, hskls, _, _⟩ := not_started_shape B ls hstl
  have hwh : B.whole = false := profile_words B hB hsl hwd
  obtain ⟨w1, w2, w3, w4, w5⟩ := hwo hstl hwd
  have hslt : startLength s = (if s.phase = .cr then t.length - 1 else t.length) := by
    by_cases hc : s.phase = .cr <;> simp [startLength, hc] <;> omega
  have hslle : startLength s ≤ t.length := by rw [hslt]; split <;> omega
  have htr := t_range w s.pos ls t hsplit hle
  rw [← hl] at htr
  have hy : range w s.line (s.line + startLength s) = t.take (startLength s) := by
    rw [htr]; exact range_prefix w s.line s.pos _ (by omega)
  have hwu : s.wordsAt ≤ s.line + startLength s := w2
  have hws : WS w s.line s := by
    refine ⟨w1, ?_, ?_, ?_⟩
    · rw [← range_take_eq w _ _ s.pos (by omega)]; exact w3
    · rw [← range_take_eq w _ _ s.pos (by omega)]; exact w4
    · rw [← range_take_eq w _ _ s.pos (by omega)]; exact w5
  have hcr : CrOk (range w s.line (s.line + startLength s)) s.line (crAt s) := by
    rw [hy]
    apply crOk_crAt t s hph _ (List.take_prefix _ _)
    · intro hc; rw [take_startLength t s hslt, ite_t hc]
    · intro hb; rw [take_startLength t s hslt, ite_f (by rw [hb]; decide)]
  have hfl := words_flaw B w (s.line + startLength s) s.line (by omega) s hws hwu (crAt s) hcr
  have hopy : open_ t <+: t.take (startLength s) := by
    rw [take_startLength t s hslt]
    split
    · rename_i hc
      unfold PhaseOk at hph; rw [hc] at hph
      unfold open_; rw [ite_t (by simp [hph.1])]
    · exact open_prefix t
  unfold judge
  rw [ite_t (by simp [hns, hwd])]
  simp only [words_line, crAt_words]
  rw [hfl, hy]
  rcases hpend with hn | ⟨_, _, k, f, hf⟩ | ⟨h1, _, _⟩
  · -- nothing settled: the request-line so far has no flaw
    have hfo : flaw B (open_ t) = none := by
      by_cases ht : t = []
      · rw [ht, open_nil, flaw_nil]
      · have ht1 := List.length_pos_iff.mpr ht
        have hv := hn (w.take s.pos).length (by rw [htl]; omega) le_rfl
        rw [List.take_length, verdictAt_open B _ ls t hsplit ht] at hv
        unfold openVerdict at hv
        rw [hstl, hwh, ite_f (by simp), ite_t hwd] at hv
        cases hfl : flaw B (open_ t) with
        | none => rfl
        | some g => rw [hfl] at hv; cases hv
    have hpw : s.pos = w.length := by
      by_contra hne
      have hwe := window_eq B w s
      have he0 : e0 B s = s.line + B.maxMethod + B.maxTarget + 12 := by
        unfold e0; simp [hns, hwh]
      rw [he0] at hwe
      have hlong : s.line + B.maxMethod + B.maxTarget + 12 ≤ s.pos := by
        split at hwe <;> omega
      have hol : B.maxMethod + B.maxTarget + 11 ≤ (open_ t).length := by
        unfold open_; split <;> (try simp) <;> omega
      exact flaw_long B _ hol hfo
    have hw : w.take s.pos = w := by rw [hpw]; exact List.take_length
    have hnw : NoDec B w w.length := by
      have h' := hn; rw [hw] at h'; exact h'
    have hnb : s.phase = .bare → (w.take s.pos).getLast? ≠ some bCR := by
      intro hb hlc
      obtain ⟨x, hx, _⟩ := (hinv.2 hb hlc).2
      rw [List.getElem?_eq_none (by omega)] at hx; cases hx
    have hyo : t.take (startLength s) = open_ t := by
      rw [take_startLength t s hslt]
      have hph' := hph
      unfold PhaseOk at hph'
      split
      · rename_i hc
        rw [hc] at hph'
        unfold open_; rw [ite_t (by simp [hph'.1])]
      · rename_i hc
        unfold open_
        rw [ite_f]
        intro hlc
        have hlc' : t.getLast? = some bCR := by simpa using hlc
        cases hp' : s.phase <;> rw [hp'] at hph'
        · have := List.all_eq_true.mp hph'.1 bCR (List.mem_of_getLast? hlc')
          rw [fieldByte_cr] at this; cases this
        · exact hph'.1 (List.mem_of_getLast? hlc')
        · exact hc hp'
        · apply hnb hp'
          rw [(split_shape _ _ _ hsplit).1, List.getLast?_append, hlc']
          rfl
    rw [hyo, hfo]
    right
    have hfn : first B w = none := (first_none_iff B w).mpr hnw
    have hsplit' : split w = some (ls, t) := by rw [← hw]; exact hsplit
    obtain ⟨hws', hge', hle', hfull⟩ :=
      words_ws w (s.line + startLength s) s.line (by omega) s hws hwu
    generalize hs' : words w (s.line + startLength s) s = s' at hws' hge' hle' hfull
    have hpos' : s'.pos = s.pos := by rw [← hs']; simp
    have hline' : s'.line = s.line := by rw [← hs']; simp
    have hsl' : startLength s' = startLength s := by rw [← hs']; exact startLength_words _ _ _
    have hph' : PhaseOk t s' := by rw [← hs']; exact (phaseOk_words _ _ _ _).mpr hph
    have hls' : LsOk B ls s' := by rw [← hs']; exact (lsOk_words _ _ _ _ _).mpr hlso
    have hsp' : s'.spaces ≤ 2 := by rw [← hs']; exact words_spaces_le w _ s hsp2
    have hrw' : 3 * s'.rows.length + s'.sect ≤ s'.line := by rw [← hs']; simpa using hrw
    have hst' : s'.started = false := by rw [← hs']; simpa using hns
    have hphase' : s'.phase = s.phase := by rw [← hs']; simp
    refine ⟨rfl, hfn, ?_, by rw [hpos', hpw], ?_⟩
    · have hab : Abs B w s' := by
        rw [abs_iff]
        refine ⟨ls, t, hsplit', by rw [hpos', hpw], by rw [hline', hl, hpw], hph', hls', ?_⟩
        intro _ _
        obtain ⟨v1, v2, v3, v4⟩ := hws'
        simp only [hline', hsl']
        exact ⟨v1, hle', v2, v3, v4⟩
      refine ⟨hab, hnw, ?_, ?_, hsp', fun _ h => absurd (h.symm.trans hwd) Bool.false_ne_true,
        hrw'⟩
      · -- no SP was passed unsearched
        intro _ _ hsp
        rw [hfull hsp]
        have hJ := (split_shape _ _ _ hsplit).1
        have hj : (joinLines ls).length = s.line := by
          have := congrArg List.length hJ; simp at this; omega
        rw [← hw, hJ, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append, show s.line + startLength s - (joinLines ls).length = startLength s by
            omega, hslt]
        split
        · rename_i hc
          have hph'' := hph
          unfold PhaseOk at hph''; rw [hc] at hph''
          obtain ⟨l, hl'⟩ := List.getLast?_eq_some_iff.mp hph''.1
          rw [hl']
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            List.drop_left', List.mem_singleton]
          decide
        · simp
      · intro hb hlc
        apply hnb (by rw [← hphase']; exact hb)
        rw [hw]; exact hlc
    · rw [found_eq B ls _ _ hls', refRows_of_none B w hfn]
      have hend : endVerdict B w = .more := by
        simp [endVerdict, hsplit', hstl]
      rw [hend, linesAt_placed B w ls t _ hsplit' (Or.inl rfl) (by rw [← hw]; exact hlast)
        (Or.inl (verdict_none_of_noDec B w hnw))]
  · -- a flaw already settled the octets
    have hft := first_start_flaw B _ ls t k f hsplit hstl hf
    rw [flaw_mono B _ _ f hft hopy]
    left
    refine ⟨⟨by simp, ?_, fun n hn => by simp at hn,
      fun n hn => by simp at hn, fun _ ho => by simp at ho⟩, by simp, by simp⟩
    rw [refRows_start B w s.pos k f _ hsplit hf]
    have hrows0 : s.rows = [] := by rw [hlso.2.2.2.2.2, placed_not_started B ls hstl]; rfl
    simp [foundOf, hns, hrows0]
  · rcases h1 with h | h
    · rw [hns] at h; cases h
    · rw [hwh] at h; cases h

/-- `judge`, when the loop's window is used up. -/
theorem judge_ref (B : LB) (hB : Shape B) (w : Bytes) (s : MS) (hinv : Inv B w s)
    (hge : window B w s ≤ s.pos) : Judged B w s (judge B w s (window B w s)) := by
  by_cases hJ : s.started = false ∧ B.words = true
  · exact judge_words B hB w s hinv hJ hge
  · apply judge_limit B hB w s hinv _ hJ hge
    by_cases hs : s.started = true
    · exact Or.inl hs
    · right
      have hs' : s.started = false := by simpa using hs
      have hwd : B.words = false := by
        cases h : B.words
        · rfl
        · exact absurd ⟨hs', h⟩ hJ
      have habs := hinv.1.2.1
      rw [abs_iff] at habs
      obtain ⟨ls, t, _, _, _, _, hlso, _⟩ := habs
      have hstl : started B ls = false := by rw [← hlso.2.1]; exact hs'
      obtain ⟨hsl, _, _, _⟩ := not_started_shape B ls hstl
      exact profile_whole B hB hsl hwd

/-! ## An LF with no CR before it -/

/-- What `lines` does after its loop stops at an LF with no CR before it. -/
def bareEnd (B : LB) (w : Bytes) (s : MS) : Out × MS :=
  if !s.started && B.words then
    match startFlaw B w (words w s.pos s) (words w s.pos s).line s.pos
        (crAt (words w s.pos s)) with
    | some f => (.start f, words w s.pos s)
    | none => (.bareLF, words w s.pos s)
  else if s.started && !B.lfFirst then
    if sectionOver B s (s.pos + 1) then (.bareLFOver, s)
    else if lineOver B s (length s) (octet w s.line) then (.bareLFOver, s)
    else (.bareLF, s)
  else (.bareLF, s)

theorem linesF_eq (B : LB) (w : Bytes) (L n : Nat) (s : MS) :
    linesF B w L n s =
      (match loop B w L n s with
        | (.bareLF, s') => bareEnd B w s'
        | r => r) := by
  unfold linesF
  generalize loop B w L n s = r
  obtain ⟨o, s'⟩ := r
  cases o <;> simp only [bareEnd, words_pos]
  split
  · cases startFlaw B w (words w s'.pos s') (words w s'.pos s').line s'.pos
      (crAt (words w s'.pos s')) <;> rfl
  · rfl

theorem linesAt_bare (B : LB) (p : Bytes) (ls : List Bytes) (t : Bytes) (v : Out)
    (h : split p = some (ls, t)) (ht : t.getLast? ≠ some bCR) :
    linesAt B (p ++ [bLF]) v = placed B ls := by
  unfold linesAt
  rw [split_snoc, h, splitStep_bare _ _ ht]
  simp [h]

/-- At an LF with no CR before it, `lines` settles the section as the
reference does. -/
theorem bare_ref (B : LB) (w : Bytes) (s : MS) (hb : BareAt B w s) :
    Final B w (bareEnd B w s) ∧ (bareEnd B w s).2.pos = s.pos := by
  obtain ⟨hinv0, hopen, hlf, hncr, ls, t, hsplit, hlastt⟩ := hb
  have hinv0c := hinv0
  obtain ⟨hle, habs, _, _, _, _, _⟩ := hinv0
  rw [abs_iff] at habs
  obtain ⟨ls', t', hsplit', hp, hl, hph, hlso, hwo⟩ := habs
  rw [hsplit] at hsplit'
  simp only [Option.some.injEq, Prod.mk.injEq] at hsplit'
  obtain ⟨rfl, rfl⟩ := hsplit'
  have htl : (w.take s.pos).length = s.pos := by simp; omega
  have hlen := split_length _ _ _ hsplit
  rw [htl] at hl hlen
  have hposw : s.pos < w.length := by
    rcases Nat.lt_or_ge s.pos w.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hlf; cases hlf
  have hP : w.take (s.pos + 1) = w.take s.pos ++ [bLF] := take_succ_of w _ _ hlf
  have hvP : verdictAt B (w.take (s.pos + 1)) = some (bareVerdict B ls t) := by
    rw [hP]; exact verdictAt_bare B _ ls t hsplit hlastt
  have hlinesP : ∀ v, linesAt B (w.take (s.pos + 1)) v = placed B ls := by
    intro v; rw [hP]; exact linesAt_bare B _ ls t v hsplit hlastt
  have htr := t_range w s.pos ls t hsplit hle
  rw [← hl] at htr
  -- where the scanner stops, at the LF
  have hbh : ∀ o : Out, (o = .bareLF ∨ o = .bareLFOver) → Halt B w (o, s) := by
    intro o ho
    refine ⟨fun n hn => by rcases ho with rfl | rfl <;> simp at hn, fun _ _ =>
      ⟨hinv0c, fun hb hlc => ?_, fun _ => ⟨hlf, hncr⟩, fun ht => by
        rcases ho with rfl | rfl <;> simp at ht⟩⟩
    exfalso
    have hcrt : bCR ∈ t := by
      unfold PhaseOk at hph; rw [hb] at hph; exact hph.2.1
    have hpos1 : 1 ≤ s.pos := by
      have := List.length_pos_iff.mpr (List.ne_nil_of_mem hcrt); omega
    rw [take_last w _ hpos1 hle, ← last_t w s.pos ls t hsplit hle (List.ne_nil_of_mem hcrt)] at hlc
    exact hlastt hlc
  have hslt : startLength s = s.pos - s.line := by unfold startLength; simp [hncr]
  have hopt : open_ t = t := by
    unfold open_; rw [ite_f (by simpa using hlastt)]
  -- the request-line's words, when it is not read
  have hwf : s.started = false → B.words = true →
      startFlaw B w (words w s.pos s) (words w s.pos s).line s.pos (crAt (words w s.pos s)) =
        flaw B t := by
    intro hns hwd
    have hstl : started B ls = false := by rw [← hlso.2.1]; exact hns
    obtain ⟨w1, w2, w3, w4, w5⟩ := hwo hstl hwd
    have hws : WS w s.line s := by
      refine ⟨w1, ?_, ?_, ?_⟩
      · rw [← range_take_eq w _ _ s.pos (by rw [hslt] at w2; omega)]; exact w3
      · rw [← range_take_eq w _ _ s.pos (by rw [hslt] at w2; omega)]; exact w4
      · rw [← range_take_eq w _ _ s.pos (by rw [hslt] at w2; omega)]; exact w5
    rw [words_line, crAt_words]
    have hcr : CrOk (range w s.line s.pos) s.line (crAt s) := by
      rw [← htr]
      exact crOk_crAt t s hph t (List.prefix_refl _) (fun h => absurd h hncr) (fun _ => rfl)
    rw [words_flaw B w s.pos s.line (by omega) s hws (by rw [hslt] at w2; omega) (crAt s) hcr,
      ← htr]
  have hrows0 : s.started = false → s.rows = [] := by
    intro hns
    rw [hlso.2.2.2.2.2, placed_not_started B ls (by rw [← hlso.2.1]; exact hns)]; rfl
  rcases hopen with hn | ⟨hns, hwd, k, f, hf⟩
  · -- the LF settles the section
    have hf := first_snoc_none B _ bLF ((first_none_iff B _).mpr hn)
    rw [← hP, hvP, htl] at hf
    have hrr : refRows B w = (bareVerdict B ls t, (placed B ls).1.map (fun p => rowM p.1 p.2),
        (placed B ls).2.map (fun p => rowM p.1 p.2)) := by
      rw [refRows_of_first B w _ _ (first_w B w _ _ _ (by simpa using hf)), hlinesP]
    unfold bareVerdict at hrr
    unfold bareEnd
    by_cases hJ : s.started = false ∧ B.words = true
    · obtain ⟨hns, hwd⟩ := hJ
      have hstl : started B ls = false := by rw [← hlso.2.1]; exact hns
      obtain ⟨hsl, _, _, _⟩ := not_started_shape B ls hstl
      rw [ite_t (by simp [hns, hwd]), hwf hns hwd]
      rw [ite_t (by simp [hsl, hwd, hstl])] at hrr
      cases hfl : flaw B t with
      | none =>
        refine ⟨⟨by simp, ?_, fun n hn => by simp at hn,
          fun n hn => by simp at hn, fun hst _ => by simp [hns] at hst⟩, by simp⟩
        rw [hrr, found_eq B ls _ _ ((lsOk_words _ _ _ _ _).mpr hlso)]
        simp [hfl]
      | some g =>
        refine ⟨⟨by simp, ?_, fun n hn => by simp at hn,
          fun n hn => by simp at hn, fun _ ho => by simp at ho⟩, by simp⟩
        rw [hrr, found_eq B ls _ _ ((lsOk_words _ _ _ _ _).mpr hlso)]
        simp [hfl]
    · have hc : ¬ (!s.started && B.words) = true := by simpa using hJ
      rw [ite_f hc]
      have hc2 : ¬ (B.startLine && B.words && !started B ls) = true := by
        rw [← hlso.2.1]; simp only [Bool.and_eq_true, Bool.not_eq_true']
        intro ⟨⟨_, h2⟩, h3⟩; exact hJ ⟨h3, h2⟩
      rw [ite_f hc2] at hrr
      by_cases hs2 : (s.started && !B.lfFirst) = true
      · rw [ite_t hs2]
        have hs2' : (started B ls && !B.lfFirst) = true := by rw [← hlso.2.1]; exact hs2
        have hso : sectionOver B s (s.pos + 1) =
            decide (off ls ls.length + t.length + 1 - sec B ls > B.maxSection) := by
          rw [sectionOver_eq, ite_f (by intro h; exact hncr h.2.1), ← hlso.2.2.1]
          congr 2; omega
        have hlo := lineOver_open B w s ls t hsplit hle hl hph hlso.2.2.2.1 (by omega)
        rw [hso, hlo]
        have key : ∀ (o : Out), o = (if (started B ls && !B.lfFirst &&
            (decide (off ls ls.length + t.length + 1 - sec B ls > B.maxSection) ||
              Http1BridgeLinesFacts.lineOver B ls t)) = true then .bareLFOver else .bareLF) →
            Final B w (o, s) ∧ (o, s).2.pos = s.pos := by
          intro o ho
          refine ⟨⟨by rw [ho]; split <;> simp, ?_, fun n hn => by rw [ho] at hn; split at hn <;>
            simp at hn, hbh o (by rw [ho]; split <;> simp)⟩, rfl⟩
          rw [hrr, found_eq B ls _ _ hlso, ← ho]
        split
        · rename_i h1; exact key _ (by simp [hs2', h1])
        · rename_i h1
          split
          · rename_i h2; exact key _ (by simp [hs2', h1, h2])
          · rename_i h2; exact key _ (by simp [hs2', h1, h2])
      · rw [ite_f hs2]
        have hs2' : ¬ (started B ls && !B.lfFirst) = true := by rw [← hlso.2.1]; exact hs2
        refine ⟨⟨by simp, ?_, fun n hn => by simp at hn, hbh _ (Or.inl rfl)⟩, rfl⟩
        rw [hrr, found_eq B ls _ _ hlso]
        rw [ite_f (by rw [Bool.and_eq_true]; exact fun h => hs2' h.1)]
  · -- a flaw settled the octets before
    have hft := first_start_flaw B _ ls t k f hsplit (by rw [← hlso.2.1]; exact hns) hf
    rw [hopt] at hft
    unfold bareEnd
    rw [ite_t (by simp [hns, hwd]), hwf hns hwd, hft]
    refine ⟨⟨by simp, ?_, fun n hn => by simp at hn,
      fun n hn => by simp at hn, fun _ ho => by simp at ho⟩, by simp⟩
    rw [refRows_start B w s.pos k f _ hsplit hf]
    simp [foundOf, hns, hrows0 hns]

end Http1BridgeLinesModel
