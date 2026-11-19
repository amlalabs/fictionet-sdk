import Http1BridgeTargetFacts
import Http1Reference.Framing

open Http1Spec Http1Spec.Ref

namespace Http1Bridge

/-- What a request-target reader's result says about the target the
reference parses: its form, and for authority-form the port test and the
host, for absolute-form the scheme test, the authority, its userinfo and
the length of its host. -/
def TgtAgrees (T : TgtM) : Http1Spec.Target → Prop
  | .origin _ _ => T.form = .Origin
  | .asterisk => T.form = .Asterisk
  | .authority h p =>
    T.form = .Authority ∧ T.portOk = connectPortValidB p ∧ T.hostStart = 0 ∧
      T.hostEnd = h.length
  | .absolute u =>
    T.form = .Absolute ∧ T.http = u.isHttpOrHttps ∧ T.hasAuthority = u.authority.isSome ∧
      T.userinfo = (u.authority.bind (·.userinfo)).isSome ∧
      T.hostEnd = T.hostStart + (u.authority.map (·.host.length)).getD 0

def authOf (a : Authority) : Bool × Nat × Nat × Nat :=
  (a.userinfo.isSome, (a.userinfo.map (fun u => u.length + 1)).getD 0,
    (a.userinfo.map (fun u => u.length + 1)).getD 0 + a.host.length, a.render.length)

theorem spanPct_of_len {p : Http1Spec.Byte → Bool} {s : Bytes} {n : Nat}
    (hn : pctLen p s = n) (hstop : ∀ r, s.drop n ≠ bPercent :: r) :
    spanPct p s = some (s.take n, s.drop n) := by
  have hl := spanPct_len p s
  cases hs : spanPct p s with
  | none =>
    rw [hs] at hl
    obtain ⟨r, hr, -⟩ := hl
    exact False.elim (hstop r (hn ▸ hr))
  | some q =>
    obtain ⟨a, r⟩ := q
    rw [hs] at hl
    simp only at hl
    obtain ⟨he, -, -⟩ := spanPct_sound p s a r hs
    rw [← hn, hl, he, List.take_left, List.drop_left]

theorem authEnd_not_pct {s : Bytes} (h : isAuthEnd s = true) :
    ∀ r, s ≠ bPercent :: r := by
  rcases authEnd_cases h with rfl | ⟨x, r, rfl, rfl | rfl⟩ <;> intro t ht <;> cases ht

theorem leadGo_end (s : Bytes) (pos colon : Nat) (seen digits : Bool) :
    (leadGo s pos colon seen digits).1 = pos + pctLen isUserChar s := by
  induction s using length_ind generalizing pos colon seen digits with
  | h s ih =>
    cases s with
    | nil => simp [leadGo, pctLen_nil]
    | cons x r =>
      rw [leadGo, pctLen_cons]
      by_cases hc : x = bColon
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte, show isUserChar bColon = true by decide]
        rw [ih r (by simp)]
        omega
      · have hc' : (x == bColon) = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ↓reduceIte]
        by_cases hr : isRegChar x = true
        · have hu : isUserChar x = true := reg_user x hr
          simp only [hr, hu, ↓reduceIte]
          rw [ih r (by simp)]
          omega
        · have hr' : isRegChar x = false := by simpa using hr
          have hu : isUserChar x = false := by simp [user_eq, hr', hc']
          simp only [hr', hu, Bool.false_eq_true, ↓reduceIte]
          by_cases hp : pctAt (x :: r) = true
          · simp only [hp, ↓reduceIte]
            rw [ih (r.drop 2) (by simp)]
            omega
          · simp [hp]

theorem leadM_end (s : Bytes) : (leadM s).1 = pctLen isUserChar s := by
  have h := leadGo_end s 0 0 false true
  unfold leadM
  cases he : leadGo s 0 0 false true with
  | mk e q =>
    obtain ⟨c, seen, d⟩ := q
    simpa only [he, Nat.zero_add] using h

theorem pctLen_of_span {p : Http1Spec.Byte → Bool} {s a r : Bytes}
    (hs : spanPct p s = some (a, r)) : pctLen p s = a.length := by
  have h := spanPct_len p s
  rw [hs] at h
  exact h

theorem authorityM_of_valid (hip : IpLitAgrees) {a : Authority} {rest : Bytes}
    (ha : a.Valid) (hend : isAuthEnd rest = true) :
    authorityM (a.render ++ rest) = some (authOf a) := by
  obtain ⟨uo, h, p⟩ := a
  obtain ⟨hu, hh, hp⟩ := ha
  have hhp := scanHostPort_complete hh
    (fun d hd => (portB_iff d).mpr (hp d hd)) hend
  have hm := hostPortM_of_scan hip hhp
  simp only at hm
  rw [render_authority]
  cases uo with
  | some u =>
    have hu' := (userinfoB_iff u).mpr (hu u rfl)
    have he := pctLen_of_span (spanPct_append userChar_not_pct hu'
      (pctStop_cons (show isUserChar bAt = false by decide) (by decide)
        (h ++ portTail p ++ rest)))
    have hb := run_not_bracket (by decide) hu'
      (show startsBracket (bAt :: (h ++ portTail p ++ rest)) = false by rfl)
    have el : (leadM (u ++ bAt :: (h ++ portTail p ++ rest))).1 = u.length := by
      rw [leadM_end, he]
    have em : (u ++ [bAt]) ++ h ++ portTail p ++ rest =
        u ++ bAt :: (h ++ portTail p ++ rest) := by simp
    rw [em]
    unfold authorityM
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hl : leadM (u ++ bAt :: (h ++ portTail p ++ rest)) with
    | mk e q =>
      obtain ⟨c, d⟩ := q
      rw [hl] at el
      simp only at el
      subst e
      have hat : (u ++ bAt :: (h ++ portTail p ++ rest))[u.length]? = some bAt := by simp
      have hdr : (u ++ bAt :: (h ++ portTail p ++ rest)).drop (u.length + 1) =
          h ++ portTail p ++ rest := by simp
      rw [hat, ite_eq_left rfl, hdr, hm]
      cases p <;> simp [authOf, hpOf, render_authority, portTail, List.length_append,
        Nat.add_assoc] <;> omega
  | none =>
    simp only [List.nil_append]
    by_cases hb : startsBracket (h ++ portTail p ++ rest) = true
    · simp only [authorityM, hb, ↓reduceIte, hm, Option.map_some]
      cases p <;> simp [authOf, hpOf, render_authority, portTail]; omega
    · have hb' : startsBracket (h ++ portTail p ++ rest) = false := by simpa using hb
      have hb'' : startsBracket (h ++ (portTail p ++ rest)) = false := by
        simpa only [List.append_assoc] using hb'
      have hstop : PctStop isRegChar (portTail p ++ rest) := by
        cases p with
        | none => exact authEnd_pctStop (by decide) (by decide) hend
        | some d => exact pctStop_cons (p := isRegChar) (x := bColon) (by decide) (by decide) _
      have hhost : spanPct isRegChar (h ++ portTail p ++ rest) =
          some (h, portTail p ++ rest) := by
        have hs : scanHost (h ++ portTail p ++ rest) = some (h, portTail p ++ rest) := by
          rcases (host_iff h).mp hh with hl | hr
          · simpa [List.append_assoc] using scanHost_lit hl (portTail p ++ rest)
          · simpa only [List.append_assoc] using scanHost_reg (regName_run.mp hr) hstop hb''
        simpa only [scanHost, hb', Bool.false_eq_true, ↓reduceIte] using hs
      have hn := pctLen_of_span hhost
      unfold authorityM
      rw [hb', ite_eq_right Bool.false_ne_true]
      cases p with
      | none =>
        have hc : (h ++ portTail none ++ rest)[h.length]? ≠ some bColon := by
          simp only [portTail, List.append_nil]
          rcases authEnd_cases hend with rfl | ⟨x, r, rfl, rfl | rfl⟩ <;> simp <;> decide
        have hat : (h ++ portTail none ++ rest)[h.length]? ≠ some bAt := by
          simp only [portTail, List.append_nil]
          rcases authEnd_cases hend with rfl | ⟨x, r, rfl, rfl | rfl⟩ <;> simp <;> decide
        rw [leadM_eq, hn, ite_eq_right hc]
        simp only
        rw [ite_eq_right hat]
        simp [authOf, render_authority, portTail]
      | some d =>
        have hd := (portB_iff d).mpr (hp d rfl)
        have hdu : pctAll isUserChar d = true := pctAll_of_all digit_user d hd
        have hsp := spanPct_append userChar_not_pct hdu
          (authEnd_pctStop (p := isUserChar) (by decide) (by decide) hend)
        have hdlen := pctLen_of_span hsp
        have hat : (h ++ portTail (some d) ++ rest)[h.length + 1 + d.length]? ≠
            some bAt := by
          have e : h.length + 1 + d.length = (h ++ portTail (some d)).length := by
            simp [portTail]; omega
          rw [e]
          have hx : ((h ++ portTail (some d)) ++ rest)[(h ++ portTail (some d)).length]? =
              rest[0]? := by
            rw [List.getElem?_append_right (by omega)]
            simp
          rw [hx]
          rcases authEnd_cases hend with rfl | ⟨x, r, rfl, rfl | rfl⟩ <;> simp <;> decide
        have hc : (h ++ portTail (some d) ++ rest)[h.length]? = some bColon := by
          simp [portTail, List.append_assoc]
        have hdr : (h ++ portTail (some d) ++ rest).drop (h.length + 1) = d ++ rest := by
          simp [portTail, List.append_assoc]
        rw [leadM_eq, hn, ite_eq_left hc, hdr, hdlen]
        have had : allDigitsRun (d ++ rest) = true := by
          unfold allDigitsRun
          rw [hdlen, List.take_left]
          exact hd
        rw [had]
        simp only
        rw [ite_eq_right hat]
        simp [authOf, render_authority, portTail]; omega

theorem authorityM_of_scan (hip : IpLitAgrees) {s : Bytes} {a : Authority} {rest : Bytes}
    (hs : scanAuthority s = some (a, rest)) : authorityM s = some (authOf a) := by
  obtain ⟨he, ha, hend⟩ := scanAuthority_sound hs
  rw [he]
  exact authorityM_of_valid hip ha hend

theorem index_lt_of_some {s : Bytes} {n : Nat} {x : Http1Spec.Byte}
    (h : s[n]? = some x) : n < s.length := by
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem hostPortM_end_le (hip : IpLitAgrees) {s : Bytes} {q : Nat × Nat × Nat × Bool}
    (hq : hostPortM s = some q) : q.2.2.1 ≤ s.length := by
  unfold hostPortM at hq
  cases hh : hostLen s with
  | none => simp [hh] at hq
  | some n =>
    rw [hh] at hq
    simp only at hq
    have hn := hostLen_le hip hh
    split at hq
    · rename_i hc
      have hi := index_lt_of_some hc
      have ht := (List.takeWhile_sublist (l := s.drop (n + 1)) isDigit).length_le
      simp only [List.length_drop] at ht
      cases hq
      simp only
      omega
    · cases hq
      exact hn

theorem authorityM_end_le (hip : IpLitAgrees) {s : Bytes} {q : Bool × Nat × Nat × Nat}
    (hq : authorityM s = some q) : q.2.2.2 ≤ s.length := by
  unfold authorityM at hq
  split at hq
  · cases hh : hostPortM s with
    | none => simp [hh] at hq
    | some hp =>
      rw [hh] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst q
      exact hostPortM_end_le hip hh
  · cases hl : leadM s with
    | mk e cd =>
      obtain ⟨c, d⟩ := cd
      rw [hl] at hq
      simp only at hq
      have he : e ≤ s.length := by
        have h := leadM_end s
        rw [hl] at h
        simp only at h
        rw [h]
        exact pctLen_le _ _
      split at hq
      · rename_i hat
        have hi := index_lt_of_some hat
        cases hh : hostPortM (s.drop (e + 1)) with
        | none => simp [hh] at hq
        | some hp =>
          rw [hh] at hq
          simp only [Option.map_some, Option.some.injEq] at hq
          subst q
          have hb := hostPortM_end_le hip hh
          simp only [List.length_drop] at hb
          simp only
          omega
      · split at hq
        · cases hq
          exact he
        · cases hq

theorem digitRun_len {s : Bytes} (hd : allDigitsRun s = true)
    (hend : isAuthEnd (s.drop (pctLen isUserChar s)) = true) :
    (s.takeWhile isDigit).length = pctLen isUserChar s := by
  have hn := pctLen_le isUserChar s
  have hs := span_exact (p := isDigit) (rest := s.drop (pctLen isUserChar s))
    (by
      intro x r hr
      rw [hr] at hend
      rcases authEnd_cases hend with h0 | ⟨y, t, he, hy⟩
      · cases h0
      · cases he
        rcases hy with rfl | rfl <;> decide)
    (s.take (pctLen isUserChar s)) hd
  rw [List.take_append_drop] at hs
  rw [hs.1]
  simp only [List.length_take, Nat.min_eq_left hn]

theorem hostPortM_of_lead {s : Bytes} {e c : Nat}
    (hb : startsBracket s = false) (hl : leadM s = (e, c, true))
    (hend : isAuthEnd (s.drop e) = true) :
    ∃ hp, hostPortM s = some hp ∧ hp.1 = c ∧ hp.2.2.1 = e := by
  rw [leadM_eq] at hl
  have hh : hostLen s = some (pctLen isRegChar s) := by simp [hostLen, hb]
  by_cases hc : s[pctLen isRegChar s]? = some bColon
  · rw [ite_eq_left hc] at hl
    simp only [Prod.mk.injEq] at hl
    obtain ⟨he, hcolon, hd⟩ := hl
    have hend' : isAuthEnd ((s.drop (pctLen isRegChar s + 1)).drop
        (pctLen isUserChar (s.drop (pctLen isRegChar s + 1)))) = true := by
      rw [List.drop_drop, he]
      exact hend
    have hn := digitRun_len hd hend'
    refine ⟨(pctLen isRegChar s, pctLen isRegChar s + 1, e, true), ?_, hcolon, rfl⟩
    simp only [hostPortM, hh, hc, ↓reduceIte, hn, he]
  · rw [ite_eq_right hc] at hl
    simp only [Prod.mk.injEq] at hl
    obtain ⟨he, hc', -⟩ := hl
    refine ⟨(e, e, e, false), ?_, ?_, rfl⟩
    · rw [hostPortM, hh]
      simp only
      rw [ite_eq_right hc, he]
    · omega

theorem drop_of_index {s : Bytes} {n : Nat} {x : Http1Spec.Byte}
    (hx : s[n]? = some x) : s.drop n = x :: s.drop (n + 1) := by
  have hget : (s.drop n)[0]? = some x := by simpa using hx
  cases hd : s.drop n with
  | nil => rw [hd] at hget; cases hget
  | cons y r =>
    rw [hd] at hget
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst y
    obtain ⟨-, hr, -⟩ := drop_head hd
    rw [hr]

theorem scan_of_authorityM (hip : IpLitAgrees) {s : Bytes} {q : Bool × Nat × Nat × Nat}
    (hq : authorityM s = some q) (hend : isAuthEnd (s.drop q.2.2.2) = true) :
    ∃ a, scanAuthority s = some (a, s.drop q.2.2.2) ∧ authOf a = q := by
  suffices hs : ∃ a, scanAuthority s = some (a, s.drop q.2.2.2) by
    obtain ⟨a, ha⟩ := hs
    refine ⟨a, ha, ?_⟩
    have hm := authorityM_of_scan hip ha
    rw [hq] at hm
    exact (Option.some.inj hm).symm
  unfold authorityM at hq
  split at hq
  · cases hh : hostPortM s with
    | none => simp [hh] at hq
    | some hp =>
      rw [hh] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst q
      obtain ⟨h, p, hscan, -, -⟩ := scan_of_hostPortM hip hh (authEnd_not_pct hend)
      refine ⟨⟨none, h, p⟩, ?_⟩
      simp only [scanAuthority, hscan, hend, ↓reduceIte]
  · rename_i hb
    have hb' : startsBracket s = false := by simpa using hb
    cases hl : leadM s with
    | mk e cd =>
      obtain ⟨c, d⟩ := cd
      rw [hl] at hq
      simp only at hq
      split at hq
      · rename_i hat
        cases hh : hostPortM (s.drop (e + 1)) with
        | none => simp [hh] at hq
        | some hp =>
          rw [hh] at hq
          simp only [Option.map_some, Option.some.injEq] at hq
          subst q
          have hend' : isAuthEnd ((s.drop (e + 1)).drop hp.2.2.1) = true := by
            simpa only [List.drop_drop] using hend
          obtain ⟨h, p, hscan, -, hehp⟩ := scan_of_hostPortM hip hh (authEnd_not_pct hend')
          obtain ⟨-, hhost, hport, -⟩ := scanHostPort_sound hscan
          have hel : pctLen isUserChar s = e := by
            have he := leadM_end s
            rw [hl] at he
            exact he.symm
          have hed := drop_of_index hat
          have hsp := spanPct_of_len hel (by
            intro r hr
            rw [hed] at hr
            cases hr)
          obtain ⟨hes, hu, -⟩ := spanPct_sound _ _ _ _ hsp
          let a : Authority := ⟨some (s.take e), h, p⟩
          have hav : a.Valid := by
            refine ⟨?_, hhost, ?_⟩
            · intro u hu'
              cases hu'
              exact (userinfoB_iff _).mp hu
            · intro p' hp'
              exact (portB_iff _).mp (hport p' hp')
          have hrender : s = a.render ++ s.drop (e + 1 + hp.2.2.1) := by
            rw [render_authority]
            change s = (s.take e ++ [bAt]) ++ h ++ portTail p ++ _
            calc
              s = s.take e ++ s.drop e := hes
              _ = (s.take e ++ [bAt]) ++ h ++ portTail p ++
                  s.drop (e + 1 + hp.2.2.1) := by
                rw [hed, hehp]
                simp [List.append_assoc, List.drop_drop]
          refine ⟨a, ?_⟩
          have hs := scanAuthority_complete hav hend
          simpa only [← hrender] using hs
      · split at hq
        · rename_i hd
          cases hq
          have hl' : leadM s = (e, c, true) := by simpa only [hd] using hl
          obtain ⟨hp, hhp, -, he⟩ := hostPortM_of_lead hb' hl' hend
          have hend' : isAuthEnd (s.drop hp.2.2.1) = true := by simpa only [he] using hend
          obtain ⟨h, p, hscan, -, -⟩ := scan_of_hostPortM hip hhp (authEnd_not_pct hend')
          refine ⟨⟨none, h, p⟩, ?_⟩
          rw [he] at hscan
          simp only [scanAuthority, hscan, hend, ↓reduceIte]
        · cases hq

theorem authorityM_full (hip : IpLitAgrees) (s : Bytes) :
    (∃ q, authorityM s = some q ∧ q.2.2.2 = s.length) ↔
      (parseAuthority s).isSome = true := by
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨a, ha, -⟩ := scan_of_authorityM hip hq (by simp [he, isAuthEnd])
    simp only [he, List.drop_length] at ha
    simp [parseAuthority, ha]
  · intro h
    cases hs : parseAuthority s with
    | none => simp [hs] at h
    | some a =>
      obtain ⟨hv, he⟩ := (parseAuthority_iff s a).mp hs
      refine ⟨authOf a, ?_, ?_⟩
      · rw [← he]
        simpa only [List.append_nil] using authorityM_of_valid hip (rest := []) hv rfl
      · simp only [authOf]
        rw [he]

#print axioms spanPct_of_len
#print axioms authEnd_not_pct
#print axioms leadGo_end
#print axioms leadM_end
#print axioms pctLen_of_span
#print axioms authorityM_of_valid
#print axioms authorityM_of_scan
#print axioms index_lt_of_some
#print axioms hostPortM_end_le
#print axioms authorityM_end_le
#print axioms digitRun_len
#print axioms hostPortM_of_lead
#print axioms drop_of_index
#print axioms scan_of_authorityM
#print axioms authorityM_full

end Http1Bridge
