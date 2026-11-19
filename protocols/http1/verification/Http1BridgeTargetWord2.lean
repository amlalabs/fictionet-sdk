import Http1BridgeTargetWord

open Http1Spec Http1Spec.Ref

namespace Http1Bridge

def absOf (s : Bytes) (u : AbsUri) : Nat × Bool × (Bool × Nat × Nat × Nat) × Nat :=
  let k := u.scheme.length + 3
  (u.scheme.length, u.authority.isSome,
    match u.authority with
    | some a => (a.userinfo.isSome, k + (authOf a).2.1,
        k + (authOf a).2.2.1, k + (authOf a).2.2.2)
    | none => (false, u.scheme.length + 1, u.scheme.length + 1, u.scheme.length + 1),
    s.length)

theorem schemeLen_prefix {sch : Bytes} (hs : scheme sch) (r : Bytes) :
    schemeLen (sch ++ bColon :: r) = sch.length := by
  obtain ⟨x, tl, rfl, hx, htl⟩ := (scheme_iff sch).mp hs
  have hsp := span_exact (p := isSchemeChar) (rest := bColon :: r)
    (by intro y t ht; cases ht; decide) tl htl
  simp [schemeLen, hx, hsp.1, Nat.add_comm]

theorem schemeTail_at (sch r : Bytes) (n : Nat) :
    (sch ++ bColon :: r)[sch.length + 1 + n]? = r[n]? := by
  rw [List.getElem?_append_right (by omega)]
  rw [show sch.length + 1 + n - sch.length = n + 1 by omega]
  rfl

theorem schemeTail_drop (sch r : Bytes) (n : Nat) :
    (sch ++ bColon :: r).drop (sch.length + 1 + n) = r.drop n := by
  have h0 : (sch ++ bColon :: r).drop (sch.length + 1) = r := by
    rw [← List.drop_drop]
    simp
  rw [← List.drop_drop, h0]

theorem pathQuery_len_of_scan {s p : Bytes} {q : Option Bytes}
    (hs : scanPathQuery s = some (p, q)) :
    pctLen isPathChar s + queryPartLen (s.drop (pctLen isPathChar s)) = s.length :=
  (pathQuery_full s).mpr (by simp [hs])

theorem authPath_len_of_scan {s p : Bytes} {q : Option Bytes}
    (hend : isAuthEnd s = true) (hs : scanPathQuery s = some (p, q)) :
    (if s[0]? = some bSlash then pctLen isPathChar s else 0) +
      queryPartLen (s.drop (if s[0]? = some bSlash then pctLen isPathChar s else 0)) =
        s.length := by
  rcases authEnd_cases hend with rfl | ⟨x, r, rfl, rfl | rfl⟩
  · simp [queryPartLen]
  · simpa using pathQuery_len_of_scan hs
  · have hz : pctLen isPathChar (bQuestion :: r) = 0 := by
      rw [pctLen_cons]
      simp [pctAt_ne (show bQuestion ≠ bPercent by decide),
        show isPathChar bQuestion = false by decide]
    simpa [hz] using pathQuery_len_of_scan hs

theorem authPath_full (s : Bytes) :
    (if s[0]? = some bSlash then pctLen isPathChar s else 0) +
      queryPartLen (s.drop (if s[0]? = some bSlash then pctLen isPathChar s else 0)) =
        s.length ↔ isAuthEnd s = true ∧ (scanPathQuery s).isSome = true := by
  cases s with
  | nil => simp [queryPartLen, isAuthEnd, scanPathQuery, spanPct_nil]
  | cons x r =>
    by_cases hx : x = bSlash
    · subst x
      simpa [isAuthEnd] using pathQuery_full (bSlash :: r)
    · by_cases hq : x = bQuestion
      · subst x
        have hz : pctLen isPathChar (bQuestion :: r) = 0 := by
          rw [pctLen_cons]
          simp [pctAt_ne (show bQuestion ≠ bPercent by decide),
            show isPathChar bQuestion = false by decide]
        simpa [isAuthEnd, hz] using pathQuery_full (bQuestion :: r)
      · simp [hx, hq, isAuthEnd, queryPartLen]

theorem pathQuery_at_full {s : Bytes} {e : Nat} (he : e ≤ s.length)
    (h : e + pctLen isPathChar (s.drop e) +
      queryPartLen (s.drop (e + pctLen isPathChar (s.drop e))) = s.length) :
    (scanPathQuery (s.drop e)).isSome = true := by
  apply (pathQuery_full (s.drop e)).mp
  rw [List.drop_drop]
  simp only [List.length_drop]
  omega

theorem authPath_at_full {s : Bytes} {e : Nat} (he : e ≤ s.length)
    (h : (if s[e]? = some bSlash then e + pctLen isPathChar (s.drop e) else e) +
      queryPartLen (s.drop (if s[e]? = some bSlash then e + pctLen isPathChar (s.drop e)
        else e)) = s.length) :
    isAuthEnd (s.drop e) = true ∧ (scanPathQuery (s.drop e)).isSome = true := by
  apply (authPath_full (s.drop e)).mp
  have hat : (s.drop e)[0]? = s[e]? := by simp
  rw [hat]
  by_cases hh : s[e]? = some bSlash
  · simp only [hh, ↓reduceIte] at h ⊢
    rw [List.drop_drop]
    simp only [List.length_drop]
    omega
  · simp only [hh, ↓reduceIte] at h ⊢
    simp only [List.drop_zero, List.length_drop]
    omega

theorem absoluteM_of_parse (hip : IpLitAgrees) {s : Bytes} {u : AbsUri}
    (hu : parseAbsUri s = some u) : absoluteM s = some (absOf s u) := by
  obtain ⟨hv, he⟩ := parseAbsUri_sound hu
  subst s
  obtain ⟨sch, auth, p, q⟩ := u
  obtain ⟨hsch, hpa, hq⟩ := hv
  rw [render_absUri]
  have hslen := schemeLen_prefix hsch
  cases auth with
  | none =>
    obtain ⟨hrun, hns⟩ := (noAuthPath_iff p).mp hpa
    have hscan := (scanPathQuery_iff (p ++ queryTail q) p q).mpr ⟨rfl, hrun, hq⟩
    have hlen := pathQuery_len_of_scan hscan
    have hslashes : ¬ ((p ++ queryTail q)[0]? = some bSlash ∧
        (p ++ queryTail q)[1]? = some bSlash) := by
      intro hh
      cases p with
      | nil => cases q <;> simp [queryTail, show bQuestion ≠ bSlash by decide] at hh
      | cons x t =>
        have hx : x = bSlash := by simpa using hh.1
        subst x
        cases t with
        | nil => cases q <;> simp [queryTail, show bQuestion ≠ bSlash by decide] at hh
        | cons y r =>
          have hy : y = bSlash := by simpa using hh.2
          exact hns r (by rw [hy])
    have hcolon : (sch ++ bColon :: (p ++ queryTail q))[sch.length]? = some bColon := by simp
    have hi0 : (sch ++ bColon :: (p ++ queryTail q))[sch.length + 1]? =
        (p ++ queryTail q)[0]? := by simpa using schemeTail_at sch (p ++ queryTail q) 0
    have hi1 : (sch ++ bColon :: (p ++ queryTail q))[sch.length + 2]? =
        (p ++ queryTail q)[1]? := by simpa [Nat.add_assoc] using schemeTail_at sch (p ++ queryTail q) 1
    have hschne : sch.length ≠ 0 := by
      obtain ⟨x, t, rfl, _, _⟩ := (scheme_iff sch).mp hsch
      simp
    rw [absoluteM, hslen]
    dsimp only
    simp only [List.nil_append]
    simp only [hcolon, hschne, ne_eq, not_true_eq_false, false_or, ↓reduceIte,
      hi0, hi1, hslashes]
    have hd0 : (sch ++ bColon :: (p ++ queryTail q)).drop (sch.length + 1) =
        p ++ queryTail q := by simp
    rw [hd0]
    have hd : (sch ++ bColon :: (p ++ queryTail q)).drop
        (sch.length + 1 + pctLen isPathChar (p ++ queryTail q)) =
        (p ++ queryTail q).drop (pctLen isPathChar (p ++ queryTail q)) := by
      exact schemeTail_drop _ _ _
    rw [hd]
    simp only [absOf, Option.isSome_none, List.length_append, List.length_cons]
    congr 1
    simp only [Prod.mk.injEq, true_and]
    have hpl : (p ++ queryTail q).length = p.length + (queryTail q).length := List.length_append
    omega
  | some a =>
    obtain ⟨hav, hp⟩ := hpa
    have hend := authEnd_of_abempty hp q
    have hau := scanAuthority_complete hav hend
    have ham := authorityM_of_scan hip hau
    have hpq := (scanPathQuery_iff (p ++ queryTail q) p q).mpr
      ⟨rfl, pathAbempty_run hp, hq⟩
    have hlen := authPath_len_of_scan hend hpq
    have hschne : sch.length ≠ 0 := by
      obtain ⟨x, t, rfl, _, _⟩ := (scheme_iff sch).mp hsch
      simp
    have hcolon : (sch ++ bColon :: (bSlash :: bSlash :: a.render ++ (p ++ queryTail q)))[
        sch.length]? = some bColon := by simp
    have hi0 : (sch ++ bColon :: (bSlash :: bSlash :: a.render ++ (p ++ queryTail q)))[
        sch.length + 1]? = some bSlash := by
      simp
    have hi1 : (sch ++ bColon :: (bSlash :: bSlash :: a.render ++ (p ++ queryTail q)))[
        sch.length + 2]? = some bSlash := by
      simpa [Nat.add_assoc] using schemeTail_at sch (bSlash :: bSlash :: a.render ++ (p ++ queryTail q)) 1
    rw [absoluteM, hslen]
    dsimp only
    simp only [hcolon, hschne, ne_eq, not_true_eq_false, false_or, ↓reduceIte,
      hi0, hi1, and_self]
    have hd : (sch ++ bColon :: (bSlash :: bSlash :: a.render ++ (p ++ queryTail q))).drop
        (sch.length + 3) = a.render ++ (p ++ queryTail q) := by
      simp
    rw [hd, ham]
    dsimp only [authOf]
    have hdr : (sch ++ bColon :: (bSlash :: bSlash :: a.render ++ (p ++ queryTail q))).drop
        (sch.length + 3 + a.render.length) = p ++ queryTail q := by
      rw [← List.drop_drop, hd]
      simp
    have hat : (sch ++ bColon :: (bSlash :: bSlash :: a.render ++ (p ++ queryTail q)))[
        sch.length + 3 + a.render.length]? = (p ++ queryTail q)[0]? := by
      have h := congrArg (fun z : Bytes => z[0]?) hdr
      simpa using h
    simp only [hat, hdr]
    by_cases hh : (p ++ queryTail q)[0]? = some bSlash
    · simp only [hh, ↓reduceIte] at hlen ⊢
      have hdq : (sch ++ bColon :: (bSlash :: bSlash :: a.render ++ (p ++ queryTail q))).drop
          (sch.length + 3 + a.render.length + pctLen isPathChar (p ++ queryTail q)) =
          (p ++ queryTail q).drop (pctLen isPathChar (p ++ queryTail q)) := by
        rw [← List.drop_drop, hdr]
      rw [hdq]
      simp only [absOf, authOf, Option.isSome_some, List.length_append, List.length_cons]
      congr 1
      simp only [Prod.mk.injEq, true_and]
      have hpl : (p ++ queryTail q).length = p.length + (queryTail q).length := List.length_append
      omega
    · simp only [hh, ↓reduceIte, List.drop_zero, Nat.zero_add] at hlen ⊢
      rw [hdr]
      simp only [absOf, authOf, Option.isSome_some, List.length_append, List.length_cons]
      congr 1
      simp only [Prod.mk.injEq, true_and]
      have hpl : (p ++ queryTail q).length = p.length + (queryTail q).length := List.length_append
      omega

theorem absoluteM_complete (hip : IpLitAgrees) {s : Bytes} {u : AbsUri}
    (hu : parseAbsUri s = some u) :
    ∃ a, absoluteM s = some a ∧ a.2.2.2 = s.length ∧
      httpSchemeB (s.take a.1) = u.isHttpOrHttps ∧
      a.2.1 = u.authority.isSome ∧
      a.2.2.1.1 = (u.authority.bind (·.userinfo)).isSome ∧
      a.2.2.1.2.2.1 = a.2.2.1.2.1 + (u.authority.map (·.host.length)).getD 0 := by
  refine ⟨absOf s u, absoluteM_of_parse hip hu, rfl, ?_, ?_⟩
  · have he := (parseAbsUri_sound hu).2
    rw [← he]
    obtain ⟨sch, auth, p, q⟩ := u
    simp [absOf, render_absUri, httpSchemeB, AbsUri.isHttpOrHttps]
  · obtain ⟨sch, auth, p, q⟩ := u
    cases auth <;> simp [absOf, authOf, Nat.add_assoc]

theorem absoluteM_sound (hip : IpLitAgrees) {s : Bytes}
    {a : Nat × Bool × (Bool × Nat × Nat × Nat) × Nat}
    (ha : absoluteM s = some a) (he : a.2.2.2 = s.length) :
    ∃ u, parseAbsUri s = some u := by
  cases s with
  | nil => simp [absoluteM, schemeLen] at ha
  | cons x r =>
    by_cases hx : isAlpha x = true
    · have er := List.takeWhile_append_dropWhile (p := isSchemeChar) (l := r)
      cases hd : r.dropWhile isSchemeChar with
      | nil =>
        rw [hd, List.append_nil] at er
        have hn : schemeLen (x :: r) = (x :: r).length := by
          have hl := congrArg List.length er
          simp only [schemeLen, hx, ↓reduceIte, List.length_cons]
          omega
        simp [absoluteM, hn] at ha
      | cons c r1 =>
        rw [hd] at er
        have hslen : schemeLen (x :: r) = 1 + (r.takeWhile isSchemeChar).length := by
          simp [schemeLen, hx]
        have hat : (x :: r)[schemeLen (x :: r)]? = some c := by
          have hget := congrArg (fun (t : Bytes) =>
            t[(r.takeWhile isSchemeChar).length]?) er
          simpa [hslen, Nat.add_comm] using hget.symm
        by_cases hc : c = bColon
        · subst c
          have hdr : (x :: r).drop (schemeLen (x :: r) + 1) = r1 := by
            have hdrop := congrArg (List.drop ((r.takeWhile isSchemeChar).length + 1)) er
            simpa [hslen, List.drop_append, Nat.add_comm] using hdrop.symm
          have hbound : schemeLen (x :: r) + 1 ≤ (x :: r).length := by
            have hn := (List.getElem?_eq_some_iff.mp hat).choose
            omega
          cases hsl : afterSlashes r1 with
          | none =>
            have hns : ¬ ((x :: r)[schemeLen (x :: r) + 1]? = some bSlash ∧
                (x :: r)[schemeLen (x :: r) + 2]? = some bSlash) := by
              intro hh
              have h0 : r1[0]? = some bSlash := by rw [← hdr]; simpa using hh.1
              have h1 : r1[1]? = some bSlash := by rw [← hdr]; simpa [Nat.add_assoc] using hh.2
              cases r1 with
              | nil => simp at h0
              | cons y t =>
                have hy : y = bSlash := by simpa using h0
                cases t with
                | nil => simp at h1
                | cons z t =>
                  have hz : z = bSlash := by simpa using h1
                  simp [hy, hz, afterSlashes] at hsl
            simp only [absoluteM, show schemeLen (x :: r) ≠ 0 by omega, hat,
              ne_eq, not_true_eq_false, or_self, ↓reduceIte, hns,
              Option.some.injEq] at ha
            subst a
            have hp := pathQuery_at_full hbound he
            rw [hdr] at hp
            cases hpq : scanPathQuery r1 with
            | none => simp [hpq] at hp
            | some pq => exact ⟨⟨x :: r.takeWhile isSchemeChar, none, pq.1, pq.2⟩,
                by simp [parseAbsUri, hx, hd, hsl, hpq]⟩
          | some r2 =>
            have hr1 := afterSlashes_eq_some hsl
            have hslashes : (x :: r)[schemeLen (x :: r) + 1]? = some bSlash ∧
                (x :: r)[schemeLen (x :: r) + 2]? = some bSlash := by
              constructor
              · have : (x :: r)[schemeLen (x :: r) + 1]? =
                    ((x :: r).drop (schemeLen (x :: r) + 1))[0]? := by simp
                rw [this, hdr, hr1]; rfl
              · have : (x :: r)[schemeLen (x :: r) + 2]? =
                    ((x :: r).drop (schemeLen (x :: r) + 1))[1]? := by simp
                rw [this, hdr, hr1]; rfl
            have hdr2 : (x :: r).drop (schemeLen (x :: r) + 3) = r2 := by
              have := congrArg (List.drop 2) hdr
              simpa [List.drop_drop, hr1, Nat.add_assoc] using this
            simp only [absoluteM, show schemeLen (x :: r) ≠ 0 by omega, hat,
              ne_eq, not_true_eq_false, or_self, ↓reduceIte, hslashes, and_self,
              hdr2] at ha
            cases ham : authorityM r2 with
            | none => simp [ham] at ha
            | some am =>
              rcases am with ⟨ui, hs, hh, ae⟩
              simp only [ham, Option.some.injEq] at ha
              subst a
              have hle := authorityM_end_le hip ham
              change ae ≤ r2.length at hle
              have hb : schemeLen (x :: r) + 3 + ae ≤ (x :: r).length := by
                have hlen := congrArg List.length hdr2
                simp only [List.length_drop] at hlen
                have hbase : schemeLen (x :: r) + 3 ≤ (x :: r).length := by
                  have hn := (List.getElem?_eq_some_iff.mp hslashes.2).choose
                  omega
                omega
              have hend := authPath_at_full hb he
              have hdrae : (x :: r).drop (schemeLen (x :: r) + 3 + ae) = r2.drop ae := by
                rw [← List.drop_drop, hdr2]
              rw [hdrae] at hend
              obtain ⟨au, hau, _⟩ := scan_of_authorityM hip ham hend.1
              cases hpq : scanPathQuery (r2.drop ae) with
              | none => simp [hpq] at hend
              | some pq => exact ⟨⟨x :: r.takeWhile isSchemeChar, some au, pq.1, pq.2⟩,
                  by simp [parseAbsUri, hx, hd, hsl, hau, hpq]⟩
        · simp [absoluteM, hat, hc] at ha
    · simp [absoluteM, schemeLen, hx] at ha

#print axioms schemeLen_prefix
#print axioms schemeTail_at
#print axioms schemeTail_drop
#print axioms pathQuery_len_of_scan
#print axioms authPath_len_of_scan
#print axioms authPath_full
#print axioms pathQuery_at_full
#print axioms authPath_at_full
#print axioms absoluteM_of_parse
#print axioms absoluteM_complete
#print axioms absoluteM_sound

end Http1Bridge
