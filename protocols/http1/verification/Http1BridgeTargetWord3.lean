import Http1BridgeTargetWord2

open Http1Spec Http1Spec.Ref

namespace Http1Bridge

theorem authorityFormM_complete (hip : IpLitAgrees) {t host port : Http1Spec.Bytes}
    (hp : scanHostPort t = some (host, some port, [])) :
    ∃ T, authorityFormM t = some T ∧ T.stop = t.length ∧
      TgtAgrees T (.authority host port) := by
  have hm := hostPortM_of_scan hip hp
  obtain ⟨he, _, _, _⟩ := scanHostPort_sound hp
  have ht : t = host ++ bColon :: port := by simpa [portTail] using he
  have hslice : (t.drop (host.length + 1)).take port.length = port := by
    rw [ht]
    simp [List.drop_append]
  refine ⟨⟨.Authority, host.length + 1 + port.length, false, false, false,
      0, host.length, host.length + 1 + port.length, connectPortB port⟩, ?_, ?_, ?_⟩
  · simp [authorityFormM, hm, hpOf, hslice]
  · change host.length + 1 + port.length = t.length
    rw [ht, List.length_append, List.length_cons]
    omega
  · simp [TgtAgrees, connectPortB, connectPortValidB]

theorem target_word_complete (hip : IpLitAgrees) (m t : Http1Spec.Bytes)
    (tg : Http1Spec.Target) (h : parseTarget m t = some tg) :
    ∃ T, requestTargetM t (m == str "CONNECT") (m == str "OPTIONS") = some T ∧
      T.stop = t.length ∧ TgtAgrees T tg := by
  by_cases hc : (m == str "CONNECT") = true
  · simp only [parseTarget, hc, ite_true] at h
    cases hp : scanHostPort t with
    | none => simp [hp] at h
    | some q =>
      rcases q with ⟨host, port, rest⟩
      cases port with
      | none => simp [hp] at h
      | some port =>
        cases rest with
        | cons x r => simp [hp] at h
        | nil =>
          simp only [hp, Option.some.injEq] at h
          subst tg
          obtain ⟨T, hT, hs, ha⟩ := authorityFormM_complete hip hp
          exact ⟨T, by simpa [requestTargetM, hc] using hT, hs, ha⟩
  · have hc' : (m == str "CONNECT") = false := Bool.eq_false_iff.mpr hc
    cases t with
    | nil => simp [parseTarget, hc'] at h
    | cons x r =>
      by_cases hx : (x == bSlash) = true
      · simp only [parseTarget, hc', Bool.false_eq_true, ite_false, hx, ite_true] at h
        cases hpq : scanPathQuery (x :: r) with
        | none => simp [hpq] at h
        | some pq =>
          simp only [hpq, Option.map_some, Option.some.injEq] at h
          subst tg
          have hn := (pathQuery_full (x :: r)).mpr (by simp [hpq])
          refine ⟨plainM .Origin (x :: r).length, ?_, rfl, ?_⟩
          · simp [requestTargetM, hc', hx, originLen, hn]
          · simp [TgtAgrees, plainM]
      · have hx' : (x == bSlash) = false := Bool.eq_false_iff.mpr hx
        by_cases ha : (x == bStar && r.isEmpty) = true
        · have hab : (x == bStar) = true ∧ r.isEmpty = true := by
            simpa only [Bool.and_eq_true] using ha
          have hstar : (x == bStar) = true := hab.1
          have hr : r = [] := List.isEmpty_iff.mp hab.2
          subst r
          simp only [parseTarget, hc', Bool.false_eq_true, ite_false, hx', ha, ite_true] at h
          by_cases hm : (m == str "OPTIONS") = true
          · simp only [hm, ite_true, Option.some.injEq] at h
            subst tg
            exact ⟨plainM .Asterisk 1, by simp [requestTargetM, hc', hx', hstar, hm], rfl, by simp [TgtAgrees, plainM]⟩
          · simp [hm] at h
        · have ha' : (x == bStar && r.isEmpty) = false := Bool.eq_false_iff.mpr ha
          simp only [parseTarget, hc', Bool.false_eq_true, ite_false, hx', ha'] at h
          cases hu : parseAbsUri (x :: r) with
          | none => simp [hu] at h
          | some u =>
            simp only [hu, Option.map_some, Option.some.injEq] at h
            subst tg
            obtain ⟨a, hab, hs, hh, hau, hui, hhost⟩ := absoluteM_complete hip hu
            have hstar : (x == bStar) = false := by
              cases hxstar : (x == bStar) with
              | false => rfl
              | true =>
                have he : x = bStar := beq_iff_eq.mp hxstar
                subst x
                simp only [parseAbsUri, show isAlpha bStar = false by decide,
                  Bool.false_eq_true, ite_false, reduceCtorEq] at hu
            refine ⟨⟨.Absolute, a.2.2.2, httpSchemeB ((x :: r).take a.1),
              a.2.1, a.2.2.1.1, a.2.2.1.2.1, a.2.2.1.2.2.1,
              a.2.2.1.2.2.2, true⟩, ?_, hs, ?_⟩
            · simp [requestTargetM, hc', hx', hstar, hab]
            · exact ⟨rfl, hh, hau, hui, hhost⟩

theorem target_word_sound (hip : IpLitAgrees) (m t : Http1Spec.Bytes) (T : TgtM)
    (h : requestTargetM t (m == str "CONNECT") (m == str "OPTIONS") = some T)
    (hs : T.stop = t.length) : ∃ tg, parseTarget m t = some tg := by
  by_cases hc : (m == str "CONNECT") = true
  · simp only [requestTargetM, hc, ite_true] at h
    unfold authorityFormM at h
    cases hp : hostPortM t with
    | none => simp [hp] at h
    | some q =>
      rcases q with ⟨he, p, e, has⟩
      cases has with
      | false => simp [hp] at h
      | true =>
        simp only [hp, Option.some.injEq] at h
        subst T
        obtain ⟨host, port, hp', eq, _⟩ := scan_of_hostPortM_full hip hp hs
        cases port with
        | none => simp [hpOf] at eq
        | some port => exact ⟨.authority host port, by simp [parseTarget, hc, hp']⟩
  · have hc' : (m == str "CONNECT") = false := Bool.eq_false_iff.mpr hc
    cases t with
    | nil => simp [requestTargetM, hc'] at h
    | cons x r =>
      by_cases hx : (x == bSlash) = true
      · simp only [requestTargetM, hc', Bool.false_eq_true, ite_false, hx, ite_true] at h
        cases ho : originLen (x :: r) with
        | none => simp [ho] at h
        | some n =>
          simp only [ho, Option.map_some, Option.some.injEq] at h
          subst T
          have hn : n = (x :: r).length := hs
          have hp : (scanPathQuery (x :: r)).isSome = true := by
            apply (pathQuery_full (x :: r)).mp
            simpa [originLen, hx] using (ho.trans (congrArg some hn))
          cases hpq : scanPathQuery (x :: r) with
          | none => simp [hpq] at hp
          | some pq => exact ⟨.origin pq.1 pq.2, by simp [parseTarget, hc', hx, hpq]⟩
      · have hx' : (x == bSlash) = false := Bool.eq_false_iff.mpr hx
        by_cases ha : (x == bStar) = true
        · simp only [requestTargetM, hc', Bool.false_eq_true, ite_false, hx', ha, ite_true] at h
          by_cases hm : (m == str "OPTIONS") = true
          · simp only [hm, ite_true, Option.some.injEq] at h
            subst T
            have hr : r = [] := by
              have h1 : 1 = (x :: r).length := hs
              simp only [List.length_cons] at h1
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst r
            exact ⟨.asterisk, by simp [parseTarget, hc', hx', ha, hm]⟩
          · simp [hm] at h
        · have ha' : (x == bStar) = false := Bool.eq_false_iff.mpr ha
          simp only [requestTargetM, hc', Bool.false_eq_true, ite_false, hx', ha'] at h
          cases hab : absoluteM (x :: r) with
          | none => simp [hab] at h
          | some a =>
            simp only [hab, Option.map_some, Option.some.injEq] at h
            subst T
            obtain ⟨u, hu⟩ := absoluteM_sound hip hab hs
            exact ⟨.absolute u, by simp [parseTarget, hc', hx', ha', hu]⟩

#print axioms authorityFormM_complete
#print axioms target_word_complete
#print axioms target_word_sound

end Http1Bridge
