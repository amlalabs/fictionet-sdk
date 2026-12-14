import Http1Reference.Target

namespace Http1Spec.Ref

set_option autoImplicit false

theorem render_origin (p : Bytes) (q : Option Bytes) :
    (Target.origin p q).render = p ++ queryTail q := by
  cases q <;> rfl

theorem parseTarget_cons {m : Bytes} (hm : m ≠ str "CONNECT") (x : Byte) (r : Bytes) :
    parseTarget m (x :: r) =
      if x == bSlash then (scanPathQuery (x :: r)).map (fun pq => Target.origin pq.1 pq.2)
      else if x == bStar && r.isEmpty then
        if m == str "OPTIONS" then some .asterisk else none
      else (parseAbsUri (x :: r)).map .absolute := by
  have h : (m == str "CONNECT") = false := beq_eq_false_iff_ne.mpr hm
  simp only [parseTarget, h, Bool.false_eq_true, ite_false]

theorem alpha_not_slash_star {x : Byte} (h : isAlpha x = true) :
    (x == bSlash) = false ∧ (x == bStar) = false := by
  constructor <;>
    (apply beq_eq_false_iff_ne.mpr
     rintro rfl
     exact absurd h (by decide))

theorem parseTarget_sound {m s : Bytes} {t : Target} (h : parseTarget m s = some t) :
    t.Valid ∧ t.fitsMethod m ∧ t.render = s := by
  by_cases hm : m = str "CONNECT"
  · subst hm
    simp only [parseTarget, beq_self_eq_true, ite_true] at h
    cases hs : scanHostPort s with
    | none => simp [hs] at h
    | some q =>
      obtain ⟨h0, p, rest⟩ := q
      cases p with
      | none => simp [hs] at h
      | some d =>
        cases rest with
        | cons _ _ => simp [hs] at h
        | nil =>
          simp only [hs, Option.some.injEq] at h
          subst h
          obtain ⟨e, hh, hp, _⟩ := scanHostPort_sound hs
          have hv : host h0 ∧ port d := ⟨hh, (portB_iff d).mp (hp d rfl)⟩
          refine ⟨hv, rfl, ?_⟩
          rw [e]
          simp [Target.render, portTail]
  · cases s with
    | nil => simp [parseTarget, hm] at h
    | cons x r =>
      rw [parseTarget_cons hm] at h
      by_cases hx : x = bSlash
      · subst hx
        simp only [beq_self_eq_true, ite_true] at h
        cases hpq : scanPathQuery (bSlash :: r) with
        | none => simp [hpq] at h
        | some pq =>
          obtain ⟨p, q⟩ := pq
          simp only [hpq, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨e, hp, hq⟩ := (scanPathQuery_iff _ _ _).mp hpq
          have hap : absolutePath p := by
            cases p with
            | nil =>
              cases q with
              | none => simp [queryTail] at e
              | some w =>
                have e' : bSlash :: r = bQuestion :: w := e
                exact absurd (List.cons.inj e').1 (by decide)
            | cons y p' =>
              have e' : bSlash :: r = y :: (p' ++ queryTail q) := e
              have hy : bSlash = y := (List.cons.inj e').1
              subst hy
              rw [pctAll_cons_pos slash_pathChar] at hp
              exact (absolutePath_iff _).mpr ⟨p', rfl, hp⟩
          have hv : absolutePath p ∧ (∀ x, q = some x → query x) := ⟨hap, hq⟩
          exact ⟨hv, hm, by rw [render_origin]; exact e.symm⟩
      · have hx' : (x == bSlash) = false := beq_eq_false_iff_ne.mpr hx
        simp only [hx', Bool.false_eq_true, ite_false] at h
        by_cases hst : (x == bStar && r.isEmpty) = true
        · simp only [hst, ite_true] at h
          by_cases ho : m = str "OPTIONS"
          · subst ho
            simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
            subst h
            rw [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hst
            obtain ⟨rfl, rfl⟩ := hst
            exact ⟨trivial, rfl, rfl⟩
          · have ho' : (m == str "OPTIONS") = false := beq_eq_false_iff_ne.mpr ho
            simp [ho'] at h
        · have hst' : (x == bStar && r.isEmpty) = false := Bool.eq_false_iff.mpr hst
          simp only [hst', Bool.false_eq_true, ite_false] at h
          cases hu : parseAbsUri (x :: r) with
          | none => simp [hu] at h
          | some u =>
            simp only [hu, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hv, he⟩ := parseAbsUri_sound hu
            exact ⟨hv, hm, he⟩

theorem parseTarget_complete {m : Bytes} {t : Target} (hv : t.Valid) (hf : t.fitsMethod m) :
    parseTarget m t.render = some t := by
  cases t with
  | authority h p =>
    have hm : m = str "CONNECT" := hf
    subst hm
    have hv' : host h ∧ port p := hv
    have hs := scanHostPort_complete (p := some p) (rest := []) hv'.1
      (fun d hd => by cases hd; exact (portB_iff _).mpr hv'.2) rfl
    have hs' : scanHostPort (h ++ portTail (some p)) = some (h, some p, []) := by
      rw [List.append_nil] at hs
      exact hs
    have e : (Target.authority h p).render = h ++ portTail (some p) := by
      simp [Target.render, portTail]
    rw [e]
    simp only [parseTarget, beq_self_eq_true, ite_true, hs']
  | asterisk =>
    have hm : m = str "OPTIONS" := hf
    subst hm
    decide
  | origin p q =>
    have hm : m ≠ str "CONNECT" := hf
    have hv' : absolutePath p ∧ (∀ x, q = some x → query x) := hv
    obtain ⟨p', rfl, hrun⟩ := (absolutePath_iff p).mp hv'.1
    rw [render_origin]
    have hpq := (scanPathQuery_iff (bSlash :: (p' ++ queryTail q)) (bSlash :: p') q).mpr
      ⟨rfl, by rw [pctAll_cons_pos slash_pathChar]; exact hrun, hv'.2⟩
    show parseTarget m (bSlash :: (p' ++ queryTail q)) = _
    rw [parseTarget_cons hm]
    simp only [beq_self_eq_true, ite_true, hpq, Option.map_some]
  | absolute u =>
    have hm : m ≠ str "CONNECT" := hf
    have hv' : u.Valid := hv
    obtain ⟨sch, auth, p, q⟩ := u
    obtain ⟨x, tl, rfl, hx, _⟩ := (scheme_iff sch).mp hv'.1
    have hc := parseAbsUri_complete hv'
    obtain ⟨r, hr⟩ : ∃ r, (AbsUri.mk (x :: tl) auth p q).render = x :: r :=
      ⟨_, by rw [render_absUri]; rfl⟩
    show parseTarget m (AbsUri.mk (x :: tl) auth p q).render = _
    rw [hr] at hc ⊢
    rw [parseTarget_cons hm]
    obtain ⟨h1, h2⟩ := alpha_not_slash_star hx
    simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ite_false, hc, Option.map_some]

theorem parseTarget_iff (method s : Bytes) (t : Target) :
    parseTarget method s = some t ↔ t.Valid ∧ t.fitsMethod method ∧ t.render = s :=
  ⟨parseTarget_sound, fun ⟨hv, hf, he⟩ => he ▸ parseTarget_complete hv hf⟩

/-! ## A valid target holds no SP, no CR and no LF, and is not empty -/

theorem avoids_ws (b : Byte) (hb : b = bSP ∨ b = bCR ∨ b = bLF) :
    Avoids b absolutePath ∧ Avoids b query ∧ Avoids b host ∧ Avoids b port ∧ Avoids b scheme ∧
      Avoids b userinfo ∧ Avoids b pathAbempty ∧ Avoids b pathAbsolute ∧ Avoids b pathRootless := by
  rcases hb with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> avoids_rule

theorem queryTail_avoids {b : Byte} (hb : b = bSP ∨ b = bCR ∨ b = bLF) {q : Option Bytes}
    (hq : ∀ x, q = some x → query x) : b ∉ queryTail q := by
  intro hm
  cases q with
  | none => simp [queryTail] at hm
  | some w =>
    have hm' : b ∈ bQuestion :: w := hm
    rcases List.mem_cons.mp hm' with h | h
    · rcases hb with rfl | rfl | rfl <;> exact absurd h (by decide)
    · exact (avoids_ws b hb).2.1 w (hq w rfl) h

theorem portTail_avoids {b : Byte} (hb : b = bSP ∨ b = bCR ∨ b = bLF) {p : Option Bytes}
    (hp : ∀ x, p = some x → port x) : b ∉ portTail p := by
  intro hm
  cases p with
  | none => simp [portTail] at hm
  | some w =>
    have hm' : b ∈ bColon :: w := hm
    rcases List.mem_cons.mp hm' with h | h
    · rcases hb with rfl | rfl | rfl <;> exact absurd h (by decide)
    · exact (avoids_ws b hb).2.2.2.1 w (hp w rfl) h

theorem authority_render_avoids {b : Byte} (hb : b = bSP ∨ b = bCR ∨ b = bLF) {a : Authority}
    (ha : a.Valid) : b ∉ a.render := by
  obtain ⟨uo, h, p⟩ := a
  obtain ⟨hu, hh, hp⟩ := ha
  rw [render_authority]
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · cases uo with
      | none => simp at hm
      | some u =>
        have hm' : b ∈ u ++ [bAt] := hm
        rcases List.mem_append.mp hm' with h1 | h1
        · exact (avoids_ws b hb).2.2.2.2.2.1 u (hu u rfl) h1
        · rcases hb with rfl | rfl | rfl <;> exact absurd h1 (by decide)
    · exact (avoids_ws b hb).2.2.1 h hh hm
  · exact portTail_avoids hb hp hm

theorem target_render_avoids {b : Byte} (hb : b = bSP ∨ b = bCR ∨ b = bLF) (t : Target) (hv : t.Valid) :
    b ∉ t.render := by
  obtain ⟨aAP, aQ, aH, aP, aS, aU, aAE, aAB, aRL⟩ := avoids_ws b hb
  cases t with
  | origin p q =>
    have hv' : absolutePath p ∧ (∀ x, q = some x → query x) := hv
    rw [render_origin]
    intro hm
    rcases List.mem_append.mp hm with h | h
    · exact aAP p hv'.1 h
    · exact queryTail_avoids hb hv'.2 h
  | authority h p =>
    have hv' : host h ∧ port p := hv
    intro hm
    have hm' : b ∈ h ++ [bColon] ++ p := hm
    rcases List.mem_append.mp hm' with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact aH h hv'.1 h2
      · rcases hb with rfl | rfl | rfl <;> exact absurd h2 (by decide)
    · exact aP p hv'.2 h1
  | asterisk =>
    intro hm
    have hm' : b ∈ [bStar] := hm
    rcases hb with rfl | rfl | rfl <;> exact absurd hm' (by decide)
  | absolute u =>
    have hv' : u.Valid := hv
    obtain ⟨sch, auth, p, q⟩ := u
    obtain ⟨hs, hpa, hq⟩ := hv'
    show b ∉ (AbsUri.mk sch auth p q).render
    rw [render_absUri]
    intro hm
    rcases List.mem_append.mp hm with h1 | h1
    · exact aS sch hs h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · rcases hb with rfl | rfl | rfl <;> exact absurd h2 (by decide)
      · rcases List.mem_append.mp h2 with h3 | h3
        · cases auth with
          | none => simp at h3
          | some a =>
            have h3' : b ∈ bSlash :: bSlash :: a.render := h3
            rcases List.mem_cons.mp h3' with h4 | h4
            · rcases hb with rfl | rfl | rfl <;> exact absurd h4 (by decide)
            · rcases List.mem_cons.mp h4 with h5 | h5
              · rcases hb with rfl | rfl | rfl <;> exact absurd h5 (by decide)
              · exact authority_render_avoids hb hpa.1 h5
        · rcases List.mem_append.mp h3 with h4 | h4
          · cases auth with
            | some a => exact aAE p hpa.2 h4
            | none =>
              have hpa' : pathAbsolute p ∨ pathRootless p ∨ p = [] := hpa
              rcases hpa' with h5 | h5 | h5
              · exact aAB p h5 h4
              · exact aRL p h5 h4
              · rw [h5] at h4
                simp at h4
          · exact queryTail_avoids hb hq h4

theorem target_render_ne (t : Target) (hv : t.Valid) : t.render ≠ [] := by
  cases t with
  | origin p q =>
    have hv' : absolutePath p ∧ (∀ x, q = some x → query x) := hv
    obtain ⟨p', rfl, _⟩ := (absolutePath_iff p).mp hv'.1
    rw [render_origin]
    simp
  | authority h p => simp [Target.render]
  | asterisk => simp [Target.render]
  | absolute u =>
    obtain ⟨sch, auth, p, q⟩ := u
    show (AbsUri.mk sch auth p q).render ≠ []
    rw [render_absUri]
    simp

theorem all_ne_of_not_mem {b : Byte} {t : Bytes} (h : b ∉ t) :
    t.all (fun x => x != b) = true :=
  List.all_eq_true.mpr (fun _ hx => bne_iff_ne.mpr (fun e => h (e ▸ hx)))

/-! ## request-line -/

/-- An octet of a request-target word: neither SP, which ends the word, nor CR,
which no start-line element holds (RFC 9112 2.2). -/
def isTargetOctet (x : Byte) : Bool := x != bSP && x != bCR

theorem targetOctets_iff (t : Bytes) :
    t.all isTargetOctet = true ↔ t.all (fun x => x != bSP) = true ∧ bCR ∉ t := by
  simp only [List.all_eq_true, isTargetOctet, Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro h
    exact ⟨fun x hx => (h x hx).1, fun hc => (h _ hc).2 rfl⟩
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 x hx, fun e => h2 (e ▸ hx)⟩

/-- The three words of a request-line whose target need not be a valid URI (for the
length checks of RFC 9112 3): a token, SP, octets other than SP and CR, SP, and an
HTTP-version to the end. -/
def parseRequestWords (raw : Bytes) : Option (Bytes × Bytes × Version) :=
  match raw.dropWhile isTchar with
  | [] => none
  | c1 :: r1 =>
    match r1.dropWhile isTargetOctet with
    | [] => none
    | c2 :: r2 =>
      match parseVersion r2 with
      | none => none
      | some v =>
        if c1 == bSP && c2 == bSP && !(raw.takeWhile isTchar).isEmpty &&
            !(r1.takeWhile isTargetOctet).isEmpty then
          some (raw.takeWhile isTchar, r1.takeWhile isTargetOctet, v)
        else none

theorem parseRequestWords_iff (raw m t : Bytes) (v : Version) :
    parseRequestWords raw = some (m, t, v) ↔
      token m ∧ t ≠ [] ∧ v.Valid ∧ t.all (fun x => x != bSP) = true ∧ bCR ∉ t ∧
        raw = m ++ [bSP] ++ t ++ [bSP] ++ v.render := by
  constructor
  · intro h
    unfold parseRequestWords at h
    cases hd1 : raw.dropWhile isTchar with
    | nil => simp [hd1] at h
    | cons c1 r1 =>
      cases hd2 : r1.dropWhile isTargetOctet with
      | nil => simp [hd1, hd2] at h
      | cons c2 r2 =>
        cases hv : parseVersion r2 with
        | none => simp [hd1, hd2, hv] at h
        | some v' =>
          by_cases hc : (c1 == bSP && c2 == bSP && !(raw.takeWhile isTchar).isEmpty &&
              !(r1.takeWhile isTargetOctet).isEmpty) = true
          · simp only [hd1, hd2, hv, hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            obtain ⟨⟨⟨rfl, rfl⟩, hA⟩, hB⟩ := hc
            obtain ⟨hvv, hvr⟩ := (parseVersion_iff _ _).mp hv
            have e1 := List.takeWhile_append_dropWhile (p := isTchar) (l := raw)
            have e2 := List.takeWhile_append_dropWhile (p := isTargetOctet) (l := r1)
            rw [hd1] at e1
            rw [hd2] at e2
            obtain ⟨hsp, hcr⟩ := (targetOctets_iff _).mp (takeWhile_all isTargetOctet r1)
            refine ⟨(token_iff _).mpr ⟨isEmpty_false hA, takeWhile_all _ _⟩, isEmpty_false hB,
              hvv, hsp, hcr, ?_⟩
            have e : raw = raw.takeWhile isTchar ++
                bSP :: (r1.takeWhile isTargetOctet ++ bSP :: r2) := by
              rw [e2]
              exact e1.symm
            rw [hvr]
            simp only [List.append_assoc, List.singleton_append]
            exact e
          · simp [hd1, hd2, hv, hc] at h
  · rintro ⟨hm, hne, hvv, hsp, hcr, rfl⟩
    obtain ⟨hmne, hmall⟩ := (token_iff m).mp hm
    have ht := (targetOctets_iff t).mpr ⟨hsp, hcr⟩
    have s1 := span_exact (p := isTchar) (rest := bSP :: (t ++ bSP :: v.render))
      (by intro x r hr; cases hr; decide) m hmall
    have s2 := span_exact (p := isTargetOctet) (rest := bSP :: v.render)
      (by intro x r hr; cases hr; decide) t ht
    have hv := (parseVersion_iff v.render v).mpr ⟨hvv, rfl⟩
    have hA : m.isEmpty = false := by cases m with
      | nil => exact absurd rfl hmne
      | cons _ _ => rfl
    have hB : t.isEmpty = false := by cases t with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    have e : m ++ [bSP] ++ t ++ [bSP] ++ v.render = m ++ bSP :: (t ++ bSP :: v.render) := by simp
    rw [e]
    simp only [parseRequestWords, s1.1, s1.2, s2.1, s2.2, hv, hA, hB, beq_self_eq_true,
      Bool.not_false, Bool.and_self, ite_true]

/-- request-line = method SP request-target SP HTTP-version, read strictly: the method is
the octets before the first SP, the version the last eight octets after the last SP. -/
def parseRequestLine (raw : Bytes) : Option RequestLine :=
  match parseRequestWords raw with
  | none => none
  | some (m, t, v) => (parseTarget m t).map (fun tg => ⟨m, tg, v⟩)

theorem parseRequestLine_iff (raw : Bytes) (rl : RequestLine) :
    parseRequestLine raw = some rl ↔ rl.Valid ∧ rl.render = raw := by
  constructor
  · intro h
    unfold parseRequestLine at h
    cases hw : parseRequestWords raw with
    | none => simp [hw] at h
    | some w =>
      obtain ⟨m, t, v⟩ := w
      cases ht : parseTarget m t with
      | none => simp [hw, ht] at h
      | some tg =>
        simp only [hw, ht, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hm, _, hvv, _, _, he⟩ := (parseRequestWords_iff _ _ _ _).mp hw
        obtain ⟨htv, hf, het⟩ := parseTarget_sound ht
        refine ⟨⟨hm, htv, hvv, hf⟩, ?_⟩
        rw [he, ← het]
        rfl
  · obtain ⟨m, tg, v⟩ := rl
    rintro ⟨⟨hm, htv, hvv, hf⟩, rfl⟩
    have hw := (parseRequestWords_iff (m ++ [bSP] ++ tg.render ++ [bSP] ++ v.render) m
      tg.render v).mpr ⟨hm, target_render_ne tg htv, hvv,
        all_ne_of_not_mem (target_render_avoids (Or.inl rfl) tg htv),
        target_render_avoids (Or.inr (Or.inl rfl)) tg htv, rfl⟩
    show parseRequestLine (m ++ [bSP] ++ tg.render ++ [bSP] ++ v.render) = _
    simp only [parseRequestLine, hw, parseTarget_complete htv hf, Option.map_some]

/-! ## The recipient's relations under strict parsing -/

theorem normCR_reject {ch : Choices} (hcr : ch.bareCR = .reject) (raw norm : Bytes) :
    NormCR ch raw norm ↔ bCR ∉ raw ∧ norm = raw := by
  unfold NormCR
  rw [hcr]

theorem version_no_cr {v : Version} (hv : v.Valid) : bCR ∉ v.render := by
  rw [version_render]
  have h1 := (digit_enc (d := v.major) (Nat.lt_succ_of_le hv.1)).1
  have h2 := (digit_enc (d := v.minor) (Nat.lt_succ_of_le hv.2)).1
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  all_goals first
    | exact absurd h (by decide)
    | (rw [← h] at h1; exact absurd h1 (by decide))
    | (rw [← h] at h2; exact absurd h2 (by decide))

/-- The three words of a request-line, written out, hold no CR when the target
holds none. -/
theorem words_no_cr {m t : Bytes} {v : Version} (hm : token m) (ht : bCR ∉ t) (hv : v.Valid) :
    bCR ∉ m ++ [bSP] ++ t ++ [bSP] ++ v.render := by
  intro h
  simp only [List.mem_append, List.mem_singleton] at h
  rcases h with (((h | h) | h) | h) | h
  · exact absurd (List.all_eq_true.mp ((token_iff m).mp hm).2 bCR h) (by decide)
  · exact absurd h (by decide)
  · exact ht h
  · exact absurd h (by decide)
  · exact version_no_cr hv h

/-- A rendered request-line holds no CR, so bare-CR handling adds nothing to it. -/
theorem requestLine_no_cr {rl : RequestLine} (hv : rl.Valid) : bCR ∉ rl.render := by
  obtain ⟨m, tg, v⟩ := rl
  obtain ⟨hm, htv, hvv, _⟩ := hv
  exact words_no_cr hm (target_render_avoids (Or.inr (Or.inl rfl)) tg htv) hvv

/-- Under strict start-line parsing the spec's relations are these functions. -/
theorem recvRequestLine_iff (ch : Choices) (hcr : ch.bareCR = .reject)
    (hl : ch.lenientStartLine = false) (raw : Bytes) (rl : RequestLine) :
    RecvRequestLine ch raw rl ↔ parseRequestLine raw = some rl := by
  constructor
  · rintro ⟨hv, ⟨norm, hn, rfl⟩ | ⟨hlen, _⟩⟩
    · exact (parseRequestLine_iff raw rl).mpr ⟨hv, ((normCR_reject hcr _ _).mp hn).2⟩
    · rw [hl] at hlen
      cases hlen
  · intro h
    obtain ⟨hv, he⟩ := (parseRequestLine_iff raw rl).mp h
    exact ⟨hv, Or.inl ⟨rl.render,
      (normCR_reject hcr _ _).mpr ⟨by rw [← he]; exact requestLine_no_cr hv, he⟩, rfl⟩⟩

theorem recvRequestWords_iff (ch : Choices) (hcr : ch.bareCR = .reject)
    (hl : ch.lenientStartLine = false) (raw m t : Bytes) (v : Version) :
    RecvRequestWords ch raw m t v ↔ parseRequestWords raw = some (m, t, v) := by
  rw [parseRequestWords_iff]
  constructor
  · rintro ⟨hm, hne, hvv, ⟨hsp, norm, hn, rfl⟩ | ⟨hlen, _⟩⟩
    · obtain ⟨hnc, he⟩ := (normCR_reject hcr _ _).mp hn
      refine ⟨hm, hne, hvv, hsp, fun hc => hnc ?_, he.symm⟩
      rw [← he]
      simp [hc]
    · rw [hl] at hlen
      cases hlen
  · rintro ⟨hm, hne, hvv, hsp, hcrt, he⟩
    exact ⟨hm, hne, hvv, Or.inl ⟨hsp, _,
      (normCR_reject hcr _ _).mpr ⟨by rw [he]; exact words_no_cr hm hcrt hvv, he.symm⟩, rfl⟩⟩

/-- A valid request-line reads as three words. -/
theorem recvRequestLine_words (ch : Choices) (raw : Bytes) (rl : RequestLine)
    (h : RecvRequestLine ch raw rl) (hl : ch.lenientStartLine = false) :
    RecvRequestWords ch raw rl.method rl.target.render rl.version := by
  obtain ⟨hv, ⟨norm, hn, he⟩ | ⟨hlen, _⟩⟩ := h
  · obtain ⟨hm, htv, hvv, _⟩ := hv
    exact ⟨hm, target_render_ne _ htv, hvv, Or.inl
      ⟨all_ne_of_not_mem (target_render_avoids (Or.inl rfl) _ htv), norm, hn, he⟩⟩
  · rw [hl] at hlen
    cases hlen

/-! ## Checks -/

/-- RFC 9112 3.2.1 -/
example : parseTarget (str "GET") (str "/where?q=now") =
    some (.origin (str "/where") (some (str "q=now"))) := by decide
/-- RFC 9112 3.2.2 -/
example : parseTarget (str "GET") (str "http://www.example.org/pub/WWW/TheProject.html") =
    some (.absolute ⟨str "http", some ⟨none, str "www.example.org", none⟩,
      str "/pub/WWW/TheProject.html", none⟩) := by decide
/-- RFC 9112 3.2.3 -/
example : parseTarget (str "CONNECT") (str "www.example.com:80") =
    some (.authority (str "www.example.com") (str "80")) := by decide
/-- The same octets with another method are absolute-form. -/
example : parseTarget (str "GET") (str "www.example.com:80") =
    some (.absolute ⟨str "www.example.com", none, str "80", none⟩) := by decide
/-- RFC 9112 3.2.4 -/
example : parseTarget (str "OPTIONS") (str "*") = some .asterisk := by decide
example : parseTarget (str "GET") (str "*") = none := by decide
example : parseTarget (str "CONNECT") (str "/") = none := by decide
example : parseTarget (str "CONNECT") (str "[::1]:8080") =
    some (.authority (str "[::1]") (str "8080")) := by decide
example : parseTarget (str "CONNECT") (str "[2001:db8::7]:1") =
    some (.authority (str "[2001:db8::7]") (str "1")) := by decide
example : parseTarget (str "CONNECT") (str "[1:2:3:4:5:6:7:8:9]:1") = none := by decide
example : parseTarget (str "GET") (str "/a%4") = none := by decide
example : parseTarget (str "GET") (str "/a%zz") = none := by decide
example : parseTarget (str "GET") (str "/a b") = none := by decide
example : hostValueB (str "[::1]:8080") = true := by decide
example : hostValueB (str "[::ffff:192.0.2.1]") = true := by decide
example : hostValueB (str "[v1.x]") = true := by decide
example : hostValueB (str "[::1::2]") = false := by decide
example : hostValueB (str "256.1.1.1") = true := by decide
example : hostValueB (str "a:b") = false := by decide
example : parseAuthority (str "u:p@[::1]:80") =
    some ⟨some (str "u:p"), str "[::1]", some (str "80")⟩ := by decide
example : parseAuthority (str "h:80") = some ⟨none, str "h", some (str "80")⟩ := by decide
example : parseAuthority (str "a@b@c") = none := by decide
example : parseAbsUri (str "s://u@h:1/p?q") =
    some ⟨str "s", some ⟨some (str "u"), str "h", some (str "1")⟩, str "/p",
      some (str "q")⟩ := by decide
example : parseRequestLine (str "GET /where?q=now HTTP/1.1") =
    some ⟨str "GET", .origin (str "/where") (some (str "q=now")), http11⟩ := by decide
example : parseRequestLine (str "OPTIONS * HTTP/1.1") =
    some ⟨str "OPTIONS", .asterisk, http11⟩ := by decide
example : parseRequestLine (str "GET  / HTTP/1.1") = none := by decide
example : parseRequestLine (str "GET / HTTP/1.1 ") = none := by decide
example : parseRequestLine (str "GET / http/1.1") = none := by decide
example : parseRequestWords (str "GET /a%4 HTTP/1.1") =
    some (str "GET", str "/a%4", http11) := by decide
example : parseRequestWords (str "GET /a\r HTTP/1.1") = none := by decide

end Http1Spec.Ref
