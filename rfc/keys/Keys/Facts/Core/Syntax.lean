import Keys.Facts.Core.Ber

section

namespace Keys

open Asn1Spec

/-! ## Named curves -/

theorem curve_oid_valid (c : Curve) : c.oid.valid := by
  cases c <;> simp [Curve.oid, Oid.valid]

theorem curveOfParams_content (c : Curve) :
    curveOfParams (some (.prim (Tag.univ 6) c.oid.content)) = some c := by
  cases c <;> decide +kernel

/-- `curveOfParams` names exactly the in-scope curves whose OBJECT IDENTIFIER
the parameters carry (RFC 5480 Section 2.1.1, namedCurve). -/
theorem curveOfParams_of_oid {p : Node} {c : Curve} (h : OidNode p c.oid) :
    curveOfParams (some p) = some c := by
  obtain ⟨-, cc, rfl, hc⟩ := h
  have := oidContent_canonical hc
  rw [this]
  exact curveOfParams_content c

theorem curveOfParams_some {params : Option Node} {c : Curve} (h : curveOfParams params = some c) :
    ∃ p, params = some p ∧ OidNode p c.oid := by
  match params, h with
  | some (.prim ⟨.universal, 6⟩ b), h =>
    simp only [curveOfParams] at h
    have hm := List.find?_some h
    have hb : c.oid.content = b := by simpa using hm
    subst hb
    exact ⟨_, rfl, curve_oid_valid c, _, rfl, oidContent_content c.oid (curve_oid_valid c)⟩

theorem otherNamedCurve_none {params : Option Node} (h : OtherNamedCurve params) :
    curveOfParams params = none := by
  obtain ⟨p, o, rfl, ho, hne⟩ := h
  cases hc : curveOfParams (some p) with
  | none => rfl
  | some c =>
    obtain ⟨p', hp', hc'⟩ := curveOfParams_some hc
    cases hp'
    exact absurd (oidNode_fun ho hc') (hne c)

/-! ## Each syntax relation reads one value from a tree -/

theorem forall2_fun {α β : Type} {R : α → β → Prop} (hR : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {l : List α} {m m' : List β}, List.Forall₂ R l m → List.Forall₂ R l m' → m = m'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 h2, .cons h1' h2' => by
    rw [hR _ _ _ h1 h1', forall2_fun hR h2 h2']

/-- A list of at most one component with property `P`, followed by
components without it, splits one way. -/
theorem opt_unique (P : Node → Prop) {a a' rest rest' : List Node}
    (ha : a.length ≤ 1) (hP : ∀ x ∈ a, P x) (ha' : a'.length ≤ 1) (hP' : ∀ x ∈ a', P x)
    (hr : ∀ y ∈ rest, ¬ P y) (hr' : ∀ y ∈ rest', ¬ P y) (he : a ++ rest = a' ++ rest') :
    a = a' ∧ rest = rest' := by
  match a, a', ha, ha' with
  | [], [], _, _ => exact ⟨rfl, he⟩
  | [], [x'], _, _ =>
    simp at he; subst he
    exact absurd (hP' x' (by simp)) (hr x' (by simp))
  | [x], [], _, _ =>
    simp at he; subst he
    exact absurd (hP x (by simp)) (hr' x (by simp))
  | [x], [x'], _, _ =>
    simp at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, rfl⟩

theorem algIdTlv_fun {t : Node} {a a' : AlgId} (h : AlgIdTlv t a) (h' : AlgIdTlv t a') : a = a' := by
  obtain ⟨alg, params⟩ := a
  obtain ⟨alg', params'⟩ := a'
  obtain ⟨ot, rest, rfl, ho, hp⟩ := h
  obtain ⟨ot', rest', he, ho', hp'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  have := oidNode_fun ho ho'
  subst this
  simp only [AlgId.mk.injEq, true_and]
  rcases hp with ⟨rfl, rfl⟩ | ⟨p, rfl, rfl⟩ <;> rcases hp' with ⟨h1, rfl⟩ | ⟨p', h1, rfl⟩
  · rfl
  · simp at h1
  · simp at h1
  · simp at h1; rw [h1]

theorem attributeTlv_fun {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node}
    {a a' : Attribute} (h : AttributeTlv r reg t a) (h' : AttributeTlv r reg t a') : a = a' := by
  obtain ⟨ty, vs⟩ := a
  obtain ⟨ty', vs'⟩ := a'
  obtain ⟨ot, rfl, ho, -, -⟩ := h
  obtain ⟨ot', he, ho', -, -⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only at ho ho'
  rw [oidNode_fun ho ho']

theorem attributesTlv_fun {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node}
    {as as' : List Attribute} (h : AttributesTlv r reg t as) (h' : AttributesTlv r reg t as') :
    as = as' := by
  obtain ⟨ts, rfl, hf, -⟩ := h
  obtain ⟨ts', he, hf', -⟩ := h'
  simp only [Node.cons.injEq, true_and] at he
  subst he
  exact forall2_fun (R := AttributeTlv r reg) (fun _ _ _ h1 h2 => attributeTlv_fun h1 h2) hf hf'

theorem attributesTlv_tag {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node}
    {as : List Attribute} (h : AttributesTlv r reg t as) : t.tag = ⟨.contextSpecific, 0⟩ := by
  obtain ⟨ts, rfl, -⟩ := h; rfl

theorem attrPart_shape {r : Rules} {reg : Charsets.Iso2022.Register} {part : List Node}
    {atts : Option (List Attribute)}
    (h : match atts with
      | none => part = []
      | some as => ∃ x, part = [x] ∧ AttributesTlv r reg x as) :
    part.length ≤ 1 ∧ ∀ x ∈ part, x.tag = ⟨.contextSpecific, 0⟩ := by
  cases atts with
  | none => simp only at h; subst h; simp
  | some as =>
    simp only at h
    obtain ⟨x, rfl, hx⟩ := h
    simp [attributesTlv_tag hx]

theorem pubPart_shape {r : Rules} {c : TagClass} {n : Nat} {part : List Node}
    {pk : Option (List Bool)}
    (h : match pk with
      | none => part = []
      | some bits => ∃ x, part = [x] ∧ BitStr r c n x bits) :
    part.length ≤ 1 ∧ ∀ x ∈ part, x.tag = ⟨c, n⟩ := by
  cases pk with
  | none => simp only at h; subst h; simp
  | some bits =>
    simp only at h
    obtain ⟨x, rfl, hx⟩ := h
    simp [bitStr_tag hx]

theorem oakTlv_fun {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node} {k k' : RawOak}
    (h : OakTlv r reg t k) (h' : OakTlv r reg t k') : k = k' := by
  obtain ⟨ver, alg, priv, atts, pub, ext⟩ := k
  obtain ⟨ver', alg', priv', atts', pub', ext'⟩ := k'
  obtain ⟨vt, at_, pt, rest, rfl, hv, ha, -, hp, ap, pp, hrest, hatt, hpub, hext⟩ := h
  obtain ⟨vt', at', pt', rest', he, hv', ha', -, hp', ap', pp', hrest', hatt', hpub', hext'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  simp only at hv ha hp hrest hatt hpub hext hv' ha' hp' hrest' hatt' hpub' hext'
  have e1 := intNode_fun hv hv'
  have e2 := algIdTlv_fun ha ha'
  have e3 := octetStr_fun _ hp hp'
  subst e1 e2 e3
  rw [hrest] at hrest'
  obtain ⟨l1, t1⟩ := attrPart_shape hatt
  obtain ⟨l1', t1'⟩ := attrPart_shape hatt'
  obtain ⟨l2, t2⟩ := pubPart_shape hpub
  obtain ⟨l2', t2'⟩ := pubPart_shape hpub'
  have notAttr : ∀ (p e : List Node), (∀ x ∈ p, x.tag = ⟨.contextSpecific, 1⟩) →
      (∀ x ∈ e, ¬ x.HasTag .contextSpecific 0 ∧ ¬ x.HasTag .contextSpecific 1 ∧ x.intrinsic r reg) →
      ∀ y ∈ p ++ e, ¬ y.tag = ⟨.contextSpecific, 0⟩ := by
    intro p e hp he y hy
    rcases List.mem_append.mp hy with hy | hy
    · rw [hp y hy]; simp
    · exact (he y hy).1
  obtain ⟨rfl, hr2⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 0⟩) l1 t1 l1' t1'
    (notAttr pp ext t2 hext) (notAttr pp' ext' t2' hext') (by simpa [List.append_assoc] using hrest')
  obtain ⟨rfl, rfl⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 1⟩) l2 t2 l2' t2'
    (fun y hy => (hext y hy).2.1) (fun y hy => (hext' y hy).2.1) hr2
  have ea : atts = atts' := by
    cases atts <;> cases atts' <;> simp only at hatt hatt'
    · rfl
    · obtain ⟨x, rfl, -⟩ := hatt'; simp at hatt
    · obtain ⟨x, rfl, -⟩ := hatt; simp at hatt'
    · obtain ⟨x, rfl, hx⟩ := hatt
      obtain ⟨x', he, hx'⟩ := hatt'
      simp at he; subst he
      rw [attributesTlv_fun hx hx']
  have ep : pub = pub' := by
    cases pub <;> cases pub' <;> simp only at hpub hpub'
    · rfl
    · obtain ⟨x, rfl, -⟩ := hpub'; simp at hpub
    · obtain ⟨x, rfl, -⟩ := hpub; simp at hpub'
    · obtain ⟨x, rfl, hx⟩ := hpub
      obtain ⟨x', he, hx'⟩ := hpub'
      simp at he; subst he
      rw [bitStr_fun _ hx hx']
  subst ea ep
  rfl

theorem otherPrimeTlv_fun {t : Node} {o o' : OtherPrimeInfo} (h : OtherPrimeTlv t o)
    (h' : OtherPrimeTlv t o') : o = o' := by
  obtain ⟨p, e, c⟩ := o
  obtain ⟨p', e', c'⟩ := o'
  obtain ⟨a, b, cc, rfl, ha, hb, hc⟩ := h
  obtain ⟨a', b', cc', he, ha', hb', hc'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  simp only at ha hb hc ha' hb' hc'
  rw [intNode_fun ha ha', intNode_fun hb hb', intNode_fun hc hc']

theorem rsaPrivateKeyTlv_fun {t : Node} {k k' : RsaPrivateKey} (h : RsaPrivateKeyTlv t k)
    (h' : RsaPrivateKeyTlv t k') : k = k' := by
  obtain ⟨v, n, e, d, p1, p2, e1, e2, co, op⟩ := k
  obtain ⟨v', n', e', d', p1', p2', e1', e2', co', op'⟩ := k'
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rest, rfl, h0, h1, h2, h3, h4, h5, h6, h7, h8, hr⟩ := h
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, rest', he, g0, g1, g2, g3, g4, g5, g6, g7, g8, hr'⟩ := h'
  simp only [Node.cons.injEq, true_and] at he
  obtain ⟨he1, rfl⟩ := List.append_inj he rfl
  simp only [List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he1
  simp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 g0 g1 g2 g3 g4 g5 g6 g7 g8 hr hr'
  rw [intNode_fun h0 g0, intNode_fun h1 g1, intNode_fun h2 g2, intNode_fun h3 g3,
    intNode_fun h4 g4, intNode_fun h5 g5, intNode_fun h6 g6, intNode_fun h7 g7, intNode_fun h8 g8]
  have : op = op' := by
    cases op <;> cases op' <;> simp only at hr hr'
    · rfl
    · obtain ⟨ys, rfl, -⟩ := hr'; simp at hr
    · obtain ⟨ys, rfl, -⟩ := hr; simp at hr'
    · obtain ⟨ys, rfl, hy⟩ := hr
      obtain ⟨ys', he, hy'⟩ := hr'
      simp at he; subst he
      rw [forall2_fun (R := OtherPrimeTlv) (fun _ _ _ h1 h2 => otherPrimeTlv_fun h1 h2) hy hy']
  rw [this]

theorem rsaPublicKeyTlv_fun {t : Node} {k k' : RsaPublicKey} (h : RsaPublicKeyTlv t k)
    (h' : RsaPublicKeyTlv t k') : k = k' := by
  obtain ⟨n, e⟩ := k
  obtain ⟨n', e'⟩ := k'
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  obtain ⟨a', b', he, ha', hb'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only at ha hb ha' hb'
  rw [intNode_fun ha ha', intNode_fun hb hb']

theorem rsaPubOfBits_fun {bits : List Bool} {k k' : RsaPublicKey} (h : RsaPubOfBits bits k)
    (h' : RsaPubOfBits bits k') : k = k' := by
  obtain ⟨-, t, ht, hk⟩ := h
  obtain ⟨-, t', ht', hk'⟩ := h'
  rw [nodeEncodes_unique ht ht'] at hk
  exact rsaPublicKeyTlv_fun hk hk'

theorem ecPrivateKeyTlv_fun {r : Rules} {t : Node} {k k' : EcPrivateKey}
    (h : EcPrivateKeyTlv r t k) (h' : EcPrivateKeyTlv r t k') : k = k' := by
  obtain ⟨v, priv, params, pub⟩ := k
  obtain ⟨v', priv', params', pub'⟩ := k'
  obtain ⟨vt, pt, rest, rfl, hv, hp, a, b, rfl, ha, hb⟩ := h
  obtain ⟨vt', pt', rest', he, hv', hp', a', b', hrest, ha', hb'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  simp only at hv hp ha hb hv' hp' ha' hb'
  rw [intNode_fun hv hv', octetStr_fun _ hp hp']
  have sa : ∀ (pa : Option Node) (part : List Node),
      (match pa with
        | none => part = []
        | some p => part = [.cons ⟨.contextSpecific, 0⟩ [p]]) →
      part.length ≤ 1 ∧ ∀ x ∈ part, x.tag = ⟨.contextSpecific, 0⟩ := by
    intro pa part hpa
    cases pa <;> simp only at hpa <;> subst hpa <;> simp [Node.tag]
  have sb : ∀ (pk : Option (List Bool)) (part : List Node),
      (match pk with
        | none => part = []
        | some bits => ∃ x, part = [.cons ⟨.contextSpecific, 1⟩ [x]] ∧ BitStr r .universal 3 x bits) →
      ∀ x ∈ part, ¬ x.tag = ⟨.contextSpecific, 0⟩ := by
    intro pk part hpk
    cases pk with
    | none => simp only at hpk; subst hpk; simp
    | some bits =>
      simp only at hpk
      obtain ⟨x, rfl, -⟩ := hpk
      simp [Node.tag]
  obtain ⟨la, ta⟩ := sa params a ha
  obtain ⟨la', ta'⟩ := sa params' a' ha'
  obtain ⟨rfl, rfl⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 0⟩) la ta la' ta'
    (sb pub b hb) (sb pub' b' hb') hrest
  have e1 : params = params' := by
    cases params <;> cases params' <;> simp only at ha ha'
    · rfl
    · subst ha'; simp at ha
    · subst ha; simp at ha'
    · subst ha; simp at ha'; rw [ha']
  have e2 : pub = pub' := by
    cases pub <;> cases pub' <;> simp only at hb hb'
    · rfl
    · obtain ⟨x, rfl, -⟩ := hb'; simp at hb
    · obtain ⟨x, rfl, -⟩ := hb; simp at hb'
    · obtain ⟨x, rfl, hx⟩ := hb
      obtain ⟨x', he, hx'⟩ := hb'
      simp at he; subst he
      rw [bitStr_fun _ hx hx']
  rw [e1, e2]

theorem defaultComp_shape {α : Type} {r : Rules} {n : Nat} {inner : Node → α → Prop} {d : α}
    {part : List Node} {v : α} (h : DefaultComp r n inner d part v) :
    part.length ≤ 1 ∧ ∀ x ∈ part, x.tag = ⟨.contextSpecific, n⟩ := by
  rcases h with ⟨rfl, -⟩ | ⟨x, rfl, -⟩ <;> simp [Node.tag]

theorem defaultComp_fun {α : Type} {r : Rules} {n : Nat} {inner : Node → α → Prop} {d : α}
    (hi : ∀ x v v', inner x v → inner x v' → v = v')
    {part : List Node} {v v' : α} (h : DefaultComp r n inner d part v)
    (h' : DefaultComp r n inner d part v') : v = v' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, rfl, hx, -⟩ <;> rcases h' with ⟨h1, rfl⟩ | ⟨x', h1, hx', -⟩
  · rfl
  · simp at h1
  · simp at h1
  · simp at h1; subst h1; exact hi _ _ _ hx hx'

/-- Components whose context-specific tag numbers are all at least `m`. -/
def Above (m : Nat) (l : List Node) : Prop :=
  ∀ x ∈ l, ∃ i, m ≤ i ∧ x.tag = ⟨.contextSpecific, i⟩

theorem above_of_tag {l : List Node} {j : Nat} (h : ∀ x ∈ l, x.tag = ⟨.contextSpecific, j⟩) :
    Above j l := fun x hx => ⟨j, Nat.le_refl _, h x hx⟩

theorem above_mono {l : List Node} {j m : Nat} (h : Above j l) (hm : m ≤ j) : Above m l := by
  intro x hx; obtain ⟨i, hi, ht⟩ := h x hx; exact ⟨i, by omega, ht⟩

theorem above_append {l l' : List Node} {j : Nat} (h : Above j l) (h' : Above j l') :
    Above j (l ++ l') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem above_not {l : List Node} {m : Nat} (h : Above (m + 1) l) :
    ∀ y ∈ l, ¬ y.tag = ⟨.contextSpecific, m⟩ := by
  intro y hy hyt
  obtain ⟨j, hj, hjt⟩ := h y hy
  rw [hyt] at hjt; simp at hjt; omega

theorem pssParamsTlv_fun {r : Rules} {t : Node} {p p' : PssParams} (h : PssParamsTlv r t p)
    (h' : PssParamsTlv r t p') : p = p' := by
  obtain ⟨ha, mg, sl, tf⟩ := p
  obtain ⟨ha', mg', sl', tf'⟩ := p'
  obtain ⟨a, b, c, d, rfl, h0, h1, h2, h3⟩ := h
  obtain ⟨a', b', c', d', he, g0, g1, g2, g3⟩ := h'
  simp only [Node.cons.injEq, true_and] at he
  simp only at h0 h1 h2 h3 g0 g1 g2 g3
  obtain ⟨l0, t0⟩ := defaultComp_shape h0
  obtain ⟨l1, t1⟩ := defaultComp_shape h1
  obtain ⟨l2, t2⟩ := defaultComp_shape h2
  obtain ⟨l3, t3⟩ := defaultComp_shape h3
  obtain ⟨l0', t0'⟩ := defaultComp_shape g0
  obtain ⟨l1', t1'⟩ := defaultComp_shape g1
  obtain ⟨l2', t2'⟩ := defaultComp_shape g2
  obtain ⟨l3', t3'⟩ := defaultComp_shape g3
  have r3 := above_of_tag t3
  have r3' := above_of_tag t3'
  have r23 := above_append (above_of_tag t2) (above_mono r3 (by omega))
  have r23' := above_append (above_of_tag t2') (above_mono r3' (by omega))
  have r123 := above_append (above_of_tag t1) (above_mono r23 (by omega))
  have r123' := above_append (above_of_tag t1') (above_mono r23' (by omega))
  obtain ⟨rfl, e1⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 0⟩) l0 t0 l0' t0'
    (above_not r123) (above_not r123') (by simpa [List.append_assoc] using he)
  obtain ⟨rfl, e2⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 1⟩) l1 t1 l1' t1'
    (above_not r23) (above_not r23') e1
  obtain ⟨rfl, rfl⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 2⟩) l2 t2 l2' t2'
    (above_not r3) (above_not r3') e2
  have e0 := defaultComp_fun (inner := AlgIdTlv) (fun _ _ _ h1 h2 => algIdTlv_fun h1 h2) h0 g0
  have e1 := defaultComp_fun (inner := AlgIdTlv) (fun _ _ _ h1 h2 => algIdTlv_fun h1 h2) h1 g1
  have e2 := defaultComp_fun (inner := UIntNode) (fun _ _ _ h1 h2 => intNode_fun h1 h2) h2 g2
  have e3 := defaultComp_fun (inner := UIntNode) (fun _ _ _ h1 h2 => intNode_fun h1 h2) h3 g3
  subst e0 e1 e2 e3
  rfl

theorem epkiTlv_fun {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node}
    {v v' : EncryptedPrivateKeyInfo} (h : EpkiTlv r reg t v) (h' : EpkiTlv r reg t v') :
    v = v' := by
  obtain ⟨alg, data⟩ := v
  obtain ⟨alg', data'⟩ := v'
  obtain ⟨at_, dt, rfl, ha, -, hd⟩ := h
  obtain ⟨at', dt', he, ha', -, hd'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only at ha hd ha' hd'
  rw [algIdTlv_fun ha ha', octetStr_fun dt hd hd']

end Keys

namespace Keys

open Asn1Spec

/-! ## The key material is read one way -/

theorem rsaPubField_fun {k : RawOak} {p p' : Option RsaPublicKey} (h : RsaPubField k p)
    (h' : RsaPubField k p') : p = p' := by
  unfold RsaPubField at h h'
  cases hk : k.publicKey <;> cases p <;> cases p' <;> simp only [hk] at h h' <;>
    first | rfl | rw [rsaPubOfBits_fun h h']

theorem materialOf_fun {r : Rules} {k : RawOak} {M M' : KeyMaterial} (h : MaterialOf r k M)
    (h' : MaterialOf r k M') : M = M' := by
  cases M <;> cases M' <;> simp only [MaterialOf] at h h'
  all_goals try first
    | rfl
    | (exfalso; have := h.1.symm.trans h'.1; cases this; done)
    | (exfalso; rcases h' with h' | ⟨⟨x, h'⟩, -⟩ <;> (have := h.1.symm.trans h'; cases this); done)
    | (exfalso; rcases h with h | ⟨⟨x, h⟩, -⟩ <;> (have := h'.1.symm.trans h; cases this); done)
  next key pub key' pub' =>
    obtain ⟨-, ⟨t, ht, hk⟩, hp⟩ := h
    obtain ⟨-, ⟨t', ht', hk'⟩, hp'⟩ := h'
    rw [nodeEncodes_unique ht ht'] at hk
    rw [rsaPrivateKeyTlv_fun hk hk', rsaPubField_fun hp hp']
  next params key pub params' key' pub' =>
    obtain ⟨-, hpp, ⟨t, ht, hk⟩, hp⟩ := h
    obtain ⟨-, hpp', ⟨t', ht', hk'⟩, hp'⟩ := h'
    rw [nodeEncodes_unique ht ht'] at hk
    rw [rsaPrivateKeyTlv_fun hk hk', rsaPubField_fun hp hp']
    have : params = params' := by
      cases params <;> cases params' <;> simp only at hpp hpp'
      · rfl
      · obtain ⟨p, hp, -⟩ := hpp'; rw [hp] at hpp; cases hpp
      · obtain ⟨p, hp, -⟩ := hpp; rw [hp] at hpp'; cases hpp'
      · obtain ⟨p, hp, hq⟩ := hpp
        obtain ⟨p', hp', hq'⟩ := hpp'
        rw [hp] at hp'; cases hp'
        rw [pssParamsTlv_fun hq hq']
    rw [this]
  next alg c key alg' c' key' =>
    obtain ⟨ha, hc, t, ht, hk⟩ := h
    obtain ⟨ha', hc', t', ht', hk'⟩ := h'
    rw [ha] at ha'; cases ha'
    rw [hc] at hc'; cases hc'
    rw [nodeEncodes_unique ht ht'] at hk
    rw [ecPrivateKeyTlv_fun hk hk']
  next alg c key =>
    exfalso
    rcases h' with h' | ⟨-, ho⟩
    · have := h.1.symm.trans h'; cases this
    · have := h.2.1
      unfold oakOuterCurve at this
      rw [otherNamedCurve_none ho] at this; cases this
  next a priv pub a' priv' pub' =>
    obtain ⟨ha, ⟨t, ht, hk⟩, rfl⟩ := h
    obtain ⟨ha', ⟨t', ht', hk'⟩, rfl⟩ := h'
    rw [ha] at ha'; cases ha'
    rw [nodeEncodes_unique ht ht'] at hk
    rw [octetStr_fun t' hk hk']
  next alg c key =>
    exfalso
    rcases h with h | ⟨-, ho⟩
    · have := h'.1.symm.trans h; cases this
    · have := h'.2.1
      unfold oakOuterCurve at this
      rw [otherNamedCurve_none ho] at this; cases this

/-! ## One meaning per message -/

theorem oak_denotes_unique {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules}
    {b : Bytes} {v v' : OneAsymmetricKey} (h : (oneAsymmetricKey km reg).denotes r b v)
    (h' : (oneAsymmetricKey km reg).denotes r b v') : v = v' := by
  obtain ⟨raw, mat⟩ := v
  obtain ⟨raw', mat'⟩ := v'
  obtain ⟨t, ht, hk, hm⟩ := h
  obtain ⟨t', ht', hk', hm'⟩ := h'
  rw [nodeEncodes_unique ht ht'] at hk
  have := oakTlv_fun hk hk'
  simp only at this hm hm'
  subst this
  rw [materialOf_fun hm hm']

/-- The element relation of AsymmetricKeyPackage's `denotes`. -/
theorem packageElem_fun {r : Rules} {reg : Charsets.Iso2022.Register} (x : Node)
    (v v' : OneAsymmetricKey) (h : OakTlv r reg x v.raw ∧ MaterialOf r v.raw v.material)
    (h' : OakTlv r reg x v'.raw ∧ MaterialOf r v'.raw v'.material) : v = v' := by
  obtain ⟨raw, mat⟩ := v
  obtain ⟨raw', mat'⟩ := v'
  have := oakTlv_fun h.1 h'.1
  simp only at this h h'
  subst this
  rw [materialOf_fun h.2 h'.2]

theorem package_denotes_unique {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules}
    {b : Bytes} {vs vs' : List OneAsymmetricKey}
    (h : (asymmetricKeyPackage km reg).denotes r b vs)
    (h' : (asymmetricKeyPackage km reg).denotes r b vs') : vs = vs' := by
  obtain ⟨t, ts, ht, rfl, hf⟩ := h
  obtain ⟨t', ts', ht', rfl, hf'⟩ := h'
  have := nodeEncodes_unique ht ht'
  simp only [Node.cons.injEq, true_and] at this
  subst this
  exact forall2_fun (R := fun x v => OakTlv r reg x v.raw ∧ MaterialOf r v.raw v.material)
    packageElem_fun hf hf'

theorem epki_denotes_unique {reg : Charsets.Iso2022.Register} {r : Rules} {b : Bytes}
    {v v' : EncryptedPrivateKeyInfo} (h : (encryptedPrivateKeyInfo reg).denotes r b v)
    (h' : (encryptedPrivateKeyInfo reg).denotes r b v') : v = v' := by
  obtain ⟨t, ht, hk⟩ := h
  obtain ⟨t', ht', hk'⟩ := h'
  rw [nodeEncodes_unique ht ht'] at hk
  exact epkiTlv_fun hk hk'

theorem ecKey_denotes_unique {km : KeyMath} {r : Rules} {b : Bytes} {v v' : EcKeyValue}
    (h : (ecPrivateKey km).denotes r b v) (h' : (ecPrivateKey km).denotes r b v') : v = v' := by
  obtain ⟨key, c⟩ := v
  obtain ⟨key', c'⟩ := v'
  obtain ⟨t, ht, hk, hc⟩ := h
  obtain ⟨t', ht', hk', hc'⟩ := h'
  rw [nodeEncodes_unique ht ht'] at hk
  have := ecPrivateKeyTlv_fun hk hk'
  simp only at this hc hc'
  subst this
  rw [← hc, ← hc']

end Keys

namespace Keys

open Asn1Spec

/-! ## Input with no reading breaks a named rule -/

theorem layer_parse {α : Type} {r : Rules} {shape : Node → α → Prop} {rules : α → Error → Prop}
    {bytes : Bytes} (h : ∀ e, ¬ LayerMust r shape rules bytes e) :
    ∃ t a, NodeEncodes r t bytes ∧ shape t a := by
  by_contra hno
  by_cases ht : ∃ t, NodeEncodes r t bytes
  · exact h .asn1 (Or.inr (Or.inl ⟨rfl, ht, hno⟩))
  · exact h .tlv (Or.inl ⟨rfl, ht⟩)

/-- The algorithm-specific part of `OakMust`, for a known algorithm class. -/
def oakMustAlg (k : RawOak) (e : Error) : AlgClass → Prop
  | .rsa | .rsaPss =>
      LayerMust .ber RsaPrivateKeyTlv RsaKeyMust k.privateKey e ∨
      (e = .publicKeyFormat ∧ ∃ bits, k.publicKey = some bits ∧ ¬ ∃ pk, RsaPubOfBits bits pk)
  | .ec _ =>
      LayerMust .ber (EcPrivateKeyTlv .ber)
        (EcKeyMust (.inPkcs8 k.privateKeyAlgorithm.parameters)) k.privateKey e ∨
      (∃ bits, k.publicKey = some bits ∧ EcPublicMust (oakOuterCurve k) bits e)
  | .curve a =>
      LayerMust .ber (OctetStr .ber .universal 4) (CurveKeyMust a) k.privateKey e ∨
      (∃ bits, k.publicKey = some bits ∧ CurvePublicMust a bits e)
  | .unknown => False

theorem oakMust_class {r : Rules} {k : RawOak} {e : Error} {c : AlgClass}
    (hc : classify k.privateKeyAlgorithm.algorithm = c) (h : oakMustAlg k e c) :
    OakMust r k e := by
  unfold OakMust; rw [hc]
  cases c <;> exact Or.inr (Or.inr h)

/-- The `.algorithmParameters` case of `AlgMust`, for a known class. -/
def algMustAlg (r : Rules) (a : AlgId) : AlgClass → Prop
  | .rsa => ¬ ∃ p, a.parameters = some p ∧ NullNode p
  | .rsaPss =>
      a.parameters = none ∨
      (∃ p, a.parameters = some p ∧ ¬ ∃ pp, PssParamsTlv r p pp) ∨
      (∃ p pp, a.parameters = some p ∧ PssParamsTlv r p pp ∧ PssMust pp .algorithmParameters)
  | .ec _ => a.parameters = none ∨ ∃ p, a.parameters = some p ∧ ¬ ∃ o, OidNode p o
  | .curve _ => a.parameters ≠ none
  | .unknown => False

theorem algMust_class {r : Rules} {a : AlgId} {c : AlgClass} (hc : classify a.algorithm = c)
    (h : algMustAlg r a c) : AlgMust r a .algorithmParameters := by
  unfold AlgMust; rw [hc]
  cases c <;> exact h

/-- A PrivateKeyInfo whose fields read and that breaks no MUST rule carries
key material: every way the material can fail to read is a MUST rule. -/
theorem material_exists {r : Rules} {k : RawOak} (hno : ∀ e, ¬ OakMust r k e) :
    ∃ M, MaterialOf r k M := by
  have alg : ∀ c, classify k.privateKeyAlgorithm.algorithm = c →
      ¬ AlgMust r k.privateKeyAlgorithm .algorithmParameters := fun _ _ h =>
    hno .algorithmParameters (Or.inr (Or.inl h))
  have rsaKey : (classify k.privateKeyAlgorithm.algorithm = .rsa ∨
      classify k.privateKeyAlgorithm.algorithm = .rsaPss) →
      (∃ t key, NodeEncodes .ber t k.privateKey ∧ RsaPrivateKeyTlv t key) ∧
      ∃ pub, RsaPubField k pub := by
    intro hc
    constructor
    · apply layer_parse (rules := RsaKeyMust)
      intro e he
      rcases hc with hc | hc
      · exact hno e (oakMust_class hc (Or.inl he))
      · exact hno e (oakMust_class hc (Or.inl he))
    · cases hp : k.publicKey with
      | none => exact ⟨none, by simp [RsaPubField, hp]⟩
      | some bits =>
        by_cases hb : ∃ pk, RsaPubOfBits bits pk
        · obtain ⟨pk, hpk⟩ := hb; exact ⟨some pk, by simp [RsaPubField, hp, hpk]⟩
        · exfalso
          rcases hc with hc | hc
          · exact hno .publicKeyFormat (oakMust_class hc (Or.inr ⟨rfl, bits, hp, hb⟩))
          · exact hno .publicKeyFormat (oakMust_class hc (Or.inr ⟨rfl, bits, hp, hb⟩))
  cases hc : classify k.privateKeyAlgorithm.algorithm with
  | rsa =>
    obtain ⟨⟨t, key, ht, hk⟩, pub, hpub⟩ := rsaKey (Or.inl hc)
    exact ⟨.rsa key pub, hc, ⟨t, ht, hk⟩, hpub⟩
  | rsaPss =>
    obtain ⟨⟨t, key, ht, hk⟩, pub, hpub⟩ := rsaKey (Or.inr hc)
    cases hp : k.privateKeyAlgorithm.parameters with
    | none => exact ⟨.rsaPss none key pub, hc, hp, ⟨t, ht, hk⟩, hpub⟩
    | some p =>
      by_cases hpp : ∃ pp, PssParamsTlv r p pp
      · obtain ⟨pp, hpp⟩ := hpp
        exact ⟨.rsaPss (some pp) key pub, hc, ⟨p, hp, hpp⟩, ⟨t, ht, hk⟩, hpub⟩
      · exact absurd (algMust_class hc (Or.inr (Or.inl ⟨p, hp, hpp⟩))) (alg _ hc)
  | ec x =>
    cases hp : k.privateKeyAlgorithm.parameters with
    | none => exact absurd (algMust_class hc (Or.inl hp)) (alg _ hc)
    | some p =>
      by_cases ho : ∃ o, OidNode p o
      · obtain ⟨o, ho⟩ := ho
        by_cases hin : ∃ c : Curve, o = c.oid
        · obtain ⟨c, rfl⟩ := hin
          obtain ⟨t, key, ht, hk⟩ := layer_parse (rules :=
            EcKeyMust (.inPkcs8 k.privateKeyAlgorithm.parameters))
            (fun e he => hno e (oakMust_class hc (Or.inl he)))
          refine ⟨.ec x c key, hc, ?_, t, ht, hk⟩
          unfold oakOuterCurve
          rw [hp]
          exact curveOfParams_of_oid ho
        · refine ⟨.other, Or.inr ⟨⟨x, hc⟩, p, o, hp, ho, ?_⟩⟩
          intro c hoc
          exact hin ⟨c, hoc⟩
      · exact absurd (algMust_class hc (Or.inr ⟨p, hp, ho⟩)) (alg _ hc)
  | curve a =>
    obtain ⟨t, key, ht, hk⟩ := layer_parse (rules := CurveKeyMust a)
      (fun e he => hno e (oakMust_class hc (Or.inl he)))
    exact ⟨.curve a key (k.publicKey.map bitsToBytes), hc, ⟨t, ht, hk⟩, rfl⟩
  | unknown => exact ⟨.other, Or.inl hc⟩

theorem oak_error_exists {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules} {b : Bytes}
    (h : ¬ ∃ v, (oneAsymmetricKey km reg).denotes r b v) :
    ∃ e, (oneAsymmetricKey km reg).must r b e := by
  by_contra hno
  have hl : ∀ e, ¬ LayerMust r (OakTlv r reg) (OakMust r) b e := fun e he => hno ⟨e, he⟩
  obtain ⟨t, k, ht, hk⟩ := layer_parse hl
  have hm : ∀ e, ¬ OakMust r k e := fun e he => hl e (Or.inr (Or.inr ⟨t, k, ht, hk, he⟩))
  obtain ⟨M, hM⟩ := material_exists hm
  exact h ⟨⟨k, M⟩, t, ht, hk, hM⟩

theorem package_error_exists {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules}
    {b : Bytes} (h : ¬ ∃ vs, (asymmetricKeyPackage km reg).denotes r b vs) :
    ∃ e, (asymmetricKeyPackage km reg).must r b e := by
  by_contra hno
  have hl : ∀ e, ¬ LayerMust r (PackageTlv r reg)
      (fun ks e => (e = .emptyPackage ∧ ks = []) ∨ ∃ k ∈ ks, OakMust r k e) b e :=
    fun e he => hno ⟨e, he⟩
  obtain ⟨t, ks, ht, ts, rfl, hf⟩ := layer_parse hl
  have hm : ∀ k ∈ ks, ∀ e, ¬ OakMust r k e := fun k hk e he =>
    hl e (Or.inr (Or.inr ⟨_, ks, ht, ⟨ts, rfl, hf⟩, Or.inr ⟨k, hk, he⟩⟩))
  have build : ∀ (ts : List Node) (ks : List RawOak), List.Forall₂ (OakTlv r reg) ts ks →
      (∀ k ∈ ks, ∀ e, ¬ OakMust r k e) →
      ∃ vs, List.Forall₂ (fun (x : Node) (v : OneAsymmetricKey) =>
        OakTlv r reg x v.raw ∧ MaterialOf r v.raw v.material) ts vs := by
    intro ts ks hf hm
    induction hf with
    | nil => exact ⟨[], .nil⟩
    | @cons x k xs ks' hx _ ih =>
      obtain ⟨M, hM⟩ := material_exists (hm k (by simp))
      obtain ⟨vs, hvs⟩ := ih (fun k' hk' => hm k' (List.mem_cons_of_mem _ hk'))
      exact ⟨⟨k, M⟩ :: vs, .cons ⟨hx, hM⟩ hvs⟩
  obtain ⟨vs, hvs⟩ := build ts ks hf hm
  exact h ⟨vs, _, ts, ht, rfl, hvs⟩

theorem epki_error_exists {reg : Charsets.Iso2022.Register} {r : Rules} {b : Bytes}
    (h : ¬ ∃ v, (encryptedPrivateKeyInfo reg).denotes r b v) :
    ∃ e, (encryptedPrivateKeyInfo reg).must r b e := by
  by_contra hno
  obtain ⟨t, v, ht, hv⟩ := layer_parse (rules := fun _ _ => False)
    (fun e he => hno ⟨e, he⟩)
  exact h ⟨v, t, ht, hv⟩

theorem ecKey_error_exists {km : KeyMath} {r : Rules} {b : Bytes}
    (h : ¬ ∃ v, (ecPrivateKey km).denotes r b v) : ∃ e, (ecPrivateKey km).must r b e := by
  by_contra hno
  obtain ⟨t, key, ht, hk⟩ := layer_parse (rules := EcKeyMust .standalone)
    (fun e he => hno ⟨e, he⟩)
  exact h ⟨⟨key, ecKeyCurve .standalone key⟩, t, ht, hk, rfl⟩

/-! ## A conforming decoder exists -/

/-- If a format's readings are unique and every input without a reading breaks
a MUST rule, a decoder meets `Format.Decoder`: it accepts exactly the valid
inputs, with their one meaning, and rejects every other input with a code
the format permits for it. -/
theorem decoder_of {V : Type} (F : Format V) (r : Rules) (hrefl : ∀ v, F.equiv v v)
    (huniq : ∀ b v v', F.denotes r b v → F.denotes r b v' → v = v')
    (herr : ∀ b, (¬ ∃ v, F.denotes r b v) → ∃ e, F.must r b e) :
    ∃ dec, F.Decoder r dec := by
  classical
  have reject : ∀ b, (¬ ∃ v, F.Valid r b v) → ∃ e, F.must r b e ∨ F.may r b e := by
    intro b hb
    by_cases hd : ∃ v, F.denotes r b v
    · obtain ⟨v, hv⟩ := hd
      by_contra hne
      exact hb ⟨v, ⟨hv, fun e he => hne ⟨e, Or.inl he⟩⟩, fun e he => hne ⟨e, Or.inr he⟩⟩
    · obtain ⟨e, he⟩ := herr b hd
      exact ⟨e, Or.inl he⟩
  refine ⟨fun b => if h : ∃ v, F.Valid r b v then .ok h.choose
    else .error (reject b h).choose, ?_, ?_, ?_⟩
  · intro b v hv
    by_cases h : ∃ v, F.Valid r b v
    · simp only [h, dite_true, Except.ok.injEq] at hv
      subst hv
      exact ⟨_, h.choose_spec.1, hrefl _⟩
    · simp only [h, dite_false] at hv; cases hv
  · intro b e he
    by_cases h : ∃ v, F.Valid r b v
    · simp only [h, dite_true] at he; cases he
    · simp only [h, dite_false, Except.error.injEq] at he
      subst he
      exact (reject b h).choose_spec
  · intro b v hv
    have h : ∃ v, F.Valid r b v := ⟨v, hv⟩
    refine ⟨h.choose, by simp only [h, dite_true], ?_⟩
    rw [huniq b _ _ h.choose_spec.1.1 hv.1.1]
    exact hrefl _

theorem forall2_refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) :
    ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (h a) (forall2_refl h l)

theorem attrsEquiv_refl : ∀ (a : Option (List Attribute)), AttrsEquiv a a
  | none => trivial
  | some xs => ⟨xs, List.Perm.refl _, forall2_refl (fun _ => ⟨rfl, List.Perm.refl _⟩) xs⟩

theorem oakEquiv_refl (v : OneAsymmetricKey) : OneAsymmetricKey.Equiv v v :=
  ⟨rfl, rfl, rfl, attrsEquiv_refl _, rfl, rfl, rfl⟩

theorem oneAsymmetricKey_decoder (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    ∃ dec, (oneAsymmetricKey km reg).Decoder r dec :=
  decoder_of _ r oakEquiv_refl (fun _ _ _ => oak_denotes_unique) (fun _ => oak_error_exists)

theorem asymmetricKeyPackage_decoder (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    ∃ dec, (asymmetricKeyPackage km reg).Decoder r dec :=
  decoder_of _ r (fun _ => forall2_refl oakEquiv_refl _)
    (fun _ _ _ => package_denotes_unique) (fun _ => package_error_exists)

theorem encryptedPrivateKeyInfo_decoder (reg : Charsets.Iso2022.Register) (r : Rules) :
    ∃ dec, (encryptedPrivateKeyInfo reg).Decoder r dec :=
  decoder_of _ r (fun _ => rfl) (fun _ _ _ => epki_denotes_unique) (fun _ => epki_error_exists)

theorem ecPrivateKey_decoder (km : KeyMath) (r : Rules) :
    ∃ dec, (ecPrivateKey km).Decoder r dec :=
  decoder_of _ r (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ => ecKey_denotes_unique)
    (fun _ => ecKey_error_exists)

/-! ## The receivers are satisfiable -/

/-- The register of the entries `Charsets.Iso2022.held` itself meets the
receiver's register conditions. -/
theorem held_extends : Charsets.Iso2022.held.Extends := fun _ _ h => h

/-- RFC 5958 Section 2: for every register a receiver may hold, a conforming
BER receiver of OneAsymmetricKey exists. -/
theorem oakReceiver_satisfiable (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (he : reg.Extends) (hs : reg.Sound) : ∃ dec, OakReceiver km reg dec := by
  obtain ⟨dec, hd⟩ := oneAsymmetricKey_decoder km reg .ber
  exact ⟨dec, he, hs, hd⟩

theorem packageReceiver_satisfiable (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (he : reg.Extends) (hs : reg.Sound) : ∃ dec, PackageReceiver km reg dec := by
  obtain ⟨dec, hd⟩ := asymmetricKeyPackage_decoder km reg .ber
  exact ⟨dec, he, hs, hd⟩

theorem epkiReceiver_satisfiable (reg : Charsets.Iso2022.Register)
    (he : reg.Extends) (hs : reg.Sound) : ∃ dec, EpkiReceiver reg dec := by
  obtain ⟨dec, hd⟩ := encryptedPrivateKeyInfo_decoder reg .ber
  exact ⟨dec, he, hs, .ber, hd⟩

theorem ecKeyReceiver_satisfiable (km : KeyMath) : ∃ dec, EcKeyReceiver km dec := by
  obtain ⟨dec, hd⟩ := ecPrivateKey_decoder km .ber
  exact ⟨dec, .ber, hd⟩

/-- A register meeting the receiver conditions exists: `held`. -/
theorem held_receiver_register :
    Charsets.Iso2022.held.Extends ∧ Charsets.Iso2022.held.Sound :=
  ⟨held_extends, Charsets.Iso2022.held_sound⟩

end Keys


end
