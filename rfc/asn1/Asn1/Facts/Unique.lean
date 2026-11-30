import Asn1.Facts.PrimUnique

section

set_option autoImplicit false

/-!
# A DER encoding has one meaning

* `node_encode_inj`: an encoding tree is determined by its octets.
* `enc_unique`: under a well-formed schema, two values encoded by the same
  tree are the same abstract value (`SameValue`).
* `decodes_unique`: two values decoded from the same octets are the same
  abstract value.

The distinct-tag rules of X.680 (25.6, 27.3, 29.3, 31.2.9, 52.7) are what
make the reading unique; each is used where it is needed.
-/

namespace Asn1Spec

/-! ## Nodes are their octets -/

theorem length_le_encodeAll {x : Node} : ∀ {cs : List Node}, x ∈ cs →
    x.encode.length ≤ (Node.encodeAll cs).length
  | c :: cs, h => by
    simp only [List.mem_cons] at h
    rw [Node.encodeAll_cons, List.length_append]
    rcases h with rfl | h
    · omega
    · have := length_le_encodeAll h; omega

theorem contents_lt_encode (n : Node) : n.contents.length < n.encode.length := by
  rw [Node.encode_eq]
  have := identifierOctets_ne_nil n.tag n.isCons
  have : 0 < (identifierOctets n.tag n.isCons).length := List.length_pos_iff.mpr this
  simp only [List.length_append]
  omega

theorem node_prefix_inj : ∀ (k : Nat) (n n' : Node) (r r' : Bytes), n.encode.length ≤ k →
    LengthsOk n → LengthsOk n' → n.encode ++ r = n'.encode ++ r' → n = n' ∧ r = r' := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro n n' r r' hk hl hl' heq
    have h1 := readTlv_node n hl.encodable r
    have h2 := readTlv_node n' hl'.encodable r'
    rw [heq, h2] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq, Header.mk.injEq] at h1
    obtain ⟨⟨htag, hcons, _⟩, hcont, hr⟩ := h1
    refine ⟨?_, hr.symm⟩
    cases n with
    | prim t c =>
      cases n' with
      | prim t' c' =>
        simp only [Node.tag, Node.contents] at htag hcont
        rw [htag, hcont]
      | cons t' cs' => simp [Node.isCons] at hcons
    | cons t cs =>
      cases n' with
      | prim t' c' => simp [Node.isCons] at hcons
      | cons t' cs' =>
        simp only [Node.tag, Node.contents] at htag hcont
        have htag' := htag.symm
        subst htag'
        -- the children, one after another
        have hlt : (Node.encodeAll cs).length < k + 1 := by
          have := contents_lt_encode (.cons t cs)
          simp only [Node.contents] at this
          omega
        have kids : ∀ (as bs : List Node), (∀ x, x ∈ as → LengthsOk x ∧ x.encode.length < k) →
            (∀ x, x ∈ bs → LengthsOk x) → Node.encodeAll as = Node.encodeAll bs → as = bs := by
          intro as
          induction as with
          | nil =>
            intro bs _ _ h
            exact (Node.encodeAll_eq_nil bs (by rw [← h, Node.encodeAll_nil])).symm
          | cons a as iha =>
            intro bs ha hb h
            cases bs with
            | nil =>
              rw [Node.encodeAll_nil] at h
              exact absurd (Node.encodeAll_eq_nil _ h) (by simp)
            | cons b bs =>
              rw [Node.encodeAll_cons, Node.encodeAll_cons] at h
              have hal := ha a (by simp)
              obtain ⟨rfl, hrest⟩ := ih a.encode.length hal.2 a b _ _ (Nat.le_refl _) hal.1
                (hb b (by simp)) h
              rw [iha bs (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) hrest]
        have hcs : ∀ x, x ∈ cs → LengthsOk x ∧ x.encode.length < k := by
          intro x hx
          refine ⟨?_, ?_⟩
          · cases hl with
            | cons _ h => exact h x hx
          · have := length_le_encodeAll hx
            have := contents_lt_encode (.cons t cs)
            simp only [Node.contents] at this
            omega
        have hcs' : ∀ x, x ∈ cs' → LengthsOk x := by
          intro x hx
          cases hl' with
          | cons _ h => exact h x hx
        rw [kids cs cs' hcs hcs' hcont.symm]

theorem node_encode_inj {n n' : Node} (hl : LengthsOk n) (hl' : LengthsOk n')
    (h : n.encode = n'.encode) : n = n' :=
  (node_prefix_inj _ n n' [] [] (Nat.le_refl _) hl hl' (by rw [h])).1

/-! ## Tags of encodings -/

theorem enc_hasTag : ∀ {s : Schema} {v : Value} {n : Node}, Enc s v n → HasTag s n.tag
  | _, _, _, .prim hk _ _ _ _ => HasTag.prim hk
  | _, _, _, .namedBits _ _ => HasTag.prim (k := .bitString true) rfl
  | _, _, _, .openType _ => HasTag.openType
  | _, _, _, .sequence _ _ _ _ => HasTag.sequence
  | _, _, _, .sequenceOf _ _ => HasTag.sequenceOf
  | _, _, _, .set _ _ _ => HasTag.set
  | _, _, _, .setOf _ _ _ _ => HasTag.setOf
  | _, _, _, .choice hi ha => HasTag.choice (List.mem_of_getElem? hi) (enc_hasTag ha)
  | _, _, _, .explicit _ => HasTag.tagged
  | _, _, _, .implicit _ => by rw [retag_tag]; exact HasTag.tagged

/-- A type that is not an untagged CHOICE or open type has one tag. -/
theorem hasTag_unique {s : Schema} (hs : ¬ s.IsChoiceOrOpen) {t t' : Tag} (h : HasTag s t)
    (h' : HasTag s t') : t = t' := by
  cases h with
  | prim hk => rw [hasTag_prim hk h']
  | openType => exact absurd trivial hs
  | sequence => rw [hasTag_sequence h']
  | sequenceOf => rw [hasTag_sequenceOf h']
  | set => rw [hasTag_set h']
  | setOf => rw [hasTag_setOf h']
  | choice _ _ => exact absurd trivial hs
  | tagged => rw [hasTag_tagged h']

/-! ## Components -/

theorem encFields_nil_absent : ∀ {fs : List (Schema × Presence)} {vs : List (Option Value)},
    EncFields fs vs [] → AbsentFrom fs vs 0
  | _, _, .nil => fun j _ => Or.inr (Or.inl (by simp))
  | _, _, .absent h => by
    intro j _
    cases j with
    | zero => exact Or.inl rfl
    | succ j => exact (notEncodedAt_succ _ _ _ _ j).mpr (encFields_nil_absent h j (Nat.zero_le _))
  | _, _, .defaultOmitted hs _ h => by
    intro j _
    cases j with
    | zero => exact Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hs⟩)
    | succ j => exact (notEncodedAt_succ _ _ _ _ j).mpr (encFields_nil_absent h j (Nat.zero_le _))

/-- The first encoded component belongs to a field whose earlier fields are
all OPTIONAL or DEFAULT. -/
theorem encFields_first : ∀ {fs : List (Schema × Presence)} {vs : List (Option Value)} {m : Node}
    {ms : List Node}, EncFields fs vs (m :: ms) →
    ∃ (j : Nat) (g : Schema × Presence), fs[j]? = some g ∧ HasTag g.1 m.tag ∧
      ∀ (k : Nat) (f : Schema × Presence), k < j → fs[k]? = some f → f.2 ≠ Presence.required
  | _, _, _, _, .present he _ _ => ⟨0, _, rfl, enc_hasTag he, fun _ _ hk => absurd hk (by omega)⟩
  | _, _, _, _, .absent h => by
    obtain ⟨j, g, hj, hg, hb⟩ := encFields_first h
    refine ⟨j + 1, g, by simpa using hj, hg, ?_⟩
    intro k f hk hf
    cases k with
    | zero => simp at hf; rw [← hf]; simp
    | succ k => exact hb k f (by omega) (by simpa using hf)
  | _, _, _, _, .defaultOmitted _ _ h => by
    obtain ⟨j, g, hj, hg, hb⟩ := encFields_first h
    refine ⟨j + 1, g, by simpa using hj, hg, ?_⟩
    intro k f hk hf
    cases k with
    | zero => simp at hf; rw [← hf]; simp
    | succ k => exact hb k f (by omega) (by simpa using hf)

theorem encFields_mem : ∀ {fs : List (Schema × Presence)} {vs : List (Option Value)}
    {ns : List Node}, EncFields fs vs ns → ∀ x, x ∈ ns → ∃ g : Schema × Presence, g ∈ fs ∧ HasTag g.1 x.tag
  | _, _, _, .nil => fun _ h => by simp at h
  | (s, p) :: _, _, _, .present he _ h => by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨(s, p), by simp, enc_hasTag he⟩
    · obtain ⟨g, hg, ht⟩ := encFields_mem h x hx
      exact ⟨g, by simp [hg], ht⟩
  | _, _, _, .absent h => fun x hx => by
    obtain ⟨g, hg, ht⟩ := encFields_mem h x hx
    exact ⟨g, by simp [hg], ht⟩
  | _, _, _, .defaultOmitted _ _ h => fun x hx => by
    obtain ⟨g, hg, ht⟩ := encFields_mem h x hx
    exact ⟨g, by simp [hg], ht⟩

theorem seqTagsDistinct_tail {f : Schema × Presence} {fs : List (Schema × Presence)}
    (h : SeqTagsDistinct (f :: fs)) : SeqTagsDistinct fs := by
  intro i j a b hij hi hj hb
  apply h (i + 1) (j + 1) a b (by omega) (by simpa using hi) (by simpa using hj)
  intro k g hik hkj hg q hq
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact hb k' g (by omega) (by omega) (by simpa using hg) q hq

/-- The extension-addition condition of `Enc.sequence`. -/
def ExtOk (fs : List (Schema × Presence)) (vs : List (Option Value)) (xs : List Node) : Prop :=
  ∀ x rest, xs = x :: rest → ∀ i f, fs[i]? = some f → AbsentFrom fs vs i → ¬ HasTag f.1 x.tag

theorem extOk_tail {f : Schema × Presence} {fs : List (Schema × Presence)} {v : Option Value}
    {vs : List (Option Value)} {xs : List Node} (h : ExtOk (f :: fs) (v :: vs) xs) :
    ExtOk fs vs xs := fun x rest hx i g hg ha =>
  h x rest hx (i + 1) g (by simpa using hg) ((absentFrom_succ f fs v vs i).mpr ha)

/-- A component present in one reading and left out in another is impossible:
the tag of what follows would be one the left-out component can carry
(X.680 25.6.1, 52.7). -/
theorem field_present_absent {s : Schema} {p : Presence} {fs : List (Schema × Presence)}
    (hd : SeqTagsDistinct ((s, p) :: fs)) (hp : p ≠ Presence.required) {n : Node}
    (hn : HasTag s n.tag) {ns1 xs1 : List Node} {v0 : Option Value} {vs2 : List (Option Value)}
    {ns2 xs2 : List Node} (h2 : EncFields fs vs2 ns2) (hv0 : NotEncodedAt ((s, p) :: fs) (v0 :: vs2) 0)
    (hext : ExtOk ((s, p) :: fs) (v0 :: vs2) xs2)
    (heq : n :: ns1 ++ xs1 = ns2 ++ xs2) : False := by
  cases ns2 with
  | nil =>
    simp only [List.nil_append] at heq
    have habs : AbsentFrom ((s, p) :: fs) (v0 :: vs2) 0 := by
      intro j _
      cases j with
      | zero => exact hv0
      | succ j => exact (notEncodedAt_succ _ _ _ _ j).mpr (encFields_nil_absent h2 j (Nat.zero_le _))
    exact hext n (ns1 ++ xs1) heq.symm 0 (s, p) rfl habs hn
  | cons m ms =>
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, _⟩ := heq
    obtain ⟨j, g, hj, hg, hb⟩ := encFields_first h2
    apply hd 0 (j + 1) (s, p) g (by omega) rfl (by simpa using hj) ?_ n.tag hn hg
    intro k f _ hk hf q hq
    cases k with
    | zero => simp at hf; rw [← hq, ← hf]; exact hp
    | succ k => rw [← hq]; exact hb k f (by omega) (by simpa using hf)

theorem fields_unique : ∀ (fs : List (Schema × Presence)),
    (∀ f, f ∈ fs → ∀ v w n, Enc f.1 v n → Enc f.1 w n → SameValue f.1 v w) →
    SeqTagsDistinct fs →
    ∀ {vs1 vs2 : List (Option Value)} {ns1 xs1 ns2 xs2 : List Node},
      EncFields fs vs1 ns1 → EncFields fs vs2 ns2 → ns1 ++ xs1 = ns2 ++ xs2 →
      ExtOk fs vs1 xs1 → ExtOk fs vs2 xs2 → ns1 = ns2 ∧ xs1 = xs2 ∧ SameFields fs vs1 vs2
  | [], _, _, _, _, _, _, _, _, h1, h2, heq, _, _ => by
    cases h1; cases h2
    simp only [List.nil_append] at heq
    exact ⟨rfl, heq, SameFields.nil⟩
  | (s, p) :: fs, hP, hd, _, _, _, _, _, _, h1, h2, heq, he1, he2 => by
    have hP' : ∀ f, f ∈ fs → ∀ v w n, Enc f.1 v n → Enc f.1 w n → SameValue f.1 v w :=
      fun f hf => hP f (by simp [hf])
    have hd' := seqTagsDistinct_tail hd
    cases h1 with
    | present he1' hnd1 h1' =>
      cases h2 with
      | present he2' _ h2' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, heq'⟩ := heq
        obtain ⟨e1, e2, e3⟩ := fields_unique fs hP' hd' h1' h2' heq' (extOk_tail he1) (extOk_tail he2)
        exact ⟨by rw [e1], e2, SameFields.some (hP (s, p) (by simp) _ _ _ he1' he2') e3⟩
      | absent h2' =>
        exact (field_present_absent hd (by simp) (enc_hasTag he1') h2' (Or.inl rfl) he2 heq).elim
      | defaultOmitted hs2 _ h2' =>
        exact (field_present_absent hd (by simp) (enc_hasTag he1') h2'
          (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hs2⟩)) he2 heq).elim
    | absent h1' =>
      cases h2 with
      | present he2' _ h2' =>
        exact (field_present_absent hd (by simp) (enc_hasTag he2') h1' (Or.inl rfl) he1
          heq.symm).elim
      | absent h2' =>
        obtain ⟨e1, e2, e3⟩ := fields_unique fs hP' hd' h1' h2' heq (extOk_tail he1) (extOk_tail he2)
        exact ⟨e1, e2, SameFields.none e3⟩
    | defaultOmitted hs1 _ h1' =>
      cases h2 with
      | present he2' _ h2' =>
        exact (field_present_absent hd (by simp) (enc_hasTag he2') h1'
          (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hs1⟩)) he1 heq.symm).elim
      | defaultOmitted hs2 _ h2' =>
        obtain ⟨e1, e2, e3⟩ := fields_unique fs hP' hd' h1' h2' heq (extOk_tail he1) (extOk_tail he2)
        exact ⟨e1, e2, SameFields.some (hs1.trans hs2.symm) e3⟩

theorem set_fields_unique : ∀ (fs : List (Schema × Presence)),
    (∀ f, f ∈ fs → ∀ v w n, Enc f.1 v n → Enc f.1 w n → SameValue f.1 v w) →
    (fs.map Prod.fst).Pairwise TagsDisjoint →
    ∀ {vs1 vs2 : List (Option Value)} {ns1 ns2 : List Node},
      EncFields fs vs1 ns1 → EncFields fs vs2 ns2 → ns1.Perm ns2 → SameFields fs vs1 vs2
  | [], _, _, _, _, _, _, h1, h2, _ => by cases h1; cases h2; exact SameFields.nil
  | (s, p) :: fs, hP, hd, _, _, _, _, h1, h2, hperm => by
    have hP' : ∀ f, f ∈ fs → ∀ v w n, Enc f.1 v n → Enc f.1 w n → SameValue f.1 v w :=
      fun f hf => hP f (by simp [hf])
    simp only [List.map_cons, List.pairwise_cons] at hd
    -- a node of this field is not a node of a later field
    have notLater : ∀ (vs : List (Option Value)) (ns : List Node) (n : Node), EncFields fs vs ns →
        HasTag s n.tag → n ∉ ns := by
      intro vs ns n h ht hn
      obtain ⟨g, hg, hgt⟩ := encFields_mem h n hn
      exact hd.1 g.1 (List.mem_map.mpr ⟨g, hg, rfl⟩) n.tag ht hgt
    cases h1 with
    | present he1' _ h1' =>
      cases h2 with
      | present he2' _ h2' =>
        have hmem : _ ∈ _ := hperm.mem_iff.mp (List.mem_cons_self ..)
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · subst heq
          exact SameFields.some (hP (s, p) (by simp) _ _ _ he1' he2') (set_fields_unique fs hP' hd.2 h1' h2' (List.Perm.cons_inv hperm))
        · exact absurd hmem (notLater _ _ _ h2' (enc_hasTag he1'))
      | absent h2' =>
        exact absurd (hperm.mem_iff.mp (List.mem_cons_self ..)) (notLater _ _ _ h2' (enc_hasTag he1'))
      | defaultOmitted _ _ h2' =>
        exact absurd (hperm.mem_iff.mp (List.mem_cons_self ..)) (notLater _ _ _ h2' (enc_hasTag he1'))
    | absent h1' =>
      cases h2 with
      | present he2' _ h2' =>
        exact absurd (hperm.mem_iff.mpr (List.mem_cons_self ..)) (notLater _ _ _ h1' (enc_hasTag he2'))
      | absent h2' => exact SameFields.none (set_fields_unique fs hP' hd.2 h1' h2' hperm)
    | defaultOmitted hs1 _ h1' =>
      cases h2 with
      | present he2' _ h2' =>
        exact absurd (hperm.mem_iff.mpr (List.mem_cons_self ..)) (notLater _ _ _ h1' (enc_hasTag he2'))
      | defaultOmitted hs2 _ h2' =>
        exact SameFields.some (hs1.trans hs2.symm) (set_fields_unique fs hP' hd.2 h1' h2' hperm)

/-! ## Items -/

theorem items_unique {s : Schema} (hP : ∀ v w n, Enc s v n → Enc s w n → SameValue s v w) :
    ∀ {vs ws : List Value} {ns : List Node}, EncItems s vs ns → EncItems s ws ns → SameItems s vs ws
  | _, _, _, .nil, .nil => SameItems.nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => SameItems.cons (hP _ _ _ h1 h2) (items_unique hP t1 t2)

theorem encItems_mem {s : Schema} : ∀ {vs : List Value} {ns : List Node}, EncItems s vs ns →
    ∀ x, x ∈ ns → ∃ v, Enc s v x
  | _, _, .nil => fun _ h => by simp at h
  | _, _, .cons h t => by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, h⟩
    · exact encItems_mem t x hx

theorem encItems_exists {s : Schema} : ∀ (ks : List Node), (∀ x, x ∈ ks → ∃ v, Enc s v x) →
    ∃ us, EncItems s us ks
  | [], _ => ⟨[], EncItems.nil⟩
  | k :: ks, h => by
    obtain ⟨v, hv⟩ := h k (by simp)
    obtain ⟨us, hus⟩ := encItems_exists ks (fun x hx => h x (by simp [hx]))
    exact ⟨v :: us, EncItems.cons hv hus⟩

/-- SET OF items read in two orders are the same items in some order
(X.690 8.12.3). -/
theorem items_perm_unique {s : Schema} (hP : ∀ v w n, Enc s v n → Enc s w n → SameValue s v w)
    {ns ms : List Node} (hp : ns.Perm ms) :
    ∀ {vs ws : List Value}, EncItems s vs ns → EncItems s ws ms →
      ∃ us, SameItems s vs us ∧ us.Perm ws := by
  induction hp with
  | nil => intro vs ws h1 h2; cases h1; cases h2; exact ⟨[], SameItems.nil, List.Perm.nil⟩
  | cons x _ ih =>
    intro vs ws h1 h2
    cases h1 with
    | cons hv t1 =>
      cases h2 with
      | cons hw t2 =>
        obtain ⟨us, hu, hup⟩ := ih t1 t2
        exact ⟨_, SameItems.cons (hP _ _ _ hv hw) hu, List.Perm.cons _ hup⟩
  | swap x y l =>
    intro vs ws h1 h2
    cases h1 with
    | cons ha t1 =>
      cases t1 with
      | cons hb t1' =>
        cases h2 with
        | cons hc t2 =>
          cases t2 with
          | cons hd t2' =>
            exact ⟨_, SameItems.cons (hP _ _ _ ha hd) (SameItems.cons (hP _ _ _ hb hc)
              (items_unique hP t1' t2')), List.Perm.swap _ _ _⟩
  | @trans l1 l2 l3 p12 _ ih1 ih2 =>
    intro vs ws h1 h3
    obtain ⟨us2, h2⟩ := encItems_exists (s := s) l2 (fun x hx =>
      encItems_mem h1 x (p12.mem_iff.mpr hx))
    obtain ⟨a, ha, hap⟩ := ih1 h1 h2
    obtain ⟨b, hb, hbp⟩ := ih2 h2 h3
    obtain ⟨c, hc, hcp⟩ := perm_sameItems hap b hb
    have he : SameEquiv s := sameEquiv_all _ s rfl
    exact ⟨c, sameItems_trans he ha hc, hcp.trans hbp⟩

/-! ## One meaning -/

theorem retag_inj {t : Tag} {n n' : Node} (h : n.retag t = n'.retag t) (ht : n.tag = n'.tag) :
    n = n' := by
  cases n <;> cases n' <;> simp_all [Node.retag, Node.tag]


/-- Under a well-formed schema, the values an encoding tree encodes are one
abstract value. -/
theorem enc_unique_aux : ∀ (k : Nat) (s : Schema), sizeOf s = k → WellFormed s →
    ∀ v w n n', Enc s v n → Enc s w n' → n = n' → SameValue s v w := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s hk hwf v w n n' h1 h2 hnn
    have sub : ∀ s', sizeOf s' < sizeOf s → WellFormed s' → ∀ v w n, Enc s' v n → Enc s' w n →
        SameValue s' v w := fun s' hs' hw v w n e1 e2 => ih _ (by omega) s' rfl hw v w n n e1 e2 rfl
    cases hwf with
    | @prim s k hk' _ =>
      cases h1 with
      | prim hk1 hnb1 hp1 _ _ =>
        cases h2 with
        | prim hk2 _ hp2 _ _ =>
          rw [hk1] at hk2; cases hk2
          simp only [Node.prim.injEq] at hnn
          rw [← hnn.2] at hp2
          rw [primDecodes_unique hp1 hp2]; exact SameValue.refl
        | namedBits _ _ => exact absurd trivial hnb1
        | _ => simp [Schema.primKind] at hk'
      | namedBits hb1 _ =>
        cases h2 with
        | prim _ hnb2 _ _ _ => exact absurd trivial hnb2
        | namedBits hb2 _ =>
          simp only [Node.prim.injEq, true_and] at hnn
          subst hnn
          rw [bitStringContent_unique hb1 hb2]; exact SameValue.namedBits
      | _ => simp [Schema.primKind] at hk'
    | openType _ =>
      cases h1 with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | openType _ =>
        cases h2 with
        | prim hk _ _ _ _ => simp [Schema.primKind] at hk
        | openType _ => subst hnn; exact SameValue.refl
    | @sequence fs ext hwfs hdist _ _ =>
      cases h1 with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | sequence hf1 _ _ hx1 =>
        cases h2 with
        | prim hk _ _ _ _ => simp [Schema.primKind] at hk
        | sequence hf2 _ _ hx2 =>
          simp only [Node.cons.injEq, true_and] at hnn
          have hP : ∀ f, f ∈ fs → ∀ v w n, Enc f.1 v n → Enc f.1 w n → SameValue f.1 v w :=
            fun f hf => sub f.1 (sizeOf_field_lt_sequence ext hf) (hwfs f hf)
          obtain ⟨_, rfl, e3⟩ := fields_unique fs hP hdist hf1 hf2 hnn hx1 hx2
          exact SameValue.sequence e3
    | @sequenceOf s sz hs _ =>
      cases h1 with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | sequenceOf he1 _ =>
        cases h2 with
        | prim hk _ _ _ _ => simp [Schema.primKind] at hk
        | sequenceOf he2 _ =>
          simp only [Node.cons.injEq, true_and] at hnn
          subst hnn
          exact SameValue.sequenceOf (items_unique
            (sub s (by simp only [Schema.sequenceOf.sizeOf_spec]; omega) hs) he1 he2)
    | @set fs hwfs hdis _ =>
      cases h1 with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | set hf1 hp1 _ =>
        cases h2 with
        | prim hk _ _ _ _ => simp [Schema.primKind] at hk
        | set hf2 hp2 _ =>
          simp only [Node.cons.injEq, true_and] at hnn
          subst hnn
          have hP : ∀ f, f ∈ fs → ∀ v w n, Enc f.1 v n → Enc f.1 w n → SameValue f.1 v w :=
            fun f hf => sub f.1 (sizeOf_field_lt_set hf) (hwfs f hf)
          exact SameValue.set (set_fields_unique fs hP (pairwiseTagsDisjoint_pairwise hdis) hf1 hf2
            (hp1.symm.trans hp2))
    | @setOf s sz hs _ =>
      cases h1 with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | setOf he1 _ hp1 _ =>
        cases h2 with
        | prim hk _ _ _ _ => simp [Schema.primKind] at hk
        | setOf he2 _ hp2 _ =>
          simp only [Node.cons.injEq, true_and] at hnn
          subst hnn
          obtain ⟨us, hu, hup⟩ := items_perm_unique
            (sub s (by simp only [Schema.setOf.sizeOf_spec]; omega) hs) (hp1.symm.trans hp2) he1 he2
          exact SameValue.setOf hu hup
    | @choice alts _ hwfs hdis =>
      cases h1 with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | @choice _ i a _ _ hi ha =>
        cases h2 with
        | prim hk _ _ _ _ => simp [Schema.primKind] at hk
        | @choice _ j b _ _ hj hb =>
          subst hnn
          have hij : i = j := by
            apply Classical.byContradiction
            intro hne
            exact hdis i j a b hne hi hj _ (enc_hasTag ha) (enc_hasTag hb)
          subst hij
          rw [hi] at hj; cases hj
          have ham := List.mem_of_getElem? hi
          exact SameValue.choice hi (sub a (sizeOf_alt_lt ham) (hwfs a ham) _ _ _ ha hb)
    | @tagged t m s hs _ himp =>
      have hsub := sub s (by simp only [Schema.tagged.sizeOf_spec]; omega) hs
      cases h1 with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | explicit ha =>
        cases h2 with
        | prim hk _ _ _ _ => simp [Schema.primKind] at hk
        | explicit hb =>
          simp only [Node.cons.injEq, List.cons.injEq, and_true, true_and] at hnn
          subst hnn
          exact SameValue.tagged (hsub _ _ _ ha hb)
      | implicit ha =>
        cases h2 with
        | prim hk _ _ _ _ => simp [Schema.primKind] at hk
        | implicit hb =>
          have htag := hasTag_unique (himp rfl) (enc_hasTag ha) (enc_hasTag hb)
          have := retag_inj hnn htag
          subst this
          exact SameValue.tagged (hsub _ _ _ ha hb)

/-- Under a well-formed schema, the values one encoding tree encodes are one
abstract value. -/
theorem enc_unique {s : Schema} (hs : WellFormed s) {v w : Value} {n : Node} (h1 : Enc s v n)
    (h2 : Enc s w n) : SameValue s v w :=
  enc_unique_aux _ s rfl hs v w n n h1 h2 rfl

/-- A well-formed message has one meaning: the values decoded from the same
octets are the same abstract value. -/
theorem decodes_unique {s : Schema} (hs : WellFormed s) {b : Bytes} {v w : Value}
    (h1 : Decodes s b v) (h2 : Decodes s b w) : SameValue s v w := by
  obtain ⟨n1, e1, l1, b1⟩ := h1
  obtain ⟨n2, e2, l2, b2⟩ := h2
  have := node_encode_inj l1 l2 (b1.trans b2.symm)
  subst this
  exact enc_unique hs e1 e2

/-- A value read from the front of octets leaves one remainder, and one
abstract value. -/
theorem decodesPrefix_unique {s : Schema} (hs : WellFormed s) {b : Bytes} {v w : Value}
    {r r' : Bytes} (h1 : DecodesPrefix s b v r) (h2 : DecodesPrefix s b w r') :
    r = r' ∧ SameValue s v w := by
  obtain ⟨n1, e1, l1, b1⟩ := h1
  obtain ⟨n2, e2, l2, b2⟩ := h2
  obtain ⟨rfl, rfl⟩ := node_prefix_inj _ n1 n2 r r' (Nat.le_refl _) l1 l2 (b1.symm.trans b2)
  exact ⟨rfl, enc_unique hs e1 e2⟩

end Asn1Spec

end
