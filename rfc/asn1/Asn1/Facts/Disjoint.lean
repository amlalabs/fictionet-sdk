import Asn1.Facts.Roundtrip

section

set_option autoImplicit false

/-!
# The rejection rules never fire on a valid encoding

`messageFails_not_valid`: under a well-formed schema, no error `MessageFails`
allows applies to a valid encoding. With `valid_or_messageFails` this gives
`valid_iff`: an input is valid exactly when no rule of the spec rejects it.
So the spec's rejection rules and its acceptance rules say the same thing.
-/

namespace Asn1Spec

/-! ## Readings are determined by the octets -/

theorem node_prefix {x y : Node} {r r' : Bytes} (hx : LengthsOk x) (hy : LengthsOk y)
    (h : x.encode ++ r = y.encode ++ r') : x = y ∧ r = r' :=
  node_prefix_inj _ x y r r' (Nat.le_refl _) hx hy h

theorem encodeAll_inj : ∀ (as bs : List Node), (∀ x, x ∈ as → LengthsOk x) →
    (∀ x, x ∈ bs → LengthsOk x) → Node.encodeAll as = Node.encodeAll bs → as = bs
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, h => by
    rw [Node.encodeAll_nil, Node.encodeAll_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 (Node.encode_ne_nil b)
  | a :: as, [], _, _, h => by
    rw [Node.encodeAll_nil, Node.encodeAll_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (Node.encode_ne_nil a)
  | a :: as, b :: bs, ha, hb, h => by
    rw [Node.encodeAll_cons, Node.encodeAll_cons] at h
    obtain ⟨rfl, hr⟩ := node_prefix (ha a (by simp)) (hb b (by simp)) h
    rw [encodeAll_inj as bs (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) hr]

theorem split_unique {c : Bytes} {ts : List Bytes} (h : SplitTlvs c ts) :
    ∀ ns, (∀ x, x ∈ ns → LengthsOk x) → Node.encodeAll ns = c → ts = ns.map Node.encode := by
  induction h with
  | nil =>
    intro ns _ hn
    rw [Node.encodeAll_eq_nil ns hn]; rfl
  | @cons b t r hd c ts hr hb _ ih =>
    intro ns hl hn
    cases ns with
    | nil => rw [Node.encodeAll_nil] at hn; subst hn; simp [readTlv, readIdentifier] at hr
    | cons x xs =>
      rw [Node.encodeAll_cons] at hn
      have hx := readTlv_node x (hl x (by simp)).encodable (Node.encodeAll xs)
      rw [hn, hr] at hx
      simp only [Except.ok.injEq, Prod.mk.injEq] at hx
      obtain ⟨_, _, hrx⟩ := hx
      rw [← hrx] at hn
      have ht : t = x.encode := List.append_cancel_right (hb.symm.trans hn.symm)
      rw [ht, ih xs (fun y hy => hl y (by simp [hy])) hrx.symm]
      rfl

theorem openList_unique : ∀ (k : Nat) (c : Bytes) (ns : List Node), c.length = k →
    OpenListDecodes c ns → ∀ ms, (∀ x, x ∈ ms → LengthsOk x) → Node.encodeAll ms = c → ns = ms := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro c ns hk h ms hl hm
    cases h with
    | nil => exact (Node.encodeAll_eq_nil ms hm).symm
    | @cons _ r n ns' hp hrest =>
      obtain ⟨_, hnl, hc⟩ := hp
      cases ms with
      | nil =>
        rw [Node.encodeAll_nil, hc] at hm
        exact absurd (List.append_eq_nil_iff.mp hm.symm).1 (Node.encode_ne_nil n)
      | cons m ms =>
        rw [Node.encodeAll_cons, hc] at hm
        obtain ⟨rfl, hr⟩ := node_prefix hnl (hl m (by simp)) hm.symm
        have hlen : r.length < k := by
          rw [← hk, hc, List.length_append]
          have := List.length_pos_iff.mpr (Node.encode_ne_nil n)
          omega
        rw [ih r.length hlen r ns' rfl hrest ms (fun x hx => hl x (by simp [hx])) hr.symm]

theorem itemsDecode_length {s : Schema} : ∀ (k : Nat) (c : Bytes) (items : List Value),
    c.length = k → ItemsDecode s c items → ∀ items' ns, EncItems s items' ns →
    (∀ x, x ∈ ns → LengthsOk x) → Node.encodeAll ns = c → items.length = items'.length := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro c items hk h items' ns he hl hn
    cases h with
    | nil =>
      have := Node.encodeAll_eq_nil ns hn
      subst this
      cases he; rfl
    | @cons _ _ r v vs hp hrest =>
      obtain ⟨m, _, hml, hc⟩ := hp
      cases he with
      | nil =>
        rw [Node.encodeAll_nil, hc] at hn
        exact absurd (List.append_eq_nil_iff.mp hn.symm).1 (Node.encode_ne_nil m)
      | @cons _ w x ws xs _ hxs =>
        rw [Node.encodeAll_cons, hc] at hn
        obtain ⟨rfl, hr⟩ := node_prefix (hl x (by simp)) hml hn
        have hlen : r.length < k := by
          rw [← hk, hc, List.length_append]
          have := List.length_pos_iff.mpr (Node.encode_ne_nil x)
          omega
        simp only [List.length_cons]
        rw [ih r.length hlen r vs rfl hrest ws xs hxs (fun y hy => hl y (by simp [hy])) hr]

/-! ## What a valid list of components contains -/

theorem encFields_node : ∀ {fs : List (Schema × Presence)} {vs : List (Option Value)} {ns : List Node},
    EncFields fs vs ns → ∀ x, x ∈ ns → ∃ g : Schema × Presence, g ∈ fs ∧ ∃ w, Enc g.1 w x ∧
      ∀ d, g.2 = Presence.default d → ¬ SameValue g.1 w d
  | _, _, _, .nil => fun _ h => by simp at h
  | (s, p) :: _, _, _, .present he hnd h => by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨(s, p), by simp, _, he, hnd⟩
    · obtain ⟨g, hg, w, hw, hd⟩ := encFields_node h x hx
      exact ⟨g, by simp [hg], w, hw, hd⟩
  | _, _, _, .absent h => fun x hx => by
    obtain ⟨g, hg, w, hw, hd⟩ := encFields_node h x hx
    exact ⟨g, by simp [hg], w, hw, hd⟩
  | _, _, _, .defaultOmitted _ _ h => fun x hx => by
    obtain ⟨g, hg, w, hw, hd⟩ := encFields_node h x hx
    exact ⟨g, by simp [hg], w, hw, hd⟩

theorem encFields_required : ∀ {fs : List (Schema × Presence)} {vs : List (Option Value)}
    {ns : List Node}, EncFields fs vs ns → ∀ s, (s, Presence.required) ∈ fs →
      ∃ x, x ∈ ns ∧ HasTag s x.tag
  | _, _, _, .nil => fun _ h => by simp at h
  | _, _, _, .present he _ h => by
    intro s hs
    simp only [List.mem_cons, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, _⟩ | hs
    · exact ⟨_, by simp, enc_hasTag he⟩
    · obtain ⟨x, hx, ht⟩ := encFields_required h s hs
      exact ⟨x, by simp [hx], ht⟩
  | _, _, _, .absent h => by
    intro s hs
    simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hs
    exact encFields_required h s hs
  | _, _, _, .defaultOmitted _ _ h => by
    intro s hs
    simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hs
    exact encFields_required h s hs

/-- Two components of a SET whose tags one field can carry are one component. -/
theorem encFields_field_unique : ∀ {fs : List (Schema × Presence)} {vs : List (Option Value)}
    {ns : List Node}, EncFields fs vs ns → (fs.map Prod.fst).Pairwise TagsDisjoint →
    ∀ f, f ∈ fs → ∀ x y, x ∈ ns → y ∈ ns → HasTag f.1 x.tag → HasTag f.1 y.tag → x = y
  | _, _, _, .nil => fun _ _ _ _ _ h => by simp at h
  | (s, p) :: fs, _, _, @EncFields.present _ _ _ _ _ _ nsT he _ h => by
    intro hd f hf x y hx hy hfx hfy
    simp only [List.map_cons, List.pairwise_cons] at hd
    have later : ∀ z, z ∈ nsT → ¬ HasTag s z.tag := by
      intro z hz hsz
      obtain ⟨g, hg, hgz⟩ := encFields_mem h z hz
      exact hd.1 g.1 (List.mem_map.mpr ⟨g, hg, rfl⟩) z.tag hsz hgz
    simp only [List.mem_cons] at hf hx hy
    rcases hf with rfl | hf
    · rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd hfy (later y hy)
      · exact absurd hfx (later x hx)
      · exact absurd hfx (later x hx)
    · have notS : ∀ z : Node, HasTag f.1 z.tag → ¬ HasTag s z.tag := fun z hfz hsz =>
        hd.1 f.1 (List.mem_map.mpr ⟨f, hf, rfl⟩) z.tag hsz hfz
      rcases hx with rfl | hx
      · exact absurd (enc_hasTag he) (notS _ hfx)
      rcases hy with rfl | hy
      · exact absurd (enc_hasTag he) (notS _ hfy)
      exact encFields_field_unique h hd.2 f hf x y hx hy hfx hfy
  | _ :: _, _, _, .absent h => by
    intro hd f hf x y hx hy hfx hfy
    simp only [List.map_cons, List.pairwise_cons] at hd
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · obtain ⟨g, hg, hgx⟩ := encFields_mem h x hx
      exact absurd hgx (hd.1 g.1 (List.mem_map.mpr ⟨g, hg, rfl⟩) x.tag hfx)
    · exact encFields_field_unique h hd.2 f hf x y hx hy hfx hfy
  | _ :: _, _, _, .defaultOmitted _ _ h => by
    intro hd f hf x y hx hy hfx hfy
    simp only [List.map_cons, List.pairwise_cons] at hd
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · obtain ⟨g, hg, hgx⟩ := encFields_mem h x hx
      exact absurd hgx (hd.1 g.1 (List.mem_map.mpr ⟨g, hg, rfl⟩) x.tag hfx)
    · exact encFields_field_unique h hd.2 f hf x y hx hy hfx hfy

/-- Two fields of a SET with a common tag are one field (X.680 27.3). -/
theorem set_field_unique {fs : List (Schema × Presence)} (hd : PairwiseTagsDisjoint (fs.map Prod.fst))
    {f g : Schema × Presence} (hf : f ∈ fs) (hg : g ∈ fs) {t : Tag} (hft : HasTag f.1 t)
    (hgt : HasTag g.1 t) : f.1 = g.1 := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hg
  by_cases hij : i = j
  · subst hij; rw [hi] at hj; cases hj; rfl
  · exact absurd hgt (hd i j f.1 g.1 hij (by simp [hi]) (by simp [hj]) t hft)

/-! ## Universal tags of unknown envelopes -/

theorem ofUniversal_reserved {m : Nat} (h : ReservedUniversal m) : PrimKind.ofUniversal m = none := by
  rcases h with rfl | rfl | h
  · rfl
  · rfl
  · unfold PrimKind.ofUniversal
    split <;> first | rfl | omega

theorem ofUniversal_leftOut {m : Nat} (h : m ∈ leftOutUniversal) : PrimKind.ofUniversal m = none := by
  simp only [leftOutUniversal, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem tag_univ_number (m : Nat) : (Tag.univ m).number = m := rfl
theorem tag_univ_cls (m : Nat) : (Tag.univ m).cls = .universal := rfl

theorem lengthsOk_of_retag {t : Tag} {n : Node} (h : LengthsOk (n.retag t)) : LengthsOk n := by
  cases n with
  | prim t' c =>
    simp only [Node.retag] at h
    cases h with
    | prim hl => exact LengthsOk.prim hl
  | cons t' cs =>
    simp only [Node.retag] at h
    cases h with
    | cons hl hc => exact LengthsOk.cons hl hc

theorem encItems_length {s : Schema} : ∀ {vs : List Value} {ns : List Node}, EncItems s vs ns →
    vs.length = ns.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [encItems_length h]

theorem nodup_getElem?_inj {α : Type} {l : List α} (hl : l.Nodup) {i j : Nat} {a : α}
    (hi : l[i]? = some a) (hj : l[j]? = some a) : i = j := by
  apply Classical.byContradiction
  intro hij
  have hi' : i < l.length := by
    apply Classical.byContradiction; intro h'; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  have hj' : j < l.length := by
    apply Classical.byContradiction; intro h'; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  have ei : l[i] = a := by simpa [hi'] using hi
  have ej : l[j] = a := by simpa [hj'] using hj
  rw [List.Nodup, List.pairwise_iff_getElem] at hl
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hl i j hi' hj' h (ei.trans ej.symm)
  · exact hl j i hj' hi' h (ej.trans ei.symm)

/-- A component left out of one reading cannot be followed by octets whose tag
it can carry (X.680 25.6.1, 52.7). -/
theorem absentFieldTag {s : Schema} {p : Presence} {fs : List (Schema × Presence)}
    (hd : SeqTagsDistinct ((s, p) :: fs)) (hp : p ≠ Presence.required) {vs : List (Option Value)}
    {ns xs : List Node} {v0 : Option Value} (hf : EncFields fs vs ns)
    (hv0 : NotEncodedAt ((s, p) :: fs) (v0 :: vs) 0) (hext : ExtOk ((s, p) :: fs) (v0 :: vs) xs)
    (hl : ∀ x, x ∈ ns ++ xs → LengthsOk x) {c : Bytes} (hcn : Node.encodeAll (ns ++ xs) = c)
    {h : Header} {c' r : Bytes} (hr : readTlv c = .ok (h, c', r)) (ht : HasTag s h.tag) : False := by
  cases hnx : ns ++ xs with
  | nil =>
    rw [hnx, Node.encodeAll_nil] at hcn
    subst hcn
    simp [readTlv, readIdentifier] at hr
  | cons y ys =>
    rw [hnx, Node.encodeAll_cons] at hcn
    have hy := readTlv_node y (hl y (by rw [hnx]; simp)).encodable (Node.encodeAll ys)
    rw [hcn, hr] at hy
    simp only [Except.ok.injEq, Prod.mk.injEq] at hy
    obtain ⟨rfl, _, _⟩ := hy
    exact field_present_absent (ns1 := []) (xs1 := ys) hd hp ht hf hv0 hext (by simpa using hnx.symm)

/-! ## The rejection rules -/

mutual

theorem fails_not_ok : ∀ {s : Schema} {b : Bytes} {e : Error}, Fails s b e → WellFormed s →
    ∀ v r, ¬ DecodesPrefix s b v r
  | _, _, _, .header hr, _, _, _, ⟨n, _, hl, hb⟩ => by
    rw [hb, readTlv_node n hl.encodable] at hr; cases hr
  | _, _, _, .tag hr ht, _, _, _, ⟨n, he, hl, hb⟩ => by
    rw [hb, readTlv_node n hl.encodable] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _, _⟩ := hr
    exact ht (enc_hasTag he)
  | _, _, _, .content hr _ hc, hs, _, _, ⟨n, he, hl, hb⟩ => by
    rw [hb, readTlv_node n hl.encodable] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    exact contentFails_not_ok hc hs _ n he hl (by rw [← hr.1]) (by rw [← hr.1]) hr.2.1

theorem contentFails_not_ok : ∀ {s : Schema} {h : Header} {c : Bytes} {e : Error},
    ContentFails s h c e → WellFormed s → ∀ v n, Enc s v n → LengthsOk n → n.tag = h.tag →
      n.isCons = h.constructed → n.contents = c → False
  | _, _, _, _, .primForm hk hcons, _, _, _, he, _, _, hf, _ => by
    cases he with
    | prim => simp [Node.isCons, hcons] at hf
    | namedBits => simp [Node.isCons, hcons] at hf
    | _ => simp [Schema.primKind] at hk
  | _, _, _, _, .primContent hk _ hno _, _, _, _, he, _, _, _, hc => by
    cases he with
    | prim hk' _ hp _ _ =>
      rw [hk] at hk'; cases hk'
      simp only [Node.contents] at hc; subst hc; exact hno ⟨_, hp⟩
    | namedBits hb _ =>
      simp only [Schema.primKind, Option.some.injEq] at hk
      subst hk
      simp only [Node.contents] at hc; subst hc; exact hno ⟨_, _, hb, rfl⟩
    | _ => simp [Schema.primKind] at hk
  | _, _, _, _, .primSize hk hnb _ hp hsz, _, _, _, he, _, _, _, hc => by
    cases he with
    | prim hk' _ hp' hsz' _ =>
      rw [hk] at hk'; cases hk'
      simp only [Node.contents] at hc
      subst hc
      rw [primDecodes_unique hp hp'] at hsz
      exact hsz hsz'
    | namedBits _ _ => exact hnb trivial
    | _ => simp [Schema.primKind] at hk
  | _, _, _, _, .enumeratedValue _ hp hni, _, _, _, he, _, _, _, hc => by
    cases he with
    | prim hk' _ hp' _ hv =>
      simp only [Schema.primKind, Option.some.injEq] at hk'
      subst hk'
      simp only [Node.contents] at hc
      subst hc
      rw [← primDecodes_unique hp hp'] at hv
      exact hni hv
  | _, _, _, _, .primSizeNamed _ hb hno, _, _, _, he, _, _, _, hc => by
    cases he with
    | prim hk' hnb _ _ _ => exact hnb trivial
    | namedBits hb' hsz =>
      simp only [Node.contents] at hc
      subst hc
      rw [bitStringContent_unique hb hb'] at hno
      exact hno ⟨_, hsz⟩
  | _, _, _, _, .openTypeTag ht, _, _, _, he, _, htag, _, _ => by
    cases he with
    | prim hk => simp [Schema.primKind] at hk
    | openType he' => exact ht (htag ▸ enc_hasTag he')
  | _, _, _, _, .openType _ hc, hs, _, _, he, hl, htag, hf, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | openType hs' =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | openType he' => exact contentFails_not_ok hc hs' _ _ he' hl htag hf hcn
  | _, _, _, _, .sequenceForm hcons, _, _, _, he, _, _, hf, _ => by
    cases he with
    | prim hk => simp [Schema.primKind] at hk
    | sequence => simp [Node.isCons, hcons] at hf
  | _, _, _, _, .sequence _ hff, hs, _, _, he, hl, _, _, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | sequence hwfs hdist _ _ =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | sequence hf hx hov hcond =>
        cases hl with
        | cons _ hcl =>
          exact fieldsFail_not_ok hff hwfs hdist hf hcond hx hov hcl hcn
  | _, _, _, _, .sequenceOfForm hcons, _, _, _, he, _, _, hf, _ => by
    cases he with
    | prim hk => simp [Schema.primKind] at hk
    | sequenceOf => simp [Node.isCons, hcons] at hf
  | _, _, _, _, .sequenceOfItem _ hif, hs, _, _, he, hl, _, _, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | sequenceOf hs' _ =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | sequenceOf hi _ =>
        cases hl with
        | cons _ hcl => exact itemsFail_not_ok hif hs' hi hcl hcn
  | _, _, _, _, .sequenceOfSize _ hid hno, hs, _, _, he, hl, _, _, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | sequenceOf hs' _ =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | sequenceOf hi hsz =>
        cases hl with
        | cons _ hcl =>
          rw [itemsDecode_length _ _ _ rfl hid _ _ hi hcl hcn] at hno
          exact hno hsz
  | _, _, _, _, .setForm hcons, _, _, _, he, _, _, hf, _ => by
    cases he with
    | prim hk => simp [Schema.primKind] at hk
    | set => simp [Node.isCons, hcons] at hf
  | _, _, _, _, .set _ hsf, hs, _, _, he, hl, _, _, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | set hwfs hdis _ =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | set hf hp hord =>
        cases hl with
        | cons _ hcl => exact setFails_not_ok hsf hwfs hdis hf hp hord hcl hcn
  | _, _, _, _, .setOfForm hcons, _, _, _, he, _, _, hf, _ => by
    cases he with
    | prim hk => simp [Schema.primKind] at hk
    | setOf => simp [Node.isCons, hcons] at hf
  | _, _, _, _, .setOfItem _ hif, hs, _, _, he, hl, _, _, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | setOf hs' _ =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | setOf hi _ hp _ =>
        cases hl with
        | cons _ hcl =>
          -- the items in the order they were read are the sorted ones, permuted
          obtain ⟨us, hus⟩ := encItems_exists _ (fun x hx =>
            encItems_mem hi x (hp.mem_iff.mp hx))
          exact itemsFail_not_ok hif hs' hus hcl hcn
  | _, _, _, _, .setOfSize _ hid hno, hs, _, _, he, hl, _, _, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | setOf hs' _ =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | @setOf _ _ items ns ordered hi hsz hp _ =>
        cases hl with
        | cons _ hcl =>
          obtain ⟨us, hus⟩ := encItems_exists _ (fun x hx =>
            encItems_mem hi x (hp.mem_iff.mp hx))
          have h1 := itemsDecode_length _ _ _ rfl hid _ _ hus hcl hcn
          have h2 : us.length = items.length := by
            have := encItems_length hus
            have := encItems_length hi
            have := hp.length_eq
            omega
          rw [h1, h2] at hno
          exact hno hsz
  | _, _, _, _, .setOfOrder _ _ hsplit hno, _, _, _, he, hl, _, _, hcn => by
    cases he with
    | prim hk => simp [Schema.primKind] at hk
    | setOf _ _ _ hord =>
      cases hl with
      | cons _ hcl =>
        rw [split_unique hsplit _ hcl hcn] at hno
        exact hno (List.pairwise_map.mpr hord)
  | _, _, _, _, .choice ha hat hc, hs, _, _, he, hl, htag, hf, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | choice _ hwfs hdis =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | @choice _ i b _ _ hi hb =>
        obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
        have hab : i = j := by
          apply Classical.byContradiction
          intro hne
          exact hdis i j b _ hne hi hj _ (htag ▸ enc_hasTag hb) hat
        rw [hab, hj] at hi
        have hba : b = _ := (Option.some.inj hi).symm
        exact contentFails_not_ok hc (hwfs _ ha) _ _ (hba ▸ hb) hl htag hf hcn
  | _, _, _, _, .explicitForm hcons, _, _, _, he, _, _, hf, _ => by
    cases he with
    | prim hk => simp [Schema.primKind] at hk
    | explicit => simp [Node.isCons, hcons] at hf
  | _, _, _, _, .explicitInner _ hfl, hs, _, _, he, hl, _, _, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | tagged hs' _ _ =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | @explicit _ _ _ m he' =>
        cases hl with
        | cons _ hcl =>
          simp only [Node.contents, Node.encodeAll_cons, Node.encodeAll_nil, List.append_nil] at hcn
          exact fails_not_ok hfl hs' _ [] ⟨m, he', hcl m (by simp), by rw [List.append_nil]; exact hcn.symm⟩
  | _, _, _, _, .explicitTrailing _ hp hr, hs, _, _, he, hl, _, _, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | tagged hs' _ _ =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | @explicit _ _ _ m he' =>
        cases hl with
        | cons _ hcl =>
          simp only [Node.contents, Node.encodeAll_cons, Node.encodeAll_nil, List.append_nil] at hcn
          have hd : DecodesPrefix _ m.encode _ [] := ⟨m, he', hcl m (by simp), by rw [List.append_nil]⟩
          exact hr (decodesPrefix_unique hs' hp (hcn ▸ hd)).1
  | _, _, _, _, .implicit ht' hc, hs, _, _, he, hl, htag, hf, hcn => by
    cases hs with
    | prim hk => simp [Schema.primKind] at hk
    | tagged hs' _ himp =>
      cases he with
      | prim hk => simp [Schema.primKind] at hk
      | @implicit _ _ _ m he' =>
        have hmt : m.tag = _ := hasTag_unique (himp rfl) (enc_hasTag he') ht'
        refine contentFails_not_ok hc hs' _ m he' ?_ hmt ?_ ?_
        · exact lengthsOk_of_retag hl
        · rw [← retag_isCons]; exact hf
        · rw [← retag_contents]; exact hcn

theorem fieldsFail_not_ok : ∀ {fs : List (Schema × Presence)} {ext : Bool} {c : Bytes} {e : Error},
    FieldsFail fs ext c e → (∀ f, f ∈ fs → WellFormed f.1) → SeqTagsDistinct fs →
    ∀ {vs : List (Option Value)} {ns xs : List Node}, EncFields fs vs ns → ExtOk fs vs xs →
      (ext = false → xs = []) → (∀ x, x ∈ xs → OpenValid x) → (∀ x, x ∈ ns ++ xs → LengthsOk x) →
      Node.encodeAll (ns ++ xs) = c → False
  | _, _, _, _, .trailing hc, _, _, _, _, _, hf, _, hx, _, _, hcn => by
    cases hf
    rw [hx rfl] at hcn
    exact hc (by rw [← hcn]; rfl)
  | _, _, _, _, .extension hol, _, _, _, _, _, hf, _, _, hov, hl, hcn => by
    cases hf
    exact openListFails_not_ok hol _ (fun x hx => ⟨hov x hx, hl x (by simpa using hx)⟩)
      (by simpa using hcn)
  | _, _, _, _, .missingAtEnd, _, _, _, _, _, hf, _, _, _, _, hcn => by
    cases hf with
    | present he _ _ =>
      rw [List.cons_append, Node.encodeAll_cons] at hcn
      exact absurd (List.append_eq_nil_iff.mp hcn).1 (Node.encode_ne_nil _)
  | _, _, _, _, .absentAtEnd hp hff, hwf, hd, _, _, _, hf, hext, hx, hov, hl, hcn => by
    have hnil := Node.encodeAll_eq_nil _ hcn
    have hns := (List.append_eq_nil_iff.mp hnil).1
    have hxs := (List.append_eq_nil_iff.mp hnil).2
    subst hns hxs
    cases hf with
    | absent hf' =>
      exact fieldsFail_not_ok hff (fun f hf => hwf f (by simp [hf])) (seqTagsDistinct_tail hd) hf'
        (extOk_tail hext) hx (by simp) (by simp) Node.encodeAll_nil
    | defaultOmitted _ _ hf' =>
      exact fieldsFail_not_ok hff (fun f hf => hwf f (by simp [hf])) (seqTagsDistinct_tail hd) hf'
        (extOk_tail hext) hx (by simp) (by simp) Node.encodeAll_nil
  | _, _, _, _, .childHeader hc hr, _, _, _, ns, xs, _, _, _, _, hl, hcn => by
    cases hnx : ns ++ xs with
    | nil => rw [hnx, Node.encodeAll_nil] at hcn; exact hc hcn.symm
    | cons y ys =>
      rw [hnx, Node.encodeAll_cons] at hcn
      have := readTlv_node y (hl y (by rw [hnx]; simp)).encodable (Node.encodeAll ys)
      rw [hcn, hr] at this; cases this
  | _, _, _, _, @FieldsFail.childFails s p _ _ c c' r h e hr ht hfl, hwf, hd, _, ns, xs, hf, hext, hx, hov, hl, hcn => by
    have hs : WellFormed s := hwf (s, p) (by simp)
    cases hf with
    | @present _ _ v n _ vs' ns' he hnd hf' =>
      rw [List.cons_append, Node.encodeAll_cons] at hcn
      exact fails_not_ok hfl hs v _ ⟨n, he, hl n (by simp), hcn.symm⟩
    | absent hf' =>
      exact absentFieldTag hd (by simp) hf' (Or.inl rfl) hext hl hcn hr ht
    | defaultOmitted hsv _ hf' =>
      exact absentFieldTag hd (by simp) hf' (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hsv⟩)) hext hl hcn hr ht
  | _, _, _, _, @FieldsFail.childDefault s _ _ c c' r r' h d v hr ht hp hsv, hwf, hd, _, ns, xs, hf, hext, hx, hov, hl, hcn => by
    have hs : WellFormed s := hwf (s, .default d) (by simp)
    cases hf with
    | @present _ _ w n _ vs' ns' he hnd hf' =>
      rw [List.cons_append, Node.encodeAll_cons] at hcn
      have hd' : DecodesPrefix s c w _ := ⟨n, he, hl n (by simp), hcn.symm⟩
      exact hnd d rfl ((decodesPrefix_unique hs hd' hp).2.trans hsv)
    | defaultOmitted hsv' _ hf' =>
      exact absentFieldTag hd (by simp) hf' (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hsv'⟩)) hext hl hcn hr ht
  | _, _, _, _, @FieldsFail.next s p _ _ c c' r r' h v e hr ht hp hnd hff, hwf, hd, _, ns, xs, hf, hext, hx, hov, hl, hcn => by
    have hs : WellFormed s := hwf (s, p) (by simp)
    cases hf with
    | @present _ _ w n _ vs' ns' he _ hf' =>
      rw [List.cons_append, Node.encodeAll_cons] at hcn
      have hd' : DecodesPrefix s c w _ := ⟨n, he, hl n (by simp), hcn.symm⟩
      have hr' := (decodesPrefix_unique hs hd' hp).1
      exact fieldsFail_not_ok hff (fun f hf => hwf f (by simp [hf])) (seqTagsDistinct_tail hd) hf'
        (extOk_tail hext) hx hov (fun y hy => hl y (by simp [hy])) hr'
    | absent hf' =>
      exact absentFieldTag hd (by simp) hf' (Or.inl rfl) hext hl hcn hr ht
    | defaultOmitted hsv _ hf' =>
      exact absentFieldTag hd (by simp) hf' (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hsv⟩)) hext hl hcn hr ht
  | _, _, _, _, @FieldsFail.skip s p _ _ c c' r h e hr ht hpr hff, hwf, hd, _, ns, xs, hf, hext, hx, hov, hl, hcn => by
    cases hf with
    | @present _ _ w n _ vs' ns' he _ hf' =>
      rw [List.cons_append, Node.encodeAll_cons] at hcn
      have := readTlv_node n (hl n (by simp)).encodable (Node.encodeAll (ns' ++ xs))
      rw [hcn, hr] at this
      simp only [Except.ok.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, _, _⟩ := this
      exact ht (enc_hasTag he)
    | absent hf' =>
      exact fieldsFail_not_ok hff (fun f hf => hwf f (by simp [hf])) (seqTagsDistinct_tail hd) hf'
        (extOk_tail hext) hx hov hl hcn
    | defaultOmitted _ _ hf' =>
      exact fieldsFail_not_ok hff (fun f hf => hwf f (by simp [hf])) (seqTagsDistinct_tail hd) hf'
        (extOk_tail hext) hx hov hl hcn
  | _, _, _, _, @FieldsFail.missing s _ _ c c' r h e hr ht _, _, _, _, ns, xs, hf, _, _, _, hl, hcn => by
    cases hf with
    | @present _ _ w n _ vs' ns' he _ hf' =>
      rw [List.cons_append, Node.encodeAll_cons] at hcn
      have := readTlv_node n (hl n (by simp)).encodable (Node.encodeAll (ns' ++ xs))
      rw [hcn, hr] at this
      simp only [Except.ok.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, _, _⟩ := this
      exact ht (enc_hasTag he)

theorem setFails_not_ok : ∀ {fs : List (Schema × Presence)} {c : Bytes} {e : Error},
    SetFails fs c e → (∀ f, f ∈ fs → WellFormed f.1) → PairwiseTagsDisjoint (fs.map Prod.fst) →
    ∀ {vs : List (Option Value)} {ns ordered : List Node}, EncFields fs vs ns → ordered.Perm ns →
      ordered.Pairwise (fun a b => Tag.lt a.tag b.tag) → (∀ x, x ∈ ordered → LengthsOk x) →
      Node.encodeAll ordered = c → False
  | _, _, _, .split hsp, _, _, _, _, _, _, _, _, hl, hcn => splitFails_not_ok hsp _ hl hcn
  | _, _, _, .unknown hsplit ht htg hno, _, _, _, _, _, hf, hp, _, hl, hcn => by
    rw [split_unique hsplit _ hl hcn] at ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    rw [tlvTag_node x (hl x hx)] at htg
    cases htg
    obtain ⟨g, hg, hgt⟩ := encFields_mem hf x (hp.mem_iff.mp hx)
    exact hno g hg hgt
  | _, _, _, .child hsplit ht htg hfm hft hfl, hwf, hdis, _, _, _, hf, hp, _, hl, hcn => by
    rw [split_unique hsplit _ hl hcn] at ht
    obtain ⟨x, hx, hxt⟩ := List.mem_map.mp ht
    have htg' : tlvTag? x.encode = some _ := hxt ▸ htg
    rw [tlvTag_node x (hl x hx)] at htg'
    have htgx := Option.some.inj htg'
    obtain ⟨g, hg, w, hw, _⟩ := encFields_node hf x (hp.mem_iff.mp hx)
    have hfg := set_field_unique hdis hfm hg (htgx ▸ hft) (enc_hasTag hw)
    exact fails_not_ok hfl (hwf _ hfm) w [] ⟨x, hfg ▸ hw, hl x hx, by rw [← hxt, List.append_nil]⟩
  | _, _, _, .duplicate hsplit hij hi hj hgi hgj hfm hfi hfj, _, hdis, _, _, _, hf, hp, hord, hl, hcn => by
    rw [split_unique hsplit _ hl hcn] at hi hj
    rw [List.getElem?_map] at hi hj
    obtain ⟨x, hxi, rfl⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨y, hyj, rfl⟩ := Option.map_eq_some_iff.mp hj
    have hxm := List.mem_of_getElem? hxi
    have hym := List.mem_of_getElem? hyj
    rw [tlvTag_node x (hl x hxm)] at hgi
    rw [tlvTag_node y (hl y hym)] at hgj
    cases hgi; cases hgj
    have hxy := encFields_field_unique hf (pairwiseTagsDisjoint_pairwise hdis) _ hfm x y
      (hp.mem_iff.mp hxm) (hp.mem_iff.mp hym) hfi hfj
    subst hxy
    -- one node at two positions of a strictly ordered list
    have hnd : (_ : List Node).Nodup := hord.imp (fun hab heq => by subst heq; exact tag_lt_irrefl _ hab)
    exact hij (nodup_getElem?_inj hnd hxi hyj)
  | _, _, _, .missing hsplit hreq hno, _, _, _, _, _, hf, hp, _, hl, hcn => by
    obtain ⟨x, hx, hxt⟩ := encFields_required hf _ hreq
    have hxo := hp.mem_iff.mpr hx
    rw [split_unique hsplit _ hl hcn] at hno
    exact hno _ _ (List.mem_map.mpr ⟨x, hxo, rfl⟩) (tlvTag_node x (hl x hxo)) hxt
  | _, _, _, @SetFails.default _ s d v _ _ _ hsplit ht hdm hdec hsv, hwf, hdis, _, _, _, hf, hp, _,
      hl, hcn => by
    rw [split_unique hsplit _ hl hcn] at ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    obtain ⟨⟨gs, gp⟩, hg, w, hw, hnd⟩ := encFields_node hf x (hp.mem_iff.mp hx)
    obtain ⟨m, hm, hml, hmx⟩ := hdec
    have hmx' := node_encode_inj hml (hl x hx) hmx
    subst hmx'
    -- the field carrying this component is the DEFAULT one (X.680 27.3)
    have hgf : (gs, gp) = (s, Presence.default d) := by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hg
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hdm
      by_cases hij : i = j
      · subst hij; rw [hi] at hj; exact Option.some.inj hj
      · exact absurd (enc_hasTag hm) (hdis i j gs s hij (by simp [hi]) (by simp [hj]) _ (enc_hasTag hw))
    simp only [Prod.mk.injEq] at hgf
    obtain ⟨rfl, rfl⟩ := hgf
    have hsame := enc_unique (hwf _ hdm) hm hw
    exact hnd d rfl (hsame.symm.trans hsv)
  | _, _, _, .order hsplit hmap hno, _, _, _, _, _, _, _, hord, hl, hcn => by
    rw [split_unique hsplit _ hl hcn, List.map_map] at hmap
    have : ∀ (as : List Node) (gs : List Tag), (∀ x, x ∈ as → LengthsOk x) →
        as.map (tlvTag? ∘ Node.encode) = gs.map some → gs = as.map Node.tag := by
      intro as
      induction as with
      | nil => intro gs _ h; cases gs <;> simp_all
      | cons a as ih =>
        intro gs hla h
        cases gs with
        | nil => simp at h
        | cons g gs =>
          simp only [List.map_cons, Function.comp, List.cons.injEq] at h
          rw [tlvTag_node a (hla a (by simp)), Option.some.injEq] at h
          rw [← h.1, ih gs (fun y hy => hla y (by simp [hy])) h.2]; rfl
    rw [this _ _ hl hmap] at hno
    exact hno (List.pairwise_map.mpr hord)

theorem splitFails_not_ok : ∀ {c : Bytes} {e : Error}, SplitFails c e →
    ∀ ns, (∀ x, x ∈ ns → LengthsOk x) → Node.encodeAll ns = c → False
  | _, _, .here hc hr, ns, hl, hcn => by
    cases ns with
    | nil => rw [Node.encodeAll_nil] at hcn; exact hc hcn.symm
    | cons x xs =>
      rw [Node.encodeAll_cons] at hcn
      have := readTlv_node x (hl x (by simp)).encodable (Node.encodeAll xs)
      rw [hcn, hr] at this; cases this
  | _, _, .next hr hsf, ns, hl, hcn => by
    cases ns with
    | nil => rw [Node.encodeAll_nil] at hcn; subst hcn; simp [readTlv, readIdentifier] at hr
    | cons x xs =>
      rw [Node.encodeAll_cons] at hcn
      have := readTlv_node x (hl x (by simp)).encodable (Node.encodeAll xs)
      rw [hcn, hr] at this
      simp only [Except.ok.injEq, Prod.mk.injEq] at this
      exact splitFails_not_ok hsf xs (fun y hy => hl y (by simp [hy])) this.2.2.symm

theorem itemsFail_not_ok : ∀ {s : Schema} {c : Bytes} {e : Error}, ItemsFail s c e → WellFormed s →
    ∀ {items : List Value} {ns : List Node}, EncItems s items ns → (∀ x, x ∈ ns → LengthsOk x) →
      Node.encodeAll ns = c → False
  | _, _, _, .here hc hfl, hs, _, _, hi, hl, hcn => by
    cases hi with
    | nil => rw [Node.encodeAll_nil] at hcn; exact hc hcn.symm
    | @cons _ v n _ ns' he _ =>
      rw [Node.encodeAll_cons] at hcn
      exact fails_not_ok hfl hs v _ ⟨n, he, hl n (by simp), hcn.symm⟩
  | _, _, _, .next hp hif, hs, _, _, hi, hl, hcn => by
    cases hi with
    | nil =>
      rw [Node.encodeAll_nil] at hcn
      subst hcn
      obtain ⟨m, _, _, hm⟩ := hp
      exact Node.encode_ne_nil m (List.append_eq_nil_iff.mp hm.symm).1
    | @cons _ v n _ ns' he hi' =>
      rw [Node.encodeAll_cons] at hcn
      have hd : DecodesPrefix _ _ v _ := ⟨n, he, hl n (by simp), hcn.symm⟩
      have hr := (decodesPrefix_unique hs hp hd).1
      exact itemsFail_not_ok hif hs hi' (fun y hy => hl y (by simp [hy])) hr.symm

theorem openFails_not_ok : ∀ {b : Bytes} {e : Error}, OpenFails b e → ∀ n r, ¬ OpenPrefix b n r
  | _, _, .header hr, n, _, ⟨_, hl, hb⟩ => by
    rw [hb, readTlv_node n hl.encodable] at hr; cases hr
  | _, _, .content hr hc, n, _, ⟨hv, hl, hb⟩ => by
    rw [hb, readTlv_node n hl.encodable] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    exact openContentFails_not_ok hc n hv hl (by rw [← hr.1]) (by rw [← hr.1]) hr.2.1

theorem openContentFails_not_ok : ∀ {h : Header} {c : Bytes} {e : Error}, OpenContentFails h c e →
    ∀ n, OpenValid n → LengthsOk n → n.tag = h.tag → n.isCons = h.constructed → n.contents = c → False
  | h, _, _, .reserved hu hres, _, hv, _, ht, _, _ => by
    cases hv with
    | @univPrim m k _ _ hk _ =>
      simp only [Node.tag] at ht
      have hm : h.tag.number = m := by rw [← ht]; rfl
      rw [hm] at hres
      rw [ofUniversal_reserved hres] at hk
      cases hk
    | sequence => simp only [Node.tag] at ht; rw [← ht] at hres; simp [ReservedUniversal, Tag.univ] at hres
    | set => simp only [Node.tag] at ht; rw [← ht] at hres; simp [ReservedUniversal, Tag.univ] at hres
    | otherPrim hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
    | otherCons hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
  | h, _, _, .leftOut hu hleft, _, hv, _, ht, _, _ => by
    cases hv with
    | @univPrim m k _ _ hk _ =>
      simp only [Node.tag] at ht
      have hm : h.tag.number = m := by rw [← ht]; rfl
      rw [hm] at hleft
      rw [ofUniversal_leftOut hleft] at hk
      cases hk
    | sequence => simp only [Node.tag] at ht; rw [← ht] at hleft; simp [leftOutUniversal, Tag.univ] at hleft
    | set => simp only [Node.tag] at ht; rw [← ht] at hleft; simp [leftOutUniversal, Tag.univ] at hleft
    | otherPrim hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
    | otherCons hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
  | h, _, _, .univConstructed hu hcons hsome, _, hv, _, ht, hf, _ => by
    cases hv with
    | univPrim => simp [Node.isCons, hcons] at hf
    | sequence =>
      simp only [Node.tag] at ht; rw [← ht] at hsome; simp [PrimKind.ofUniversal, Tag.univ] at hsome
    | set =>
      simp only [Node.tag] at ht; rw [← ht] at hsome; simp [PrimKind.ofUniversal, Tag.univ] at hsome
    | otherPrim hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
    | otherCons hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
  | h, _, _, .univPrimitive hu hcons h1617, _, hv, _, ht, hf, _ => by
    cases hv with
    | @univPrim m k _ _ hk _ =>
      simp only [Node.tag] at ht
      have hm : h.tag.number = m := by rw [← ht]; rfl
      rw [hm] at h1617
      rcases h1617 with rfl | rfl <;> simp [PrimKind.ofUniversal] at hk
    | sequence => simp [Node.isCons, hcons] at hf
    | set => simp [Node.isCons, hcons] at hf
    | otherPrim hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
    | otherCons hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
  | h, _, _, .univContent hu hcons hk hno _, _, hv, _, ht, hf, hcn => by
    cases hv with
    | @univPrim m k' c' v hk' hp =>
      simp only [Node.tag] at ht
      have hm : h.tag.number = m := by rw [← ht]; rfl
      rw [hm, hk'] at hk
      cases hk
      simp only [Node.contents] at hcn
      subst hcn
      exact hno ⟨_, hp⟩
    | sequence => simp [Node.isCons, hcons] at hf
    | set => simp [Node.isCons, hcons] at hf
    | otherPrim hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
    | otherCons hc => simp only [Node.tag] at ht; exact hc (ht ▸ hu)
  | _, _, _, .children hcons hol, _, hv, hl, _, hf, hcn => by
    cases hv with
    | univPrim => simp [Node.isCons, hcons] at hf
    | otherPrim => simp [Node.isCons, hcons] at hf
    | sequence hcs =>
      cases hl with
      | cons _ hcl => exact openListFails_not_ok hol _ (fun x hx => ⟨hcs x hx, hcl x hx⟩) hcn
    | set hcs _ =>
      cases hl with
      | cons _ hcl => exact openListFails_not_ok hol _ (fun x hx => ⟨hcs x hx, hcl x hx⟩) hcn
    | otherCons _ hcs =>
      cases hl with
      | cons _ hcl => exact openListFails_not_ok hol _ (fun x hx => ⟨hcs x hx, hcl x hx⟩) hcn
  | _, _, _, .setOrder ht17 _ hdec hno, _, hv, hl, ht, _, hcn => by
    cases hv with
    | univPrim =>
      simp only [Node.tag] at ht; rw [← ht] at ht17
      simp only [Tag.univ, Tag.mk.injEq, true_and] at ht17
      simp_all [PrimKind.ofUniversal]
    | otherPrim hc => simp only [Node.tag] at ht; exact hc (by rw [ht, ht17]; rfl)
    | sequence => simp only [Node.tag] at ht; rw [← ht] at ht17; simp [Tag.univ] at ht17
    | set _ hord =>
      cases hl with
      | cons _ hcl =>
        simp only [Node.contents] at hcn
        rw [openList_unique _ _ _ rfl hdec _ hcl hcn] at hno
        exact hno hord
    | otherCons hc => simp only [Node.tag] at ht; exact hc (by rw [ht, ht17]; rfl)

theorem openListFails_not_ok : ∀ {c : Bytes} {e : Error}, OpenListFails c e →
    ∀ ns, (∀ x, x ∈ ns → OpenValid x ∧ LengthsOk x) → Node.encodeAll ns = c → False
  | _, _, .here hc hof, ns, hok, hcn => by
    cases ns with
    | nil => rw [Node.encodeAll_nil] at hcn; exact hc hcn.symm
    | cons x xs =>
      rw [Node.encodeAll_cons] at hcn
      have hx := hok x (by simp)
      exact openFails_not_ok hof x _ ⟨hx.1, hx.2, hcn.symm⟩
  | _, _, .next hp holf, ns, hok, hcn => by
    obtain ⟨_, hnl, hc⟩ := hp
    cases ns with
    | nil =>
      rw [Node.encodeAll_nil, hc] at hcn
      exact Node.encode_ne_nil _ (List.append_eq_nil_iff.mp hcn.symm).1
    | cons x xs =>
      rw [Node.encodeAll_cons, hc] at hcn
      obtain ⟨_, hr⟩ := node_prefix hnl (hok x (by simp)).2 hcn.symm
      exact openListFails_not_ok holf xs (fun y hy => hok y (by simp [hy])) hr.symm

end


/-! ## The results -/

/-- No rejection rule of the spec applies to a valid encoding. -/
theorem messageFails_not_valid {s : Schema} (hs : WellFormed s) {b : Bytes} {e : Error}
    (h : MessageFails s b e) : ¬ Valid s b := by
  rintro ⟨w, hw⟩
  have hw' : DecodesPrefix s b w [] := by
    obtain ⟨n, he, hl, hb⟩ := hw
    exact ⟨n, he, hl, by rw [hb, List.append_nil]⟩
  rcases h with hf | ⟨_, v, r, hp, hr⟩
  · exact fails_not_ok hf hs w [] hw'
  · exact hr (decodesPrefix_unique hs hp hw').1

/-- An input is a valid DER encoding exactly when no rule of the spec rejects
it: the acceptance rules (`Decodes`) and the rejection rules (`MessageFails`)
split every input of a well-formed schema between them. -/
theorem valid_iff {s : Schema} (hs : WellFormed s) (b : Bytes) :
    Valid s b ↔ ¬ ∃ e, MessageFails s b e := by
  constructor
  · rintro hv ⟨e, he⟩
    exact messageFails_not_valid hs he hv
  · intro hno
    rcases valid_or_messageFails s hs b with hv | hm
    · exact hv
    · exact absurd hm hno

/-- A conforming decoder rejects an input exactly when the input is not a
valid encoding, and then only with a reason the spec gives. -/
theorem decoderCorrect_error_iff {dec : Schema → Bytes → Except Error Value}
    (hd : DecoderCorrect dec) {s : Schema} (hs : WellFormed s) (b : Bytes) :
    (∃ e, dec s b = .error e) ↔ ¬ Valid s b := by
  constructor
  · rintro ⟨e, he⟩
    exact messageFails_not_valid hs ((hd s hs b).2.2 e he)
  · intro hnv
    cases hdec : dec s b with
    | error e => exact ⟨e, rfl⟩
    | ok v => exact absurd ((hd s hs b).1 v hdec) (fun hv => hnv ⟨v, hv⟩)

end Asn1Spec

end
