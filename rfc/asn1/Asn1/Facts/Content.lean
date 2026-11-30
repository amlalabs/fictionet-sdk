import Asn1.Facts.Total

section

set_option autoImplicit false

/-!
# Every input decodes or fails: SEQUENCE OF, SET OF, SET and the rest

Continues `Asn1Properties.Total`: the item lists of SEQUENCE OF and SET OF,
the components of a SET, and the induction that puts every case together.
-/

namespace Asn1Spec

open Classical

/-! ### SEQUENCE OF and SET OF items -/

/-- What a run of items of schema `s` reads to. -/
def ItemsOk (s : Schema) (c : Bytes) : Prop :=
  ∃ items ns, EncItems s items ns ∧ (∀ x, x ∈ ns → LengthsOk x) ∧ Node.encodeAll ns = c ∧
    ItemsDecode s c items

theorem items_total (N : Nat) (T : TotalUpTo N) (s : Schema) (hs : WellFormed s) :
    ∀ c : Bytes, c.length ≤ N → ItemsOk s c ∨ ∃ e, ItemsFail s c e := by
  have key : ∀ m, ∀ c : Bytes, c.length = m → m ≤ N → ItemsOk s c ∨ ∃ e, ItemsFail s c e := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro c hc hm
      cases c with
      | nil =>
        exact Or.inl ⟨[], [], EncItems.nil, by simp, Node.encodeAll_nil, ItemsDecode.nil⟩
      | cons b0 bs =>
        rcases T s hs (b0 :: bs) (by omega) with ⟨h, c', r, v, n, hr, hok⟩ | ⟨e, he⟩
        · have hlt := readTlv_shorter hr
          have hpre := hok.decodesPrefix hr
          rcases ih r.length (by omega) r rfl (by omega) with ⟨items, ns, he, hl, henc, hd⟩ |
            ⟨e, he⟩
          · refine Or.inl ⟨v :: items, n :: ns, EncItems.cons hok.enc he, ?_, ?_,
              ItemsDecode.cons hpre hd⟩
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hok.lengths
              · exact hl x hx
            · rw [Node.encodeAll_cons, henc, hok.encode hr]
          · exact Or.inr ⟨e, ItemsFail.next hpre he⟩
        · exact Or.inr ⟨e, ItemsFail.here (by simp) he⟩
  exact fun c hc => key c.length c rfl hc

/-! ### SET components -/

theorem split_total : ∀ (m : Nat) (c : Bytes), c.length = m →
    (∃ ts, SplitTlvs c ts) ∨ ∃ e, SplitFails c e := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro c hc
    cases c with
    | nil => exact Or.inl ⟨[], SplitTlvs.nil⟩
    | cons b0 bs =>
      rcases hr : readTlv (b0 :: bs) with e | ⟨h, c', r⟩
      · exact Or.inr ⟨e, SplitFails.here (by simp) hr⟩
      have hlt := readTlv_shorter hr
      obtain ⟨h1, _, _⟩ := readTlv_sound _ h c' r hr
      rcases ih r.length (by omega) r rfl with ⟨ts, hts⟩ | ⟨e, he⟩
      · exact Or.inl ⟨_, SplitTlvs.cons hr h1 hts⟩
      · exact Or.inr ⟨e, SplitFails.next hr he⟩

theorem encodeAll_eq_flatten (ns : List Node) :
    Node.encodeAll ns = (ns.map Node.encode).flatten := by
  induction ns with
  | nil => simp [Node.encodeAll_nil]
  | cons n ns ih => simp [Node.encodeAll_cons, ih]

theorem length_le_flatten {t : Bytes} : ∀ {ts : List Bytes}, t ∈ ts → t.length ≤ ts.flatten.length
  | t' :: ts, h => by
    simp only [List.mem_cons] at h
    simp only [List.flatten_cons, List.length_append]
    rcases h with rfl | h
    · omega
    · have := length_le_flatten h; omega

theorem tag_lt_irrefl (t : Tag) : ¬ Tag.lt t t := by
  simp [Tag.lt]

theorem pairwiseTagsDisjoint_pairwise {ss : List Schema} (h : PairwiseTagsDisjoint ss) :
    ss.Pairwise TagsDisjoint := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact h i j _ _ (by omega) (by simp [hi]) (by simp [hj])

/-- What the components of a SET read to (X.690 8.11, 10.3). -/
def SetOk (fs : List (Schema × Presence)) (c : Bytes) : Prop :=
  ∃ vs ns ordered, EncFields fs vs ns ∧ ordered.Perm ns ∧
    ordered.Pairwise (fun a b => Tag.lt a.tag b.tag) ∧ (∀ x, x ∈ ordered → LengthsOk x) ∧
    Node.encodeAll ordered = c

theorem set_total (N : Nat) (T : TotalUpTo N) (fs : List (Schema × Presence))
    (hwf : ∀ f, f ∈ fs → WellFormed f.1) (hdis : PairwiseTagsDisjoint (fs.map Prod.fst))
    (hdef : ∀ s d, (s, Presence.default d) ∈ fs → ∃ n, Enc s d n ∧ LengthsOk n)
    (c : Bytes) (hc : c.length ≤ N) : SetOk fs c ∨ ∃ e, SetFails fs c e := by
  rcases split_total c.length c rfl with ⟨ts, hsplit⟩ | ⟨e, he⟩
  case inr => exact Or.inr ⟨e, SetFails.split he⟩
  obtain ⟨hflat, hread⟩ := hsplit.facts
  have hlen : ∀ t, t ∈ ts → t.length ≤ c.length := by
    intro t ht
    rw [hflat]
    exact length_le_flatten ht
  -- every TLV has a tag
  have htagOf : ∀ t, t ∈ ts → ∃ tg, tlvTag? t = some tg := by
    intro t ht
    obtain ⟨hd, c', hr⟩ := hread t ht
    exact ⟨hd.tag, by simp [tlvTag?, hr]⟩
  -- an unknown tag
  by_cases hunk : ∃ t tg, t ∈ ts ∧ tlvTag? t = some tg ∧ ∀ f, f ∈ fs → ¬ HasTag f.1 tg
  · obtain ⟨t, tg, ht, htg, hno⟩ := hunk
    exact Or.inr ⟨_, SetFails.unknown hsplit ht htg hno⟩
  have hfield : ∀ t tg, t ∈ ts → tlvTag? t = some tg → ∃ f, f ∈ fs ∧ HasTag f.1 tg := by
    intro t tg ht htg
    apply Classical.byContradiction; intro hne
    exact hunk ⟨t, tg, ht, htg, fun f hf hft => hne ⟨f, hf, hft⟩⟩
  -- a component that fails
  by_cases hchild : ∃ t tg f e, t ∈ ts ∧ tlvTag? t = some tg ∧ f ∈ fs ∧ HasTag f.1 tg ∧ Fails f.1 t e
  · obtain ⟨t, tg, f, e, ht, htg, hf, hft, he⟩ := hchild
    exact Or.inr ⟨e, SetFails.child hsplit ht htg hf hft he⟩
  -- so every component decodes as the field its tag names
  have hdec : ∀ t tg f, t ∈ ts → tlvTag? t = some tg → f ∈ fs → HasTag f.1 tg →
      ∃ v n, Enc f.1 v n ∧ LengthsOk n ∧ n.encode = t ∧ n.tag = tg := by
    intro t tg f ht htg hf hft
    obtain ⟨hd, c', hr⟩ := hread t ht
    rcases T f.1 (hwf f hf) t (by have := hlen t ht; omega) with
      ⟨h1, c1, r1, v, n, hr1, hok⟩ | ⟨e, he⟩
    · obtain ⟨rfl, rfl, rfl⟩ := readTlv_inj hr hr1
      have hb := hok.encode hr
      rw [List.append_nil] at hb
      refine ⟨v, n, hok.enc, hok.lengths, hb.symm, ?_⟩
      have : tlvTag? t = some hd.tag := by simp [tlvTag?, hr]
      rw [htg] at this
      cases this
      exact hok.tag
    · exact absurd ⟨t, tg, f, e, ht, htg, hf, hft, he⟩ hchild
  -- two components for one field
  by_cases hdup : ∃ (f : Schema × Presence) (i j : Nat) (ti tj : Bytes) (gi gj : Tag), f ∈ fs ∧ i ≠ j ∧ ts[i]? = some ti ∧ ts[j]? = some tj ∧
      tlvTag? ti = some gi ∧ tlvTag? tj = some gj ∧ HasTag f.1 gi ∧ HasTag f.1 gj
  · obtain ⟨f, i, j, ti, tj, gi, gj, hf, hij, hi, hj, hgi, hgj, hfi, hfj⟩ := hdup
    exact Or.inr ⟨_, SetFails.duplicate hsplit hij hi hj hgi hgj hf hfi hfj⟩
  -- a missing required field
  by_cases hmiss : ∃ s, (s, Presence.required) ∈ fs ∧ ∀ t tg, t ∈ ts → tlvTag? t = some tg → ¬ HasTag s tg
  · obtain ⟨s, hs, hno⟩ := hmiss
    exact Or.inr ⟨_, SetFails.missing hsplit hs hno⟩
  -- a default value encoded
  by_cases hdflt : ∃ s d v t, t ∈ ts ∧ (s, Presence.default d) ∈ fs ∧ Decodes s t v ∧ SameValue s v d
  · obtain ⟨s, d, v, t, ht, hs, hd, hsv⟩ := hdflt
    exact Or.inr ⟨_, SetFails.default hsplit ht hs hd hsv⟩
  -- the order of the components
  let tgs : List Tag := ts.map (fun t => (tlvTag? t).getD (Tag.univ 0))
  have hmap : ts.map tlvTag? = tgs.map some := by
    simp only [tgs, List.map_map]
    apply List.map_congr_left
    intro t ht
    obtain ⟨tg, htg⟩ := htagOf t ht
    simp [htg]
  by_cases hord : tgs.Pairwise Tag.lt
  case neg => exact Or.inr ⟨_, SetFails.order hsplit hmap hord⟩
  -- uniqueness of the field of a tag, and of the component of a field
  have hpair := pairwiseTagsDisjoint_pairwise hdis
  have fieldUnique : ∀ f g tg, f ∈ fs → g ∈ fs → HasTag f.1 tg → HasTag g.1 tg → f = g := by
    intro f g tg hf hg hft hgt
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hg
    by_cases hij : i = j
    · subst hij; rw [hi] at hj; cases hj; rfl
    · exact absurd hgt (hdis i j f.1 g.1 hij (by simp [hi]) (by simp [hj]) tg hft)
  have compUnique : ∀ f t t' tg tg', f ∈ fs → t ∈ ts → t' ∈ ts → tlvTag? t = some tg →
      tlvTag? t' = some tg' → HasTag f.1 tg → HasTag f.1 tg' → t = t' := by
    intro f t t' tg tg' hf ht ht' htg htg' hft hft'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ht'
    by_cases hij : i = j
    · subst hij; rw [hi] at hj; cases hj; rfl
    · exact absurd ⟨f, i, j, t, t', tg, tg', hf, hij, hi, hj, htg, htg', hft, hft'⟩ hdup
  -- build the components field by field
  have build : ∀ gs : List (Schema × Presence), (∀ g, g ∈ gs → g ∈ fs) →
      gs.Pairwise (fun a b => TagsDisjoint a.1 b.1) →
      ∃ vs ns, EncFields gs vs ns ∧ (∀ x, x ∈ ns → LengthsOk x ∧ x.encode ∈ ts) ∧
        ns.Pairwise (fun x y => x.tag ≠ y.tag) ∧ (∀ x, x ∈ ns → ∃ g, g ∈ gs ∧ HasTag g.1 x.tag) ∧
        (∀ g t tg, g ∈ gs → t ∈ ts → tlvTag? t = some tg → HasTag g.1 tg →
          ∃ x, x ∈ ns ∧ x.encode = t) := by
    intro gs
    induction gs with
    | nil =>
      exact fun _ _ => ⟨[], [], EncFields.nil, by simp, List.Pairwise.nil, by simp, by simp⟩
    | cons g gs ih =>
      intro hsub hp
      obtain ⟨s, p⟩ := g
      have hgfs : (s, p) ∈ fs := hsub _ (by simp)
      have hp' := List.pairwise_cons.mp hp
      obtain ⟨vs, ns, hf, hns, hnp, hnf, hcov⟩ := ih (fun g hg => hsub g (by simp [hg])) hp'.2
      by_cases hm : ∃ t tg, t ∈ ts ∧ tlvTag? t = some tg ∧ HasTag s tg
      · obtain ⟨t, tg, ht, htg, hst⟩ := hm
        obtain ⟨v, n, hen, hnl, hne, hnt⟩ := hdec t tg (s, p) ht htg hgfs hst
        have hnd : ∀ d, p = .default d → ¬ SameValue s v d := by
          intro d hpd hsv
          subst hpd
          exact hdflt ⟨s, d, v, t, ht, hgfs, ⟨n, hen, hnl, by rw [hne]⟩, hsv⟩
        refine ⟨some v :: vs, n :: ns, EncFields.present hen hnd hf, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨hnl, by rw [hne]; exact ht⟩
          · exact hns x hx
        · refine List.Pairwise.cons ?_ hnp
          intro x hx heq
          obtain ⟨g', hg', hxt⟩ := hnf x hx
          exact hp'.1 g' hg' n.tag (by rw [hnt]; exact hst) (by rw [heq]; exact hxt)
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨(s, p), by simp, by rw [hnt]; exact hst⟩
          · obtain ⟨g', hg', hxt⟩ := hnf x hx
            exact ⟨g', by simp [hg'], hxt⟩
        · intro g' t' tg' hg' ht' htg' hgt
          simp only [List.mem_cons] at hg'
          rcases hg' with rfl | hg'
          · have := compUnique (s, p) t t' tg tg' hgfs ht ht' htg htg' hst hgt
            subst this
            exact ⟨n, by simp, hne⟩
          · obtain ⟨x, hx, hxe⟩ := hcov g' t' tg' hg' ht' htg' hgt
            exact ⟨x, by simp [hx], hxe⟩
      · have hno : ∀ t tg, t ∈ ts → tlvTag? t = some tg → ¬ HasTag s tg :=
          fun t tg ht htg hst => hm ⟨t, tg, ht, htg, hst⟩
        have hcov' : ∀ g t tg, g ∈ (s, p) :: gs → t ∈ ts → tlvTag? t = some tg → HasTag g.1 tg →
            ∃ x, x ∈ ns ∧ x.encode = t := by
          intro g' t' tg' hg' ht' htg' hgt
          simp only [List.mem_cons] at hg'
          rcases hg' with rfl | hg'
          · exact absurd hgt (hno t' tg' ht' htg')
          · exact hcov g' t' tg' hg' ht' htg' hgt
        have hnf' : ∀ x, x ∈ ns → ∃ g, g ∈ (s, p) :: gs ∧ HasTag g.1 x.tag := by
          intro x hx
          obtain ⟨g', hg', hxt⟩ := hnf x hx
          exact ⟨g', by simp [hg'], hxt⟩
        cases p with
        | required => exact absurd ⟨s, hgfs, hno⟩ hmiss
        | optional => exact ⟨none :: vs, ns, EncFields.absent hf, hns, hnp, hnf', hcov'⟩
        | default d =>
          obtain ⟨n0, hn0, _⟩ := hdef s d hgfs
          exact ⟨some d :: vs, ns, EncFields.defaultOmitted SameValue.refl hn0 hf, hns, hnp, hnf',
            hcov'⟩
  obtain ⟨vs, ns, hf, hns, hnp, _, hcov⟩ := build fs (fun g hg => hg)
    (by
      have := hpair
      rw [List.pairwise_map] at this
      exact this)
  -- the components in the order they were sent
  have hcover : ∀ t, t ∈ ts → ∃ x, x ∈ ns ∧ x.encode = t := by
    intro t ht
    obtain ⟨tg, htg⟩ := htagOf t ht
    obtain ⟨f, hf', hft⟩ := hfield t tg ht htg
    exact hcov f t tg hf' ht htg hft
  let node : (t : Bytes) → t ∈ ts → Node := fun t ht => Classical.choose (hcover t ht)
  have hnode : ∀ t (ht : t ∈ ts), node t ht ∈ ns := fun t ht => (Classical.choose_spec (hcover t ht)).1
  have hnodeEnc : ∀ t (ht : t ∈ ts), (node t ht).encode = t :=
    fun t ht => (Classical.choose_spec (hcover t ht)).2
  let ordered : List Node := ts.attach.map (fun t => node t.1 t.2)
  have hordEnc : ordered.map Node.encode = ts := by
    simp only [ordered, List.map_map]
    conv => rhs; rw [← List.attach_map_subtype_val ts]
    apply List.map_congr_left
    intro t _
    exact hnodeEnc t.1 t.2
  have hordMem : ∀ x, x ∈ ordered → x ∈ ns := by
    intro x hx
    simp only [ordered, List.mem_map] at hx
    obtain ⟨t, _, rfl⟩ := hx
    exact hnode t.1 t.2
  -- a node's tag is the tag of its encoding
  have tagOfEnc : ∀ x, LengthsOk x → tlvTag? x.encode = some x.tag := fun x hx => tlvTag_node x hx
  have hordTags : ordered.map Node.tag = tgs := by
    have : tgs = (ordered.map Node.encode).map (fun t => (tlvTag? t).getD (Tag.univ 0)) := by
      rw [hordEnc]
    have key : ∀ l : List Node, (∀ x, x ∈ l → LengthsOk x) →
        (l.map Node.encode).map (fun t => (tlvTag? t).getD (Tag.univ 0)) = l.map Node.tag := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp [tagOfEnc x (hl x (by simp)), ih (fun y hy => hl y (by simp [hy]))]
    rw [this, key ordered (fun x hx => (hns x (hordMem x hx)).1)]
  have hordPair : ordered.Pairwise (fun a b => Tag.lt a.tag b.tag) := by
    rw [← List.pairwise_map, hordTags]; exact hord
  have hordNodup : ordered.Nodup := by
    apply hordPair.imp
    intro a b hab heq
    subst heq
    exact tag_lt_irrefl _ hab
  have hnsNodup : ns.Nodup := by
    apply hnp.imp
    intro a b hab heq
    subst heq
    exact hab rfl
  -- two components with one encoding are one component
  have encInj : ∀ x y, x ∈ ns → y ∈ ns → x.encode = y.encode → x = y := by
    intro x y hx hy hxy
    have hxt := tagOfEnc x (hns x hx).1
    have hyt := tagOfEnc y (hns y hy).1
    rw [hxy, hyt] at hxt
    simp only [Option.some.injEq] at hxt
    apply Classical.byContradiction; intro hne
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
    have hij : i ≠ j := by
      intro hij; subst hij; rw [hi] at hj; cases hj; exact hne rfl
    rw [List.pairwise_iff_getElem] at hnp
    have hi' : i < ns.length := by
      apply Classical.byContradiction; intro h'; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
    have hj' : j < ns.length := by
      apply Classical.byContradiction; intro h'; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    have ei : ns[i] = x := by simpa [hi'] using hi
    have ej : ns[j] = y := by simpa [hj'] using hj
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have := hnp i j hi' hj' hlt; rw [ei, ej] at this; exact this hxt.symm
    · have := hnp j i hj' hi' hlt; rw [ei, ej] at this; exact this hxt
  have hperm : ordered.Perm ns := by
    rw [List.perm_ext_iff_of_nodup hordNodup hnsNodup]
    intro x
    constructor
    · exact hordMem x
    · intro hx
      have hxe : x.encode ∈ ts := (hns x hx).2
      have hmem : node x.encode hxe ∈ ordered := by
        simp only [ordered, List.mem_map]
        exact ⟨⟨x.encode, hxe⟩, List.mem_attach _ _, rfl⟩
      have := encInj (node x.encode hxe) x (hnode _ hxe) hx (hnodeEnc _ hxe)
      rw [this] at hmem
      exact hmem
  refine Or.inl ⟨vs, ns, ordered, hf, hperm, hordPair, fun x hx => (hns x (hordMem x hx)).1, ?_⟩
  rw [encodeAll_eq_flatten, hordEnc, hflat]


/-! ### Every schema -/

theorem content_of_total (N : Nat) (T : TotalUpTo N) : ContentUpTo N := by
  intro s hs
  induction hs with
  | @prim s k hk hok =>
    intro h c _ ht hcE
    exact content_prim hk hok h c ht hcE
  | @openType s _ ih =>
    intro h c hc _ hcE
    by_cases ht : HasTag s h.tag
    · rcases ih h c hc ht hcE with ⟨v, n, hok⟩ | ⟨e, he⟩
      · exact Or.inl ⟨_, n, ⟨Enc.openType hok.enc, hok.lengths, hok.tag, hok.form, hok.contents⟩⟩
      · exact Or.inr ⟨e, ContentFails.openType ht he⟩
    · exact Or.inr ⟨_, ContentFails.openTypeTag ht⟩
  | @sequence fs ext hwf _ _ hdef _ =>
    intro h c hc ht hcE
    have htag := hasTag_sequence ht
    cases hcons : h.constructed
    · exact Or.inr ⟨_, ContentFails.sequenceForm hcons⟩
    · rcases fields_total N T ext fs hwf hdef c hc with
        ⟨vs, ns, xs, hf, hx, hov, hcond, hlen, henc⟩ | ⟨e, he⟩
      · exact Or.inl ⟨_, .cons (Tag.univ 16) (ns ++ xs),
          ⟨Enc.sequence hf hx hov hcond, LengthsOk.cons (by rw [henc]; exact hcE) hlen, htag.symm,
            by simp [Node.isCons, hcons], henc⟩⟩
      · exact Or.inr ⟨e, ContentFails.sequence hcons he⟩
  | @sequenceOf s sz hs _ _ =>
    intro h c hc ht hcE
    have htag := hasTag_sequenceOf ht
    cases hcons : h.constructed
    · exact Or.inr ⟨_, ContentFails.sequenceOfForm hcons⟩
    · rcases items_total N T s hs c hc with ⟨items, ns, he, hl, henc, hd⟩ | ⟨e, he⟩
      · by_cases hsz : sz.Contains items.length
        · exact Or.inl ⟨_, .cons (Tag.univ 16) ns,
            ⟨Enc.sequenceOf he hsz, LengthsOk.cons (by rw [henc]; exact hcE) hl, htag.symm,
              by simp [Node.isCons, hcons], henc⟩⟩
        · exact Or.inr ⟨_, ContentFails.sequenceOfSize hcons hd hsz⟩
      · exact Or.inr ⟨e, ContentFails.sequenceOfItem hcons he⟩
  | @set fs hwf hdis hdef _ =>
    intro h c hc ht hcE
    have htag := hasTag_set ht
    cases hcons : h.constructed
    · exact Or.inr ⟨_, ContentFails.setForm hcons⟩
    · rcases set_total N T fs hwf hdis hdef c hc with
        ⟨vs, ns, ordered, hf, hperm, hpair, hlen, henc⟩ | ⟨e, he⟩
      · exact Or.inl ⟨_, .cons (Tag.univ 17) ordered,
          ⟨Enc.set hf hperm hpair, LengthsOk.cons (by rw [henc]; exact hcE) hlen, htag.symm,
            by simp [Node.isCons, hcons], henc⟩⟩
      · exact Or.inr ⟨e, ContentFails.set hcons he⟩
  | @setOf s sz hs _ _ =>
    intro h c hc ht hcE
    have htag := hasTag_setOf ht
    cases hcons : h.constructed
    · exact Or.inr ⟨_, ContentFails.setOfForm hcons⟩
    · rcases items_total N T s hs c hc with ⟨items, ns, he, hl, henc, hd⟩ | ⟨e, he⟩
      · by_cases hsz : sz.Contains items.length
        · have hsplit := split_encodeAll ns hl
          rw [henc] at hsplit
          by_cases hord : (ns.map Node.encode).Pairwise PaddedLe
          · exact Or.inl ⟨_, .cons (Tag.univ 17) ns,
              ⟨Enc.setOf he hsz (List.Perm.refl ns) (List.pairwise_map.mp hord),
                LengthsOk.cons (by rw [henc]; exact hcE) hl, htag.symm,
                by simp [Node.isCons, hcons], henc⟩⟩
          · exact Or.inr ⟨_, ContentFails.setOfOrder hcons hd hsplit hord⟩
        · exact Or.inr ⟨_, ContentFails.setOfSize hcons hd hsz⟩
      · exact Or.inr ⟨e, ContentFails.setOfItem hcons he⟩
  | @choice alts _ _ _ ih =>
    intro h c hc ht hcE
    obtain ⟨a, ha, hat⟩ := hasTag_choice ht
    rcases ih a ha h c hc hat hcE with ⟨v, n, hok⟩ | ⟨e, he⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      exact Or.inl ⟨_, n, ⟨Enc.choice hi hok.enc, hok.lengths, hok.tag, hok.form, hok.contents⟩⟩
    · exact Or.inr ⟨e, ContentFails.choice ha hat he⟩
  | @tagged t m s hs _ _ ih =>
    intro h c hc ht hcE
    have htag := hasTag_tagged ht
    cases m with
    | explicit =>
      cases hcons : h.constructed
      · exact Or.inr ⟨_, ContentFails.explicitForm hcons⟩
      · rcases T s hs c hc with ⟨h1, c1, r1, v, n, hr1, hok⟩ | ⟨e, he⟩
        · by_cases hr : r1 = []
          · subst hr
            have hcn : c = n.encode := by simpa using hok.encode hr1
            have hca : Node.encodeAll [n] = c := by
              rw [Node.encodeAll_cons, Node.encodeAll_nil, List.append_nil, hcn]
            exact Or.inl ⟨_, .cons t [n],
              ⟨Enc.explicit hok.enc,
                LengthsOk.cons (by rw [hca]; exact hcE) (fun x hx => by
                  simp only [List.mem_singleton] at hx; subst hx; exact hok.lengths),
                htag.symm, by simp [Node.isCons, hcons], hca⟩⟩
          · exact Or.inr ⟨_, ContentFails.explicitTrailing hcons (hok.decodesPrefix hr1) hr⟩
        · exact Or.inr ⟨e, ContentFails.explicitInner hcons he⟩
    | implicit =>
      obtain ⟨t', ht'⟩ := hs.hasTag
      rcases ih { h with tag := t' } c hc ht' hcE with ⟨v, n, hok⟩ | ⟨e, he⟩
      · exact Or.inl ⟨_, n.retag t,
          ⟨Enc.implicit hok.enc, retag_lengthsOk t hok.lengths, by rw [retag_tag, htag],
            by rw [retag_isCons]; exact hok.form, by rw [retag_contents]; exact hok.contents⟩⟩
      · exact Or.inr ⟨e, ContentFails.implicit ht' he⟩

theorem total_of_content (N : Nat) (C : ContentUpTo N) : TotalUpTo (N + 1) := by
  intro s hs b hb
  rcases hr : readTlv b with e | ⟨h, c, r⟩
  · exact Or.inr ⟨e, Fails.header hr⟩
  have hlt := readTlv_shorter hr
  obtain ⟨_, hcl, henc⟩ := readTlv_sound b h c r hr
  by_cases ht : HasTag s h.tag
  · rcases C s hs h c (by omega) ht (by rw [hcl]; exact henc) with ⟨v, n, hok⟩ | ⟨e, he⟩
    · exact Or.inl ⟨h, c, r, v, n, hr, hok⟩
    · exact Or.inr ⟨e, Fails.content hr ht he⟩
  · exact Or.inr ⟨_, Fails.tag hr ht⟩

theorem total_zero : TotalUpTo 0 := by
  intro s _ b hb
  rcases hr : readTlv b with e | ⟨h, c, r⟩
  · exact Or.inr ⟨e, Fails.header hr⟩
  · have := readTlv_shorter hr; omega

theorem all_total : ∀ N, TotalUpTo N ∧ ContentUpTo N
  | 0 => ⟨total_zero, content_of_total 0 total_zero⟩
  | N + 1 =>
    have T := total_of_content N (all_total N).2
    ⟨T, content_of_total (N + 1) T⟩

/-! ## The results -/

/-- Every input either starts with a DER encoding of a value of a well-formed
schema, or `Fails` names a rule it breaks at the point a reader reaches it. -/
theorem decodesPrefix_or_fails (s : Schema) (hs : WellFormed s) (b : Bytes) :
    (∃ v r, DecodesPrefix s b v r) ∨ ∃ e, Fails s b e := by
  rcases (all_total b.length).1 s hs b (Nat.le_refl _) with ⟨h, c, r, v, n, hr, hok⟩ | hf
  · exact Or.inl ⟨v, r, hok.decodesPrefix hr⟩
  · exact Or.inr hf

/-- Every whole message of a well-formed schema is a valid DER encoding, or
`MessageFails` names a rule it breaks. -/
theorem valid_or_messageFails (s : Schema) (hs : WellFormed s) (b : Bytes) :
    Valid s b ∨ ∃ e, MessageFails s b e := by
  rcases (all_total b.length).1 s hs b (Nat.le_refl _) with ⟨h, c, r, v, n, hr, hok⟩ | ⟨e, he⟩
  · by_cases hrn : r = []
    · subst hrn
      exact Or.inl ⟨v, n, hok.enc, hok.lengths, by simpa using (hok.encode hr).symm⟩
    · exact Or.inr ⟨_, Or.inr ⟨rfl, v, r, hok.decodesPrefix hr, hrn⟩⟩
  · exact Or.inr ⟨e, Or.inl he⟩

end Asn1Spec

end
