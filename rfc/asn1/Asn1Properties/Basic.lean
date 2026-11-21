import Asn1Properties.Header

set_option autoImplicit false

/-!
# Encoding trees, tags and primitive contents

Facts about `Node`, `HasTag`, `Enc` and the primitive contents rules of
`Asn1ProtoSpec` that the totality and uniqueness proofs share.
-/

namespace Asn1Spec

/-! ## Nodes -/

/-- Whether a node is a constructed encoding (X.690 8.1.2.5). -/
def Node.isCons : Node → Bool
  | .prim _ _ => false
  | .cons _ _ => true

/-- The contents octets of a node (X.690 8.1.1.1 c)). -/
def Node.contents : Node → Bytes
  | .prim _ c => c
  | .cons _ cs => Node.encodeAll cs

theorem Node.encode_eq (n : Node) :
    n.encode = identifierOctets n.tag n.isCons ++ lengthOctets n.contents.length ++ n.contents := by
  cases n <;> simp [Node.encode, Node.tag, Node.isCons, Node.contents]

theorem identifierOctets_ne_nil (t : Tag) (k : Bool) : identifierOctets t k ≠ [] := by
  unfold identifierOctets; by_cases h : t.number ≤ 30 <;> simp [h]

theorem Node.encode_ne_nil (n : Node) : n.encode ≠ [] := by
  rw [Node.encode_eq]; simp [identifierOctets_ne_nil]

theorem Node.encodeAll_cons (n : Node) (ns : List Node) :
    Node.encodeAll (n :: ns) = n.encode ++ Node.encodeAll ns := by
  simp [Node.encodeAll]

theorem Node.encodeAll_nil : Node.encodeAll [] = [] := by
  simp [Node.encodeAll]

theorem Node.encodeAll_append (ns ms : List Node) :
    Node.encodeAll (ns ++ ms) = Node.encodeAll ns ++ Node.encodeAll ms := by
  induction ns with
  | nil => simp [Node.encodeAll_nil]
  | cons n ns ih => simp [Node.encodeAll_cons, ih]

theorem Node.encodeAll_eq_nil (ns : List Node) (h : Node.encodeAll ns = []) : ns = [] := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    rw [Node.encodeAll_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (Node.encode_ne_nil n)

theorem LengthsOk.encodable {n : Node} (h : LengthsOk n) : LengthEncodable n.contents.length := by
  cases h <;> simpa [Node.contents]

theorem readTlv_node (n : Node) (h : LengthEncodable n.contents.length) (r : Bytes) :
    readTlv (n.encode ++ r) = .ok (⟨n.tag, n.isCons, n.contents.length⟩, n.contents, r) := by
  rw [Node.encode_eq]
  exact readTlv_build _ _ _ _ h

/-- A node whose header and contents are what `readTlv` read is the TLV read. -/
theorem node_of_header {b : Bytes} {h : Header} {c r : Bytes} (hr : readTlv b = .ok (h, c, r))
    (n : Node) (ht : n.tag = h.tag) (hf : n.isCons = h.constructed) (hc : n.contents = c) :
    b = n.encode ++ r := by
  obtain ⟨h1, h2, _⟩ := readTlv_sound b h c r hr
  rw [h1, Node.encode_eq, ht, hf, hc, h2]

theorem readTlv_shorter {b : Bytes} {h : Header} {c r : Bytes} (hr : readTlv b = .ok (h, c, r)) :
    c.length + r.length < b.length := by
  obtain ⟨h1, _, _⟩ := readTlv_sound b h c r hr
  rw [h1]
  have := identifierOctets_ne_nil h.tag h.constructed
  have : 0 < (identifierOctets h.tag h.constructed).length := List.length_pos_iff.mpr this
  simp only [List.length_append]
  omega

theorem retag_tag (t : Tag) (n : Node) : (n.retag t).tag = t := by
  cases n <;> rfl

theorem retag_isCons (t : Tag) (n : Node) : (n.retag t).isCons = n.isCons := by
  cases n <;> rfl

theorem retag_contents (t : Tag) (n : Node) : (n.retag t).contents = n.contents := by
  cases n <;> rfl

theorem retag_lengthsOk (t : Tag) {n : Node} (h : LengthsOk n) : LengthsOk (n.retag t) := by
  cases h with
  | prim hl => exact LengthsOk.prim hl
  | cons hl hc => exact LengthsOk.cons hl hc

/-- `SplitTlvs` cuts the octets into the TLVs it reads. -/
theorem SplitTlvs.facts {b : Bytes} {ts : List Bytes} (h : SplitTlvs b ts) :
    b = ts.flatten ∧ ∀ t, t ∈ ts → ∃ hd c, readTlv t = .ok (hd, c, []) := by
  induction h with
  | nil => simp
  | @cons b t r hd c ts hr hb _ ih =>
    obtain ⟨h1, h2, h3⟩ := readTlv_sound b hd c r hr
    have ht : t = identifierOctets hd.tag hd.constructed ++ lengthOctets hd.length ++ c := by
      have := hb.symm.trans h1
      exact List.append_cancel_right this
    refine ⟨by rw [hb, ih.1]; simp, ?_⟩
    intro t' ht'
    simp only [List.mem_cons] at ht'
    rcases ht' with rfl | ht'
    · refine ⟨hd, c, ?_⟩
      have := readTlv_build hd.tag hd.constructed c [] (by rw [h2]; exact h3)
      rw [ht, h2, List.append_nil] at *
      simpa [← h2] using this
    · exact ih.2 t' ht'

theorem split_encodeAll : ∀ (ns : List Node), (∀ x, x ∈ ns → LengthsOk x) →
    SplitTlvs (Node.encodeAll ns) (ns.map Node.encode)
  | [], _ => by simpa [Node.encodeAll_nil] using SplitTlvs.nil
  | n :: ns, h => by
    rw [Node.encodeAll_cons, List.map_cons]
    exact SplitTlvs.cons (readTlv_node n (h n (by simp)).encodable _) rfl
      (split_encodeAll ns (fun x hx => h x (by simp [hx])))

theorem tlvTag_node (n : Node) (h : LengthsOk n) : tlvTag? n.encode = some n.tag := by
  have := readTlv_node n h.encodable []
  rw [List.append_nil] at this
  simp [tlvTag?, this]

/-! ## Tags -/

theorem hasTag_prim {s : Schema} {k : PrimKind} {t : Tag} (hk : s.primKind = some k)
    (h : HasTag s t) : t = Tag.univ k.tagNumber := by
  cases h with
  | prim hk' => rw [hk] at hk'; cases hk'; rfl
  | _ => simp [Schema.primKind] at hk

theorem hasTag_sequence {fs : List (Schema × Presence)} {ext : Bool} {t : Tag}
    (h : HasTag (.sequence fs ext) t) : t = Tag.univ 16 := by
  cases h with
  | prim hk => simp [Schema.primKind] at hk
  | sequence => rfl

theorem hasTag_sequenceOf {s : Schema} {sz : SizeRange} {t : Tag}
    (h : HasTag (.sequenceOf s sz) t) : t = Tag.univ 16 := by
  cases h with
  | prim hk => simp [Schema.primKind] at hk
  | sequenceOf => rfl

theorem hasTag_set {fs : List (Schema × Presence)} {t : Tag}
    (h : HasTag (.set fs) t) : t = Tag.univ 17 := by
  cases h with
  | prim hk => simp [Schema.primKind] at hk
  | set => rfl

theorem hasTag_setOf {s : Schema} {sz : SizeRange} {t : Tag}
    (h : HasTag (.setOf s sz) t) : t = Tag.univ 17 := by
  cases h with
  | prim hk => simp [Schema.primKind] at hk
  | setOf => rfl

theorem hasTag_choice {alts : List Schema} {t : Tag}
    (h : HasTag (.choice alts) t) : ∃ a, a ∈ alts ∧ HasTag a t := by
  cases h with
  | prim hk => simp [Schema.primKind] at hk
  | choice ha ht => exact ⟨_, ha, ht⟩

theorem hasTag_tagged {t' : Tag} {m : TagMode} {s : Schema} {t : Tag}
    (h : HasTag (.tagged t' m s) t) : t = t' := by
  cases h with
  | prim hk => simp [Schema.primKind] at hk
  | tagged => rfl

/-- Every well-formed type has a tag (X.680 8.6, 29.3 with a nonempty
alternative list). -/
theorem WellFormed.hasTag {s : Schema} (h : WellFormed s) : ∃ t, HasTag s t := by
  induction h with
  | prim hk _ => exact ⟨_, HasTag.prim hk⟩
  | openType _ _ => exact ⟨Tag.univ 0, HasTag.openType⟩
  | sequence _ _ _ _ _ => exact ⟨_, HasTag.sequence⟩
  | sequenceOf _ _ _ => exact ⟨_, HasTag.sequenceOf⟩
  | set _ _ _ _ => exact ⟨_, HasTag.set⟩
  | setOf _ _ _ => exact ⟨_, HasTag.setOf⟩
  | @choice alts hne _ _ ih =>
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil alts hne
    obtain ⟨t, ht⟩ := ih a ha
    exact ⟨t, HasTag.choice ha ht⟩
  | tagged _ _ _ _ => exact ⟨_, HasTag.tagged⟩

/-! ## Primitive contents: every invalid contents breaks a named rule -/

/-- OBJECT IDENTIFIER contents split into subidentifiers at the octets with bit
8 clear (X.690 8.19.2). `st` says whether the first octet starts a
subidentifier. -/
theorem oid_groups : ∀ (c : Bytes) (st : Bool), c ≠ [] →
    (∀ l, c.getLast? = some l → l.toNat < 128) →
    (∀ (i : Nat) (x : UInt8), c[i]? = some x → x.toNat = 0x80 →
      ¬ ((i = 0 ∧ st = true) ∨ (0 < i ∧ ∃ p, c[i - 1]? = some p ∧ p.toNat < 128))) →
    ∃ g gs, c = (g :: gs).flatten ∧
      (∀ x, x ∈ g :: gs → ∃ init last, x = init ++ [last] ∧ last.toNat < 128 ∧
        ∀ y, y ∈ init → y.toNat ≥ 128) ∧
      (∀ x, x ∈ gs → ∀ h, x.head? = some h → h.toNat ≠ 0x80) ∧
      (st = true → ∀ h, g.head? = some h → h.toNat ≠ 0x80)
  | [], _, h, _, _ => absurd rfl h
  | [x], st, _, hl, hbad => by
    have hx : x.toNat < 128 := hl x (by simp)
    refine ⟨[x], [], by simp, ?_, by simp, ?_⟩
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      exact ⟨[], x, by simp, hx, by simp⟩
    · intro _ h hh
      simp at hh; subst hh; omega
  | x :: y :: c, st, _, hl, hbad => by
    have hl' : ∀ l, (y :: c).getLast? = some l → l.toNat < 128 := by
      intro l hl0; apply hl l; simpa [List.getLast?_cons_cons] using hl0
    have hbad' : ∀ (i : Nat) (z : UInt8), (y :: c)[i]? = some z → z.toNat = 0x80 →
        ¬ ((i = 0 ∧ decide (x.toNat < 128) = true) ∨
          (0 < i ∧ ∃ p, (y :: c)[i - 1]? = some p ∧ p.toNat < 128)) := by
      intro i z hz hz80 hcase
      apply hbad (i + 1) z (by simpa using hz) hz80
      right
      refine ⟨by omega, ?_⟩
      rcases hcase with ⟨rfl, hxs⟩ | ⟨hi, p, hp, hp'⟩
      · exact ⟨x, by simp, by simpa using hxs⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact ⟨p, by simpa using hp, hp'⟩
    obtain ⟨g, gs, hc, hshape, hheads, hfirst⟩ :=
      oid_groups (y :: c) (decide (x.toNat < 128)) (by simp) hl' hbad'
    by_cases hx : x.toNat < 128
    · refine ⟨[x], g :: gs, by simp [hc], ?_, ?_, ?_⟩
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨[], x, by simp, hx, by simp⟩
        · exact hshape z (by simp [hz])
      · intro z hz h hh
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hfirst (by simp [hx]) h hh
        · exact hheads z hz h hh
      · intro _ h hh; simp at hh; subst hh; omega
    · obtain ⟨init, last, hg, hlast, hinit⟩ := hshape g (by simp)
      refine ⟨x :: g, gs, by simp [hc], ?_, hheads, ?_⟩
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · refine ⟨x :: init, last, by simp [hg], hlast, ?_⟩
          intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · omega
          · exact hinit w hw
        · exact hshape z (by simp [hz])
      · intro hst h hh
        simp at hh; subst hh
        intro h80
        exact hbad 0 _ (by simp) h80 (Or.inl ⟨rfl, hst⟩)

theorem primError_total (k : PrimKind) (c : Bytes) (h : ¬ ∃ v, PrimDecodes k c v) :
    ∃ e, PrimError k c e := by
  cases k with
  | boolean => exact ⟨_, rfl⟩
  | integer =>
    by_cases hc : c = []
    · exact ⟨_, Or.inl ⟨hc, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨hc, rfl⟩⟩
  | enumerated =>
    by_cases hc : c = []
    · exact ⟨_, Or.inl ⟨hc, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨hc, rfl⟩⟩
  | bitString nb =>
    cases c with
    | nil => exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    | cons u rest =>
      by_cases h1 : u.toNat > 7
      · exact ⟨_, Or.inr ⟨u, rest, rfl, Or.inl ⟨h1, rfl⟩⟩⟩
      by_cases h2 : rest = [] ∧ u.toNat ≠ 0
      · exact ⟨_, Or.inr ⟨u, rest, rfl, Or.inr (Or.inl ⟨h2.1, h2.2, rfl⟩)⟩⟩
      by_cases h3 : ∃ last, rest.getLast? = some last ∧ last.toNat % 2 ^ u.toNat ≠ 0
      · obtain ⟨last, hl, hl'⟩ := h3
        exact ⟨_, Or.inr ⟨u, rest, rfl, Or.inr (Or.inr (Or.inl ⟨last, hl, by omega, hl', rfl⟩))⟩⟩
      by_cases h4 : nb = true ∧
          ((rest.flatMap octetBits).take (8 * rest.length - u.toNat)).getLast? = some false
      · exact ⟨_, Or.inr ⟨u, rest, rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, by omega, h4.2, rfl⟩))⟩⟩
      exfalso
      apply h
      refine ⟨_, _, ⟨u, rest, rfl, by omega, ?_, ?_, rfl, ?_⟩, rfl⟩
      · intro hr; apply Classical.byContradiction; intro hu; exact h2 ⟨hr, hu⟩
      · intro last hl; apply Classical.byContradiction; intro hn; exact h3 ⟨last, hl, hn⟩
      · intro hnb l hl
        cases l with
        | true => rfl
        | false => exact absurd ⟨hnb, hl⟩ h4
  | octetString => exact absurd ⟨_, rfl⟩ h
  | null => exact ⟨_, rfl⟩
  | oid =>
    by_cases hc : c = []
    · exact ⟨_, Or.inl ⟨hc, rfl⟩⟩
    by_cases hl : ∃ last, c.getLast? = some last ∧ last.toNat ≥ 128
    · obtain ⟨last, h1, h2⟩ := hl
      exact ⟨_, Or.inr (Or.inl ⟨last, h1, h2, rfl⟩)⟩
    by_cases hb : ∃ i x, c[i]? = some x ∧ x.toNat = 0x80 ∧
        (i = 0 ∨ ∃ p, c[i - 1]? = some p ∧ p.toNat < 128)
    · obtain ⟨i, x, h1, h2, h3⟩ := hb
      exact ⟨_, Or.inr (Or.inr ⟨i, x, h1, h2, h3, rfl⟩)⟩
    exfalso
    obtain ⟨g, gs, hcg, hshape, hheads, hfirst⟩ := oid_groups c true hc
      (fun l hl' => by
        apply Classical.byContradiction; intro hge; exact hl ⟨l, hl', by omega⟩)
      (fun i x hx h80 hcase => by
        apply hb
        refine ⟨i, x, hx, h80, ?_⟩
        rcases hcase with ⟨hi, _⟩ | ⟨_, p, hp, hp'⟩
        · exact Or.inl hi
        · exact Or.inr ⟨p, hp, hp'⟩)
    apply h
    refine ⟨_, _, ⟨g, gs, hcg, ?_, rfl⟩, rfl⟩
    intro x hx
    obtain ⟨init, last, hxe, hlast, hinit⟩ := hshape x hx
    refine ⟨init, last, hxe, hlast, hinit, ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hfirst rfl
    · exact hheads x hx
  | string k =>
    cases k <;> exact ⟨_, rfl⟩
  | utcTime => exact ⟨_, rfl⟩
  | generalizedTime => exact ⟨_, rfl⟩

end Asn1Spec
