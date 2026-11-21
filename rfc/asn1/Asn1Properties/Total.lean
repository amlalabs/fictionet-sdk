import Asn1Properties.Basic

set_option autoImplicit false

/-!
# Every input either decodes or breaks a named rule

`decodesPrefix_or_fails`: for every well-formed schema and every input, the
input starts with a DER encoding of a value of the schema, or `Fails` names a
rule it breaks. `valid_or_messageFails` is the same for whole messages. This
is what makes `DecoderCorrect` satisfiable: the rejection relation of the
spec covers every input the acceptance relation leaves out.
-/

namespace Asn1Spec

open Classical

/-! ## Open types of unknown type (X.690 8.15) -/

/-- An unknown extension envelope with its lengths in range. -/
def OpenOk (n : Node) : Prop := OpenValid n ∧ LengthsOk n

/-- One open encoding at the start of `b` reads, or `OpenFails` names its error. -/
def OpenOneAt (b : Bytes) : Prop :=
  (∃ h c r n, readTlv b = .ok (h, c, r) ∧ OpenOk n ∧ n.tag = h.tag ∧ n.isCons = h.constructed ∧
    n.contents = c) ∨ ∃ e, OpenFails b e

/-- A run of open encodings reads, or `OpenListFails` names its error. -/
def OpenListAt (c : Bytes) : Prop :=
  (∃ ns, OpenListDecodes c ns ∧ (∀ x, x ∈ ns → OpenOk x) ∧ Node.encodeAll ns = c) ∨
    ∃ e, OpenListFails c e

/-- X.680 8.4 Table 1: every universal tag number is reserved, left out of
this spec, a primitive type in scope, SEQUENCE or SET. -/
theorem universal_cases (m : Nat) :
    ReservedUniversal m ∨ m ∈ leftOutUniversal ∨ (PrimKind.ofUniversal m).isSome ∨ m = 16 ∨ m = 17 := by
  by_cases h : m ≥ 37
  · exact Or.inl (Or.inr (Or.inr h))
  have key : ∀ m, m < 37 → (m = 0 ∨ m = 15 ∨ m ≥ 37) ∨ m ∈ leftOutUniversal ∨
      (PrimKind.ofUniversal m).isSome = true ∨ m = 16 ∨ m = 17 := by decide
  simpa [ReservedUniversal] using key m (by omega)

theorem tag_eq_univ {t : Tag} (h : t.cls = .universal) : t = Tag.univ t.number := by
  cases t with
  | mk cls num => simp only at h; subst h; rfl

theorem openList_of_one (N : Nat) (h1 : ∀ b : Bytes, b.length ≤ N → OpenOneAt b) :
    ∀ c : Bytes, c.length ≤ N → OpenListAt c := by
  have key : ∀ m, ∀ c : Bytes, c.length = m → m ≤ N → OpenListAt c := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro c hc hm
      cases c with
      | nil => exact Or.inl ⟨[], OpenListDecodes.nil, by simp, Node.encodeAll_nil⟩
      | cons x xs =>
        rcases h1 (x :: xs) (by omega) with ⟨h, c', r, n, hr, hok, ht, hf, hcn⟩ | ⟨e, he⟩
        · have hb := node_of_header hr n ht hf hcn
          have hlt := readTlv_shorter hr
          rcases ih r.length (by omega) r rfl (by omega) with ⟨ns, hd, hns, henc⟩ | ⟨e, he⟩
          · refine Or.inl ⟨n :: ns, OpenListDecodes.cons ⟨hok.1, hok.2, hb⟩ hd, ?_, ?_⟩
            · intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact hok
              · exact hns y hy
            · rw [Node.encodeAll_cons, henc, hb]
          · exact Or.inr ⟨e, OpenListFails.next ⟨hok.1, hok.2, hb⟩ he⟩
        · exact Or.inr ⟨e, OpenListFails.here (by simp) he⟩
  exact fun c hc => key c.length c rfl hc

theorem openOne_of_list (N : Nat) (hl : ∀ c : Bytes, c.length < N → OpenListAt c) :
    ∀ b : Bytes, b.length ≤ N → OpenOneAt b := by
  intro b hb
  rcases hr : readTlv b with e | ⟨h, c, r⟩
  · exact Or.inr ⟨e, OpenFails.header hr⟩
  have hlt := readTlv_shorter hr
  obtain ⟨_, hcl, henc⟩ := readTlv_sound b h c r hr
  have hcE : LengthEncodable c.length := by rw [hcl]; exact henc
  have fail : ∀ e, OpenContentFails h c e → OpenOneAt b :=
    fun e he => Or.inr ⟨e, OpenFails.content hr he⟩
  have done : ∀ n, OpenValid n → LengthsOk n → n.tag = h.tag → n.isCons = h.constructed →
      n.contents = c → OpenOneAt b :=
    fun n h1 h2 h3 h4 h5 => Or.inl ⟨h, c, r, n, hr, ⟨h1, h2⟩, h3, h4, h5⟩
  -- the constructed case reads the inner encodings
  have inner : h.constructed = true → (∀ ns, OpenListDecodes c ns → (∀ x, x ∈ ns → OpenOk x) →
      Node.encodeAll ns = c → OpenOneAt b) → OpenOneAt b := by
    intro hcons k
    rcases hl c (by omega) with ⟨ns, hd, hns, henc⟩ | ⟨e, he⟩
    · exact k ns hd hns henc
    · exact fail e (OpenContentFails.children hcons he)
  have consLengths : ∀ ns : List Node, (∀ x, x ∈ ns → OpenOk x) → Node.encodeAll ns = c →
      ∀ t, LengthsOk (.cons t ns) := by
    intro ns hns henc t
    exact LengthsOk.cons (by rw [henc]; exact hcE) (fun x hx => (hns x hx).2)
  by_cases hu : h.tag.cls = .universal
  · have htag := tag_eq_univ hu
    rcases universal_cases h.tag.number with hres | hleft | hprim | h16 | h17
    · exact fail _ (OpenContentFails.reserved hu hres)
    · exact fail _ (OpenContentFails.leftOut hu hleft)
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hprim
      cases hcons : h.constructed
      · by_cases hv : ∃ v, PrimDecodes k c v
        · obtain ⟨v, hv⟩ := hv
          exact done (.prim (Tag.univ h.tag.number) c) (OpenValid.univPrim hk hv)
            (LengthsOk.prim hcE) htag.symm (by simp [Node.isCons, hcons]) rfl
        · obtain ⟨e, he⟩ := primError_total k c hv
          exact fail e (OpenContentFails.univContent hu hcons hk hv he)
      · exact fail _ (OpenContentFails.univConstructed hu hcons hprim)
    · cases hcons : h.constructed
      · exact fail _ (OpenContentFails.univPrimitive hu hcons (Or.inl h16))
      · refine inner hcons fun ns hd hns henc => ?_
        refine done (.cons (Tag.univ 16) ns) (OpenValid.sequence fun x hx => (hns x hx).1)
          (consLengths ns hns henc _) ?_ (by simp [Node.isCons, hcons]) henc
        rw [htag, h16]; rfl
    · cases hcons : h.constructed
      · exact fail _ (OpenContentFails.univPrimitive hu hcons (Or.inr h17))
      · refine inner hcons fun ns hd hns henc => ?_
        have h17' : h.tag = Tag.univ 17 := by rw [htag, h17]
        by_cases hord : SetOrderAnyType ns
        · exact done (.cons (Tag.univ 17) ns) (OpenValid.set (fun x hx => (hns x hx).1) hord)
            (consLengths ns hns henc _) h17'.symm (by simp [Node.isCons, hcons]) henc
        · exact fail _ (OpenContentFails.setOrder h17' hcons hd hord)
  · cases hcons : h.constructed
    · exact done (.prim h.tag c) (OpenValid.otherPrim hu) (LengthsOk.prim hcE) rfl
        (by simp [Node.isCons, hcons]) rfl
    · refine inner hcons fun ns _ hns henc => ?_
      exact done (.cons h.tag ns) (OpenValid.otherCons hu fun x hx => (hns x hx).1)
        (consLengths ns hns henc _) rfl (by simp [Node.isCons, hcons]) henc

theorem open_total : ∀ N, (∀ b : Bytes, b.length ≤ N → OpenOneAt b) ∧
    (∀ c : Bytes, c.length ≤ N → OpenListAt c)
  | 0 => by
    have h1 := openOne_of_list 0 (fun c hc => absurd hc (Nat.not_lt_zero _))
    exact ⟨h1, openList_of_one 0 h1⟩
  | N + 1 => by
    have ih := open_total N
    have h1 := openOne_of_list (N + 1) (fun c hc => ih.2 c (by omega))
    exact ⟨h1, openList_of_one (N + 1) h1⟩

/-! ## Schemas -/

/-- The contents `c` under header `h` are the contents of an encoding of `v`. -/
structure ContentOk (s : Schema) (h : Header) (c : Bytes) (v : Value) (n : Node) : Prop where
  enc : Enc s v n
  lengths : LengthsOk n
  tag : n.tag = h.tag
  form : n.isCons = h.constructed
  contents : n.contents = c

/-- One encoding of schema `s` at the start of `b` reads, or `Fails` names its
error. -/
def TotalAt (s : Schema) (b : Bytes) : Prop :=
  (∃ h c r v n, readTlv b = .ok (h, c, r) ∧ ContentOk s h c v n) ∨ ∃ e, Fails s b e

def TotalUpTo (N : Nat) : Prop :=
  ∀ s, WellFormed s → ∀ b : Bytes, b.length ≤ N → TotalAt s b

def ContentAt (s : Schema) (h : Header) (c : Bytes) : Prop :=
  (∃ v n, ContentOk s h c v n) ∨ ∃ e, ContentFails s h c e

def ContentUpTo (N : Nat) : Prop :=
  ∀ s, WellFormed s → ∀ (h : Header) (c : Bytes), c.length ≤ N → HasTag s h.tag →
    LengthEncodable c.length → ContentAt s h c

theorem ContentOk.decodesPrefix {s : Schema} {b : Bytes} {h : Header} {c r : Bytes} {v : Value}
    {n : Node} (hr : readTlv b = .ok (h, c, r)) (hc : ContentOk s h c v n) :
    DecodesPrefix s b v r :=
  ⟨n, hc.enc, hc.lengths, node_of_header hr n hc.tag hc.form hc.contents⟩

theorem ContentOk.encode {s : Schema} {b : Bytes} {h : Header} {c r : Bytes} {v : Value}
    {n : Node} (hr : readTlv b = .ok (h, c, r)) (hc : ContentOk s h c v n) : b = n.encode ++ r :=
  node_of_header hr n hc.tag hc.form hc.contents

theorem readTlv_inj {b : Bytes} {h h' : Header} {c c' r r' : Bytes}
    (h1 : readTlv b = .ok (h, c, r)) (h2 : readTlv b = .ok (h', c', r')) :
    h = h' ∧ c = c' ∧ r = r' := by
  rw [h1] at h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  exact ⟨h2.1, h2.2.1, h2.2.2⟩

/-! ### Primitive types -/

theorem content_prim {s : Schema} {k : PrimKind} (hk : s.primKind = some k) (hok : s.PrimTypeOk)
    (h : Header) (c : Bytes) (ht : HasTag s h.tag) (hcE : LengthEncodable c.length) :
    ContentAt s h c := by
  have htag := hasTag_prim hk ht
  cases hcons : h.constructed
  · by_cases hv : ∃ v, PrimDecodes k c v
    · obtain ⟨v, hv⟩ := hv
      have mk : ∀ w, Enc s w (.prim (Tag.univ k.tagNumber) c) → ContentAt s h c := fun w hw =>
        Or.inl ⟨w, _, ⟨hw, LengthsOk.prim hcE, htag.symm, by simp [Node.isCons, hcons], rfl⟩⟩
      by_cases hnb : s.IsNamedBits
      · -- a BIT STRING with named bits (X.690 11.2.2)
        obtain ⟨sz, rfl⟩ : ∃ sz, s = .bitString true sz := by
          cases s with
          | bitString nb sz => cases nb <;> simp_all [Schema.IsNamedBits]
          | _ => simp [Schema.IsNamedBits] at hnb
        simp only [Schema.primKind, Option.some.injEq] at hk
        subst hk
        obtain ⟨bits, hbits, rfl⟩ := hv
        by_cases hsz : ∃ j, sz.Contains (bits.length + j)
        · obtain ⟨j, hj⟩ := hsz
          exact mk _ (Enc.namedBits hbits hj)
        · exact Or.inr ⟨_, ContentFails.primSizeNamed hcons hbits hsz⟩
      · by_cases hsize : s.SizeOk v
        · by_cases hval : s.ValueOk v
          · exact mk v (Enc.prim hk hnb hv hsize hval)
          · -- only ENUMERATED restricts values
            cases s <;> simp [Schema.ValueOk] at hval
            simp [Schema.primKind] at hk
            subst hk
            obtain ⟨hic, rfl⟩ := hv
            exact Or.inr ⟨_, ContentFails.enumeratedValue hcons ⟨hic, rfl⟩ hval⟩
        · exact Or.inr ⟨_, ContentFails.primSize hk hnb hcons hv hsize⟩
    · obtain ⟨e, he⟩ := primError_total k c hv
      exact Or.inr ⟨e, ContentFails.primContent hk hcons hv he⟩
  · exact Or.inr ⟨_, ContentFails.primForm hk hcons⟩

/-! ### SEQUENCE components -/

theorem notEncodedAt_succ (f : Schema × Presence) (fs : List (Schema × Presence)) (v : Option Value)
    (vs : List (Option Value)) (j : Nat) :
    NotEncodedAt (f :: fs) (v :: vs) (j + 1) ↔ NotEncodedAt fs vs j := by
  simp [NotEncodedAt]

theorem absentFrom_succ (f : Schema × Presence) (fs : List (Schema × Presence)) (v : Option Value)
    (vs : List (Option Value)) (i : Nat) :
    AbsentFrom (f :: fs) (v :: vs) (i + 1) ↔ AbsentFrom fs vs i := by
  constructor
  · intro h j hj
    exact (notEncodedAt_succ f fs v vs j).mp (h (j + 1) (by omega))
  · intro h j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact (notEncodedAt_succ f fs v vs j').mpr (h j' (by omega))

theorem absentFrom_zero_tail {f : Schema × Presence} {fs : List (Schema × Presence)} {v : Option Value}
    {vs : List (Option Value)} (h : AbsentFrom (f :: fs) (v :: vs) 0) : AbsentFrom fs vs 0 :=
  (absentFrom_succ f fs v vs 0).mp (fun j _ => h j (Nat.zero_le _))

/-- A present component is encoded (X.690 11.5 omits only a default value). -/
theorem notEncodedAt_present {s : Schema} {p : Presence} {fs : List (Schema × Presence)} {v : Value}
    {vs : List (Option Value)} (hnd : ∀ d, p = .default d → ¬ SameValue s v d) :
    ¬ NotEncodedAt ((s, p) :: fs) (some v :: vs) 0 := by
  intro h
  simp only [NotEncodedAt, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, false_or,
    Prod.mk.injEq] at h
  obtain ⟨s', d, v', ⟨rfl, rfl⟩, rfl, hs⟩ := h
  exact hnd d rfl hs

theorem encFields_absent_nil : ∀ {fs : List (Schema × Presence)} {vs : List (Option Value)}
    {ns : List Node}, EncFields fs vs ns → AbsentFrom fs vs 0 → ns = []
  | _, _, _, .nil, _ => rfl
  | _, _, _, .present _ hnd _, ha => absurd (ha 0 (Nat.le_refl _)) (notEncodedAt_present hnd)
  | _, _, _, .absent h, ha => encFields_absent_nil h (absentFrom_zero_tail ha)
  | _, _, _, .defaultOmitted _ _ h, ha => encFields_absent_nil h (absentFrom_zero_tail ha)

/-- What a SEQUENCE's components and extension additions read to. -/
def FieldsOk (fs : List (Schema × Presence)) (ext : Bool) (c : Bytes) : Prop :=
  ∃ vs ns xs, EncFields fs vs ns ∧ (ext = false → xs = []) ∧ (∀ x, x ∈ xs → OpenValid x) ∧
    (∀ x rest, xs = x :: rest → ∀ i f, fs[i]? = some f → AbsentFrom fs vs i → ¬ HasTag f.1 x.tag) ∧
    (∀ x, x ∈ ns ++ xs → LengthsOk x) ∧ Node.encodeAll (ns ++ xs) = c

theorem fields_total (N : Nat) (T : TotalUpTo N) (ext : Bool) :
    ∀ (fs : List (Schema × Presence)), (∀ f, f ∈ fs → WellFormed f.1) →
    (∀ s d, (s, Presence.default d) ∈ fs → ∃ n, Enc s d n ∧ LengthsOk n) →
    ∀ c : Bytes, c.length ≤ N → FieldsOk fs ext c ∨ ∃ e, FieldsFail fs ext c e := by
  intro fs
  induction fs with
  | nil =>
    intro _ _ c hc
    cases c with
    | nil =>
      exact Or.inl ⟨[], [], [], EncFields.nil, fun _ => rfl, by simp, by simp, by simp,
        Node.encodeAll_nil⟩
    | cons x xs =>
      cases ext with
      | false => exact Or.inr ⟨_, FieldsFail.trailing (by simp)⟩
      | true =>
        rcases (open_total N).2 (x :: xs) hc with ⟨ns, _, hns, henc⟩ | ⟨e, he⟩
        · refine Or.inl ⟨[], [], ns, EncFields.nil, by simp, fun y hy => (hns y hy).1, ?_,
            fun y hy => (hns y (by simpa using hy)).2, by simpa using henc⟩
          intro _ _ _ i f hf
          simp at hf
        · exact Or.inr ⟨e, FieldsFail.extension he⟩
  | cons f fs ih =>
    obtain ⟨s, p⟩ := f
    intro hwf hdef c hc
    have hwf' : ∀ g, g ∈ fs → WellFormed g.1 := fun g hg => hwf g (by simp [hg])
    have hdef' : ∀ s d, (s, Presence.default d) ∈ fs → ∃ n, Enc s d n ∧ LengthsOk n :=
      fun s d h => hdef s d (by simp [h])
    have hs : WellFormed s := hwf (s, p) (by simp)
    -- the component is left out of the encoding: none for OPTIONAL, the
    -- default for DEFAULT (X.690 8.9.3, 11.5)
    have leftOut : p ≠ .required →
        ∃ v0, ∀ vs ns, EncFields fs vs ns → EncFields ((s, p) :: fs) (v0 :: vs) ns := by
      intro hp
      cases p with
      | required => exact absurd rfl hp
      | optional => exact ⟨none, fun vs ns h => EncFields.absent h⟩
      | default d =>
        obtain ⟨n0, hn0, _⟩ := hdef s d (by simp)
        exact ⟨some d, fun vs ns h => EncFields.defaultOmitted SameValue.refl hn0 h⟩
    have hpr : p ≠ .required → ∀ q, p = q → q ≠ .required := fun hreq q hq => hq ▸ hreq
    cases c with
    | nil =>
      by_cases hreq : p = .required
      · subst hreq; exact Or.inr ⟨_, FieldsFail.missingAtEnd⟩
      rcases ih hwf' hdef' [] hc with ⟨vs, ns, xs, hf, hx, hov, hcond, hlen, henc⟩ | ⟨e, he⟩
      · have hnil := Node.encodeAll_eq_nil _ henc
        have hns : ns = [] := (List.append_eq_nil_iff.mp hnil).1
        have hxs : xs = [] := (List.append_eq_nil_iff.mp hnil).2
        subst hns hxs
        obtain ⟨v0, henc0⟩ := leftOut hreq
        refine Or.inl ⟨v0 :: vs, [], [], henc0 vs [] hf, fun _ => rfl, by simp, ?_, by simp,
          Node.encodeAll_nil⟩
        intro _ _ h; simp at h
      · exact Or.inr ⟨e, FieldsFail.absentAtEnd (hpr hreq) he⟩
    | cons b0 bs =>
      rcases hr : readTlv (b0 :: bs) with e | ⟨h, c', r⟩
      · exact Or.inr ⟨e, FieldsFail.childHeader (by simp) hr⟩
      have hlt := readTlv_shorter hr
      by_cases ht : HasTag s h.tag
      · rcases T s hs (b0 :: bs) hc with ⟨h1, c1, r1, v, n, hr1, hok⟩ | ⟨e, he⟩
        · obtain ⟨rfl, rfl, rfl⟩ := readTlv_inj hr hr1
          have hpre := hok.decodesPrefix hr
          have hb := hok.encode hr
          by_cases hdflt : ∃ d, p = .default d ∧ SameValue s v d
          · obtain ⟨d, rfl, hsv⟩ := hdflt
            exact Or.inr ⟨_, FieldsFail.childDefault hr ht hpre hsv⟩
          have hnd : ∀ d, p = .default d → ¬ SameValue s v d := fun d hp hsv => hdflt ⟨d, hp, hsv⟩
          rcases ih hwf' hdef' r (by omega) with ⟨vs, ns, xs, hf, hx, hov, hcond, hlen, henc⟩ |
            ⟨e, he⟩
          · refine Or.inl ⟨some v :: vs, n :: ns, xs, EncFields.present hok.enc hnd hf, hx, hov, ?_,
              ?_, ?_⟩
            · intro x rest hxs i g hg habs
              cases i with
              | zero => exact absurd (habs 0 (Nat.le_refl _)) (notEncodedAt_present hnd)
              | succ i =>
                exact hcond x rest hxs i g (by simpa using hg)
                  ((absentFrom_succ _ fs _ vs i).mp habs)
            · intro y hy
              simp only [List.cons_append, List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact hok.lengths
              · exact hlen y hy
            · rw [List.cons_append, Node.encodeAll_cons, henc, hb]
          · exact Or.inr ⟨e, FieldsFail.next hr ht hpre hnd he⟩
        · exact Or.inr ⟨e, FieldsFail.childFails hr ht he⟩
      · by_cases hreq : p = .required
        · subst hreq; exact Or.inr ⟨_, FieldsFail.missing hr ht (Or.inl rfl)⟩
        rcases ih hwf' hdef' (b0 :: bs) hc with ⟨vs, ns, xs, hf, hx, hov, hcond, hlen, henc⟩ |
          ⟨e, he⟩
        · obtain ⟨v0, henc0⟩ := leftOut hreq
          refine Or.inl ⟨v0 :: vs, ns, xs, henc0 vs ns hf, hx, hov, ?_, hlen, henc⟩
          intro x rest hxs i g hg habs
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
            subst hg
            -- every listed component is left out, so the first addition starts `c`
            have hns : ns = [] := encFields_absent_nil hf (absentFrom_zero_tail habs)
            subst hns
            subst hxs
            have hxl : LengthsOk x := hlen x (by simp)
            rw [List.nil_append, Node.encodeAll_cons] at henc
            have hrx := readTlv_node x hxl.encodable (Node.encodeAll rest)
            rw [henc] at hrx
            obtain ⟨hh, _, _⟩ := readTlv_inj hr hrx
            subst hh
            exact ht
          | succ i =>
            exact hcond x rest hxs i g (by simpa using hg) ((absentFrom_succ _ fs _ vs i).mp habs)
        · exact Or.inr ⟨e, FieldsFail.skip hr ht (hpr hreq) he⟩

end Asn1Spec
