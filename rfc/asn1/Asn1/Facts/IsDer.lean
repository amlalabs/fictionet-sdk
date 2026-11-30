import Asn1.Facts.Basic
import Asn1.Spec.Ber

section

set_option autoImplicit false

/-!
# DER trees read without a schema

Introduction and elimination facts for `Node.IsDer`: a tree is DER when its
lengths are expressible, no tag is UNIVERSAL 0, and every universal value in
it has the DER contents of its type (`UniversalNode .der`). The facts for
single universal types state which contents `UniversalNode` accepts for
them.
-/

namespace Asn1Spec

theorem Node.wfList_iff : ∀ ns : List Node, Node.wfList ns ↔ ∀ x ∈ ns, x.wf
  | [] => by simp [Node.wfList]
  | n :: ns => by simp [Node.wfList, Node.wfList_iff ns]

theorem Node.intrinsicList_iff (r : Rules) (reg : Charsets.Iso2022.Register) :
    ∀ ns : List Node, Node.intrinsicList r reg ns ↔ ∀ x ∈ ns, x.intrinsic r reg
  | [] => by simp [Node.intrinsicList]
  | n :: ns => by simp [Node.intrinsicList, Node.intrinsicList_iff r reg ns]

theorem Node.IsDer.prim {reg : Charsets.Iso2022.Register} {t : Tag} {c : Bytes}
    (hl : LengthEncodable c.length) (ht : t ≠ Tag.univ 0)
    (hu : UniversalNode .der reg (.prim t c)) : (Node.prim t c).IsDer reg :=
  ⟨⟨ht, .prim hl, rfl⟩, hu, trivial⟩

theorem Node.IsDer.cons {reg : Charsets.Iso2022.Register} {t : Tag} {cs : List Node}
    (hl : LengthEncodable (Node.encodeAll cs).length) (ht : t ≠ Tag.univ 0)
    (hu : UniversalNode .der reg (.cons t cs)) (hcs : ∀ x ∈ cs, x.IsDer reg) :
    (Node.cons t cs).IsDer reg := by
  refine ⟨⟨⟨ht, (Node.wfList_iff cs).mpr fun x hx => (hcs x hx).1.1⟩,
    .cons hl fun x hx => (hcs x hx).1.2.1, rfl⟩, hu, ?_⟩
  exact (Node.intrinsicList_iff .der reg cs).mpr fun x hx => (hcs x hx).2

theorem Node.IsDer.children {reg : Charsets.Iso2022.Register} {t : Tag} {cs : List Node}
    (h : (Node.cons t cs).IsDer reg) : ∀ x ∈ cs, x.IsDer reg := by
  obtain ⟨⟨hw, hl, -⟩, -, hi⟩ := h
  intro x hx
  refine ⟨⟨(Node.wfList_iff cs).mp hw.2 x hx, ?_, rfl⟩, (Node.intrinsicList_iff .der reg cs).mp hi x hx⟩
  cases hl with
  | cons _ h => exact h x hx

theorem Node.IsDer.universal {reg : Charsets.Iso2022.Register} {t : Node} (h : t.IsDer reg) :
    UniversalNode .der reg t := by
  obtain ⟨-, h⟩ := h
  unfold Node.intrinsic at h
  exact h.1

theorem Node.IsDer.lengthsOk {reg : Charsets.Iso2022.Register} {t : Node} (h : t.IsDer reg) :
    LengthsOk t :=
  h.1.2.1

/-- A tag of another class than universal carries no contents rule. -/
theorem universalNode_of_cls {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node}
    (h : t.cls ≠ .universal) : UniversalNode r reg t := by
  simp [UniversalNode, h]

theorem ctx_ne_univ0 (n : Nat) : Tag.ctx n ≠ Tag.univ 0 := by
  simp [Tag.ctx, Tag.univ]

theorem univ_ne_univ0 {n : Nat} (h : n ≠ 0) : Tag.univ n ≠ Tag.univ 0 := by
  simp [Tag.univ, h]

theorem universalNode_ctxPrim {r : Rules} {reg : Charsets.Iso2022.Register} (n : Nat) (c : Bytes) :
    UniversalNode r reg (.prim (Tag.ctx n) c) :=
  universalNode_of_cls (by simp [Node.cls, Node.tag, Tag.ctx])

theorem universalNode_ctxCons {r : Rules} {reg : Charsets.Iso2022.Register} (n : Nat) (cs : List Node) :
    UniversalNode r reg (.cons (Tag.ctx n) cs) :=
  universalNode_of_cls (by simp [Node.cls, Node.tag, Tag.ctx])

theorem universalNode_sequence {r : Rules} {reg : Charsets.Iso2022.Register} (cs : List Node) :
    UniversalNode r reg (.cons (Tag.univ 16) cs) := by
  simp [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]

theorem universalNode_set {r : Rules} {reg : Charsets.Iso2022.Register} {cs : List Node}
    (h : UntypedSetOrder r cs) : UniversalNode r reg (.cons (Tag.univ 17) cs) := by
  simp [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ, h]

theorem universalNode_boolean {reg : Charsets.Iso2022.Register} (b : Bool) :
    UniversalNode .der reg (.prim (Tag.univ 1) [if b then 0xFF else 0x00]) := by
  simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]
  exact ⟨_, rfl, fun _ => by cases b <;> simp⟩

theorem universalNode_integer {r : Rules} {reg : Charsets.Iso2022.Register} {c : Bytes}
    (h : IntegerContentOk c) : UniversalNode r reg (.prim (Tag.univ 2) c) := by
  simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]
  exact ⟨c, rfl, h⟩

theorem universalNode_enumerated {r : Rules} {reg : Charsets.Iso2022.Register} {c : Bytes}
    (h : IntegerContentOk c) : UniversalNode r reg (.prim (Tag.univ 10) c) := by
  simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]
  exact ⟨c, rfl, h⟩

theorem universalNode_bitString {reg : Charsets.Iso2022.Register} {c : Bytes} {bits : List Bool}
    (h : BitStringContent false c bits) : UniversalNode .der reg (.prim (Tag.univ 3) c) := by
  simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]
  exact ⟨bits, .prim h⟩

theorem universalNode_octetString {reg : Charsets.Iso2022.Register} (c : Bytes) :
    UniversalNode .der reg (.prim (Tag.univ 4) c) := by
  simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]
  exact ⟨c, .prim⟩

theorem universalNode_null {r : Rules} {reg : Charsets.Iso2022.Register} :
    UniversalNode r reg (.prim (Tag.univ 5) []) := by
  simp [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ, NullNode]

theorem universalNode_oid {r : Rules} {reg : Charsets.Iso2022.Register} {c : Bytes} {o : Oid}
    (h : OidNode (.prim (Tag.univ 6) c) o) : UniversalNode r reg (.prim (Tag.univ 6) c) := by
  simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]
  exact ⟨o, h⟩

theorem universalNode_utcTime {reg : Charsets.Iso2022.Register} {c : Bytes} {t : UtcTime}
    (h : UtcTimeContent c t) : UniversalNode .der reg (.prim (Tag.univ 23) c) := by
  simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]
  exact ⟨c, .prim, t, h⟩

theorem universalNode_genTime {reg : Charsets.Iso2022.Register} {c : Bytes} {t : GenTime}
    (h : GenTimeContent c t) : UniversalNode .der reg (.prim (Tag.univ 24) c) := by
  simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]
  exact ⟨c, .prim, t, h⟩

/-- The restricted strings coded as numbers (all but TeletexString). -/
theorem universalNode_string {reg : Charsets.Iso2022.Register} {k : StringKind} {c : Bytes}
    {chars : List Nat} (h : StringContent k c chars) :
    UniversalNode .der reg (.prim (Tag.univ k.tagNumber) c) := by
  cases k with
  | teletex => exact absurd h (by simp [StringContent])
  | _ =>
    simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ, StringKind.tagNumber]
    exact ⟨c, .prim, chars, h⟩

theorem universalNode_teletex {reg : Charsets.Iso2022.Register} {c : Bytes}
    {chars : List Charsets.Iso2022.Elem} (h : TeletexContent c chars) :
    UniversalNode .der reg (.prim (Tag.univ 20) c) := by
  simp only [UniversalNode, Node.cls, Node.num, Node.tag, Tag.univ]
  refine ⟨c, .prim, ?_⟩
  simp only [CharacterContent, RegisterString]
  exact ⟨chars, h⟩

/-! ## The contents `Oid.content` writes -/

theorem mark_shape : ∀ ds : List Nat, ds ≠ [] → (∀ d ∈ ds, d < 128) →
    ∃ init last, markContinuation ds = init ++ [last] ∧ last.toNat < 128 ∧
      ∀ x ∈ init, x.toNat ≥ 128
  | [], h, _ => absurd rfl h
  | [d], _, hlt => by
    have hd := hlt d (by simp)
    refine ⟨[], UInt8.ofNat d, rfl, ?_, by simp⟩
    rw [uint8_ofNat_toNat_of_lt d (by omega)]
    exact hd
  | d :: e :: ds, _, hlt => by
    obtain ⟨init, last, h, hl, hi⟩ :=
      mark_shape (e :: ds) (by simp) (fun x hx => hlt x (List.mem_cons_of_mem d hx))
    refine ⟨UInt8.ofNat (d + 128) :: init, last, by rw [markContinuation_cons_cons, h]; rfl, hl, ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := hlt d (by simp)
      rw [uint8_ofNat_toNat_of_lt _ (by omega)]
      omega
    · exact hi x hx

theorem mark_value : ∀ (ds : List Nat) (acc : Nat), (∀ d ∈ ds, d < 128) →
    (markContinuation ds).foldl (fun a b => a * 128 + b.toNat % 128) acc =
      ds.foldl (fun a d => a * 128 + d) acc
  | [], _, _ => rfl
  | [d], acc, hlt => by
    have hd := hlt d (by simp)
    simp only [markContinuation, List.foldl_cons, List.foldl_nil]
    rw [uint8_ofNat_toNat_of_lt d (by omega), Nat.mod_eq_of_lt hd]
  | d :: e :: ds, acc, hlt => by
    have hd := hlt d (by simp)
    rw [markContinuation_cons_cons]
    simp only [List.foldl_cons]
    rw [uint8_ofNat_toNat_of_lt _ (by omega), show (d + 128) % 128 = d by omega]
    exact mark_value (e :: ds) _ (fun x hx => hlt x (List.mem_cons_of_mem d hx))

theorem base128_zero : base128 0 = [0] := by
  rw [base128]; simp

theorem mark_base128_head (n : Nat) :
    ∀ h, (markContinuation (base128 n)).head? = some h → h.toNat ≠ 0x80 := by
  intro h hh
  have hlt := base128_lt n
  cases hb : base128 n with
  | nil => exact absurd hb (base128_ne_nil n)
  | cons d rest =>
    rw [hb] at hh hlt
    cases rest with
    | nil =>
      simp only [markContinuation, List.head?_cons, Option.some.injEq] at hh
      subst hh
      have := hlt d (by simp)
      rw [uint8_ofNat_toNat_of_lt d (by omega)]
      omega
    | cons e es =>
      rw [markContinuation_cons_cons] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hd := hlt d (by simp)
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [base128_zero] at hb
          simp at hb
        · exact hpos
      have := base128_head n hn d (by simp [hb])
      rw [uint8_ofNat_toNat_of_lt _ (by omega)]
      omega

/-- The octets of one subidentifier (X.690 8.19.2) form a group and give it
back. -/
theorem subidGroup_base128 (n : Nat) :
    SubidGroup (markContinuation (base128 n)) ∧ base128Value (markContinuation (base128 n)) = n := by
  obtain ⟨init, last, h, hl, hi⟩ := mark_shape (base128 n) (base128_ne_nil n) (base128_lt n)
  refine ⟨⟨init, last, h, hl, hi, mark_base128_head n⟩, ?_⟩
  unfold base128Value
  rw [mark_value _ 0 (base128_lt n)]
  exact digitsValue_base128 n

/-- The contents `Oid.content` writes for a valid identifier are its
contents (X.690 8.19). -/
theorem Oid.content_ok {o : Oid} (h : o.valid) : OidContent o.content o.arcs := by
  obtain ⟨arcs⟩ := o
  match arcs, h with
  | x :: y :: rest, h =>
    simp only [Oid.valid] at h
    refine ⟨markContinuation (base128 (40 * x + y)), rest.map fun a => markContinuation (base128 a),
      ?_, ?_, ?_⟩
    · simp [Oid.content, List.flatMap_def]
    · intro g hg
      simp only [List.mem_cons, List.mem_map] at hg
      rcases hg with rfl | ⟨a, -, rfl⟩
      · exact (subidGroup_base128 _).1
      · exact (subidGroup_base128 _).1
    · rw [(subidGroup_base128 _).2, List.map_map]
      have hrest : rest.map (base128Value ∘ fun a => markContinuation (base128 a)) = rest := by
        conv => rhs; rw [← List.map_id rest]
        apply List.map_congr_left
        intro a _
        exact (subidGroup_base128 a).2
      rw [hrest]
      have hf : firstArcs (40 * x + y) = [x, y] := by
        obtain ⟨h1, h2⟩ := h
        unfold firstArcs
        have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases hx with rfl | rfl | rfl
        · have := h2 (by decide)
          rw [ite_eq_left (by omega)]
          simp
        · have := h2 (by decide)
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [List.cons.injEq, and_true, true_and]
          omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [List.cons.injEq, and_true, true_and]
          omega
      rw [hf]
      rfl

theorem oidNode_content {o : Oid} (h : o.valid) : OidNode (.prim (Tag.univ 6) o.content) o :=
  ⟨h, o.content, rfl, Oid.content_ok h⟩

end Asn1Spec

end
