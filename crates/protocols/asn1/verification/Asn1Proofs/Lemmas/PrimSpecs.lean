import Asn1.Facts.ProtoSpec
import Asn1.Witnesses.Properties
import Library
import Asn1Proofs.Effect.Prim
import Asn1Proofs.Lemmas.Header

/-!
# Spec-level equivalences for primitive ASN.1 contents

Pure specification equivalences between the octet-by-octet bad/end
predicates of `Asn1Prim` and `Asn1Spec.PrimDecodes`, used by
`Asn1Proofs.Lemmas.Prim`, `Asn1Proofs.Lemmas.Time`, and `Asn1Proofs.Top.Utf8`.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Asn1Prim

open Classical

/-- No octet of `c`, read after `p`, is refused by `bad`. -/
def AllGood (bad : List U8 → U8 → Prop) (p c : List U8) : Prop :=
  ∀ q b r, c = q ++ b :: r → ¬ bad (p ++ q) b

theorem allGood_nil (bad : List U8 → U8 → Prop) (p : List U8) : AllGood bad p [] := by
  intro q b r h
  cases q <;> simp at h

theorem allGood_cons (bad : List U8 → U8 → Prop) (p : List U8) (b : U8) (c : List U8) :
    AllGood bad p (b :: c) ↔ ¬ bad p b ∧ AllGood bad (p ++ [b]) c := by
  constructor
  · intro h
    refine ⟨fun hb => h [] b c rfl (by simpa using hb), ?_⟩
    intro q b' r hc hbad
    exact h (b :: q) b' r (by simp [hc]) (by simpa [List.append_assoc] using hbad)
  · rintro ⟨hb, hc⟩ q b' r heq hbad
    cases q with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hb (by simpa using hbad)
    | cons x q =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hc q b' r rfl (by simpa [List.append_assoc] using hbad)

/-- With a refusal `bad` that depends only on the octet, no octet is
refused exactly when every octet passes. -/
theorem allGood_pointwise (P : U8 → Prop) (p c : List U8) :
    AllGood (fun _ b => ¬ P b) p c ↔ ∀ b, b ∈ c → P b := by
  constructor
  · intro h b hb
    obtain ⟨q, r, hq⟩ := List.append_of_mem hb
    exact Classical.byContradiction (h q b r hq)
  · intro h q b r hc hb
    exact hb (h b (by simp [hc]))

theorem allGood_triv (bad : List U8 → U8 → Prop) (p c : List U8)
    (h : ∀ q b, ¬ bad (p ++ q) b) : AllGood bad p c :=
  fun q b _ _ => h q b

/-! ## Octets of the translation as octets of the spec -/

theorem u_eq (x : U8) (n : UInt8) : UInt8.ofNat x.val = n ↔ x.val = n.toNat := by
  constructor
  · intro h
    rw [← Asn1Header.u_toNat x]
    exact congrArg UInt8.toNat h
  · intro h
    rw [h]
    exact Asn1Spec.uint8_eq_ofNat n

theorem map_toNat (c : List U8) :
    (c.map fun b => UInt8.ofNat b.val).map UInt8.toNat = c.map (·.val) := by
  simp [List.map_map, Function.comp_def, Asn1Header.u_toNat]

theorem toNat_u (b : U8) : (UInt8.ofNat b.val).toNat = b.val := Asn1Header.u_toNat b

/-! ## BOOLEAN -/

/-- A BOOLEAN contents octet is refused when it is not the first, or is
neither 00 nor FF. -/
def boolBad (p : List U8) (b : U8) : Prop := p ≠ [] ∨ (b.val ≠ 0 ∧ b.val ≠ 255)

theorem boolean_spec (c : List U8) :
    (AllGood boolBad [] c ∧ c.length = 1) ↔
      ∃ v, Asn1Spec.PrimDecodes .boolean (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes]
  match c with
  | [] => simp
  | x :: y :: r => simp
  | [x] =>
    rw [allGood_cons]
    simp only [allGood_nil, and_true, boolBad, List.length_singleton, List.map_cons,
      List.map_nil, List.cons.injEq]
    constructor
    · intro h
      by_cases h0 : x.val = 0
      · refine ⟨.boolean false, Or.inl ⟨?_, rfl⟩⟩
        rw [u_eq]; simpa using h0
      · refine ⟨.boolean true, Or.inr ⟨?_, rfl⟩⟩
        rw [u_eq]; simp; omega
    · rintro ⟨v, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> rw [u_eq] at h <;> simp at h ⊢ <;> omega

/-! ## INTEGER and ENUMERATED -/

/-- The second contents octet of an INTEGER is refused when it and the first
are not in the fewest octets. -/
def intBad (p : List U8) (b : U8) : Prop :=
  ∃ a, p = [a] ∧ ((a.val = 0 ∧ b.val < 128) ∨ (a.val = 255 ∧ 128 ≤ b.val))

theorem integer_content_spec (c : List U8) :
    (AllGood intBad [] c ∧ c ≠ []) ↔
      Asn1Spec.IntegerContentOk (c.map fun b => UInt8.ofNat b.val) := by
  unfold Asn1Spec.IntegerContentOk
  match c with
  | [] => simp
  | [x] =>
    rw [allGood_cons]
    simp [allGood_nil, intBad]
  | x :: y :: r =>
    have hx := Asn1Header.u_toNat x
    have hy := Asn1Header.u_toNat y
    simp only [Asn1Header.u] at hx hy
    have hAG : AllGood intBad [] (x :: y :: r) ↔ ¬ intBad [x] y := by
      rw [allGood_cons, allGood_cons]
      have h0 : ¬ intBad [] x := by rintro ⟨a, ha, _⟩; simp at ha
      have htail : AllGood intBad ([] ++ [x] ++ [y]) r := by
        apply allGood_triv; rintro q b ⟨a, ha, _⟩; simp at ha
      simp only [List.nil_append] at htail ⊢
      exact ⟨fun h => h.2.1, fun h => ⟨h0, h, htail⟩⟩
    rw [hAG]
    constructor
    · rintro ⟨h, -⟩
      refine ⟨by simp, ?_⟩
      intro a b rest he
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      rw [hx, hy]
      have : ¬ ((x.val = 0 ∧ y.val < 128) ∨ (x.val = 255 ∧ 128 ≤ y.val)) :=
        fun hh => h ⟨x, rfl, hh⟩
      omega
    · rintro ⟨-, h⟩
      refine ⟨?_, by simp⟩
      rintro ⟨a, ha, hh⟩
      simp only [List.cons.injEq, and_true] at ha
      subst ha
      have := h _ _ _ rfl
      rw [hx, hy] at this
      omega

theorem integer_spec (c : List U8) :
    (AllGood intBad [] c ∧ c ≠ []) ↔
      ∃ v, Asn1Spec.PrimDecodes .integer (c.map fun b => UInt8.ofNat b.val) v := by
  rw [integer_content_spec]
  simp [Asn1Spec.PrimDecodes]

theorem enumerated_spec (c : List U8) :
    (AllGood intBad [] c ∧ c ≠ []) ↔
      ∃ v, Asn1Spec.PrimDecodes .enumerated (c.map fun b => UInt8.ofNat b.val) v := by
  rw [integer_content_spec]
  simp [Asn1Spec.PrimDecodes]

/-! ## OCTET STRING and NULL -/

theorem octets_spec (c : List U8) :
    (AllGood (fun _ _ => False) [] c ∧ True) ↔
      ∃ v, Asn1Spec.PrimDecodes .octetString (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, exists_eq, and_true, iff_true]
  exact allGood_triv _ _ _ (fun _ _ h => h)

theorem null_spec (c : List U8) :
    (AllGood (fun _ _ => True) [] c ∧ True) ↔
      ∃ v, Asn1Spec.PrimDecodes .null (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, and_true, exists_eq_right, List.map_eq_nil_iff]
  match c with
  | [] => exact ⟨fun _ => rfl, fun _ => allGood_nil _ _⟩
  | b :: c =>
    simp only [reduceCtorEq, iff_false]
    intro h
    exact h [] b c rfl trivial

/-! ## Text strings -/

theorem text_spec (P : Nat → Prop) (k : Asn1Spec.StringKind)
    (hk : ∀ (c : Asn1Spec.Bytes) chars, Asn1Spec.StringContent k c chars ↔
      chars = c.map UInt8.toNat ∧ ∀ ch, ch ∈ chars → P ch)
    (hk' : k ≠ .teletex) (c : List U8) :
    (AllGood (fun _ b => ¬ P b.val) [] c ∧ True) ↔
      ∃ v, Asn1Spec.PrimDecodes (.string k) (c.map fun b => UInt8.ofNat b.val) v := by
  have hpd : ∀ (c : Asn1Spec.Bytes) v, Asn1Spec.PrimDecodes (.string k) c v ↔
      ∃ chars, Asn1Spec.StringContent k c chars ∧ v = .string k chars := by
    intro c v
    cases k <;> first | exact absurd rfl hk' | rfl
  simp only [hpd, hk, and_true, allGood_pointwise]
  constructor
  · intro h
    refine ⟨_, _, ⟨rfl, ?_⟩, rfl⟩
    intro ch hch
    rw [map_toNat] at hch
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hch
    exact h b hb
  · rintro ⟨v, chars, ⟨rfl, h⟩, _⟩ b hb
    apply h
    rw [map_toNat]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩

/-! ## BIT STRING without named bits -/

/-- The initial octet of a BIT STRING is refused when it counts more than
seven unused bits. -/
def bitsBad (p : List U8) (b : U8) : Prop := p = [] ∧ 7 < b.val

/-- Named view of `List.map f l = a ++ b`. -/
structure MapAppend {α β : Type} (f : α → β) (l : List α) (a b : List β) where
  left : List α
  right : List α
  eq : l = left ++ right
  mapLeft : left.map f = a
  mapRight : right.map f = b

theorem map_append_parts {α β : Type} {f : α → β} {l : List α} {a b : List β}
    (h : l.map f = a ++ b) : Nonempty (MapAppend f l a b) := by
  cases List.map_eq_append_iff.mp h with
  | intro l1 h1 =>
    cases h1 with
    | intro l2 h2 =>
      exact ⟨{ left := l1, right := l2, eq := h2.1, mapLeft := h2.2.1, mapRight := h2.2.2 }⟩

/-- Named view of `List.map f l = x :: xs`. -/
structure MapCons {α β : Type} (f : α → β) (l : List α) (x : β) (xs : List β) where
  head : α
  tail : List α
  eq : l = head :: tail
  mapHead : f head = x
  mapTail : tail.map f = xs

theorem map_cons_parts {α β : Type} {f : α → β} {l : List α} {x : β} {xs : List β}
    (h : l.map f = x :: xs) : Nonempty (MapCons f l x xs) := by
  cases List.map_eq_cons_iff.mp h with
  | intro a ha =>
    cases ha with
    | intro t ht =>
      exact ⟨{ head := a, tail := t, eq := ht.1, mapHead := ht.2.1, mapTail := ht.2.2 }⟩

/-- What `finish` asks of BIT STRING contents: an initial octet, zero when
it is alone, and unused bits of the final octet that are zero. -/
structure BitsEndData (c : List U8) where
  u : U8
  rest : List U8
  eq : c = u :: rest
  emptyZero : rest = [] → u.val = 0
  padZero : ∀ l, rest.getLast? = some l → l.val % 2 ^ u.val = 0

def BitsEnd (c : List U8) : Prop := Nonempty (BitsEndData c)

theorem getLast_map_u (r : List U8) (l : UInt8)
    (h : (r.map fun b => UInt8.ofNat b.val).getLast? = some l) :
    ∃ y, r.getLast? = some y ∧ l = UInt8.ofNat y.val := by
  rw [List.getLast?_map] at h
  cases hr : r.getLast? with
  | none => rw [hr] at h; cases h
  | some y =>
    rw [hr] at h
    cases h
    exact ⟨y, rfl, rfl⟩

/-- Named unpack of `Asn1Spec.BitStringContent` (without named bits). -/
structure BitStringParts (c : Asn1Spec.Bytes) where
  unused : UInt8
  rest : Asn1Spec.Bytes
  eq : c = unused :: rest
  unusedLe : unused.toNat ≤ 7
  emptyZero : rest = [] → unused.toNat = 0
  padZero : ∀ last, rest.getLast? = some last → last.toNat % 2 ^ unused.toNat = 0

private theorem unpack_bitString {c : Asn1Spec.Bytes} {bits : List Bool}
    (h : Asn1Spec.BitStringContent false c bits) : Nonempty (BitStringParts c) := by
  unfold Asn1Spec.BitStringContent at h
  obtain ⟨u, rest, hc⟩ := h
  exact ⟨{
    unused := u
    rest := rest
    eq := by tauto
    unusedLe := by tauto
    emptyZero := by tauto
    padZero := by tauto
  }⟩

theorem bits_spec (c : List U8) :
    (AllGood bitsBad [] c ∧ BitsEnd c) ↔
      ∃ v, Asn1Spec.PrimDecodes (.bitString false) (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes]
  constructor
  · rintro ⟨hg, ⟨be⟩⟩
    rw [be.eq] at hg ⊢
    have hu : be.u.val ≤ 7 := by
      have := ((allGood_cons bitsBad [] be.u be.rest).1 hg).1
      simp only [bitsBad, true_and, not_lt] at this
      exact this
    have hp1 : (UInt8.ofNat be.u.val).toNat ≤ 7 := by rw [toNat_u]; exact hu
    have hp2 : be.rest.map (fun b => UInt8.ofNat b.val) = [] → (UInt8.ofNat be.u.val).toNat = 0 := by
      intro hr; rw [toNat_u]; exact be.emptyZero (List.map_eq_nil_iff.mp hr)
    have hp3 : ∀ last, (be.rest.map (fun b => UInt8.ofNat b.val)).getLast? = some last →
        last.toNat % 2 ^ (UInt8.ofNat be.u.val).toNat = 0 := by
      intro last hl
      obtain ⟨y, hy, rfl⟩ := getLast_map_u be.rest last hl
      rw [toNat_u, toNat_u]; exact be.padZero y hy
    have hbc : Asn1Spec.BitStringContent false ((be.u :: be.rest).map fun b => UInt8.ofNat b.val)
        (((be.rest.map fun b => UInt8.ofNat b.val).flatMap Asn1Spec.octetBits).take
          (8 * (be.rest.map fun b => UInt8.ofNat b.val).length - (UInt8.ofNat be.u.val).toNat)) := by
      unfold Asn1Spec.BitStringContent
      refine ⟨UInt8.ofNat be.u.val, be.rest.map (fun b => UInt8.ofNat b.val), ?_⟩
      simp only [List.map_cons, hp1, Bool.false_eq_true, false_implies, true_and, and_true]
      exact ⟨hp2, hp3⟩
    exact ⟨_, _, hbc, rfl⟩
  · rintro ⟨v, bits, hbc, _⟩
    obtain ⟨bp⟩ := unpack_bitString hbc
    obtain ⟨mc⟩ := map_cons_parts bp.eq
    have hu : mc.head.val ≤ 7 := by have := bp.unusedLe; rw [← mc.mapHead, toNat_u] at this; exact this
    refine ⟨?_, ?_⟩
    · rw [mc.eq, allGood_cons]
      refine ⟨?_, allGood_triv _ _ _ (fun q b h => by simp [bitsBad] at h)⟩
      simp only [bitsBad, true_and, not_lt]; exact hu
    · exact ⟨{
        u := mc.head
        rest := mc.tail
        eq := mc.eq
        emptyZero := fun hr => by
          have := bp.emptyZero (by rw [← mc.mapTail, hr]; rfl)
          rw [← mc.mapHead, toNat_u] at this; exact this
        padZero := fun l hl => by
          have := bp.padZero (UInt8.ofNat l.val) (by rw [← mc.mapTail, List.getLast?_map, hl]; rfl)
          rw [← mc.mapHead, toNat_u, toNat_u] at this; exact this
      }⟩

/-! ## OBJECT IDENTIFIER -/

/-- The octets read so far end inside a subidentifier: the last has bit 8 set. -/
def Cont (p : List U8) : Prop := ∃ x, p.getLast? = some x ∧ 128 ≤ x.val

/-- An OBJECT IDENTIFIER contents octet is refused when it is 80 hex and
starts a subidentifier. -/
def oidBad (p : List U8) (b : U8) : Prop := b.val = 128 ∧ ¬ Cont p

theorem cont_snoc (p : List U8) (b : U8) : Cont (p ++ [b]) ↔ 128 ≤ b.val := by
  simp [Cont]

theorem cont_nil : ¬ Cont [] := by simp [Cont]

/-- Reading OBJECT IDENTIFIER contents octet by octet: `cont` says whether
the octets so far end inside a subidentifier. A subidentifier never starts
with 80 hex, and the contents end outside one. -/
def Scan : Bool → List UInt8 → Prop
  | cont, [] => cont = false
  | cont, x :: xs => ¬ (x.toNat = 0x80 ∧ cont = false) ∧ Scan (decide (128 ≤ x.toNat)) xs

theorem scan_of_rust : ∀ (c p : List U8),
    (AllGood oidBad p c ∧ ¬ Cont (p ++ c)) ↔
      Scan (decide (Cont p)) (c.map fun b => UInt8.ofNat b.val)
  | [], p => by
    simp only [List.append_nil, List.map_nil, Scan, decide_eq_false_iff_not]
    exact ⟨fun h => h.2, fun h => ⟨allGood_nil _ _, h⟩⟩
  | b :: c, p => by
    have ih := scan_of_rust c (p ++ [b])
    rw [allGood_cons]
    simp only [List.map_cons, Scan, toNat_u]
    have hpc : p ++ b :: c = p ++ [b] ++ c := by simp
    have hd : decide (Cont (p ++ [b])) = decide (128 ≤ b.val) := by simp [cont_snoc]
    rw [hpc, and_assoc, ih, hd]
    simp only [oidBad, decide_eq_false_iff_not]

theorem scan_groups : ∀ (l pend : List UInt8), (∀ x, x ∈ pend → 128 ≤ x.toNat) →
    (∀ h, pend.head? = some h → h.toNat ≠ 0x80) → Scan (decide (pend ≠ [])) l →
    ∃ gs : List Asn1Spec.Bytes, pend ++ l = gs.flatten ∧ ∀ g, g ∈ gs → Asn1Spec.SubidGroup g
  | [], pend, _, _, hs => by
    simp only [Scan, decide_eq_false_iff_not, not_not] at hs
    subst hs
    exact ⟨[], rfl, by simp⟩
  | x :: l, pend, hp, hh, hs => by
    simp only [Scan] at hs
    obtain ⟨hx, hs⟩ := hs
    by_cases h128 : 128 ≤ x.toNat
    · have hs' : Scan (decide (pend ++ [x] ≠ [])) l := by simpa [h128] using hs
      obtain ⟨gs, he, hg⟩ := scan_groups l (pend ++ [x])
        (fun y hy => by
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hp y hy
          · exact h128)
        (fun h hhd => by
          cases pend with
          | nil =>
            simp at hhd; subst hhd; intro h80; exact hx ⟨h80, by simp⟩
          | cons y ys => exact hh h (by simpa using hhd))
        hs'
      exact ⟨gs, by simpa using he, hg⟩
    · have hs' : Scan (decide (([] : List UInt8) ≠ [])) l := by simpa [h128] using hs
      obtain ⟨gs, he, hg⟩ := scan_groups l [] (by simp) (by simp) hs'
      refine ⟨(pend ++ [x]) :: gs, by simp [← he], ?_⟩
      intro g hgm
      simp only [List.mem_cons] at hgm
      rcases hgm with rfl | hgm
      · exists pend, x
        refine ⟨rfl, by omega, hp, ?_⟩
        intro h hhd
        cases pend with
        | nil => simp at hhd; subst hhd; omega
        | cons y ys => exact hh h (by simpa using hhd)
      · exact hg g hgm

theorem scan_tail (last : UInt8) (rest : List UInt8) (hl : last.toNat < 128)
    (hr : Scan false rest) : ∀ (init : List UInt8) (cont : Bool),
    (∀ y, y ∈ init → 128 ≤ y.toNat) →
    (cont = false → ∀ h, (init ++ [last]).head? = some h → h.toNat ≠ 0x80) →
    Scan cont (init ++ last :: rest)
  | [], cont, _, hh => by
    simp only [List.nil_append, Scan]
    refine ⟨fun ⟨h80, _⟩ => by omega, ?_⟩
    have : decide (128 ≤ last.toNat) = false := by simp; omega
    rw [this]; exact hr
  | y :: init, cont, hi, hh => by
    simp only [List.cons_append, Scan]
    refine ⟨fun ⟨h80, hc⟩ => hh hc y rfl h80, ?_⟩
    have : decide (128 ≤ y.toNat) = true := by simp; exact hi y (by simp)
    rw [this]
    exact scan_tail last rest hl hr init true (fun z hz => hi z (by simp [hz]))
      (fun h => by cases h)

theorem scan_of_groups : ∀ (gs : List Asn1Spec.Bytes), (∀ g, g ∈ gs → Asn1Spec.SubidGroup g) →
    Scan false gs.flatten
  | [], _ => rfl
  | g :: gs, hg => by
    cases hg g (by simp) with
    | intro init h1 =>
      cases h1 with
      | intro last hsg =>
        have hgeq := hsg.1
        have hl := hsg.2.1
        have hi := hsg.2.2.1
        have hh := hsg.2.2.2
        subst hgeq
        have hr := scan_of_groups gs (fun g' hg' => hg g' (by simp [hg']))
        simp only [List.flatten_cons, List.append_assoc, List.singleton_append]
        exact scan_tail last gs.flatten hl hr init false hi (fun _ => hh)

theorem oid_spec (c : List U8) :
    (AllGood oidBad [] c ∧ (c ≠ [] ∧ ¬ Cont c)) ↔
      ∃ v, Asn1Spec.PrimDecodes .oid (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, Asn1Spec.OidContent]
  have hscan := scan_of_rust c []
  simp only [List.nil_append, cont_nil, decide_false] at hscan
  constructor
  · rintro ⟨hg, hne, hnc⟩
    have hs := hscan.1 ⟨hg, hnc⟩
    obtain ⟨gs, he, hgs⟩ := scan_groups _ [] (by simp) (by simp) (by simpa using hs)
    cases gs with
    | nil =>
      simp only [List.nil_append, List.flatten_nil, List.map_eq_nil_iff] at he
      exact absurd he hne
    | cons g gs =>
      refine ⟨Asn1Spec.Value.oid (Asn1Spec.firstArcs (Asn1Spec.base128Value g) ++ gs.map Asn1Spec.base128Value),
        Asn1Spec.firstArcs (Asn1Spec.base128Value g) ++ gs.map Asn1Spec.base128Value, ?_, rfl⟩
      refine ⟨g, gs, ?_⟩
      exact ⟨by simpa using he, hgs, rfl⟩
  · rintro ⟨v, arcs, hoc, _⟩
    cases hoc with
    | intro g h1 =>
      cases h1 with
      | intro gs hgs_pack =>
        have he := hgs_pack.1
        have hgs := hgs_pack.2.1
        have hs := scan_of_groups (g :: gs) hgs
        rw [← he] at hs
        obtain ⟨hg, hnc⟩ := hscan.2 hs
        refine ⟨hg, ?_, hnc⟩
        intro h0
        subst h0
        obtain ⟨init, last, hgl, _⟩ := hgs g (by simp)
        simp only [List.map_nil] at he
        have : g = [] := by
          have := congrArg List.length he
          simp at this
          exact this.1
        rw [this] at hgl
        simp at hgl

/-! ## IA5String and escape sequences -/

/-- One character through the escape-sequence state of `Check`: whether the
characters so far end in ESC and intermediates (NUL changes nothing). -/
abbrev escStep := escStepNat

/-- The escape-sequence state after the characters `q`. -/
def esc (q : List Nat) : Bool := q.foldl escStep false

/-- A final character of an escape sequence (ISO/IEC 2022 13.1). -/
def Final (ch : Nat) : Prop := 0x30 ≤ ch ∧ ch ≤ 0x7E

/-- An escape-sequence intermediate character (ISO/IEC 2022 13.1). -/
def Inter (ch : Nat) : Prop := 0x20 ≤ ch ∧ ch ≤ 0x2F

/-- An IA5String contents octet is refused when it is above 7F or is the
final character of an escape sequence. -/
def ia5Bad (p : List U8) (b : U8) : Prop :=
  128 ≤ b.val ∨ (esc (p.map (·.val)) = true ∧ Final b.val)

/-- The escape-sequence state from any start: on, exactly when the
characters (NUL left out) end in ESC and intermediates, or the state
started on and only intermediates followed. -/
theorem esc_from : ∀ (q : List Nat) (e0 : Bool),
    q.foldl escStep e0 = true ↔
      (∃ pre ints, q.filter (· ≠ 0) = pre ++ [0x1B] ++ ints ∧ ∀ i, i ∈ ints → Inter i) ∨
        (e0 = true ∧ ∀ y, y ∈ q.filter (· ≠ 0) → Inter y)
  | [], e0 => by
    simp only [List.foldl_nil, List.filter_nil, List.not_mem_nil, false_implies,
      implies_true, and_true]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨pre, ints, h, _⟩ | h)
      · have := congrArg List.length h; simp at this
      · exact h
  | x :: q, e0 => by
    rw [List.foldl_cons, esc_from q (escStep e0 x)]
    by_cases h0 : x = 0
    · subst h0
      have : escStep e0 0 = e0 := by cases e0 <;> rfl
      rw [this]; simp
    · have hf : (x :: q).filter (· ≠ 0) = x :: q.filter (· ≠ 0) := by simp [h0]
      rw [hf]
      generalize q.filter (· ≠ 0) = fq
      by_cases h1 : x = 0x1B
      · subst h1
        have : escStep e0 0x1B = true := by simp [escStep, escStepNat]
        rw [this]
        constructor
        · rintro (⟨pre, ints, he, hi⟩ | ⟨_, hi⟩)
          · exact Or.inl ⟨0x1B :: pre, ints, by simp [he], hi⟩
          · exact Or.inl ⟨[], fq, by simp, hi⟩
        · rintro (⟨pre, ints, he, hi⟩ | ⟨_, hi⟩)
          · cases pre with
            | nil =>
              simp only [List.nil_append, List.singleton_append, List.cons.injEq, true_and] at he
              subst he; exact Or.inr ⟨rfl, hi⟩
            | cons y pre =>
              simp only [List.cons_append, List.cons.injEq] at he
              exact Or.inl ⟨pre, ints, by simpa using he.2, hi⟩
          · have := hi 0x1B (by simp); simp [Inter] at this
      · by_cases h2 : Inter x
        · have : escStep e0 x = e0 := by
            unfold Inter at h2
            cases e0 <;> simp [escStep, escStepNat, h0, h1, h2.1, h2.2]
          rw [this]
          constructor
          · rintro (⟨pre, ints, he, hi⟩ | ⟨he0, hi⟩)
            · exact Or.inl ⟨x :: pre, ints, by simp [he], hi⟩
            · refine Or.inr ⟨he0, ?_⟩
              intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact h2
              · exact hi y hy
          · rintro (⟨pre, ints, he, hi⟩ | ⟨he0, hi⟩)
            · cases pre with
              | nil =>
                simp only [List.nil_append, List.singleton_append, List.cons.injEq] at he
                exact absurd he.1 h1
              | cons y pre =>
                simp only [List.cons_append, List.cons.injEq] at he
                exact Or.inl ⟨pre, ints, by simpa using he.2, hi⟩
            · exact Or.inr ⟨he0, fun y hy => hi y (by simp [hy])⟩
        · have : escStep e0 x = false := by
            unfold Inter at h2
            cases he : escStep e0 x with
            | false => rfl
            | true =>
              exfalso; simp [escStep, escStepNat, h0, h1] at he; omega
          rw [this]
          simp only [Bool.false_eq_true, false_and, or_false]
          constructor
          · rintro ⟨pre, ints, he, hi⟩
            exact Or.inl ⟨x :: pre, ints, by simp [he], hi⟩
          · rintro (⟨pre, ints, he, hi⟩ | ⟨_, hi⟩)
            · cases pre with
              | nil =>
                simp only [List.nil_append, List.singleton_append, List.cons.injEq] at he
                exact absurd he.1 h1
              | cons y pre =>
                simp only [List.cons_append, List.cons.injEq] at he
                exact ⟨pre, ints, by simpa using he.2, hi⟩
            · exact absurd (hi x (by simp)) h2

theorem esc_iff (q : List Nat) :
    esc q = true ↔
      ∃ pre ints, q.filter (· ≠ 0) = pre ++ [0x1B] ++ ints ∧ ∀ i, i ∈ ints → Inter i := by
  unfold esc
  rw [esc_from]
  simp

/-- A character other than NUL that `filter` keeps comes from some place. -/
theorem filter_split : ∀ (l A B : List Nat) (x : Nat), x ≠ 0 →
    l.filter (· ≠ 0) = A ++ x :: B → ∃ q r, l = q ++ x :: r ∧ q.filter (· ≠ 0) = A
  | [], A, B, x, _, h => by
    have := congrArg List.length h; simp at this
  | y :: l, A, B, x, hx, h => by
    by_cases hy : y = 0
    · subst hy
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨q, r, rfl, hq⟩ := filter_split l A B x hx h
      exact ⟨0 :: q, r, rfl, by simpa using hq⟩
    · simp only [List.filter_cons, ne_eq, hy, not_false_eq_true, decide_true, ↓reduceIte] at h
      cases A with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨[], l, rfl, rfl⟩
      | cons a A =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨q, r, rfl, hq⟩ := filter_split l A B x hx h
        exact ⟨y :: q, r, rfl, by simpa [hy] using hq⟩

theorem noEscape_iff (l : List Nat) :
    Asn1Spec.NoEscapeSequence l ↔ ∀ q x r, l = q ++ x :: r → ¬ (esc q = true ∧ Final x) := by
  unfold Asn1Spec.NoEscapeSequence
  constructor
  · intro hno q x r hl ⟨he, hfin⟩
    obtain ⟨pre, ints, hq, hi⟩ := (esc_iff q).1 he
    apply hno
    have hx : x ≠ 0 := by unfold Final at hfin; omega
    exists pre, ints, x, r.filter (· ≠ 0)
    refine ⟨?_, hi, hfin.1, hfin.2⟩
    rw [hl, List.filter_append, hq]
    simp [hx]
  · intro h hnes
    cases hnes with
    | intro pre h1 =>
      cases h1 with
      | intro ints h2 =>
        cases h2 with
        | intro fin h3 =>
          cases h3 with
          | intro post hne =>
            have hl := hne.1
            have hi := hne.2.1
            have hf1 := hne.2.2.1
            have hf2 := hne.2.2.2
            have hx : fin ≠ 0 := by omega
            obtain ⟨q, r, hqr, hq⟩ := filter_split l (pre ++ [0x1B] ++ ints) post fin hx
              (by rw [hl]; simp)
            exact h q fin r hqr ⟨(esc_iff q).2 ⟨pre, ints, hq, hi⟩, hf1, hf2⟩

theorem split_map {α : Type} (f : α → Nat) (c : List α) (P : List Nat → Nat → Prop) :
    (∀ q x r, c.map f = q ++ x :: r → P q x) ↔ (∀ q b r, c = q ++ b :: r → P (q.map f) (f b)) := by
  constructor
  · intro h q b r hc
    exact h _ _ (r.map f) (by simp [hc])
  · intro h q x r hc
    obtain ⟨ma⟩ := map_append_parts hc
    obtain ⟨mc⟩ := map_cons_parts ma.mapRight
    have h1 := ma.mapLeft
    have h2 := mc.mapHead
    have he := ma.eq.trans (congrArg (ma.left ++ ·) mc.eq)
    have hP := h ma.left mc.head mc.tail he
    rw [h1, h2] at hP
    exact hP

theorem ia5_spec (c : List U8) :
    (AllGood ia5Bad [] c ∧ True) ↔
      ∃ v, Asn1Spec.PrimDecodes (.string .ia5) (c.map fun b => UInt8.ofNat b.val) v := by
  have hpd : ∀ (c : Asn1Spec.Bytes) v, Asn1Spec.PrimDecodes (.string .ia5) c v ↔
      ∃ chars, Asn1Spec.StringContent .ia5 c chars ∧ v = .string .ia5 chars := fun _ _ => Iff.rfl
  simp only [hpd, Asn1Spec.StringContent, and_true]
  rw [map_toNat]
  have hall : AllGood ia5Bad [] c ↔ (∀ b, b ∈ c → b.val < 128) ∧
      ∀ q b r, c = q ++ b :: r → ¬ (esc (q.map (·.val)) = true ∧ Final b.val) := by
    unfold AllGood ia5Bad
    simp only [List.nil_append, not_or, not_le]
    constructor
    · intro h
      refine ⟨fun b hb => ?_, fun q b r hc => (h q b r hc).2⟩
      obtain ⟨q, r, hq⟩ := List.append_of_mem hb
      exact (h q b r hq).1
    · rintro ⟨h1, h2⟩ q b r hc
      exact ⟨h1 b (by simp [hc]), h2 q b r hc⟩
  rw [hall]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, _, ⟨rfl, ?_, ?_⟩, rfl⟩
    · intro ch hch
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hch
      exact h1 b hb
    · rw [noEscape_iff, split_map (·.val) c (fun q x => ¬ (esc q = true ∧ Final x))]
      exact h2
  · rintro ⟨v, chars, ⟨rfl, h1, h2⟩, _⟩
    rw [noEscape_iff, split_map (·.val) c (fun q x => ¬ (esc q = true ∧ Final x))] at h2
    exact ⟨fun b hb => h1 _ (List.mem_map.mpr ⟨b, hb, rfl⟩), h2⟩

end Asn1Prim
