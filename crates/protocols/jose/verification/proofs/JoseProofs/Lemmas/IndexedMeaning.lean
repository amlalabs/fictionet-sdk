module

public import JsonProofs.Lemmas.RfcRefinement
public import JsonProofs.Lemmas.Meaning
public import Jose.Spec.Rfc
public import Jose.Facts.Base64
import all JsonProtoSpec.Rfc

/-!
# The JOSE view of a decoded JSON value

`crates/protocols/json` describes what its decoder returns as a `JsonProtoSpec.Value`
(names and strings as Unicode scalars, numbers as exact decimals) and relates
it to the RFC 8259 value of the input (`RfcMeaning`) and to the decoder's
own member order (`Equivalent`, which allows object members to be
permuted). `joseOf` is the JOSE view `JoseProtoSpec.valueOf` takes of such a
value, with names and strings as their UTF-8 octets.

* `joseOf_rfc`: the JOSE view of the decoded value is `valueOf` of the RFC
  8259 value.
* `members_rfc`: the members of a decoded object are `membersOf` of the RFC
  8259 object's members.
* `joseOf_equiv`, `equiv_members`: permuting nested object members does not
  change the JOSE view.
* `lookup_perm`: with unique names, `lookup` does not depend on member order.
* `textOfChars_injective`: distinct names have distinct UTF-8 octets.
-/

@[expose] public section

open Wire JsonProtoSpec

namespace JoseIndexedMeaning

/-- The UTF-8 octets of a string of Unicode scalars. -/
def textOfChars (chars : List Char) : Bytes := JoseProtoSpec.utf8 (String.ofList chars)

/-- The octets of a decoded string, and nothing for any other value. -/
def stringText : JsonProtoSpec.Value → Option Bytes
  | .string chars => some (textOfChars chars)
  | _ => none

/-- The JOSE view of a decoded JSON value. -/
def joseOf : JsonProtoSpec.Value → JoseProtoSpec.Value
  | .string chars => .text (textOfChars chars)
  | .number d => .number (JoseProtoSpec.decimalValue d)
  | .boolean b => .bool b
  | .array items =>
    match items.mapM stringText with
    | some texts => .texts texts
    | none => .other
  | _ => .other

/-- The JOSE view of a decoded member. -/
def conv (member : List Char × JsonProtoSpec.Value) : Bytes × JoseProtoSpec.Value :=
  (textOfChars member.1, joseOf member.2)

theorem textOf_decoded {atoms : List StringAtom} {text : List Char}
    (decoded : Rfc.decodeAtoms atoms = some text) :
    JoseProtoSpec.textOf atoms = some (textOfChars text) := by
  simp [JoseProtoSpec.textOf, decoded, textOfChars]

private def rfcText : RfcValue → Option Bytes
  | .string atoms => JoseProtoSpec.textOf atoms
  | _ => none

private theorem rfc_text (meaning : RfcMeaning value rfc) : rfcText rfc = stringText value := by
  cases meaning with
  | string decoded => simp [rfcText, stringText, textOf_decoded decoded]
  | _ => rfl

private theorem rfc_items_texts : ∀ {items : List JsonProtoSpec.Value} {rfc : List RfcValue},
    RfcItems items rfc → rfc.mapM rfcText = items.mapM stringText
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons head tail => by
    simp only [List.mapM_cons, rfc_text head, rfc_items_texts tail]

/-- The JOSE view of a decoded value is `valueOf` of the RFC 8259 value it
means. -/
theorem joseOf_rfc (meaning : RfcMeaning value rfc) : JoseProtoSpec.valueOf rfc = joseOf value := by
  cases meaning with
  | null => rfl
  | boolean => rfl
  | number => rfl
  | string decoded => simp [JoseProtoSpec.valueOf, joseOf, textOf_decoded decoded]
  | @array its rs items =>
    have same := rfc_items_texts items
    simp only [JoseProtoSpec.valueOf, joseOf]
    change (match rs.mapM rfcText with | some texts => _ | none => _) = _
    rw [same]
  | object _ => rfl

/-- The members of a decoded object are `membersOf` of the RFC 8259 object's
members. -/
theorem members_rfc : ∀ {members : List (List Char × JsonProtoSpec.Value)}
    {fields : List (List StringAtom × RfcValue)},
    RfcMembers members fields → JoseProtoSpec.membersOf fields = some (members.map conv)
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, .cons decoded value tail => by
    have rest := members_rfc tail
    unfold JoseProtoSpec.membersOf at rest ⊢
    simp only [List.mapM_cons, textOf_decoded decoded, Option.map_some, rest, joseOf_rfc value,
      List.map_cons, conv]
    rfl

private theorem string_equiv (same : Equivalent a b) : stringText a = stringText b := by
  cases same <;> rfl

private theorem items_equiv : ∀ {left right : List JsonProtoSpec.Value},
    EquivalentItems left right → left.mapM stringText = right.mapM stringText
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons head tail => by
    simp only [List.mapM_cons, string_equiv head, items_equiv tail]

/-- Permuting nested object members does not change the JOSE view. -/
theorem joseOf_equiv (same : Equivalent a b) : joseOf a = joseOf b := by
  cases same with
  | array items => simp only [joseOf, items_equiv items]
  | object _ _ => rfl
  | _ => rfl

/-- Equivalent member lists have the same JOSE view. -/
theorem equiv_members : ∀ {left right : List (List Char × JsonProtoSpec.Value)},
    EquivalentMembers left right → left.map conv = right.map conv
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons head tail => by
    simp only [List.map_cons, conv, joseOf_equiv head, equiv_members tail]

theorem equiv_members_names : ∀ {left right : List (List Char × JsonProtoSpec.Value)},
    EquivalentMembers left right → left.map Prod.fst = right.map Prod.fst
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ tail => by
    simp only [List.map_cons, equiv_members_names tail]

/-- With unique names, `lookup` finds a member exactly when it is present. -/
theorem lookup_some_iff {members : JoseProtoSpec.Object} (unique : JoseProtoSpec.NamesUnique members)
    (key : Bytes) (v : JoseProtoSpec.Value) :
    JoseProtoSpec.lookup key members = some v ↔ (key, v) ∈ members := by
  induction members with
  | nil => simp [JoseProtoSpec.lookup]
  | cons head tail ih =>
    obtain ⟨k, w⟩ := head
    simp only [JoseProtoSpec.NamesUnique, List.map_cons, List.nodup_cons] at unique
    obtain ⟨fresh, rest⟩ := unique
    by_cases same : k = key
    · subst same
      simp only [JoseProtoSpec.lookup, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · intro h; exact .inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) fresh
    · have differ : (k == key) = false := by simpa using same
      have tailLookup : JoseProtoSpec.lookup key ((k, w) :: tail) = JoseProtoSpec.lookup key tail := by
        simp [JoseProtoSpec.lookup, differ]
      rw [tailLookup, ih rest]
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · exact .inr
      · rintro (h | h)
        · exact absurd h.1.symm same
        · exact h

/-- With unique names, `lookup` does not depend on member order. -/
theorem lookup_perm {left right : JoseProtoSpec.Object} (unique : JoseProtoSpec.NamesUnique left)
    (perm : left.Perm right) (key : Bytes) :
    JoseProtoSpec.lookup key left = JoseProtoSpec.lookup key right := by
  have uniqueRight : JoseProtoSpec.NamesUnique right := (perm.map Prod.fst).nodup_iff.mp unique
  cases found : JoseProtoSpec.lookup key left with
  | some v =>
    exact ((lookup_some_iff uniqueRight key v).mpr
      (perm.mem_iff.mp ((lookup_some_iff unique key v).mp found))).symm
  | none =>
    cases other : JoseProtoSpec.lookup key right with
    | none => rfl
    | some v =>
      have := (lookup_some_iff unique key v).mpr
        (perm.mem_iff.mpr ((lookup_some_iff uniqueRight key v).mp other))
      rw [found] at this
      cases this

private theorem byte_toNat_injective : Function.Injective (fun b : UInt8 => Wire.byte b.toNat) := by
  intro a b same
  have values := congrArg (fun x : Wire.Byte => x.val) same
  simp only [Wire.byte_val] at values
  have a' := a.toNat_lt
  have b' := b.toNat_lt
  rw [Nat.mod_eq_of_lt a', Nat.mod_eq_of_lt b'] at values
  exact UInt8.toNat_inj.mp values

/-- Distinct names have distinct UTF-8 octets. -/
theorem textOfChars_injective : Function.Injective textOfChars := by
  intro a b same
  unfold textOfChars JoseProtoSpec.utf8 at same
  have lists := List.map_injective_iff.mpr byte_toNat_injective same
  have arrays : (String.ofList a).toUTF8.data = (String.ofList b).toUTF8.data := Array.ext' lists
  have bytes : (String.ofList a).toUTF8 = (String.ofList b).toUTF8 := ByteArray.ext arrays
  rw [String.toUTF8_eq_toByteArray, String.toUTF8_eq_toByteArray, String.toByteArray_inj] at bytes
  have := congrArg String.toList bytes
  simpa [String.toList_ofList] using this

/-- The JOSE view of members with distinct names has unique names. -/
theorem conv_unique {members : List (List Char × JsonProtoSpec.Value)}
    (distinct : (members.map Prod.fst).Nodup) : JoseProtoSpec.NamesUnique (members.map conv) := by
  unfold JoseProtoSpec.NamesUnique
  have names : (members.map conv).map Prod.fst = (members.map Prod.fst).map textOfChars := by
    simp [conv]
  rw [names]
  exact distinct.map textOfChars_injective

/-- Named unpacking of `Rfc.JsonText`. -/
structure JsonTextParts (wire : ByteArray) (v : RfcValue) where
  text : String
  tokens : List RfcToken
  utf8 : String.fromUTF8? wire = some text
  lexed : rfcTokens text.toList = some tokens
  reads : DocumentOf tokens v

theorem jsonTextParts_of {wire : ByteArray} {v : RfcValue} (h : Rfc.JsonText wire v) :
    Nonempty (JsonTextParts wire v) := by
  unfold Rfc.JsonText at h
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{ text := _, tokens := _, utf8 := by assumption, lexed := by assumption, reads := by assumption }⟩

/-- RFC 8259 reads one value from a JSON text. -/
theorem json_text_unique {wire : ByteArray} {left right : RfcValue} (l : Rfc.JsonText wire left)
    (r : Rfc.JsonText wire right) : left = right := by
  obtain ⟨p1⟩ := jsonTextParts_of l
  obtain ⟨p2⟩ := jsonTextParts_of r
  have ht : p1.text = p2.text := Option.some.inj (p1.utf8.symm.trans p2.utf8)
  have hx : p1.tokens = p2.tokens := Option.some.inj ((ht ▸ p1.lexed).symm.trans p2.lexed)
  exact document_unique (hx ▸ p1.reads) p2.reads

/-- A JSON object text has one member list. -/
theorem jose_object_unique {wire : Bytes} {left right : JoseProtoSpec.Object}
    (l : JoseProtoSpec.JoseObject wire left) (r : JoseProtoSpec.JoseObject wire right) : left = right := by
  obtain ⟨f1, t1, m1⟩ := l
  obtain ⟨f2, t2, m2⟩ := r
  have same := json_text_unique t1 t2
  cases same
  rw [m1] at m2
  exact Option.some.inj m2

end JoseIndexedMeaning
