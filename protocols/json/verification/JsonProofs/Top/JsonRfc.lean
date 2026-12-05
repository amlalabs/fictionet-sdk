module

public import JsonProofs.Lemmas.IndexedAcceptance
public import JsonProofs.Lemmas.ScalarAcceptance
public import JsonProofs.Lemmas.RfcComplete
public import JsonProofs.Lemmas.IndexedMeaning
public import JsonProofs.Lemmas.RfcRefinement
public import JsonProofs.Lemmas.Meaning
public import JsonProofs.Lemmas.LexerByte
public import JsonProofs.Lemmas.SiblingChain
public import JsonProofs.Lemmas.MemberSearch
import all JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.IndexedFits
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProofs.Lemmas.CanonicalWireTrace
import all JsonProtoSpec.Rfc
import all JsonProtoSpec.Lexical
public import JsonProtoSpec.Properties
public import FictionetProtoJson.Groups.string_scalar
public import FictionetProtoJson.Groups.Node_first_child
public import FictionetProtoJson.Groups.Node_next_sibling

/-! # The translated JSON decoders meet RFC 8259 and RFC 7493

The decoders accept only I-JSON texts (`JsonProtoSpec.Rfc.IJsonText`, RFC
8259 §§2–8 with RFC 7493 §2), accept every I-JSON text within their limits
(RFC 8259 §9), and return a document that holds the value the text denotes.
Each statement names only the translated Rust and `rfc/json`. -/

public section

namespace JsonRfc

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec JsonProtoSpec.Runtime

private theorem input_wire (input : Slice U8) :
    JsonProtoSpec.Runtime.inputByteArray input =
      (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray := by
  simp [JsonProtoSpec.Runtime.inputByteArray, JsonProtoSpec.Runtime.sourceSuffix]

/-! ## What a returned document holds

A returned `Document` is the input and an index of nodes. Each node has a
kind, a source span, a name span (for an object member), and links to its
first child and next sibling. `holds input document value` says that node
zero holds the RFC value `value`, read through the document's public
accessors (`Document.node`, `Node.first_child`, `Node.next_sibling`) and the
crate's string decoder `string_scalar`:

* `null`, `false` and `true` are nodes of that kind;
* a number is a node whose span is RFC 8259 §6's lexeme of that number
  (`rfcNumber`);
* a string is a node whose body, read by `string_scalar` from just after
  the opening quote to the closing quote, gives the Unicode scalars the RFC
  string resolves to (`Rfc.decodeAtoms`; RFC 8259 §8.3 compares strings
  after their escapes are resolved, and RFC 7493 §2.3 names likewise);
* an array is a node whose children, in order, hold its items;
* an object is a node whose children hold its members, each child's name
  span read the same way as a string, in some order: RFC 8259 §4 leaves the
  order of members without meaning, and the document keeps them sorted by
  name;
* every array meets RFC 7493 §2.1 (`Rfc.IJsonItems`), and every object
  RFC 7493 §§2.1 and 2.3 (`Rfc.IJsonMembers`, distinct names, each name
  `Rfc.InteroperableText`) and RFC 8259 §4's recommendation that names be
  unique in code units (`Rfc.RecommendedUniqueNames`).

The relation `R` between slots and values is any one closed under these
rules. RFC values are finite trees and each rule passes to strictly smaller
values, so `R slot value` holds only when the node at `slot` holds `value`
in the inductive sense. -/

set_option quotPrecheck false

/-- The scalars `string_scalar` reads from position `start` up to a closing
quote: each step starts at a byte other than `"`, and the last position
holds `"`. -/
local notation "scalarsAt " input:max start:max chars:max =>
  ∃ positions : List Usize, positions.head?.map UScalar.val = some start ∧
    List.Forall₂ (fun (step : Usize × Usize) (scalar : Char) =>
        (input : Slice U8).val[step.1.val]? ≠ some 34#u8 ∧
        ∃ code : U32, string_scalar input step.1 = ok (.Ok (step.2, code)) ∧
          code.val = scalar.toNat)
      (positions.zip positions.tail) chars ∧
    positions.getLast?.bind (fun last => (input : Slice U8).val[last.val]?) = some 34#u8

/-- `slots` are the children of `node` in order, by `Node.first_child` and
then `Node.next_sibling`. -/
local notation "childrenOf " document:max node:max slots:max =>
  (node : Node).first_child = ok (slots : List Usize).head? ∧
    ∀ link ∈ List.zip slots (List.map some (List.tail slots) ++ [none]), ∃ row,
      fictionet_proto_json.Document.node document (Prod.fst link) = ok (some row) ∧
      row.next_sibling = ok (Prod.snd link)

/-- Node zero of `document` holds the RFC value `root`. -/
local notation "holds " input:max document:max root:max =>
  ∃ R : Usize → RfcValue → Prop, R 0#usize root ∧ ∀ slot value, R slot value →
    ∃ node, fictionet_proto_json.Document.node document slot = ok (some node) ∧
      match value with
      | .null => node.kind = .Null
      | .boolean truth => node.kind = (if truth then .True else .False)
      | .number number => node.kind = .Number ∧
          rfcNumber ((((input : Slice U8).val.drop node.span.start.val).take
            (node.span.end.val - node.span.start.val)).map (fun byte => Char.ofNat byte.val)) =
            some number
      | .string atoms => node.kind = .String ∧ ∃ chars, Rfc.decodeAtoms atoms = some chars ∧
          scalarsAt input (node.span.start.val + 1) chars
      | .array items => node.kind = .Array ∧ Rfc.IJsonItems items ∧ ∃ slots : List Usize,
          childrenOf document node slots ∧ List.Forall₂ R slots items
      | .object members => node.kind = .Object ∧
          (∃ names, Rfc.IJsonMembers members names ∧ names.Nodup) ∧
          Rfc.RecommendedUniqueNames members ∧
          ∃ (slots : List Usize) (entries : List (List StringAtom × RfcValue)),
            childrenOf document node slots ∧ entries.Perm members ∧
            List.Forall₂ (fun child entry => R child entry.2 ∧ ∃ row,
                fictionet_proto_json.Document.node document child = ok (some row) ∧
                ∃ chars, Rfc.InteroperableText entry.1 chars ∧
                  scalarsAt input (row.name.start.val + 1) chars)
              slots entries

private theorem node_some {capacity : Usize} {document : fictionet_proto_json.Document capacity}
    {slot : Usize} {node : Node} (occupied : slot.val < document.index.len.val)
    (read : readNode document.index slot = ok node) :
    fictionet_proto_json.Document.node document slot = ok (some node) :=
  Document_node_some document slot node occupied read

private theorem byte_at {input : Slice U8} {position : Usize} {byte : U8}
    (read : lex.byte input position = ok (.Ok byte)) : input.val[position.val]? = some byte := by
  by_cases inside : position.val < input.val.length
  · rw [lexerByteInBounds _ _ inside] at read
    have same := core.result.Result.Ok.inj (ok_injective read)
    simp [List.getElem?_eq_getElem inside, same]
  · rw [lexerByteOutOfBounds _ _ (by omega)] at read
    simp at read

private theorem scalars_of_names {input : Slice U8} {position : Usize} {chars : List Char}
    (names : NameScalars input position chars) :
    ∃ positions : List Usize, positions.head? = some position ∧
      List.Forall₂ (fun (step : Usize × Usize) (scalar : Char) =>
          input.val[step.1.val]? ≠ some 34#u8 ∧
          ∃ code : U32, string_scalar input step.1 = ok (.Ok (step.2, code)) ∧
            code.val = scalar.toNat)
        (positions.zip positions.tail) chars ∧
      positions.getLast?.bind (fun last => input.val[last.val]?) = some 34#u8 := by
  induction names with
  | close quote => exact ⟨[_], rfl, by simp, by simp [byte_at quote]⟩
  | more current unquoted decoded code _ ih =>
    obtain ⟨positions, head, steps, last⟩ := ih
    cases positions with
    | nil => simp at head
    | cons first rest =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst head
      refine ⟨_ :: first :: rest, rfl, ?_, ?_⟩
      · simp only [List.tail_cons, List.zip_cons_cons]
        refine .cons ⟨?_, _, by rw [string_scalar_eq]; exact decoded, code⟩ steps
        rw [byte_at current]
        simpa using unquoted
      · simpa using last

private theorem scalars_after {input : Slice U8} {start first : Usize} {chars : List Char}
    (advance : start + 1#usize = ok first) (names : NameScalars input first chars) :
    scalarsAt input (start.val + 1) chars := by
  have arithmetic := UScalar.add_equiv start 1#usize
  rw [advance] at arithmetic
  have value : first.val = start.val + 1 := arithmetic.2.1
  obtain ⟨positions, head, steps, last⟩ := scalars_of_names names
  exact ⟨positions, by simp [head, value], steps, last⟩

private theorem links_tail (slot : Usize) (rest : List Usize) :
    (slot :: rest).zip (rest.map some ++ [none]) =
      (slot, rest.head?) :: rest.zip (rest.tail.map some ++ [none]) := by
  cases rest <;> rfl

private theorem first_child_of {node : Node} {slots : List Usize}
    (linked : (if node.first = NO_NODE then none else some node.first) = slots.head?) :
    node.first_child = ok slots.head? := by
  rw [Node_first_child_eq, linked]

private theorem siblings_of_chain {capacity : Usize}
    {document : fictionet_proto_json.Document capacity} {first : Usize} {slots : List Usize}
    (chain : SiblingChain document.index first slots)
    (occupied : ∀ slot ∈ slots, slot.val < document.index.len.val) :
    (if first = NO_NODE then none else some first) = slots.head? ∧
      ∀ link ∈ slots.zip (slots.tail.map some ++ [none]), ∃ row,
        fictionet_proto_json.Document.node document link.1 = ok (some row) ∧
        row.next_sibling = ok link.2 := by
  induction chain with
  | empty => simp
  | @child slot node rest present read _ ih =>
    obtain ⟨linked, later⟩ := ih (fun other listed => occupied other (List.mem_cons_of_mem _ listed))
    refine ⟨by simp [present], ?_⟩
    simp only [List.tail_cons]
    rw [links_tail]
    intro link listed
    rcases List.mem_cons.mp listed with same | other
    · subst same
      refine ⟨node, node_some (occupied slot (by simp)) read, ?_⟩
      rw [Node_next_sibling_eq, linked]
    · exact later link other

private theorem members_of_chain {capacity : Usize} {input : Slice U8}
    {document : fictionet_proto_json.Document capacity} {first : Usize}
    {children : List (Usize × List Char)}
    (chain : MemberChain input document.index first children)
    (occupied : ∀ child ∈ children, child.1.val < document.index.len.val) :
    (if first = NO_NODE then none else some first) = (children.map Prod.fst).head? ∧
      (∀ link ∈ (children.map Prod.fst).zip ((children.map Prod.fst).tail.map some ++ [none]),
        ∃ row, fictionet_proto_json.Document.node document link.1 = ok (some row) ∧
          row.next_sibling = ok link.2) ∧
      ∀ child ∈ children, ∃ row,
        fictionet_proto_json.Document.node document child.1 = ok (some row) ∧
        scalarsAt input (row.name.start.val + 1) child.2 := by
  induction chain with
  | empty => simp
  | @child current node start key rest present lookup advance names _ ih =>
    obtain ⟨linked, later, named⟩ :=
      ih (fun other listed => occupied other (List.mem_cons_of_mem _ listed))
    have here := node_some (occupied (current, key) (by simp)) lookup
    refine ⟨by simp [present], ?_, ?_⟩
    · simp only [List.map_cons, List.tail_cons]
      rw [links_tail]
      intro link listed
      rcases List.mem_cons.mp listed with same | other
      · subst same
        refine ⟨node, here, ?_⟩
        rw [Node_next_sibling_eq, linked]
      · exact later link other
    · intro child listed
      rcases List.mem_cons.mp listed with same | other
      · subst same
        exact ⟨node, here, scalars_after advance names⟩
      · exact named child other

mutual

private theorem equivalent_refl : (value : Value) → Equivalent value value
  | .null => .null
  | .boolean _ => .boolean
  | .number _ => .number
  | .string _ => .string
  | .array items => .array (equivalent_items_refl items)
  | .object members => .object (List.Perm.refl _) (equivalent_members_refl members)

private theorem equivalent_items_refl : (items : List Value) → EquivalentItems items items
  | [] => .nil
  | value :: rest => .cons (equivalent_refl value) (equivalent_items_refl rest)

private theorem equivalent_members_refl :
    (members : List (List Char × Value)) → EquivalentMembers members members
  | [] => .nil
  | (_, value) :: rest => .cons (equivalent_refl value) (equivalent_members_refl rest)

end

/-- Reordering the decoded members reorders their RFC counterparts. -/
private theorem rfc_members_perm {left sorted : List (List Char × Value)}
    {rfc : List (List StringAtom × RfcValue)} (permutation : left.Perm sorted)
    (meaning : RfcMembers left rfc) :
    ∃ reordered, RfcMembers sorted reordered ∧ reordered.Perm rfc := by
  induction permutation generalizing rfc with
  | nil => exact ⟨rfc, meaning, .refl _⟩
  | cons _ _ ih =>
    cases meaning with
    | cons atoms value tail =>
      obtain ⟨reordered, members, perm⟩ := ih tail
      exact ⟨_, .cons atoms value members, perm.cons _⟩
  | swap _ _ _ =>
    cases meaning with
    | cons atoms value tail =>
      cases tail with
      | cons otherAtoms otherValue rest =>
        exact ⟨_, .cons otherAtoms otherValue (.cons atoms value rest), .swap _ _ _⟩
  | trans _ _ first second =>
    obtain ⟨middle, members, perm⟩ := first meaning
    obtain ⟨reordered, final, perm'⟩ := second members
    exact ⟨reordered, final, perm'.trans perm⟩

/-- Witness that a slot holds the RFC value via an equivalent indexed value. -/
private structure HeldData {capacity : Usize} (input : Slice U8)
    (document : fictionet_proto_json.Document capacity) (slot : Usize) (rfc : RfcValue) where
  occupied : slot.val < document.index.len.val
  indexed : Value
  wire : Value
  found : IndexedValue input document.index slot indexed
  agreement : Equivalent wire indexed
  meaning : RfcMeaning wire rfc
  position : Rfc.StringPosition
  ijson : Rfc.IJsonValue position rfc

/-- The slot holds the RFC value: the index reads a value there that is
equivalent to a decoded value whose RFC counterpart it is. -/
private def Held {capacity : Usize} (input : Slice U8)
    (document : fictionet_proto_json.Document capacity) (slot : Usize) (rfc : RfcValue) : Prop :=
  Nonempty (HeldData input document slot rfc)

/-- A Unicode scalar is below U+D800 or above U+DFFF, and below U+110000. -/
private theorem char_code (c : Char) :
    c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := by
  exact c.valid

private theorem ofNat_code {n : Nat} (valid : n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)) :
    (Char.ofNat n).toNat = n := by
  have checked : n.isValidChar := valid
  rw [Char.ofNat, dite_eq_left checked]
  rfl

private theorem code_units_cons (atom : StringAtom) (tail : List StringAtom) :
    Rfc.NameCodeUnits (atom :: tail) =
      (match atom with
        | .scalar value => Rfc.utf16Units value
        | .codeUnit unit => [unit]) ++ Rfc.NameCodeUnits tail := by
  cases atom <;> simp [Rfc.NameCodeUnits, List.flatMap_cons]

/-- RFC 8259 §8.3's code units of a name whose escapes resolve are the
UTF-16 code units of the scalars it resolves to. -/
private theorem code_units_decoded : ∀ (count : Nat) (atoms : List StringAtom) (chars : List Char),
    atoms.length ≤ count → Rfc.decodeAtoms atoms = some chars →
    Rfc.NameCodeUnits atoms = chars.flatMap Rfc.utf16Units
  | _, [], chars, _, decoded => by
    simp only [Rfc.decodeAtoms, Option.some.injEq] at decoded
    subst decoded
    simp [Rfc.NameCodeUnits]
  | count + 1, .scalar value :: tail, chars, short, decoded => by
    simp only [Rfc.decodeAtoms] at decoded
    cases rest : Rfc.decodeAtoms tail with
    | none => simp [rest] at decoded
    | some later =>
      simp only [rest, Option.map_some, Option.some.injEq] at decoded
      subst decoded
      rw [code_units_cons, code_units_decoded count tail later (by simp at short; omega) rest]
      simp
  | count + 1, .codeUnit unit :: tail, chars, short, decoded => by
    rw [Rfc.decodeAtoms.eq_def] at decoded
    simp only at decoded
    split at decoded
    · rename_i bmp
      cases rest : Rfc.decodeAtoms tail with
      | none => simp [rest] at decoded
      | some later =>
        simp only [rest, Option.map_some, Option.some.injEq] at decoded
        subst decoded
        rw [code_units_cons, code_units_decoded count tail later (by simp at short; omega) rest]
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at bmp
        have code : (Char.ofNat unit).toNat = unit := ofNat_code (by omega)
        simp [Rfc.utf16Units, code, show unit < 0x10000 by omega]
    · rename_i notBmp
      split at decoded
      · rename_i high
        split at decoded
        · rename_i low rest
          split at decoded
          · rename_i inRange
            cases later : Rfc.decodeAtoms rest with
            | none => simp [later] at decoded
            | some more =>
              simp only [later, Option.map_some, Option.some.injEq] at decoded
              subst decoded
              simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or,
                not_and, not_lt] at notBmp inRange
              rw [code_units_cons, code_units_cons,
                code_units_decoded count rest more (by simp at short; omega) later]
              have code : (Char.ofNat (0x10000 + (unit - 0xd800) * 1024 + (low - 0xdc00))).toNat =
                  0x10000 + (unit - 0xd800) * 1024 + (low - 0xdc00) := ofNat_code (by omega)
              simp only [List.flatMap_cons, Rfc.utf16Units, code]
              have above : ¬ (0x10000 + (unit - 0xd800) * 1024 + (low - 0xdc00) < 0x10000) := by omega
              simp only [above, ite_false, List.cons_append, List.nil_append, List.cons.injEq]
              and_intros <;> first | omega | trivial
          · simp at decoded
        · simp at decoded
      · simp at decoded

/-- Distinct scalar sequences have distinct UTF-16 code units. -/
private theorem utf16_injective {left right : List Char}
    (same : left.flatMap Rfc.utf16Units = right.flatMap Rfc.utf16Units) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons d _ =>
      simp only [List.flatMap_nil, List.flatMap_cons, Rfc.utf16Units] at same
      split at same <;> simp at same
  | cons c left ih =>
    cases right with
    | nil =>
      simp only [List.flatMap_nil, List.flatMap_cons, Rfc.utf16Units] at same
      split at same <;> simp at same
    | cons d right =>
      have cRange := char_code c
      have dRange := char_code d
      simp only [List.flatMap_cons, Rfc.utf16Units] at same
      have heads : c.toNat = d.toNat ∧ left.flatMap Rfc.utf16Units = right.flatMap Rfc.utf16Units := by
        split at same <;> split at same <;>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at same
        · exact same
        · omega
        · omega
        · exact ⟨by omega, same.2.2⟩
      rw [Char.toNat_inj.mp heads.1, ih heads.2]

/-- RFC 7493 §2.3's distinct names are distinct in RFC 8259 §8.3's code
units, which is what RFC 8259 §4 recommends. -/
private theorem unique_names {members : List (List StringAtom × RfcValue)} {names : List (List Char)}
    (ijson : Rfc.IJsonMembers members names) (distinct : names.Nodup) :
    Rfc.RecommendedUniqueNames members := by
  have units : ∀ {members : List (List StringAtom × RfcValue)} {names : List (List Char)},
      Rfc.IJsonMembers members names →
      members.map (fun member => Rfc.NameCodeUnits member.1) =
        names.map (fun label => label.flatMap Rfc.utf16Units) := by
    intro members names ijson
    induction members generalizing names with
    | nil => cases ijson; rfl
    | cons member members ih =>
      cases ijson with
      | cons text _ tail =>
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨code_units_decoded _ _ _ le_rfl text.1, ih tail⟩
  unfold Rfc.RecommendedUniqueNames
  rw [units ijson]
  exact distinct.map (fun _ _ same => utf16_injective same)

/-- Every member of an I-JSON object has an interoperable name and an
I-JSON value (RFC 7493 §2.1). -/
private theorem members_interoperable : ∀ {members : List (List StringAtom × RfcValue)}
    {names : List (List Char)}, Rfc.IJsonMembers members names →
    ∀ entry ∈ members, ∃ chars, Rfc.InteroperableText entry.1 chars ∧ Rfc.IJsonValue .element entry.2
  | _, _, .nil => by simp
  | _, _, .cons text value tail => by
    intro entry listed
    rcases List.mem_cons.mp listed with same | other
    · subst same
      exact ⟨_, text, value⟩
    · exact members_interoperable tail entry other

private theorem items_held {capacity : Usize} {input : Slice U8}
    {document : fictionet_proto_json.Document capacity} {children : List Usize}
    {indexed left : List Value} {rfc : List RfcValue}
    (decoded : List.Forall₂ (IndexedValue input document.index) children indexed)
    (equivalent : EquivalentItems left indexed) (meaning : RfcItems left rfc)
    (ijson : Rfc.IJsonItems rfc)
    (occupied : ∀ child ∈ children, child.val < document.index.len.val) :
    List.Forall₂ (Held input document) children rfc := by
  induction decoded generalizing left rfc with
  | nil =>
    cases equivalent
    cases meaning
    exact .nil
  | cons head _ ih =>
    cases equivalent with
    | cons same rest =>
      cases meaning with
      | cons headMeaning tailMeaning =>
        cases ijson with
        | cons headValue tailItems =>
          exact .cons
            ⟨{ occupied := occupied _ (by simp)
               indexed := _
               wire := _
               found := head
               agreement := same
               meaning := headMeaning
               position := _
               ijson := headValue }⟩
            (ih rest tailMeaning tailItems
              (fun child listed => occupied child (List.mem_cons_of_mem _ listed)))

private theorem members_held {capacity : Usize} {input : Slice U8}
    {document : fictionet_proto_json.Document capacity} :
    ∀ {children : List (Usize × List Char)} {indexed sorted : List (List Char × Value)}
      {rfc : List (List StringAtom × RfcValue)},
    (∀ child ∈ children, ∃ row,
      fictionet_proto_json.Document.node document child.1 = ok (some row) ∧
      scalarsAt input (row.name.start.val + 1) child.2) →
    (∀ child ∈ children, child.1.val < document.index.len.val) →
    indexed.map Prod.fst = children.map Prod.snd →
    List.Forall₂ (IndexedValue input document.index) (children.map Prod.fst) (indexed.map Prod.snd) →
    EquivalentMembers sorted indexed → RfcMembers sorted rfc →
    (∀ entry ∈ rfc, ∃ chars, Rfc.InteroperableText entry.1 chars ∧
      Rfc.IJsonValue .element entry.2) →
    List.Forall₂ (fun child entry => Held input document child entry.2 ∧ ∃ row,
        fictionet_proto_json.Document.node document child = ok (some row) ∧
        ∃ chars, Rfc.InteroperableText entry.1 chars ∧
          scalarsAt input (row.name.start.val + 1) chars)
      (children.map Prod.fst) rfc
  | [], indexed, sorted, rfc, _, _, names, _, equivalent, meaning, _ => by
    cases indexed with
    | cons _ _ => simp at names
    | nil =>
      cases equivalent
      cases meaning
      exact .nil
  | (slot, key) :: children, indexed, sorted, rfc, named, occupied, names, decoded, equivalent,
      meaning, interoperable => by
    cases indexed with
    | nil => simp at names
    | cons entry indexed =>
      obtain ⟨label, value⟩ := entry
      simp only [List.map_cons, List.cons.injEq] at names
      obtain ⟨sameName, names⟩ := names
      subst sameName
      simp only [List.map_cons] at decoded
      cases decoded with
      | cons head decoded =>
        cases equivalent with
        | cons same equivalent =>
          cases meaning with
          | cons atoms headMeaning meaning =>
            obtain ⟨row, read, scalars⟩ := named _ (List.mem_cons.mpr (Or.inl rfl))
            obtain ⟨chars, text, headValue⟩ := interoperable _ (List.mem_cons.mpr (Or.inl rfl))
            have sameChars : chars = _ := Option.some.inj (text.1.symm.trans atoms)
            subst sameChars
            have heldEntry : Held input document slot _ :=
              ⟨{ occupied := occupied _ (List.mem_cons.mpr (Or.inl rfl))
                 indexed := _
                 wire := _
                 found := head
                 agreement := same
                 meaning := headMeaning
                 position := _
                 ijson := headValue }⟩
            have textEntry : ∃ chars, Rfc.InteroperableText _ chars ∧
                scalarsAt input (row.name.start.val + 1) chars :=
              ⟨_, text, scalars⟩
            have rowEntry : ∃ row,
                fictionet_proto_json.Document.node document slot = ok (some row) ∧
                ∃ chars, Rfc.InteroperableText _ chars ∧
                  scalarsAt input (row.name.start.val + 1) chars :=
              ⟨row, read, textEntry⟩
            exact .cons ⟨heldEntry, rowEntry⟩
              (members_held (fun child listed => named child (List.mem_cons_of_mem _ listed))
                (fun child listed => occupied child (List.mem_cons_of_mem _ listed))
                names decoded equivalent meaning
                (fun entry listed => interoperable entry (List.mem_cons_of_mem _ listed)))

/-- A slot that holds an RFC value meets the rule for that value, with
`Held` as the relation. -/
private theorem holds_of_held {capacity : Usize} {input : Slice U8}
    {document : fictionet_proto_json.Document capacity} {root : RfcValue}
    (held : Held input document 0#usize root) : holds input document root := by
  refine ⟨Held input document, held, ?_⟩
  intro slot rfc heldSlot
  obtain ⟨h⟩ := heldSlot
  have occupied := h.occupied
  have found := h.found
  have equivalent := h.agreement
  have meaning := h.meaning
  have ijson := h.ijson
  generalize h.indexed = indexed at found equivalent
  generalize h.wire = wire at equivalent meaning
  generalize h.position = pos at ijson
  cases found with
  | scalar read scalar =>
    have here := node_some occupied read
    cases scalar with
    | null kind =>
      cases equivalent
      cases meaning
      exact ⟨_, here, kind⟩
    | false kind =>
      cases equivalent
      cases meaning
      exact ⟨_, here, by simpa using kind⟩
    | true kind =>
      cases equivalent
      cases meaning
      exact ⟨_, here, by simpa using kind⟩
    | number kind read =>
      cases equivalent
      cases meaning
      exact ⟨_, here, ⟨kind, generalNumber_refines_rfc read⟩⟩
    | string kind advance names =>
      cases equivalent
      cases meaning with
      | string decoded =>
        have body : ∃ chars, Rfc.decodeAtoms _ = some chars ∧ scalarsAt input _ chars :=
          ⟨_, decoded, scalars_after advance names⟩
        exact ⟨_, here, kind, body⟩
  | array read kind chain owned decoded =>
    have here := node_some occupied read
    have within := fun child listed => (owned child listed).occupied
    obtain ⟨linked, siblings⟩ := siblings_of_chain chain within
    cases equivalent with
    | array items =>
      cases meaning with
      | array rfcItems =>
        cases ijson with
        | array ijsonItems =>
          have childLinks : childrenOf document _ _ := ⟨first_child_of linked, siblings⟩
          have slotList : ∃ slots : List Usize, childrenOf document _ slots ∧
              List.Forall₂ (Held input document) slots _ :=
            ⟨_, childLinks, items_held decoded items rfcItems ijsonItems within⟩
          have arrayBody : _ ∧ Rfc.IJsonItems _ ∧
              ∃ slots : List Usize, childrenOf document _ slots ∧
                List.Forall₂ (Held input document) slots _ :=
            ⟨kind, ijsonItems, slotList⟩
          exact ⟨_, here, arrayBody⟩
  | @object _ _ children _ read kind chain owned names decoded =>
    have here := node_some occupied read
    have within := fun child listed => (owned child listed).occupied
    obtain ⟨linked, siblings, named⟩ := members_of_chain chain within
    cases equivalent with
    | object permutation matching =>
      cases meaning with
      | object rfcMembers =>
        obtain ⟨reordered, sortedMeaning, perm⟩ := rfc_members_perm permutation rfcMembers
        cases ijson with
        | object ijsonMembers distinct =>
          have childLinks : childrenOf document _ (children.map Prod.fst) :=
            ⟨first_child_of linked, siblings⟩
          have heldRows := members_held named within names decoded matching sortedMeaning
            (fun entry listed => members_interoperable ijsonMembers entry (perm.mem_iff.mp listed))
          have entryRows : childrenOf document _ (children.map Prod.fst) ∧
              reordered.Perm _ ∧ _ :=
            ⟨childLinks, perm, heldRows⟩
          have memberList : ∃ (slots : List Usize) (entries : List (List StringAtom × RfcValue)),
              childrenOf document _ slots ∧ entries.Perm _ ∧ _ :=
            ⟨children.map Prod.fst, reordered, entryRows⟩
          have ijsonNames : ∃ names, Rfc.IJsonMembers _ names ∧ names.Nodup :=
            ⟨_, ijsonMembers, distinct⟩
          have objRest : (∃ names, Rfc.IJsonMembers _ names ∧ names.Nodup) ∧
              Rfc.RecommendedUniqueNames _ ∧ _ :=
            ⟨ijsonNames, unique_names ijsonMembers distinct, memberList⟩
          exact ⟨_, here, kind, objRest⟩

/-- RFC 8259 §§2–9 and RFC 7493 §2: every input the translated general
decoder accepts is an I-JSON text (UTF-8 without a byte order mark, one JSON
value under the RFC grammar, strings and names free of surrogates and
noncharacters after unescaping, object names distinct after unescaping), and
the returned document holds the value the text denotes (`DocumentOf`). -/
theorem decode_ijson (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (document : fictionet_proto_json.Document capacity)
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    ∃ value, Rfc.IJsonText (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value ∧
      holds input document value := by
  obtain ⟨wire, indexed, okDec⟩ := Runtime.general_decode_accepts_ok decoded
  obtain ⟨rfc, text, meaning⟩ := accepts_refines_ijson okDec.accepted
  have occupied := (Runtime.document_node_bound (spelling := .Alternate)
    (decode_eq_decode_with capacity input limits ▸ decoded)).1
  rw [← input_wire]
  exact ⟨rfc, text, holds_of_held
    ⟨{ occupied := occupied
       indexed := indexed
       wire := wire
       found := okDec.found
       agreement := okDec.agreement
       meaning := meaning
       position := _
       ijson := text.2 }⟩⟩

/-- The same for the translated canonical decoder. -/
theorem decode_canonical_ijson (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (document : fictionet_proto_json.Document capacity)
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    ∃ value, Rfc.IJsonText (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value ∧
      holds input document value := by
  obtain ⟨value, accepted, found⟩ := Runtime.canonical_decode_accepts decoded
  obtain ⟨rfc, text, meaning⟩ := accepts_refines_ijson accepted
  have occupied := (Runtime.document_node_bound (spelling := .Canonical)
    (decode_canonical_eq_decode_with capacity input limits ▸ decoded)).1
  rw [← input_wire]
  exact ⟨rfc, text, holds_of_held
    ⟨{ occupied := occupied
       indexed := value
       wire := value
       found := found
       agreement := equivalent_refl value
       meaning := meaning
       position := _
       ijson := text.2 }⟩⟩


private theorem lex_length {Text Number : Type} {trim : List Char → List Char}
    {read : List Char → Option (TokenOf Text Number × List Char)} {fuel : Nat} {input : List Char}
    {tokens : List (TokenOf Text Number)}
    (lexed : lexWithFuel trim read fuel input = some tokens) : tokens.length ≤ fuel := by
  induction fuel generalizing input tokens with
  | zero =>
    simp only [lexWithFuel] at lexed
    split at lexed
    · simp at lexed
      subst tokens
      simp
    · contradiction
  | succ fuel ih =>
    simp only [lexWithFuel] at lexed
    split at lexed
    · simp at lexed
      subst tokens
      simp
    · cases head : read (trim input) with
      | none => simp [head] at lexed
      | some pair =>
        obtain ⟨token, rest⟩ := pair
        cases tail : lexWithFuel trim read fuel rest with
        | none => simp [head, tail] at lexed
        | some suffix =>
          simp [head, tail] at lexed
          subst tokens
          have := ih tail
          simp only [List.length_cons]
          omega

private theorem wire_length (chars : List Char) :
    chars.length ≤ (wireBytes chars).length := by
  induction chars with
  | nil => simp [wireBytes]
  | cons c chars ih =>
    have pos := Char.utf8Size_pos c
    simp only [wireBytes, List.flatMap_cons, List.length_append, String.length_utf8EncodeChar,
      List.length_cons] at ih ⊢
    omega

set_option exponentiation.threshold 1100 in
private theorem interoperable_of_within (number : Decimal)
    (within : match number with
      | .zero => True
      | .nonzero _ coefficient scale =>
          10 ^ (-scale).toNat ≤ coefficient * 10 ^ scale.toNat * 2 ^ 1074 ∧
          coefficient * 10 ^ scale.toNat ≤ 10 ^ (-scale).toNat * ((2 ^ 53 - 1) * 2 ^ 971)) :
    number.interoperable = true := by
  cases number with
  | zero => rfl
  | nonzero negative coefficient scale =>
    unfold Decimal.interoperable
    generalize (2 : Nat) ^ 1074 = least at within ⊢
    generalize ((2 : Nat) ^ 53 - 1) * 2 ^ 971 = greatest at within ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact within

/-- RFC 8259 §9, with RFC 7493's I-JSON: the translated general decoder
accepts every I-JSON text within the limits it sets. Its limits are the four
kinds §9 allows: the input size, the nesting depth, numbers (an exact
magnitude between the least positive binary64 subnormal and the greatest
finite binary64 value, RFC 7493 §2.2's interoperable range) and strings
(names and values that resolve to Unicode scalars, none a noncharacter, and
no longer in UTF-8 than the string limit). The input also has to fit the
decoder's value nodes and per-object member limit; these hypotheses bound
both by the input's length, which is more than enough. The returned document
holds the value the text denotes ("transformed into the value it denotes"). -/
theorem decode_complete (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (value : RfcValue)
    (text : Rfc.IJsonText (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value)
    (within : Rfc.WithinLimits
      { size := some limits.input_bytes_max.val
        depth := some limits.depth_max.val
        number := fun number => match number with
          | .zero => True
          | .nonzero _ coefficient scale =>
              10 ^ (-scale).toNat ≤ coefficient * 10 ^ scale.toNat * 2 ^ 1074 ∧
              coefficient * 10 ^ scale.toNat ≤ 10 ^ (-scale).toNat * ((2 ^ 53 - 1) * 2 ^ 971)
        string := fun atoms => ∃ scalars, Rfc.decodeAtoms atoms = some scalars ∧
          (∀ scalar ∈ scalars, Rfc.InteroperableScalar scalar) ∧
          (String.ofList scalars).utf8ByteSize ≤ limits.string_bytes_max.val }
      (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value)
    (nodes : input.val.length ≤ capacity.val)
    (members : input.val.length ≤ limits.object_members_max.val) :
    ∃ document, fictionet_proto_json.decode capacity input limits = ok (.Ok document) ∧
      holds input document value := by
  rw [← input_wire] at text within
  obtain ⟨str, rfcs, wireText⟩ := jsonText_witness text.1
  have ijson := text.2
  obtain ⟨work, read⟩ := wireText.derived
  obtain ⟨sizeOk, depthOk, every⟩ := within
  obtain ⟨consumed, same, tokensWithin⟩ := reads_tokens_within read every
  simp only [List.append_nil] at same
  subst same
  obtain ⟨tokens, aligned⟩ := rfcTokens_resolve
    (fun atoms h => by obtain ⟨scalars, decoded, _⟩ := h; exact ⟨scalars, decoded⟩) _ tokensWithin
  have general : generalTokens str.toList = some tokens :=
    generalTokens_complete wireText.lexed aligned (fun number member =>
      interoperable_of_within number (tokensWithin _ member))
  obtain ⟨decodedValue, rest, completed⟩ := reads_complete read aligned
  cases completed.aligned
  have chars : str.toList.length ≤ input.val.length := by
    have source := Runtime.utf8_source wireText.utf8
    have size := congrArg List.length source
    have full : (Runtime.sourceSuffix input 0#usize).length = input.val.length := by
      simp [Runtime.sourceSuffix]
    rw [full] at size
    have := wire_length str.toList
    omega
  have tokenCount : tokens.length ≤ input.val.length := by
    have := lex_length wireText.lexed
    have := aligned.length_eq
    omega
  obtain ⟨count, fits, used⟩ := reads_fit (limits := Runtime.profileLimits limits capacity)
    (bound := input.val.length)
    (by
      intro atoms scalars h decoded
      obtain ⟨scalars', decoded', interoperable, bytes⟩ := h
      rw [decoded] at decoded'
      cases decoded'
      exact ⟨bytes, interoperable⟩)
    members completed.read value 0 .root completed.meaning ijson every
    (by simpa [Runtime.profileLimits] using depthOk limits.depth_max.val rfl) tokenCount
  have accepted : General (Runtime.profileLimits limits capacity) (Runtime.inputByteArray input)
      decodedValue :=
    { size_le := by simpa [Runtime.profileLimits] using sizeOk limits.input_bytes_max.val rfl
      decoded := ⟨str, tokens,
        { utf8 := wireText.utf8, lexed := general, document := ⟨work, completed.read⟩ }⟩
      within := ⟨count, by
        simp only [Runtime.profileLimits, List.length_nil, Nat.add_zero] at used ⊢
        omega, fits⟩ }
  obtain ⟨document, indexed, comp⟩ := Runtime.general_decode_complete_ok accepted
  have occupied := (Runtime.document_node_bound (spelling := .Alternate)
    (decode_eq_decode_with capacity input limits ▸ comp.decoded)).1
  exact ⟨document, comp.decoded, holds_of_held
    ⟨{ occupied := occupied
       indexed := indexed
       wire := decodedValue
       found := comp.found
       agreement := comp.agreement
       meaning := completed.meaning
       position := _
       ijson := ijson }⟩⟩

/-- The four bytes `null`. -/
def nullText : Slice U8 := Slice.from [110#u8, 117#u8, 108#u8, 108#u8] (by simp; scalar_tac)

/-- Limits that admit `null`. -/
def nullLimits : fictionet_proto_json.Limits := Limits.mk 4#usize 0#usize 0#usize 0#usize

/-- Both translated decoders accept `null` with one value node. -/
theorem null_decodes (canonical : Bool) :
    ∃ document, decode_with 1#usize nullText nullLimits
      (if canonical then .Canonical else .Alternate) = ok (.Ok document) := by
  have wire : sourceSuffix nullText 0#usize = wireBytes "null".toList := rfl
  have accepted : Accepts (profileLimits nullLimits 1#usize) canonical (inputByteArray nullText) .null := by
    cases canonical
    · exact { size_le := by decide
              decoded := ⟨String.ofList "null".toList, [.null],
                { utf8 := source_utf8 wire, lexed := rfl, document := ⟨1, .null⟩ }⟩
              within := ⟨1, by decide, .null⟩ }
    · exact { size_le := by decide
              decoded := ⟨String.ofList "null".toList, [.null],
                { utf8 := source_utf8 wire, lexed := rfl, document := ⟨1, .null⟩ }⟩
              within := ⟨1, by decide, .null⟩ }
  obtain ⟨document, decoded, _⟩ := Runtime.scalar_acceptance_complete accepted trivial
  exact ⟨document, decoded⟩

/-- The general decoder accepts `null`. -/
theorem null_decode : ∃ document, fictionet_proto_json.decode 1#usize nullText nullLimits = ok (.Ok document) := by
  obtain ⟨document, decoded⟩ := null_decodes false
  exact ⟨document, (decode_eq_decode_with 1#usize nullText nullLimits).symm ▸ decoded⟩

/-- The canonical decoder accepts `null`. -/
theorem null_decode_canonical :
    ∃ document, decode_canonical 1#usize nullText nullLimits = ok (.Ok document) := by
  obtain ⟨document, decoded⟩ := null_decodes true
  exact ⟨document, (decode_canonical_eq_decode_with 1#usize nullText nullLimits).symm ▸ decoded⟩

/-- Limits that admit `null` with four value nodes and four members. -/
def nullRoom : fictionet_proto_json.Limits := Limits.mk 4#usize 0#usize 4#usize 0#usize

/-- `null` is an I-JSON text (RFC 8259 §3). -/
theorem null_ijson :
    Rfc.IJsonText (nullText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray .null := by
  have bytes : nullText.val.map (fun byte => UInt8.ofNat byte.val) = [110, 117, 108, 108] := rfl
  rw [bytes]
  exact ⟨jsonText_of "null" [.null] (by decide) (by decide) ⟨1, .null⟩, .null⟩

/-- `null` is within any limits whose size limit admits four bytes. -/
theorem null_within {limits : Rfc.Limits} (size : ∀ n, limits.size = some n → 4 ≤ n) :
    Rfc.WithinLimits limits (nullText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray .null := by
  have bytes : nullText.val.map (fun byte => UInt8.ofNat byte.val) = [110, 117, 108, 108] := rfl
  rw [bytes]
  refine ⟨fun n h => ?_, fun n _ => by simp [Rfc.depth], .null⟩
  have := size n h
  simpa using this

/-- The four bytes `true`. -/
def trueText : Slice U8 := Slice.from [116#u8, 114#u8, 117#u8, 101#u8] (by simp; scalar_tac)

/-- `null` is a JSON text of the value `null` and of no other (RFC 8259 §3). -/
theorem null_only {value : RfcValue}
    (text : Rfc.JsonText (nullText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value) :
    value = .null := by
  have bytes : nullText.val.map (fun byte => UInt8.ofNat byte.val) = [110, 117, 108, 108] := rfl
  rw [bytes] at text
  exact Properties.jsonText_functional text
    (jsonText_of "null" [.null] (by decide) (by decide) ⟨1, .null⟩)

/-- `true` is a JSON text of the value `true` and of no other (RFC 8259 §3). -/
theorem true_only {value : RfcValue}
    (text : Rfc.JsonText (trueText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value) :
    value = .boolean true := by
  have bytes : trueText.val.map (fun byte => UInt8.ofNat byte.val) = [116, 114, 117, 101] := rfl
  rw [bytes] at text
  exact Properties.jsonText_functional text
    (jsonText_of "true" [.boolean true] (by decide) (by decide) ⟨1, .boolean⟩)

/-- No document holds both the value of `null` and the value of `true`: a
decoder that returns the document of `null` for the input `true` breaks
`decode_ijson`. -/
theorem null_document_not_true {capacity : Usize} {document : fictionet_proto_json.Document capacity}
    (real : ∃ value,
      Rfc.IJsonText (nullText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value ∧
        holds nullText document value)
    (wrong : ∃ value,
      Rfc.IJsonText (trueText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value ∧
        holds trueText document value) : False := by
  obtain ⟨value, ijsonReal, heldReal⟩ := real
  cases null_only ijsonReal.1
  obtain ⟨R, root, step⟩ := heldReal
  obtain ⟨node, read, kind⟩ := step 0#usize .null root
  obtain ⟨other, ijsonWrong, heldWrong⟩ := wrong
  cases true_only ijsonWrong.1
  obtain ⟨S, otherRoot, otherStep⟩ := heldWrong
  obtain ⟨otherNode, otherRead, otherKind⟩ := otherStep 0#usize (.boolean true) otherRoot
  have same : node = otherNode := Option.some.inj (ok_injective (read.symm.trans otherRead))
  subst same
  simp only [ite_true] at otherKind
  rw [kind] at otherKind
  cases otherKind

end JsonRfc
