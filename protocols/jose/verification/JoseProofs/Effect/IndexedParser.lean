module

public import FictionetProtoJose
public import JoseProofs.Effect.IndexedText
public import JoseProofs.Effect.IndexedObject
public import JoseProofs.Lemmas.IndexedMeaning
public import JsonProofs.Lemmas.IndexedAcceptance
public import JsonProofs.Lemmas.IndexedMeaning
public import JsonProofs.Lemmas.ParserMembers
public import JsonProofs.Top.NumberOrder
public import JsonProofs.Lemmas.ValueProgress
import all JsonProofs.Lemmas.CanonicalWireTrace
import all FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_copy_text
import all FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_element_loop
import all FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_kind
import all FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_member_loop
import all FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_number_order
import all FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_span
import all FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_string_eq
import all FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_strings_loop
import all FictionetProtoJose.Groups.indexed_IndexedParser_Insts_Fictionet_proto_joseJsonParseObjectIndexedObject_object
import all FictionetProtoJson.Groups.Node_first_child
import all FictionetProtoJson.Groups.Node_impl_kind
import all FictionetProtoJson.Groups.Node_impl_name
import all FictionetProtoJson.Groups.Node_impl_span
import all FictionetProtoJson.Groups.Node_next_sibling
import all FictionetProtoJson.Groups.decode
import FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_has_string_loop
import all FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_has_string_loop

/-!
# The shipped indexed parser reads the RFC 8259 object

`IndexedParser` is the JSON parser `verify_jws`, `verify_jwt`, `decode_jwk`
and `decode_public_jwk` use. It decodes with `fictionet_proto_json::decode`,
which `protocols/json` proves.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose fictionet_proto_json
open JsonProtoSpec JsonProtoSpec.Runtime JoseIndexedMeaning JoseIndexedText

namespace JoseIndexedParser

/-- The cursor `first_child` and `next_sibling` return for a link. -/
def cursorOf (s : Usize) : Option Usize := if s = NO_NODE then none else some s

theorem first_child_eq (n : Node) : Node.first_child n = ok (cursorOf n.first) := by
  unfold Node.first_child cursorOf
  split <;> rfl

theorem next_sibling_eq (n : Node) : Node.next_sibling n = ok (cursorOf n.next) := by
  unfold Node.next_sibling cursorOf
  split <;> rfl

theorem cursorOf_present {s : Usize} (present : s ≠ NO_NODE) : cursorOf s = some s := by
  simp [cursorOf, present]

theorem cursorOf_absent : cursorOf NO_NODE = none := by
  simp [cursorOf]

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simpa using h

section

variable {VALUES : Usize} {input : Slice U8} {document : fictionet_proto_json.Document VALUES}
  {obj : indexed.IndexedObject VALUES}

theorem obj_node_in (same : ∀ j, indexed.IndexedObject.node obj j = Document.node document j)
    {j : Usize} {node : Node} (lt : j.val < document.index.len.val)
    (read : readNode document.index j = ok node) :
    indexed.IndexedObject.node obj j = ok (some node) := by
  rw [same, JoseIndexedObject.document_node_eq_some_iff]
  refine ⟨lt, ?_⟩
  simp only [readNode, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq] at read
  cases h : document.index.nodes.val[j.val]? with
  | none => simp [h] at read
  | some n =>
    simp [h] at read
    subst read
    rfl

theorem obj_node_out (same : ∀ j, indexed.IndexedObject.node obj j = Document.node document j)
    {j : Usize} (ge : ¬ j.val < document.index.len.val) :
    indexed.IndexedObject.node obj j = ok none := by
  rw [same, JoseIndexedObject.document_node_eq_none_iff]
  omega

open scoped Classical in
/-- The JOSE view of the value at a slot of the decoder's index: the value
`IndexedValue` gives it for an occupied slot, `other` for any other. -/
noncomputable def nodeValue (input : Slice U8) (index : parse.Index VALUES) (i : Usize) :
    JoseProtoSpec.Value :=
  if h : i.val < index.len.val ∧ ∃ v, IndexedValue input index i v then joseOf (Classical.choose h.2)
  else .other

theorem nodeValue_eq {index : parse.Index VALUES} {i : Usize} {v : JsonProtoSpec.Value}
    (lt : i.val < index.len.val) (meaning : IndexedValue input index i v) :
    nodeValue input index i = joseOf v := by
  have h : i.val < index.len.val ∧ ∃ v, IndexedValue input index i v := ⟨lt, v, meaning⟩
  unfold nodeValue
  split
  · rename_i found
    rw [(Classical.choose_spec found.2).unique meaning]
  · rename_i missing
    exact absurd h missing

theorem nodeValue_out {index : parse.Index VALUES} {i : Usize} (ge : ¬ i.val < index.len.val) :
    nodeValue input index i = .other := by
  unfold nodeValue
  split
  · rename_i found
    exact absurd found.1 ge
  · rfl

/-- Classification of an indexed node and its JSON value by node kind. -/
inductive SlotView (input : Slice U8) (index : parse.Index VALUES) (i : Usize)
    (v : JsonProtoSpec.Value) (node : Node) : Prop where
  | string (chars : List Char) (first : Usize) (valEq : v = .string chars)
      (kind : node.kind = .String) (advance : node.span.start + 1#usize = ok first)
      (names : NameScalars input first chars)
  | number (d : Decimal) (valEq : v = .number d) (kind : node.kind = .Number)
      (dec : generalNumber (numberSpanChars input node.span.start.val node.span.end.val) = some d)
  | array (children : List Usize) (items : List JsonProtoSpec.Value) (valEq : v = .array items)
      (kind : node.kind = .Array) (chain : SiblingChain index node.first children)
      (owned : ∀ c ∈ children, OwnedChild index i c)
      (decoded : List.Forall₂ (IndexedValue input index) children items)
  | other (notStr : node.kind ≠ .String) (notNum : node.kind ≠ .Number) (notArr : node.kind ≠ .Array)
      (noText : stringText v = none) (jv : joseOf v = .other ∨ ∃ b, joseOf v = .bool b)

/-- What a slot's node and value look like, by the node's kind. -/
theorem view {index : parse.Index VALUES} {i : Usize} {v : JsonProtoSpec.Value} {node : Node}
    (meaning : IndexedValue input index i v) (read : readNode index i = ok node) :
    SlotView input index i v node := by
  cases meaning with
  | scalar found scalar =>
    have same := ok_inj (found.symm.trans read)
    subst same
    cases scalar with
    | null kind => exact .other (by simp [kind]) (by simp [kind]) (by simp [kind]) rfl (.inl rfl)
    | false kind => exact .other (by simp [kind]) (by simp [kind]) (by simp [kind]) rfl (.inr ⟨_, rfl⟩)
    | true kind => exact .other (by simp [kind]) (by simp [kind]) (by simp [kind]) rfl (.inr ⟨_, rfl⟩)
    | number kind number => exact .number _ rfl kind number
    | string kind advance names => exact .string _ _ rfl kind advance names
  | array found kind chain owned decoded =>
    have same := ok_inj (found.symm.trans read)
    subst same
    exact .array _ _ rfl kind chain owned decoded
  | object found kind _ _ _ _ =>
    have same := ok_inj (found.symm.trans read)
    subst same
    exact .other (by simp [kind]) (by simp [kind]) (by simp [kind]) rfl (.inl rfl)

/-- Every occupied slot has a node and a value. -/
theorem occupied (members : IndexMembers input document.index limits.object_members_max.val)
    (origins : IndexOrigins input document.index limits mode) {i : Usize}
    (lt : i.val < document.index.len.val) :
    ∃ node v, readNode document.index i = ok node ∧ IndexedValue input document.index i v := by
  obtain ⟨node, read⟩ := node_room (index := document.index) (lt.trans_le members.1)
  obtain ⟨v, meaning⟩ := IndexedValue.exists_of_origins members origins i lt read
  exact ⟨node, v, read, meaning⟩

end

/-- What the JOSE theorems use of a decode: the object's nodes are the
document's, and the decoder's member and origin invariants hold. -/
structure Ctx {VALUES : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (document : fictionet_proto_json.Document VALUES) (obj : indexed.IndexedObject VALUES) : Prop where
  same : ∀ j, indexed.IndexedObject.node obj j = Document.node document j
  members : IndexMembers input document.index limits.object_members_max.val
  origins : IndexOrigins input document.index limits .Alternate

section

variable {VALUES : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
  {document : fictionet_proto_json.Document VALUES} {obj : indexed.IndexedObject VALUES}

/-- The texts of an array of decoded strings, when every item is one. -/
theorem joseOf_array (items : List JsonProtoSpec.Value) :
    joseOf (.array items) = match items.mapM stringText with
      | some texts => .texts texts
      | none => .other := rfl

/-- Whether slot `i` is unoccupied or holds a decoded node and value. -/
inductive SlotState (input : Slice U8) (document : fictionet_proto_json.Document VALUES)
    (obj : indexed.IndexedObject VALUES) (i : Usize) : Prop where
  | empty (out : ¬ i.val < document.index.len.val) (hn : indexed.IndexedObject.node obj i = ok none)
      (hv : nodeValue input document.index i = .other)
  | occupied (node : Node) (v : JsonProtoSpec.Value) (lt : i.val < document.index.len.val)
      (hn : indexed.IndexedObject.node obj i = ok (some node))
      (read : readNode document.index i = ok node)
      (meaning : IndexedValue input document.index i v)
      (hv : nodeValue input document.index i = joseOf v)

/-- A slot is unoccupied, or it has a node and a value. -/
theorem slot (ctx : Ctx input limits document obj) (i : Usize) :
    SlotState input document obj i := by
  by_cases lt : i.val < document.index.len.val
  · obtain ⟨node, v, read, meaning⟩ := occupied ctx.members ctx.origins lt
    exact .occupied node v lt (obj_node_in ctx.same lt read) read meaning (nodeValue_eq lt meaning)
  · exact .empty lt (obj_node_out ctx.same lt) (nodeValue_out lt)

theorem kind_spec (ctx : Ctx input limits document obj) (i : Usize) :
    ∃ k : json.Kind, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.kind obj i = ok k ∧
      match nodeValue input document.index i with
      | .text _ => k = .String
      | .number _ => k = .Number
      | .texts _ => k = .Array
      | .bool _ => k ≠ .String ∧ k ≠ .Number
      | .other => k ≠ .String ∧ k ≠ .Number := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.kind
  cases slot ctx i with
  | empty _ hn hv =>
    refine ⟨.Other, by simp [hn], ?_⟩
    rw [hv]
    simp
  | occupied node v _ hn read meaning hv =>
    cases view meaning read with
    | string chars first hvEq hk _ _ =>
      subst hvEq
      exact ⟨.String, by simp [hn, JoseIndexedObject.node_impl_kind_eq, hk], by rw [hv]; simp [joseOf]⟩
    | number d hvEq hk _ =>
      subst hvEq
      exact ⟨.Number, by simp [hn, JoseIndexedObject.node_impl_kind_eq, hk], by rw [hv]; simp [joseOf]⟩
    | array children items hvEq hk _ _ _ =>
      subst hvEq
      refine ⟨.Array, by simp [hn, JoseIndexedObject.node_impl_kind_eq, hk], ?_⟩
      rw [hv, joseOf_array]
      cases (items.mapM stringText) <;> simp
    | other nS nN nA _ jv =>
      have other : (do
            let o ← ok (some node)
            match o with
            | none => ok json.Kind.Other
            | some node => do
              let k ← Node.impl.kind node
              match k with
              | .Object => ok json.Kind.Other
              | .Array => ok json.Kind.Array
              | .String => ok json.Kind.String
              | .Number => ok json.Kind.Number
              | .Null => ok json.Kind.Other
              | .False => ok json.Kind.Other
              | .True => ok json.Kind.Other : Result json.Kind) = ok .Other := by
        cases hk : node.kind <;> simp_all [JoseIndexedObject.node_impl_kind_eq]
      refine ⟨.Other, by rw [hn]; exact other, ?_⟩
      rcases jv with h | ⟨b, h⟩ <;> rw [hv, h] <;> simp

theorem span_total (ctx : Ctx input limits document obj) (i : Usize) :
    ∃ r, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.span obj i = ok r := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.span
  cases slot ctx i with
  | empty _ hn _ => exact ⟨json.Span.mk 0#usize 0#usize, by simp [hn]⟩
  | occupied node _ _ hn _ _ _ =>
    exact ⟨json.Span.mk node.span.start node.span.end, by simp [hn, Node.impl.span]⟩

theorem string_eq_spec (ctx : Ctx input limits document obj) (i : Usize) (query : Slice U8) :
    indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.string_eq obj input i query =
      ok (decide (nodeValue input document.index i = .text query.val)) := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.string_eq
  cases slot ctx i with
  | empty _ hn hv => simp [hn, hv]
  | occupied node v _ hn read meaning hv =>
    cases view meaning read with
    | string chars first hvEq hk advance names =>
      subst hvEq
      have compared := text_eq_spec names query
      simp only [hn, JoseIndexedObject.node_impl_kind_eq, hk, Node.impl.span, bind_ok, ite_true,
        advance, compared, hv, joseOf, textOfChars, ← textOctets, JoseProtoSpec.Value.text.injEq]
      simp only [ok.injEq, decide_eq_decide]
      exact eq_comm
    | number d hvEq hk _ =>
      subst hvEq
      simp [hn, JoseIndexedObject.node_impl_kind_eq, hk, hv, joseOf]
    | array children items hvEq hk _ _ _ =>
      subst hvEq
      have notText : decide (nodeValue input document.index i = .text query.val) = false := by
        rw [hv, joseOf_array]
        cases (items.mapM stringText) <;> simp
      rw [notText]
      simp [hn, JoseIndexedObject.node_impl_kind_eq, hk]
    | other nS nN nA _ jv =>
      have notString : ∀ t, nodeValue input document.index i ≠ .text t := by
        intro t same
        rcases jv with h | ⟨b, h⟩ <;> rw [hv, h] at same <;> cases same
      have result : decide (nodeValue input document.index i = .text query.val) = false := by
        simpa using notString query.val
      rw [result]
      cases hk : node.kind <;> simp_all [JoseIndexedObject.node_impl_kind_eq]

theorem strings_loop_spec (ctx : Ctx input limits document obj) :
    ∀ {first : Usize} {children : List Usize} {items : List JsonProtoSpec.Value},
      SiblingChain document.index first children →
      (∀ c ∈ children, c.val < document.index.len.val) →
      List.Forall₂ (IndexedValue input document.index) children items →
      indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.strings_loop (cursorOf first) obj =
        ok (items.mapM stringText).isSome := by
  intro first children items chain
  induction chain generalizing items with
  | empty =>
    intro _ decoded
    cases decoded
    rw [cursorOf_absent, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.strings_loop]
    rfl
  | @child slot node rest present read tail ih =>
    intro inside decoded
    cases decoded with
    | @cons _ item _ others meaning restDecoded =>
    have lt := inside slot (by simp)
    have hn := obj_node_in ctx.same lt read
    rw [cursorOf_present present, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.strings_loop]
    cases view meaning read with
    | string chars first hvEq hk _ _ =>
      subst hvEq
      simp only [hn, JoseIndexedObject.node_impl_kind_eq, hk, bind_ok, ite_true, next_sibling_eq,
        ih (fun c m => inside c (by simp [m])) restDecoded, List.mapM_cons, stringText]
      cases (others.mapM stringText) <;> rfl
    | number d hvEq hk _ =>
      subst hvEq
      simp [hn, JoseIndexedObject.node_impl_kind_eq, hk, List.mapM_cons, stringText]
    | array children items hvEq hk _ _ _ =>
      subst hvEq
      simp [hn, JoseIndexedObject.node_impl_kind_eq, hk, List.mapM_cons, stringText]
    | other nS nN nA noText _ =>
      have result : (List.mapM stringText (item :: others)).isSome = false := by
        simp [List.mapM_cons, noText]
      rw [result]
      cases hk : node.kind <;> simp_all [JoseIndexedObject.node_impl_kind_eq]

theorem strings_spec (ctx : Ctx input limits document obj) (i : Usize)
    (array : indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.kind obj i = ok .Array) :
    indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.strings obj i =
      ok (match nodeValue input document.index i with | .texts _ => true | _ => false) := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.kind at array
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.strings
  cases slot ctx i with
  | empty _ hn _ => simp [hn] at array
  | occupied node v _ hn read meaning hv =>
    cases view meaning read with
    | string chars first hvEq hk _ _ => subst hvEq; simp [hn, JoseIndexedObject.node_impl_kind_eq, hk] at array
    | number d hvEq hk _ => subst hvEq; simp [hn, JoseIndexedObject.node_impl_kind_eq, hk] at array
    | array children items hvEq hk chain owned decoded =>
      subst hvEq
      have inside : ∀ c ∈ children, c.val < document.index.len.val := fun c m => (owned c m).2.1
      simp only [hn, bind_ok, first_child_eq, strings_loop_spec ctx chain inside decoded, hv,
        joseOf_array]
      cases (items.mapM stringText) <;> rfl
    | other nS nN nA _ _ => cases hk : node.kind <;> simp_all [JoseIndexedObject.node_impl_kind_eq]

/-- The JOSE view of an array value that is an array of strings. -/
theorem texts_of {v : JsonProtoSpec.Value} {ss : List Bytes} (hv : joseOf v = .texts ss) :
    ∃ items, v = .array items ∧ items.mapM stringText = some ss := by
  cases v with
  | array items =>
    rw [joseOf_array] at hv
    cases hm : items.mapM stringText with
    | none => rw [hm] at hv; cases hv
    | some ts =>
      rw [hm] at hv
      injection hv with same
      subst same
      exact ⟨items, rfl, hm⟩
  | _ => simp [joseOf] at hv

theorem string_of_text {item : JsonProtoSpec.Value} {t : Bytes} (h : stringText item = some t) :
    ∃ chars, item = .string chars ∧ t = textOfChars chars := by
  cases item <;> simp [stringText] at h
  exact ⟨_, rfl, h.symm⟩

theorem has_string_loop_spec (ctx : Ctx input limits document obj) (query : Slice U8) :
    ∀ {first : Usize} {children : List Usize} {items : List JsonProtoSpec.Value} {ss : List Bytes},
      SiblingChain document.index first children →
      (∀ c ∈ children, c.val < document.index.len.val) →
      List.Forall₂ (IndexedValue input document.index) children items →
      items.mapM stringText = some ss →
      indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.has_string_loop (cursorOf first) obj
        input query = ok true → query.val ∈ ss := by
  intro first children items ss chain
  induction chain generalizing items ss with
  | empty =>
    intro _ _ _ run
    rw [cursorOf_absent, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.has_string_loop] at run
    simp at run
  | @child slot node rest present read tail ih =>
    intro inside decoded texts run
    cases decoded with
    | @cons _ item _ others meaning restDecoded =>
    have lt := inside slot (by simp)
    have hn := obj_node_in ctx.same lt read
    simp only [List.mapM_cons] at texts
    cases headText : stringText item with
    | none => simp [headText] at texts
    | some t =>
    cases restTexts : others.mapM stringText with
    | none => simp [headText, restTexts] at texts
    | some ts =>
    simp [headText, restTexts] at texts
    subst texts
    obtain ⟨chars, rfl, rfl⟩ := string_of_text headText
    have value := nodeValue_eq lt meaning
    rw [cursorOf_present present,
      indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.has_string_loop,
      string_eq_spec ctx, value] at run
    by_cases hit : joseOf (.string chars) = .text query.val
    · simp only [joseOf, JoseProtoSpec.Value.text.injEq] at hit
      rw [← hit]
      exact List.mem_cons_self
    · simp only [hit, decide_false, bind_ok, Bool.false_eq_true, ite_false, hn, next_sibling_eq] at run
      exact List.mem_cons_of_mem _ (ih (fun c m => inside c (by simp [m])) restDecoded restTexts run)

theorem has_string_spec (ctx : Ctx input limits document obj) (i : Usize) (query : Slice U8)
    (ss : List Bytes) (texts : nodeValue input document.index i = .texts ss)
    (run : indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.has_string obj input i query =
      ok true) : query.val ∈ ss := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.has_string at run
  cases slot ctx i with
  | empty _ _ hv => rw [hv] at texts; cases texts
  | occupied node v _ hn read meaning hv =>
    rw [hv] at texts
    obtain ⟨items, rfl, itemTexts⟩ := texts_of texts
    cases view meaning read with
    | string _ _ h _ _ _ => cases h
    | number _ h _ _ => cases h
    | array children items' same _ chain owned decoded =>
      cases same
      have inside : ∀ c ∈ children, c.val < document.index.len.val := fun c m => (owned c m).2.1
      simp only [hn, bind_ok, first_child_eq] at run
      exact has_string_loop_spec ctx query chain inside decoded itemTexts run
    | other _ _ _ _ jv => rcases jv with h | ⟨b, h⟩ <;> rw [texts] at h <;> cases h

theorem copy_text_spec (ctx : Ctx input limits document obj) (i : Usize) (output final : Slice U8)
    (n : Usize)
    (run : indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.copy_text obj input i output =
      ok (.Ok n, final)) :
    final.length = output.length ∧ n.val ≤ output.length ∧
      nodeValue input document.index i = .text (final.val.take n.val) := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.copy_text at run
  cases slot ctx i with
  | empty _ hn _ => simp [hn] at run
  | occupied node v _ hn read meaning hv =>
    cases view meaning read with
    | string chars first hvEq hk advance names =>
      subst hvEq
      obtain ⟨cp⟩ := copy_utf8_spec names output
      simp only [hn, JoseIndexedObject.node_impl_kind_eq, hk, Node.impl.span, bind_ok, ite_true,
        advance, cp.run, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨hres, hfin⟩ := run
      subst hfin
      obtain ⟨nVal, taken⟩ := cp.written n hres
      have fits : n.val ≤ cp.final.val.length := by
        have := congrArg List.length taken
        simp only [List.length_take] at this
        omega
      refine ⟨cp.finalLen, by simp only [Slice.length] at cp ⊢; have := cp.finalLen; omega, ?_⟩
      rw [hv, taken, textOctets]
      rfl
    | number _ hvEq hk _ => subst hvEq; simp [hn, JoseIndexedObject.node_impl_kind_eq, hk] at run
    | array _ _ hvEq hk _ _ _ => subst hvEq; simp [hn, JoseIndexedObject.node_impl_kind_eq, hk] at run
    | other _ _ _ _ _ => cases hk : node.kind <;> simp_all [JoseIndexedObject.node_impl_kind_eq]

theorem element_loop_spec (ctx : Ctx input limits document obj) (k : Usize) :
    ∀ {first : Usize} {children : List Usize}, SiblingChain document.index first children →
      (∀ c ∈ children, c.val < document.index.len.val) →
      ∀ at' : Usize, at'.val ≤ k.val →
      indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.element_loop (cursorOf first) obj
        k at' = ok (children[k.val - at'.val]?) := by
  intro first children chain
  induction chain with
  | empty =>
    intro _ at' _
    rw [cursorOf_absent, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.element_loop]
    simp
  | @child slot node rest present read tail ih =>
    intro inside at' le
    have lt := inside slot (by simp)
    have hn := obj_node_in ctx.same lt read
    rw [cursorOf_present present, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.element_loop]
    by_cases hit : at' = k
    · subst hit
      simp
    · have before : at'.val < k.val := by
        have : at'.val ≠ k.val := fun h => hit (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨at1, at1Run, at1Val⟩ := JoseIndexedObject.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      have at1Val' : at1.val = at'.val + 1 := by rw [at1Val]; rfl
      simp only [hit, ite_false, hn, bind_ok, next_sibling_eq, at1Run,
        ih (fun c m => inside c (by simp [m])) at1 (by omega)]
      congr 1
      rw [show k.val - at'.val = (k.val - at1.val) + 1 by omega]
      simp

theorem element_values (ctx : Ctx input limits document obj) :
    ∀ {children : List Usize} {items : List JsonProtoSpec.Value},
      (∀ c ∈ children, c.val < document.index.len.val) →
      List.Forall₂ (IndexedValue input document.index) children items → ∀ k : Nat,
      (children[k]?).map (nodeValue input document.index) = (items[k]?).map joseOf
  | [], [], _, .nil, _ => rfl
  | c :: cs, item :: its, inside, .cons meaning rest, k => by
    cases k with
    | zero => simp [nodeValue_eq (inside c (by simp)) meaning]
    | succ k =>
      simpa using element_values ctx (fun c m => inside c (by simp [m])) rest k

theorem texts_values : ∀ {items : List JsonProtoSpec.Value} {ss : List Bytes},
    items.mapM stringText = some ss → ∀ k : Nat, (items[k]?).map joseOf = (ss[k]?).map .text
  | [], ss, h, k => by simp at h; subst h; simp
  | item :: its, ss, h, k => by
    simp only [List.mapM_cons] at h
    cases headText : stringText item with
    | none => simp [headText] at h
    | some t =>
    cases restTexts : its.mapM stringText with
    | none => simp [headText, restTexts] at h
    | some ts =>
    simp [headText, restTexts] at h
    subst h
    obtain ⟨chars, rfl, rfl⟩ := string_of_text headText
    cases k with
    | zero => simp [joseOf]
    | succ k => simpa using texts_values restTexts k

theorem element_spec (ctx : Ctx input limits document obj) (i : Usize) (ss : List Bytes)
    (texts : nodeValue input document.index i = .texts ss) (k : Usize) :
    ∃ r, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.element obj i k = ok r ∧
      r.map (nodeValue input document.index) = (ss[k.val]?).map .text := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.element
  cases slot ctx i with
  | empty _ _ hv => rw [hv] at texts; cases texts
  | occupied node v _ hn read meaning hv =>
    rw [hv] at texts
    obtain ⟨items, rfl, itemTexts⟩ := texts_of texts
    cases view meaning read with
    | string _ _ h _ _ _ => cases h
    | number _ h _ _ => cases h
    | array children items' same _ chain owned decoded =>
      cases same
      have inside : ∀ c ∈ children, c.val < document.index.len.val := fun c m => (owned c m).2.1
      refine ⟨children[k.val]?, ?_, ?_⟩
      · simp only [hn, bind_ok, first_child_eq, element_loop_spec ctx k chain inside 0#usize (by simp)]
        simp
      · rw [element_values ctx inside decoded, texts_values itemTexts]
    | other _ _ _ _ jv => rcases jv with h | ⟨b, h⟩ <;> rw [texts] at h <;> cases h

theorem decimal_rational (d : Decimal) : JoseProtoSpec.decimalValue d = d.rational := by
  cases d with
  | zero => rfl
  | nonzero negative coefficient scale =>
    cases negative <;> simp [JoseProtoSpec.decimalValue, Decimal.rational]

theorem order_eq (q : Rat) (n : Nat) :
    orderAgainst q n = if q < n then .Less else if q = n then .Equal else .Greater := by
  unfold orderAgainst
  by_cases below : q < n
  · simp [below]
  · by_cases same : q = n
    · simp [same]
    · have above : (n : Rat) < q := lt_of_le_of_ne (not_lt.mp below) (Ne.symm same)
      simp [below, same, above]

private structure OpeningValueOut (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (node : Node) where
  depth : Usize
  parsed : Node
  valueRead : parse.value input node.span.start depth limits mode = ok (.Ok parsed)
  kindMatch : parsed.kind = node.kind
  endMatch : node.kind ≠ .Object → node.kind ≠ .Array → parsed.span.end = node.span.end

private theorem openingValue_of {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {node : Node} (h : OpeningOrigin input limits mode node) :
    Nonempty (OpeningValueOut input limits mode node) := by
  obtain ⟨depth, parsed, origin⟩ := h.value
  exact ⟨{
    depth := depth, parsed := parsed, valueRead := origin.read, kindMatch := origin.kind,
    endMatch := origin.ending }⟩

private structure OwnedChildOut {capacity : Usize} (index : parse.Index capacity)
    (owner slot : Usize) where
  lt : slot.val < index.len.val
  node : Node
  read : readNode index slot = ok node
  parent : node.parent = owner

private theorem ownedChild_of {capacity : Usize} {index : parse.Index capacity}
    {owner slot : Usize} (h : OwnedChild index owner slot) :
    Nonempty (OwnedChildOut index owner slot) := by
  unfold OwnedChild at h
  casesm* _ ∧ _
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{ lt := by assumption, node := _, read := by assumption, parent := by assumption }⟩

private structure GeneralDecodeAccepted {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (document : fictionet_proto_json.Document capacity) where
  wire : JsonProtoSpec.Value
  indexed : JsonProtoSpec.Value
  accepted : General (profileLimits limits capacity) (inputByteArray input) wire
  rootValue : IndexedValue input document.index 0#usize indexed
  equiv : Equivalent wire indexed

private theorem generalDecodeAccepted_of {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    Nonempty (GeneralDecodeAccepted input limits document) := by
  have h := general_decode_accepts decoded
  clear decoded
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    wire := _, indexed := _, accepted := by assumption, rootValue := by assumption,
    equiv := by assumption }⟩

theorem number_order_spec (ctx : Ctx input limits document obj) (i : Usize) (q : Rat) (now : U64)
    (number : nodeValue input document.index i = .number q) :
    indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.number_order obj input i now =
      ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater)) := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.number_order
  cases slot ctx i with
  | empty _ _ hv => rw [hv] at number; cases number
  | occupied node v lt hn read meaning hv =>
    rw [hv] at number
    cases view meaning read with
    | string _ _ hvEq _ _ _ => subst hvEq; simp [joseOf] at number
    | number d hvEq hk decimal =>
      subst hvEq
      simp only [joseOf, JoseProtoSpec.Value.number.injEq] at number
      subst number
      obtain ⟨ov⟩ := openingValue_of (ctx.origins i node lt read).1
      have valueEnd := value_end_read ov.valueRead
      rw [ov.kindMatch, ov.endMatch (by simp [hk]) (by simp [hk]), hk] at valueEnd
      obtain ⟨scanned, scan, ending⟩ := number_value_scan valueEnd
      have compared := compare_number_scanned scan (by rw [ending]; exact decimal) now
      simp only [hn, JoseIndexedObject.node_impl_kind_eq, hk, Node.impl.span, bind_ok, ite_true,
        compared, decimal_rational, order_eq]
    | array _ items hvEq _ _ _ _ =>
      subst hvEq
      rw [joseOf_array] at number
      cases hm : items.mapM stringText <;> rw [hm] at number <;> cases number
    | other _ _ _ _ jv => rcases jv with h | ⟨b, h⟩ <;> rw [number] at h <;> cases h

/-- The first member whose name's UTF-8 octets are `key`. -/
def handleOf (children : List (Usize × List Char)) (key : Bytes) : Option Usize :=
  (children.find? (fun c => decide (key = charsOctets c.2))).map Prod.fst

theorem member_loop_spec (ctx : Ctx input limits document obj) {root : Node}
    (rootRead : readNode document.index 0#usize = ok root) (rootKind : root.kind = .Object)
    (fieldName : Slice U8) :
    ∀ {first : Usize} {children : List (Usize × List Char)},
      MemberChain input document.index first children →
      (∀ c ∈ children, OwnedChild document.index 0#usize c.1) →
      indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member_loop (cursorOf first) obj
        input fieldName = ok (handleOf children fieldName.val) := by
  intro first children chain
  induction chain with
  | empty =>
    intro _
    rw [cursorOf_absent, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member_loop]
    rfl
  | @child current node start key rest present lookup advance decoded tail ih =>
    intro owned
    obtain ⟨oc⟩ := ownedChild_of (owned (current, key) (by simp))
    have same : node = oc.node := ok_inj (lookup.symm.trans oc.read)
    have read := oc.read
    have parent := oc.parent
    have lt := oc.lt
    subst same
    have hn := obj_node_in ctx.same lt read
    have placement := (ctx.origins current oc.node lt read).2
    have named : oc.node.name.start ≠ oc.node.name.end :=
      (placement.child root (by rw [parent]; exact rootRead)).mpr rootKind
    have nameRun : Node.impl.name oc.node = ok (some oc.node.name) := by
      unfold Node.impl.name
      simp [named]
    rw [cursorOf_present present,
      indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member_loop]
    simp only [hn, bind_ok, nameRun, advance, text_eq_spec decoded fieldName]
    by_cases hit : fieldName.val = charsOctets key
    · simp [hit, handleOf]
    · simp only [hit, decide_false, Bool.false_eq_true, ite_false, next_sibling_eq, bind_ok]
      rw [ih (fun c m => owned c (by simp [m]))]
      simp [handleOf, hit]

theorem handle_lookup (ctx : Ctx input limits document obj) :
    ∀ {children : List (Usize × List Char)} {members : List (List Char × JsonProtoSpec.Value)},
      members.map Prod.fst = children.map Prod.snd →
      List.Forall₂ (IndexedValue input document.index) (children.map Prod.fst) (members.map Prod.snd) →
      (∀ c ∈ children, c.1.val < document.index.len.val) → ∀ key : Bytes,
      (handleOf children key).map (nodeValue input document.index) =
        JoseProtoSpec.lookup key (members.map conv)
  | [], [], _, _, _, key => rfl
  | [], _ :: _, names, _, _, _ => by simp at names
  | _ :: _, [], names, _, _, _ => by simp at names
  | (slot, k) :: cs, (n, v) :: ms, names, decoded, inside, key => by
    simp only [List.map_cons, List.cons.injEq] at names
    obtain ⟨rfl, restNames⟩ := names
    simp only [List.map_cons] at decoded
    cases decoded with
    | cons meaning restDecoded =>
    have rest := handle_lookup ctx restNames restDecoded (fun c m => inside c (by simp [m])) key
    have value := nodeValue_eq (inside (slot, n) (by simp)) meaning
    by_cases hit : key = charsOctets n
    · have found : (textOfChars n == key) = true := beq_iff_eq.mpr (by rw [hit, textOctets]; rfl)
      have h1 : handleOf ((slot, n) :: cs) key = some slot := by simp [handleOf, hit]
      have h2 : JoseProtoSpec.lookup key (((n, v) :: ms).map conv) = some (joseOf v) := by
        simp only [List.map_cons, conv, JoseProtoSpec.lookup, List.find?_cons, found]
        rfl
      rw [h1, h2]
      simp [value]
    · have differ : textOfChars n ≠ key := fun h => hit (by rw [← h, textOctets]; rfl)
      have missed : (textOfChars n == key) = false := by simpa using differ
      have h1 : handleOf ((slot, n) :: cs) key = handleOf cs key := by simp [handleOf, hit]
      have h2 : JoseProtoSpec.lookup key (((n, v) :: ms).map conv) =
          JoseProtoSpec.lookup key (ms.map conv) := by
        simp only [List.map_cons, conv, JoseProtoSpec.lookup, List.find?_cons, missed]
      rw [h1, h2]
      exact rest

/-- With room for its UTF-8 octets, `copy_text` copies a string value. -/
theorem copy_text_complete (ctx : Ctx input limits document obj) (i : Usize) (t : Bytes)
    (text : nodeValue input document.index i = .text t) (output : Slice U8)
    (room : t.length ≤ output.val.length) :
    ∃ n final, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.copy_text obj input i
      output = ok (.Ok n, final) := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.copy_text
  cases slot ctx i with
  | empty _ _ hv => rw [hv] at text; cases text
  | occupied node v _ hn read meaning hv =>
    rw [hv] at text
    cases view meaning read with
    | string chars first hvEq hk advance names =>
      subst hvEq
      simp only [joseOf, textOfChars, JoseProtoSpec.Value.text.injEq] at text
      subst text
      obtain ⟨n, final, run⟩ := copy_utf8_ok names output (by rw [textOctets]; exact room)
      refine ⟨n, final, ?_⟩
      simp only [hn, JoseIndexedObject.node_impl_kind_eq, hk, Node.impl.span, bind_ok, ite_true,
        advance, run]
    | number _ hvEq _ _ => subst hvEq; simp [joseOf] at text
    | array _ items hvEq _ _ _ _ =>
      subst hvEq
      rw [joseOf_array] at text
      cases hm : items.mapM stringText <;> rw [hm] at text <;> cases text
    | other _ _ _ _ jv => rcases jv with h | ⟨b, h⟩ <;> rw [text] at h <;> cases h

/-- When the decoded value is an object, the root node is one. -/
theorem root_object {VALUES : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {document : fictionet_proto_json.Document VALUES}
    (decoded : fictionet_proto_json.decode VALUES input limits = ok (.Ok document))
    {fields : List (List StringAtom × RfcValue)}
    (text : Rfc.JsonText (inputByteArray input) (.object fields)) :
    ∃ root, Document.node document 0#usize = ok (some root) ∧ root.kind = .Object := by
  obtain ⟨gda⟩ := generalDecodeAccepted_of decoded
  have hacc := gda.accepted
  have hroot := gda.rootValue
  have heq := gda.equiv
  generalize gda.wire = wire at hacc heq
  generalize gda.indexed = indexed at hroot heq
  obtain ⟨rfc, ijson, meaning⟩ := accepts_refines_ijson hacc
  have same := json_text_unique ijson.1 text
  subst same
  cases meaning with
  | object rm =>
  cases heq with
  | object perm em =>
  have lt0 := (document_node_bound decoded).1
  cases hroot with
  | scalar _ scalar => cases scalar
  | object found kind _ _ _ _ =>
    refine ⟨_, ?_, kind⟩
    rw [JoseIndexedObject.document_node_eq_some_iff]
    refine ⟨lt0, ?_⟩
    simp only [readNode, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq] at found
    cases h : document.index.nodes.val[0]? with
    | none => simp [h] at found
    | some n =>
      simp [h] at found
      subst found
      exact h

end

/-- The octets `JoseObject` reads are the decoder's input. -/
theorem wire_bytes (input : Slice U8) : JoseProtoSpec.toByteArray input.val = inputByteArray input := by
  apply ByteArray.ext
  simp [JoseProtoSpec.toByteArray, inputByteArray, sourceSuffix]

/-- The shipped parser. -/
abbrev parser (VALUES : Usize) :
    json.ParseObject (indexed.IndexedParser VALUES) (indexed.IndexedObject VALUES) :=
  indexed.IndexedParser.Insts.Fictionet_proto_joseJsonParseObjectIndexedObject VALUES

/-- Decoded view of an object returned by `IndexedParser::object`. -/
structure IndexedView {VALUES : Usize} (bytes : Slice U8) (limits : fictionet_proto_json.Limits)
    (doc : indexed.IndexedObject VALUES) where
  document : fictionet_proto_json.Document VALUES
  members : JoseProtoSpec.Object
  handle : Bytes → Option Usize
  ctx : Ctx bytes limits document doc
  object : JoseProtoSpec.JoseObject bytes.val members
  unique : JoseProtoSpec.NamesUnique members
  member : ∀ fieldName : Slice U8,
    (parser VALUES).JsonObjectInst.member doc bytes fieldName = ok (handle fieldName.val)
  found : ∀ fieldName : Bytes, (handle fieldName).map (nodeValue bytes document.index) =
    JoseProtoSpec.lookup fieldName members

theorem indexed_view {VALUES : Usize} (bytes : Slice U8) (limits : fictionet_proto_json.Limits)
    (doc : indexed.IndexedObject VALUES)
    (parsed : (parser VALUES).object bytes limits = ok (.Ok doc)) :
    Nonempty (IndexedView bytes limits doc) := by
  obtain ⟨document, decoded, ⟨root, rootRun, rootKind⟩, same⟩ :=
    JoseIndexedObject.object_spec bytes limits doc parsed
  have ctx : Ctx bytes limits document doc :=
    ⟨same, document_members decoded, document_opening_origins decoded⟩
  have lt0 : (0#usize).val < document.index.len.val := by
    by_contra out
    rw [← same, obj_node_out same out] at rootRun
    simp at rootRun
  obtain ⟨root', rootRead⟩ := node_room (index := document.index) (lt0.trans_le ctx.members.1)
  have sameRoot : root' = root := by
    have := obj_node_in same lt0 rootRead
    rw [same, rootRun] at this
    simpa using this.symm
  subst sameRoot
  obtain ⟨gda⟩ := generalDecodeAccepted_of decoded
  have hacc := gda.accepted
  have hroot := gda.rootValue
  have heq := gda.equiv
  generalize gda.wire = wire at hacc heq
  generalize gda.indexed = indexed at hroot heq
  cases hroot with
  | scalar found scalar =>
    have := ok_inj (found.symm.trans rootRead)
    subst this
    exact absurd rootKind scalar.noncontainer.1
  | array found kind _ _ _ =>
    have := ok_inj (found.symm.trans rootRead)
    subst this
    rw [rootKind] at kind
    cases kind
  | @object _ node children idx found _ chain owned names decodedMembers =>
  have := ok_inj (found.symm.trans rootRead)
  subst this
  cases heq with
  | @object wms sorted _ perm em =>
  obtain ⟨rfc, ijson, meaning⟩ := accepts_refines_ijson hacc
  cases meaning with
  | @object _ fields rm =>
  have distinct : (wms.map Prod.fst).Nodup := by
    have shape := (ctx.members.2 0#usize node lt0 rootRead).2.2
    simp only [ContainerMembers, rootKind] at shape
    obtain ⟨ms, objectMembers, _⟩ := shape
    have chainSame := objectMembers.chain.unique chain
    subst chainSame
    have idxNames : (idx.map Prod.fst).Nodup := by rw [names]; exact objectMembers.names_distinct
    rw [← equiv_members_names em] at idxNames
    exact (perm.map Prod.fst).nodup_iff.mpr idxNames
  have unique := conv_unique distinct
  have inside : ∀ c ∈ children, c.1.val < document.index.len.val := fun c m => (owned c m).2.1
  refine ⟨{
    document := document, members := wms.map conv, handle := handleOf children,
    ctx := ctx, object := ⟨fields, by rw [wire_bytes]; exact ijson.1, members_rfc rm⟩,
    unique := unique, member := ?_, found := ?_ }⟩
  · intro fieldName
    change indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member doc bytes fieldName = _
    unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member
    simp only [obj_node_in same lt0 rootRead, bind_ok, first_child_eq,
      member_loop_spec ctx rootRead rootKind fieldName chain owned]
  · intro key
    rw [handle_lookup ctx names decodedMembers inside key, ← equiv_members em]
    exact (lookup_perm unique (perm.map conv) key).symm

/-- Full JSON object interpretation of a parsed `IndexedObject`. -/
structure IndexedParses {VALUES : Usize} (bytes : Slice U8) (doc : indexed.IndexedObject VALUES) where
  members : JoseProtoSpec.Object
  value : Usize → JoseProtoSpec.Value
  handle : Bytes → Option Usize
  range : Usize → json.Span
  object : JoseProtoSpec.JoseObject bytes.val members
  unique : JoseProtoSpec.NamesUnique members
  member : ∀ fieldName : Slice U8,
    (parser VALUES).JsonObjectInst.member doc bytes fieldName = ok (handle fieldName.val)
  found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members
  kind : ∀ i, ∃ k : json.Kind, (parser VALUES).JsonObjectInst.kind doc i = ok k ∧
    match value i with
    | .text _ => k = .String
    | .number _ => k = .Number
    | .texts _ => k = .Array
    | .bool _ => k ≠ .String ∧ k ≠ .Number
    | .other => k ≠ .String ∧ k ≠ .Number
  strings : ∀ i, (parser VALUES).JsonObjectInst.kind doc i = ok .Array →
    (parser VALUES).JsonObjectInst.strings doc i =
      ok (match value i with | .texts _ => true | _ => false)
  span : ∀ i, (parser VALUES).JsonObjectInst.span doc i = ok (range i)
  stringEq : ∀ (i : Usize) (query : Slice U8),
    (parser VALUES).JsonObjectInst.string_eq doc bytes i query =
      ok (decide (value i = .text query.val))
  hasString : ∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
    (parser VALUES).JsonObjectInst.has_string doc bytes i query = ok true → query.val ∈ ss
  copyText : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
    (parser VALUES).JsonObjectInst.copy_text doc bytes i output = ok (.Ok n, final) →
    final.length = output.length ∧ n.val ≤ output.length ∧
      value i = .text (final.val.take n.val)
  element : ∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r,
    (parser VALUES).JsonObjectInst.element doc i k = ok r ∧ r.map value = (ss[k.val]?).map .text
  numberOrder : ∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
    (parser VALUES).JsonObjectInst.number_order doc bytes i now =
      ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater))

theorem indexed_parses {VALUES : Usize} (bytes : Slice U8) (limits : fictionet_proto_json.Limits)
    (doc : indexed.IndexedObject VALUES)
    (parsed : (parser VALUES).object bytes limits = ok (.Ok doc)) :
    Nonempty (IndexedParses bytes doc) := by
  obtain ⟨v⟩ := indexed_view bytes limits doc parsed
  exact ⟨{
    members := v.members, value := nodeValue bytes v.document.index, handle := v.handle,
    range := fun i => Classical.choose (span_total v.ctx i), object := v.object, unique := v.unique,
    member := v.member, found := v.found, kind := kind_spec v.ctx, strings := strings_spec v.ctx,
    span := fun i => Classical.choose_spec (span_total v.ctx i), stringEq := string_eq_spec v.ctx,
    hasString := has_string_spec v.ctx, copyText := copy_text_spec v.ctx,
    element := element_spec v.ctx, numberOrder := number_order_spec v.ctx }⟩

/-- The JSON facts the JWK readers use, with `copy_text` succeeding when the
output has room. -/
structure IndexedJwk {VALUES : Usize} (bytes : Slice U8) (doc : indexed.IndexedObject VALUES) where
  members : JoseProtoSpec.Object
  value : Usize → JoseProtoSpec.Value
  handle : Bytes → Option Usize
  object : JoseProtoSpec.JoseObject bytes.val members
  unique : JoseProtoSpec.NamesUnique members
  member : ∀ fieldName : Slice U8,
    (parser VALUES).JsonObjectInst.member doc bytes fieldName = ok (handle fieldName.val)
  found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members
  stringEq : ∀ (i : Usize) (query : Slice U8),
    (parser VALUES).JsonObjectInst.string_eq doc bytes i query =
      ok (decide (value i = .text query.val))
  copyText : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
    (parser VALUES).JsonObjectInst.copy_text doc bytes i output = ok (.Ok n, final) →
    final.length = output.length ∧ n.val ≤ output.length ∧
      value i = .text (final.val.take n.val)
  copyComplete : ∀ (i : Usize) (t : Bytes) (output : Slice U8), value i = .text t →
    t.length ≤ output.val.length →
    ∃ n final, (parser VALUES).JsonObjectInst.copy_text doc bytes i output = ok (.Ok n, final)

theorem indexed_jwk {VALUES : Usize} (bytes : Slice U8) (limits : fictionet_proto_json.Limits)
    (doc : indexed.IndexedObject VALUES)
    (parsed : (parser VALUES).object bytes limits = ok (.Ok doc)) :
    Nonempty (IndexedJwk bytes doc) := by
  obtain ⟨v⟩ := indexed_view bytes limits doc parsed
  exact ⟨{
    members := v.members, value := nodeValue bytes v.document.index, handle := v.handle,
    object := v.object, unique := v.unique, member := v.member, found := v.found,
    stringEq := string_eq_spec v.ctx, copyText := copy_text_spec v.ctx,
    copyComplete := fun i t output text room => copy_text_complete v.ctx i t text output room }⟩

end JoseIndexedParser
