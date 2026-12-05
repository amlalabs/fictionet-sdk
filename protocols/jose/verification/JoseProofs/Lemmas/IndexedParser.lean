module

public import FictionetProtoJose
public import JoseProofs.Lemmas.IndexedText
public import JoseProofs.Lemmas.IndexedObject
public import JoseProofs.Lemmas.IndexedMeaning
public import JsonProofs.Lemmas.IndexedAcceptance
public import JsonProofs.Lemmas.IndexedMeaning
public import JsonProofs.Lemmas.ParserMembers
public import JsonProofs.Top.NumberOrder
public import JsonProofs.Lemmas.ValueProgress
import all JsonProofs.Lemmas.CanonicalWireTrace

/-!
# The shipped indexed parser reads the RFC 8259 object

`IndexedParser` is the JSON parser `verify_jws`, `verify_jwt`, `decode_jwk`
and `decode_public_jwk` use. It decodes with `fictionet_proto_json::decode`,
which `protocols/json` proves: a decoded document is an I-JSON text whose
RFC 8259 value the decoder's index describes (`general_decode_accepts`,
`accepts_refines_ijson`, `IndexedValue`). From those theorems:

* `indexed_parses`: every object `IndexedParser::object` returns is the
  RFC 8259 object `JoseObject` of its input, with unique names; and its
  `member`, `kind`, `strings`, `span`, `string_eq`, `has_string`,
  `copy_text`, `element` and `number_order` are that object's lookups,
  kinds, string comparisons and copies, array elements and exact number
  comparisons. These are the parser hypotheses of the JOSE theorems.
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
  rw [same]
  unfold Document.node
  have inside : ¬ j ≥ document.index.len := by scalar_tac
  simp only [inside, ite_false]
  simp only [readNode] at read
  simp [read]

theorem obj_node_out (same : ∀ j, indexed.IndexedObject.node obj j = Document.node document j)
    {j : Usize} (ge : ¬ j.val < document.index.len.val) :
    indexed.IndexedObject.node obj j = ok none := by
  rw [same]
  unfold Document.node
  have outside : j ≥ document.index.len := by scalar_tac
  simp [outside]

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

/-- What a slot's node and value look like, by the node's kind. -/
theorem view {index : parse.Index VALUES} {i : Usize} {v : JsonProtoSpec.Value} {node : Node}
    (meaning : IndexedValue input index i v) (read : readNode index i = ok node) :
    (∃ chars first, v = .string chars ∧ node.kind = .String ∧ node.span.start + 1#usize = ok first ∧
      NameScalars input first chars) ∨
    (∃ d, v = .number d ∧ node.kind = .Number ∧
      generalNumber (numberSpanChars input node.span.start.val node.span.end.val) = some d) ∨
    (∃ children items, v = .array items ∧ node.kind = .Array ∧ SiblingChain index node.first children ∧
      (∀ c ∈ children, OwnedChild index i c) ∧ List.Forall₂ (IndexedValue input index) children items) ∨
    (node.kind ≠ .String ∧ node.kind ≠ .Number ∧ node.kind ≠ .Array ∧ stringText v = none ∧
      (joseOf v = .other ∨ ∃ b, joseOf v = .bool b)) := by
  cases meaning with
  | scalar found scalar =>
    have same := ok_inj (found.symm.trans read)
    subst same
    cases scalar with
    | null kind => exact .inr (.inr (.inr ⟨by simp [kind], by simp [kind], by simp [kind], rfl, .inl rfl⟩))
    | false kind => exact .inr (.inr (.inr ⟨by simp [kind], by simp [kind], by simp [kind], rfl, .inr ⟨_, rfl⟩⟩))
    | true kind => exact .inr (.inr (.inr ⟨by simp [kind], by simp [kind], by simp [kind], rfl, .inr ⟨_, rfl⟩⟩))
    | number kind number => exact .inr (.inl ⟨_, rfl, kind, number⟩)
    | string kind advance names => exact .inl ⟨_, _, rfl, kind, advance, names⟩
  | array found kind chain owned decoded =>
    have same := ok_inj (found.symm.trans read)
    subst same
    exact .inr (.inr (.inl ⟨_, _, rfl, kind, chain, owned, decoded⟩))
  | object found kind _ _ _ _ =>
    have same := ok_inj (found.symm.trans read)
    subst same
    exact .inr (.inr (.inr ⟨by simp [kind], by simp [kind], by simp [kind], rfl, .inl rfl⟩))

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

/-- A slot is unoccupied, or it has a node and a value. -/
theorem slot (ctx : Ctx input limits document obj) (i : Usize) :
    (¬ i.val < document.index.len.val ∧ indexed.IndexedObject.node obj i = ok none ∧
      nodeValue input document.index i = .other) ∨
    (∃ node v, i.val < document.index.len.val ∧ indexed.IndexedObject.node obj i = ok (some node) ∧
      readNode document.index i = ok node ∧ IndexedValue input document.index i v ∧
      nodeValue input document.index i = joseOf v) := by
  by_cases lt : i.val < document.index.len.val
  · obtain ⟨node, v, read, meaning⟩ := occupied ctx.members ctx.origins lt
    exact .inr ⟨node, v, lt, obj_node_in ctx.same lt read, read, meaning, nodeValue_eq lt meaning⟩
  · exact .inl ⟨lt, obj_node_out ctx.same lt, nodeValue_out lt⟩

theorem kind_spec (ctx : Ctx input limits document obj) (i : Usize) :
    ∃ k : json.Kind, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.kind obj i = ok k ∧
      match nodeValue input document.index i with
      | .text _ => k = .String
      | .number _ => k = .Number
      | .texts _ => k = .Array
      | .bool _ => k ≠ .String ∧ k ≠ .Number
      | .other => k ≠ .String ∧ k ≠ .Number := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.kind
  rcases slot ctx i with ⟨_, hn, hv⟩ | ⟨node, v, _, hn, read, meaning, hv⟩
  · refine ⟨.Other, by simp [hn], ?_⟩
    rw [hv]
    simp
  · rcases view meaning read with ⟨chars, first, rfl, hk, _, _⟩ | ⟨d, rfl, hk, _⟩ |
        ⟨children, items, rfl, hk, _⟩ | ⟨nS, nN, nA, _, jv⟩
    · exact ⟨.String, by simp [hn, Node.impl.kind, hk], by rw [hv]; simp [joseOf]⟩
    · exact ⟨.Number, by simp [hn, Node.impl.kind, hk], by rw [hv]; simp [joseOf]⟩
    · refine ⟨.Array, by simp [hn, Node.impl.kind, hk], ?_⟩
      rw [hv, joseOf_array]
      cases (items.mapM stringText) <;> simp
    · have other : (do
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
        cases hk : node.kind <;> simp_all [Node.impl.kind]
      refine ⟨.Other, by rw [hn]; exact other, ?_⟩
      rcases jv with h | ⟨b, h⟩ <;> rw [hv, h] <;> simp

theorem span_total (ctx : Ctx input limits document obj) (i : Usize) :
    ∃ r, indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.span obj i = ok r := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.span
  rcases slot ctx i with ⟨_, hn, _⟩ | ⟨node, v, _, hn, _⟩
  · exact ⟨{ start := 0#usize, «end» := 0#usize }, by simp [hn]⟩
  · exact ⟨{ start := node.span.start, «end» := node.span.end }, by simp [hn, Node.impl.span]⟩

theorem string_eq_spec (ctx : Ctx input limits document obj) (i : Usize) (query : Slice U8) :
    indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.string_eq obj input i query =
      ok (decide (nodeValue input document.index i = .text query.val)) := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.string_eq
  rcases slot ctx i with ⟨_, hn, hv⟩ | ⟨node, v, _, hn, read, meaning, hv⟩
  · simp [hn, hv]
  · rcases view meaning read with ⟨chars, first, rfl, hk, advance, names⟩ | ⟨d, rfl, hk, _⟩ |
        ⟨children, items, rfl, hk, _⟩ | ⟨nS, nN, nA, _, jv⟩
    · have compared := text_eq_spec names query
      simp only [hn, Node.impl.kind, hk, Node.impl.span, bind_ok, ite_true, advance, compared, hv,
        joseOf, textOfChars, ← textOctets, JoseProtoSpec.Value.text.injEq]
      simp only [ok.injEq, decide_eq_decide]
      exact eq_comm
    · simp [hn, Node.impl.kind, hk, hv, joseOf]
    · have notText : decide (nodeValue input document.index i = .text query.val) = false := by
        rw [hv, joseOf_array]
        cases (items.mapM stringText) <;> simp
      rw [notText]
      simp [hn, Node.impl.kind, hk]
    · have notString : ∀ t, nodeValue input document.index i ≠ .text t := by
        intro t same
        rcases jv with h | ⟨b, h⟩ <;> rw [hv, h] at same <;> cases same
      have result : decide (nodeValue input document.index i = .text query.val) = false := by
        simpa using notString query.val
      rw [result]
      cases hk : node.kind <;> simp_all [Node.impl.kind]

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
    rcases view meaning read with ⟨chars, first, rfl, hk, _, _⟩ | ⟨d, rfl, hk, _⟩ |
        ⟨children, items, rfl, hk, _⟩ | ⟨nS, nN, nA, noText, _⟩
    · simp only [hn, Node.impl.kind, hk, bind_ok, ite_true, next_sibling_eq,
        ih (fun c m => inside c (by simp [m])) restDecoded, List.mapM_cons, stringText]
      cases (others.mapM stringText) <;> rfl
    · simp [hn, Node.impl.kind, hk, List.mapM_cons, stringText]
    · simp [hn, Node.impl.kind, hk, List.mapM_cons, stringText]
    · have result : (List.mapM stringText (item :: others)).isSome = false := by
        simp [List.mapM_cons, noText]
      rw [result]
      cases hk : node.kind <;> simp_all [Node.impl.kind]

theorem strings_spec (ctx : Ctx input limits document obj) (i : Usize)
    (array : indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.kind obj i = ok .Array) :
    indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.strings obj i =
      ok (match nodeValue input document.index i with | .texts _ => true | _ => false) := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.kind at array
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.strings
  rcases slot ctx i with ⟨_, hn, hv⟩ | ⟨node, v, _, hn, read, meaning, hv⟩
  · simp [hn] at array
  · rcases view meaning read with ⟨chars, first, rfl, hk, _, _⟩ | ⟨d, rfl, hk, _⟩ |
        ⟨children, items, rfl, hk, chain, owned, decoded⟩ | ⟨nS, nN, nA, _, _⟩
    · simp [hn, Node.impl.kind, hk] at array
    · simp [hn, Node.impl.kind, hk] at array
    · have inside : ∀ c ∈ children, c.val < document.index.len.val := fun c m => (owned c m).2.1
      simp only [hn, bind_ok, first_child_eq, strings_loop_spec ctx chain inside decoded, hv,
        joseOf_array]
      cases (items.mapM stringText) <;> rfl
    · cases hk : node.kind <;> simp_all [Node.impl.kind]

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
  rcases slot ctx i with ⟨_, _, hv⟩ | ⟨node, v, _, hn, read, meaning, hv⟩
  · rw [hv] at texts; cases texts
  · rw [hv] at texts
    obtain ⟨items, rfl, itemTexts⟩ := texts_of texts
    rcases view meaning read with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨children, items', same, hk, chain, owned, decoded⟩ |
        ⟨_, _, _, _, jv⟩
    · cases h
    · cases h
    · cases same
      have inside : ∀ c ∈ children, c.val < document.index.len.val := fun c m => (owned c m).2.1
      simp only [hn, bind_ok, first_child_eq] at run
      exact has_string_loop_spec ctx query chain inside decoded itemTexts run
    · rcases jv with h | ⟨b, h⟩ <;> rw [texts] at h <;> cases h

theorem copy_text_spec (ctx : Ctx input limits document obj) (i : Usize) (output final : Slice U8)
    (n : Usize)
    (run : indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.copy_text obj input i output =
      ok (.Ok n, final)) :
    final.length = output.length ∧ n.val ≤ output.length ∧
      nodeValue input document.index i = .text (final.val.take n.val) := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.copy_text at run
  rcases slot ctx i with ⟨_, hn, _⟩ | ⟨node, v, _, hn, read, meaning, hv⟩
  · simp [hn] at run
  · rcases view meaning read with ⟨chars, first, rfl, hk, advance, names⟩ | ⟨d, rfl, hk, _⟩ |
        ⟨children, items, rfl, hk, _⟩ | ⟨nS, nN, nA, _, _⟩
    · obtain ⟨r, out, copyRun, outLen, written⟩ := copy_utf8_spec names output
      simp only [hn, Node.impl.kind, hk, Node.impl.span, bind_ok, ite_true, advance, copyRun,
        ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      obtain ⟨nVal, taken⟩ := written n rfl
      have fits : n.val ≤ out.val.length := by
        have := congrArg List.length taken
        simp only [List.length_take] at this
        omega
      refine ⟨outLen, by simp only [Slice.length] at outLen ⊢; omega, ?_⟩
      rw [hv, taken, textOctets]
      rfl
    · simp [hn, Node.impl.kind, hk] at run
    · simp [hn, Node.impl.kind, hk] at run
    · cases hk : node.kind <;> simp_all [Node.impl.kind]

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
  rcases slot ctx i with ⟨_, _, hv⟩ | ⟨node, v, _, hn, read, meaning, hv⟩
  · rw [hv] at texts; cases texts
  · rw [hv] at texts
    obtain ⟨items, rfl, itemTexts⟩ := texts_of texts
    rcases view meaning read with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨children, items', same, hk, chain, owned, decoded⟩ |
        ⟨_, _, _, _, jv⟩
    · cases h
    · cases h
    · cases same
      have inside : ∀ c ∈ children, c.val < document.index.len.val := fun c m => (owned c m).2.1
      refine ⟨children[k.val]?, ?_, ?_⟩
      · simp only [hn, bind_ok, first_child_eq, element_loop_spec ctx k chain inside 0#usize (by simp)]
        simp
      · rw [element_values ctx inside decoded, texts_values itemTexts]
    · rcases jv with h | ⟨b, h⟩ <;> rw [texts] at h <;> cases h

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

theorem number_order_spec (ctx : Ctx input limits document obj) (i : Usize) (q : Rat) (now : U64)
    (number : nodeValue input document.index i = .number q) :
    indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.number_order obj input i now =
      ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater)) := by
  unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.number_order
  rcases slot ctx i with ⟨_, _, hv⟩ | ⟨node, v, lt, hn, read, meaning, hv⟩
  · rw [hv] at number; cases number
  · rw [hv] at number
    rcases view meaning read with ⟨_, _, rfl, _⟩ | ⟨d, rfl, hk, decimal⟩ | ⟨_, items, rfl, _⟩ |
        ⟨_, _, _, _, jv⟩
    · simp [joseOf] at number
    · simp only [joseOf, JoseProtoSpec.Value.number.injEq] at number
      subst number
      obtain ⟨depth, parsed, valueRead, kindMatch, endMatch⟩ := (ctx.origins i node lt read).1.value
      have valueEnd := value_end_read valueRead
      rw [kindMatch, endMatch (by simp [hk]) (by simp [hk]), hk] at valueEnd
      obtain ⟨scanned, scan, ending⟩ := number_value_scan valueEnd
      have compared := compare_number_scanned scan (by rw [ending]; exact decimal) now
      simp only [hn, Node.impl.kind, hk, Node.impl.span, bind_ok, ite_true, compared,
        decimal_rational, order_eq]
    · rw [joseOf_array] at number
      cases hm : items.mapM stringText <;> rw [hm] at number <;> cases number
    · rcases jv with h | ⟨b, h⟩ <;> rw [number] at h <;> cases h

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
    obtain ⟨_, lt, n, read, parent⟩ := owned (current, key) (by simp)
    have same : n = node := ok_inj (read.symm.trans lookup)
    subst same
    have hn := obj_node_in ctx.same lt read
    have placement := (ctx.origins current n lt read).2
    have named : n.name.start ≠ n.name.end :=
      (placement.child root (by rw [parent]; exact rootRead)).mpr rootKind
    have nameRun : Node.impl.name n = ok (some n.name) := by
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
  rcases slot ctx i with ⟨_, _, hv⟩ | ⟨node, v, _, hn, read, meaning, hv⟩
  · rw [hv] at text; cases text
  · rw [hv] at text
    rcases view meaning read with ⟨chars, first, rfl, hk, advance, names⟩ | ⟨_, rfl, _⟩ |
        ⟨_, items, rfl, _⟩ | ⟨_, _, _, _, jv⟩
    · simp only [joseOf, textOfChars, JoseProtoSpec.Value.text.injEq] at text
      subst text
      obtain ⟨n, final, run⟩ := copy_utf8_loop_ok names output 0#usize (by
        rw [textOctets]; simpa using room)
      refine ⟨n, final, ?_⟩
      simp only [hn, Node.impl.kind, hk, Node.impl.span, bind_ok, ite_true, advance,
        indexed.copy_utf8, run]
    · simp [joseOf] at text
    · rw [joseOf_array] at text
      cases hm : items.mapM stringText <;> rw [hm] at text <;> cases text
    · rcases jv with h | ⟨b, h⟩ <;> rw [text] at h <;> cases h

/-- When the decoded value is an object, the root node is one. -/
theorem root_object {VALUES : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {document : fictionet_proto_json.Document VALUES}
    (decoded : fictionet_proto_json.decode VALUES input limits = ok (.Ok document))
    {fields : List (List StringAtom × RfcValue)}
    (text : Rfc.JsonText (inputByteArray input) (.object fields)) :
    ∃ root, Document.node document 0#usize = ok (some root) ∧ root.kind = .Object := by
  obtain ⟨wire, indexed, accepted, rootValue, equiv⟩ := general_decode_accepts decoded
  obtain ⟨rfc, ijson, meaning⟩ := accepts_refines_ijson accepted
  have same := json_text_unique ijson.1 text
  subst same
  cases meaning with
  | object rm =>
  cases equiv with
  | object perm em =>
  have lt0 := (document_node_bound decoded).1
  cases rootValue with
  | scalar _ scalar => cases scalar
  | object found kind _ _ _ _ =>
    refine ⟨_, ?_, kind⟩
    unfold Document.node
    have inside : ¬ (0#usize) ≥ document.index.len := by scalar_tac
    simp only [readNode] at found
    simp [inside, found]

end

/-- The octets `JoseObject` reads are the decoder's input. -/
theorem wire_bytes (input : Slice U8) : JoseProtoSpec.toByteArray input.val = inputByteArray input := by
  apply ByteArray.ext
  simp [JoseProtoSpec.toByteArray, inputByteArray, sourceSuffix]

/-- The shipped parser. -/
abbrev parser (VALUES : Usize) :
    json.ParseObject (indexed.IndexedParser VALUES) (indexed.IndexedObject VALUES) :=
  indexed.IndexedParser.Insts.Fictionet_proto_joseJsonParseObjectIndexedObject VALUES

/-- What an object `IndexedParser::object` returns is: the decoder's nodes
(`Ctx`), the RFC 8259 object `JoseObject` of the input with unique names,
and `member` finding a member by name, at a slot whose value is the one
`lookup` gives. -/
theorem indexed_view {VALUES : Usize} (bytes : Slice U8) (limits : fictionet_proto_json.Limits)
    (doc : indexed.IndexedObject VALUES)
    (parsed : (parser VALUES).object bytes limits = ok (.Ok doc)) :
    ∃ (document : fictionet_proto_json.Document VALUES) (members : JoseProtoSpec.Object)
      (handle : Bytes → Option Usize),
      Ctx bytes limits document doc ∧
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8,
        (parser VALUES).JsonObjectInst.member doc bytes fieldName = ok (handle fieldName.val)) ∧
      (∀ fieldName : Bytes, (handle fieldName).map (nodeValue bytes document.index) =
        JoseProtoSpec.lookup fieldName members) := by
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
  obtain ⟨wire, indexed, accepted, rootValue, equiv⟩ := general_decode_accepts decoded
  cases rootValue with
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
  cases equiv with
  | @object wms sorted _ perm em =>
  obtain ⟨rfc, ijson, meaning⟩ := accepts_refines_ijson accepted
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
  refine ⟨document, wms.map conv, handleOf children, ctx, ⟨fields, ?_, members_rfc rm⟩, unique, ?_, ?_⟩
  · rw [wire_bytes]
    exact ijson.1
  · intro fieldName
    change indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member doc bytes fieldName = _
    unfold indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member
    simp only [obj_node_in same lt0 rootRead, bind_ok, first_child_eq,
      member_loop_spec ctx rootRead rootKind fieldName chain owned]
  · intro key
    rw [handle_lookup ctx names decodedMembers inside key, ← equiv_members em]
    exact (lookup_perm unique (perm.map conv) key).symm


/-- RFC 8259 and RFC 7493 through `protocols/json`'s decoder theorems; RFC 7515
§10.13 (names compared as UTF-8 after escape processing). Every object the
shipped `IndexedParser::object` returns is the RFC 8259 object `JoseObject`
of its input, with unique names, and its lookups, kinds, spans, string
comparisons and copies, array elements and exact number comparisons are that
object's: the JSON hypotheses of the JOSE theorems hold for it. -/
theorem indexed_parses {VALUES : Usize} (bytes : Slice U8) (limits : fictionet_proto_json.Limits)
    (doc : indexed.IndexedObject VALUES)
    (parsed : (parser VALUES).object bytes limits = ok (.Ok doc)) :
    ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
      (handle : Bytes → Option Usize) (range : Usize → json.Span),
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8,
        (parser VALUES).JsonObjectInst.member doc bytes fieldName = ok (handle fieldName.val)) ∧
      (∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members) ∧
      (∀ i, ∃ k : json.Kind, (parser VALUES).JsonObjectInst.kind doc i = ok k ∧
        match value i with
        | .text _ => k = .String
        | .number _ => k = .Number
        | .texts _ => k = .Array
        | .bool _ => k ≠ .String ∧ k ≠ .Number
        | .other => k ≠ .String ∧ k ≠ .Number) ∧
      (∀ i, (parser VALUES).JsonObjectInst.kind doc i = ok .Array →
        (parser VALUES).JsonObjectInst.strings doc i =
          ok (match value i with | .texts _ => true | _ => false)) ∧
      (∀ i, (parser VALUES).JsonObjectInst.span doc i = ok (range i)) ∧
      (∀ (i : Usize) (query : Slice U8), (parser VALUES).JsonObjectInst.string_eq doc bytes i query =
        ok (decide (value i = .text query.val))) ∧
      (∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
        (parser VALUES).JsonObjectInst.has_string doc bytes i query = ok true → query.val ∈ ss) ∧
      (∀ (i : Usize) (output final : Slice U8) (n : Usize),
        (parser VALUES).JsonObjectInst.copy_text doc bytes i output = ok (.Ok n, final) →
        final.length = output.length ∧ n.val ≤ output.length ∧
          value i = .text (final.val.take n.val)) ∧
      (∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r,
        (parser VALUES).JsonObjectInst.element doc i k = ok r ∧ r.map value = (ss[k.val]?).map .text) ∧
      (∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
        (parser VALUES).JsonObjectInst.number_order doc bytes i now =
          ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater))) := by
  obtain ⟨document, members, handle, ctx, object, unique, member, found⟩ :=
    indexed_view bytes limits doc parsed
  exact ⟨members, nodeValue bytes document.index, handle,
    fun i => Classical.choose (span_total ctx i), object, unique, member, found,
    kind_spec ctx, strings_spec ctx, fun i => Classical.choose_spec (span_total ctx i),
    string_eq_spec ctx, has_string_spec ctx, copy_text_spec ctx, element_spec ctx,
    number_order_spec ctx⟩

/-- The JSON facts the JWK readers use, with `copy_text` succeeding when the
output has room. -/
theorem indexed_jwk {VALUES : Usize} (bytes : Slice U8) (limits : fictionet_proto_json.Limits)
    (doc : indexed.IndexedObject VALUES)
    (parsed : (parser VALUES).object bytes limits = ok (.Ok doc)) :
    ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
      (handle : Bytes → Option Usize),
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8,
        (parser VALUES).JsonObjectInst.member doc bytes fieldName = ok (handle fieldName.val)) ∧
      (∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members) ∧
      (∀ (i : Usize) (query : Slice U8), (parser VALUES).JsonObjectInst.string_eq doc bytes i query =
        ok (decide (value i = .text query.val))) ∧
      (∀ (i : Usize) (output final : Slice U8) (n : Usize),
        (parser VALUES).JsonObjectInst.copy_text doc bytes i output = ok (.Ok n, final) →
        final.length = output.length ∧ n.val ≤ output.length ∧
          value i = .text (final.val.take n.val)) ∧
      (∀ (i : Usize) (t : Bytes) (output : Slice U8), value i = .text t →
        t.length ≤ output.val.length →
        ∃ n final, (parser VALUES).JsonObjectInst.copy_text doc bytes i output = ok (.Ok n, final)) := by
  obtain ⟨document, members, handle, ctx, object, unique, member, found⟩ :=
    indexed_view bytes limits doc parsed
  exact ⟨members, nodeValue bytes document.index, handle, object, unique, member, found,
    string_eq_spec ctx, copy_text_spec ctx, fun i t output text room =>
      copy_text_complete ctx i t text output room⟩

end JoseIndexedParser
