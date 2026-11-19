module

public import JoseJsonLexemes
public import JoseSnapshotCodec
public import JoseIndexedHeader
public import JoseIndexedWork
public import JoseJwkDecodeCodec
public import JoseSharedBase64Decode
public import JsonProtoSpec.StringScan
public import JsonProtoSpec.Interface

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json fictionet_proto_jose
open Wire (Bytes)
open JoseAsciiAgreement (DecodedSpelling IsAscii)
open JoseIndexedAgreement (nodeAt quotedInterior SiblingChain MemberChecks MemberSpellings DisjointNames)
open JoseJsonNames (nameBytes)

namespace JoseCodec

/-- A recorded string occupies its opening quote, body and closing quote.
Its decoded bytes come from the shared lexer's scalar sequence. -/
def QuotedSpan (source : Slice U8) (span : Span) (text : Bytes) : Prop :=
  span.start.val + 2 ≤ span.end.val ∧ span.end.val ≤ source.val.length ∧
    DecodedSpelling (quotedInterior source span) text

theorem parsed_quoted_span {source : Slice U8} {span : Span} {limits : Limits}
    (read : parse.string source span.start limits .Alternate = ok (.Ok span.end)) :
    ∃ first chars, span.start + 1#usize = ok first ∧ JsonProtoSpec.NameScalars source first chars ∧
      QuotedSpan source span (nameBytes chars) := by
  obtain ⟨first, chars, opens, nameScalars, spelling⟩ := JoseJsonNames.parsed_name_spelling read
  have scanned := JsonProtoSpec.scan_string_spec source span.start limits.string_bytes_max
  cases run : lex.scan_string source span.start limits.string_bytes_max with
  | div => simp [run] at scanned
  | vis => simp [run] at scanned
  | ret result =>
    cases result with
    | Err error =>
      simp [parse.string, run, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
    | Ok pair =>
      obtain ⟨ending, spellingMode⟩ := pair
      have same : ending = span.end := by
        cases spellingMode <;> simpa [parse.string, run, parse.check_spelling,
          core.result.Result.Insts.CoreOpsTry.branch] using read
      subst ending
      rw [run, WP.spec_ok] at scanned
      obtain ⟨_, within, bodyStart, _, _, _, advance, body, _⟩ := scanned
      have offset := UScalar.add_equiv span.start 1#usize
      rw [advance] at offset
      have firstPosition : bodyStart.val = span.start.val + 1 := offset.2.1
      have work := body.work
      exact ⟨first, chars, opens, nameScalars, by omega, within, spelling⟩

/-- The decoded value of a string token is the UTF-8 of its Unicode scalar
sequence. The scanner bounds and validates the whole span separately. -/
def ScalarText (source : Slice U8) (span : Span) (text : Bytes) : Prop :=
  ∃ first chars, span.start + 1#usize = ok first ∧ JsonProtoSpec.NameScalars source first chars ∧
    text = nameBytes chars

theorem ScalarText.unique {source : Slice U8} {span : Span} {left right : Bytes}
    (first : ScalarText source span left) (second : ScalarText source span right) : left = right := by
  obtain ⟨a, xs, opens, first, rfl⟩ := first
  obtain ⟨b, ys, starts, second, rfl⟩ := second
  have eq := ok_injective (opens.symm.trans starts)
  subst b
  rw [first.unique second]

noncomputable def spanText (source : Slice U8) (span : Span) : Bytes := by
  classical
  exact if h : ∃ text, ScalarText source span text then Classical.choose h else []

theorem span_text_of_scalars {source : Slice U8} {span : Span} {text : Bytes}
    (meaning : ScalarText source span text) : spanText source span = text := by
  classical
  have h : ∃ value, ScalarText source span value := ⟨text, meaning⟩
  simp only [spanText, dite_eq_left h]
  exact (Classical.choose_spec h).unique meaning

theorem parsed_span_text {source : Slice U8} {span : Span} {limits : Limits}
    (read : parse.string source span.start limits .Alternate = ok (.Ok span.end)) :
    ScalarText source span (spanText source span) ∧ QuotedSpan source span (spanText source span) := by
  obtain ⟨first, chars, opens, scalars, quoted⟩ := parsed_quoted_span read
  have meaning : ScalarText source span (nameBytes chars) := ⟨first, chars, opens, scalars, rfl⟩
  rw [span_text_of_scalars meaning]
  exact ⟨meaning, quoted⟩

/-- The shared index orders decoded Unicode scalar sequences. Mapping an
ordered chain to the JOSE UTF-8 representation preserves distinctness. -/
theorem snapshot_ordered_names {source : Slice U8} {children : List (Usize × Node)}
    {members : List (Usize × List Char)}
    (aligned : List.Forall₂ (fun child member => child.1 = member.1 ∧
      ∃ start, child.2.name.start + 1#usize = ok start ∧ JsonProtoSpec.NameScalars source start member.2)
      children members)
    (ordered : (members.map Prod.snd).Pairwise JsonProtoSpec.NameBefore) :
    (children.map fun entry => spanText source entry.2.name).Nodup := by
  have same : children.map (fun entry => spanText source entry.2.name) = (members.map Prod.snd).map nameBytes := by
    clear ordered
    induction aligned with
    | nil => rfl
    | cons semantic _ ih =>
      obtain ⟨_, start, opens, scalars⟩ := semantic
      have read := span_text_of_scalars ⟨start, _, opens, scalars, rfl⟩
      simp only [List.map_cons, read, ih]
  rw [same]
  exact (JsonProtoSpec.ordered_names_distinct ordered).map JoseJsonNames.nameBytes_injective

/-- Each successful JOSE snapshot gives the translated parser's lexical
and parent witnesses for its own occupied handles. -/
theorem snapshot_lexemes {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity}
    (read : indexed.object capacity source limits = ok (.Ok doc)) :
    doc.count.val ≤ capacity.val ∧
    (∀ i node, nodeAt doc i = some node → JoseJsonLexemes.ValueRead source limits node) ∧
    (∀ i node, nodeAt doc i = some node → i.val ≠ 0 → node.parent.val < i.val ∧
      ∃ parent, nodeAt doc node.parent = some parent ∧ JoseJsonLexemes.Container parent.kind ∧
        JoseJsonLexemes.NameRead source limits parent.kind node.name) ∧
    (∀ i j earlier later, nodeAt doc i = some earlier → nodeAt doc j = some later → i.val < j.val →
      later.name.start.val < later.name.end.val → earlier.name.end.val ≤ later.name.start.val) := by
  obtain ⟨document, root, decoded, rootRead, kind⟩ := (translated_object_acceptance capacity source limits).mp
    ⟨doc, read⟩
  obtain ⟨_, _, found, accessor, stored⟩ := translated_json_root decoded
  have sameRoot : found = root := Option.some.inj (ok_injective (accessor.symm.trans rootRead))
  subst found
  obtain ⟨snapshot, evaluated, _, _, fits, _, copied⟩ := translated_object_snapshot decoded stored kind
  have same := core.result.Result.Ok.inj (ok_injective (evaluated.symm.trans read))
  subst snapshot
  have valid := JoseJsonLexemes.decoded_origins decoded
  have occupied (i : Usize) (node : Node) (found : nodeAt doc i = some node) :
      i.val < document.index.len.val ∧ document.index.nodes.val[i.val]? = some node := by
    rw [copied] at found
    split at found
    · exact ⟨by assumption, found⟩
    · simp at found
  refine ⟨fits, ?_, ?_, ?_⟩
  · intro i node found
    exact valid.value i.val node (occupied i node found).1 (occupied i node found).2
  · intro i node found nonroot
    obtain ⟨inUse, stored⟩ := occupied i node found
    obtain ⟨earlier, parent, saved, container, lexical⟩ := valid.parent i.val node inUse nonroot stored
    exact ⟨earlier, parent, by rw [copied, ite_eq_left (earlier.trans inUse), saved], container, lexical⟩
  · intro i j earlier later a b insertionOrder named
    obtain ⟨_, provisionedEarlier⟩ := occupied i earlier a
    obtain ⟨bounded, provisionedLater⟩ := occupied j later b
    exact valid.ordered i.val j.val earlier later insertionOrder bounded provisionedEarlier provisionedLater named

noncomputable def headerValue {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (source : Slice U8) (i : Usize) : JoseProtoSpec.Value :=
  match nodeAt doc i with
  | some node => match node.kind with
    | .String => .text (spanText source node.span)
    | _ => .other
  | none => .other

/-- Every occupied JSON string projects to the exact UTF-8 decoded by
the lexer. Other header values need only their member presence. -/
theorem snapshot_string_values {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    IndexedStringValues doc source (headerValue doc source) := by
  have ⟨_, lexical, _⟩ := snapshot_lexemes parsed
  intro i
  cases found : nodeAt doc i with
  | none => simp [headerValue, found]
  | some node =>
    cases kind : node.kind
    case String =>
      simp only [headerValue, found, kind]
      exact ⟨_, rfl, (parsed_span_text ((lexical i node found).1 kind)).2⟩
    all_goals simp [headerValue, found, kind]

/-- A nonroot handle whose stored parent is an object has the lexical
name required by the JOSE member comparator. -/
theorem snapshot_member_name {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) {i : Usize} {node parent : Node}
    (found : nodeAt doc i = some node) (nonroot : i.val ≠ 0)
    (parentFound : nodeAt doc node.parent = some parent) (object : parent.kind = .Object) :
    ScalarText source node.name (spanText source node.name) ∧
      QuotedSpan source node.name (spanText source node.name) := by
  obtain ⟨_, _, parents, _⟩ := snapshot_lexemes parsed
  obtain ⟨_, stored, saved, _, lexical⟩ := parents i node found nonroot
  have same := Option.some.inj (saved.symm.trans parentFound)
  subst stored
  exact parsed_span_text (lexical.1 object)

theorem snapshot_member_spans {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {parentIndex : Usize} {parent : Node}
    {children : List (Usize × Node)}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (parentFound : nodeAt doc parentIndex = some parent) (object : parent.kind = .Object)
    (childrenAtParent : ∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = parentIndex) :
    ∀ entry ∈ children, QuotedSpan source entry.2.name (spanText source entry.2.name) := by
  intro entry present
  obtain ⟨nonroot, found, atParent⟩ := childrenAtParent entry present
  exact (snapshot_member_name parsed found nonroot (by rw [atParent]; exact parentFound) object).2

/-- From a successful object snapshot, the protected-header proof needs
only the root's complete child chain and distinct decoded names. -/
theorem snapshot_header {capacity : Usize} {source expected : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {root cursor children}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (rootFound : nodeAt doc 0#usize = some root) (object : root.kind = .Object)
    (first : Node.first_child root = ok cursor) (chain : SiblingChain doc cursor children)
    (childrenAtRoot : ∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = 0#usize)
    (unique : (children.map fun entry => spanText source entry.2.name).Nodup)
    (expectedAscii : IsAscii expected.val) :
    jwt.check_header (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source expected = ok (.Ok ()) ↔ JoseProtoSpec.HeaderGrammar expected.val
        (children.map fun entry => (spanText source entry.2.name, headerValue doc source entry.1)) := by
  have names := snapshot_member_spans parsed rootFound object childrenAtRoot
  exact translated_indexed_header doc (snapshot_lexemes parsed).1 source expected
    (fun node => spanText source node.name) (headerValue doc source) rootFound first chain
    (fun entry present => ⟨(names entry present).1, (names entry present).2.1⟩)
    (fun entry present => (names entry present).2.2) unique (snapshot_string_values parsed) expectedAscii

/-- For a complete sibling chain from a successful object snapshot,
member lookup costs at most one check per source byte plus a final check. -/
theorem snapshot_member_loop_work {capacity : Usize} {source query : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {parentIndex : Usize} {parent : Node} {cursor children}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (parentFound : nodeAt doc parentIndex = some parent) (object : parent.kind = .Object)
    (chain : SiblingChain doc cursor children)
    (childrenAtParent : ∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = parentIndex) :
    ∃ result checks,
      indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member_loop cursor doc source query = ok result ∧
      MemberChecks doc source query cursor result checks ∧ checks ≤ source.val.length + 1 := by
  have names := snapshot_member_spans parsed parentFound object childrenAtParent
  have spellings : MemberSpellings source children := by
    apply MemberSpellings.of_source (fun entry present => ⟨(names entry present).1, (names entry present).2.1⟩)
    intro entry present
    cases (names entry present).2.2 with
    | ascii spelling => exact .inl ⟨_, spelling⟩
    | nonAscii spelling _ => exact .inr ⟨_, spelling⟩
  obtain ⟨fits, _, _, inSourceOrder⟩ := snapshot_lexemes parsed
  have distinct : children.Pairwise (fun a b => a.1.val ≠ b.1.val) :=
    List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp chain.nodup_indices)
  have disjoint : DisjointNames children := by
    apply distinct.imp_of_mem
    intro a b here there unequal
    have foundA := (childrenAtParent a here).2.1
    have foundB := (childrenAtParent b there).2.1
    have namedA := (names a here).1
    have namedB := (names b there).1
    rcases lt_or_gt_of_ne unequal with earlier | later
    · exact .inl (inSourceOrder _ _ _ _ foundA foundB earlier (by omega))
    · exact .inr (inSourceOrder _ _ _ _ foundB foundA later (by omega))
  exact JoseIndexedAgreement.translated_member_loop_work doc fits source query chain spellings disjoint

theorem snapshot_ascii_agreement {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {root cursor children}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (rootFound : nodeAt doc 0#usize = some root) (object : root.kind = .Object)
    (first : Node.first_child root = ok cursor) (chain : SiblingChain doc cursor children)
    (childrenAtRoot : ∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = 0#usize)
    (unique : (children.map fun entry => spanText source entry.2.name).Nodup) :
    AsciiJsonAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity) doc source
      (children.map fun entry => (spanText source entry.2.name, headerValue doc source entry.1))
      (headerValue doc source) := by
  have names := snapshot_member_spans parsed rootFound object childrenAtRoot
  exact indexed_ascii_agreement doc (snapshot_lexemes parsed).1 source
    (fun node => spanText source node.name) (headerValue doc source) rootFound first chain
    (fun entry present => ⟨(names entry present).1, (names entry present).2.1⟩)
    (fun entry present => (names entry present).2.2) unique (snapshot_string_values parsed)

/-- Given the occupied root chain, the translated decoder recovers the
public key and optional private seed from the original JWK bytes. -/
theorem snapshot_jwk_complete {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {root cursor children}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (rootFound : nodeAt doc 0#usize = some root) (object : root.kind = .Object)
    (first : Node.first_child root = ok cursor) (chain : SiblingChain doc cursor children)
    (childrenAtRoot : ∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = 0#usize)
    (unique : (children.map fun entry => spanText source entry.2.name).Nodup)
    (raw : Bytes) (seed : Option Bytes)
    (grammar : JoseProtoSpec.JwkGrammar JoseProtoSpec.base64url
      (children.map fun entry => (spanText source entry.2.name, headerValue doc source entry.1)) raw seed) :
    ∃ key, jwk.decode_jwk capacity source limits = ok (.Ok key) ∧ key.public.x.val = raw ∧
      key.d.map Array.val = seed := by
  have agreement := snapshot_ascii_agreement parsed rootFound object first chain childrenAtRoot unique
  have copies := translated_indexed_jwk_copies doc (snapshot_lexemes parsed).1 source _
    (snapshot_string_values parsed)
  exact translated_decode_jwk_of_ascii_agreement capacity source limits _
    ⟨doc, headerValue doc source, parsed, agreement, copies⟩ shared_decodes64 raw seed grammar

/-- Each successful object snapshot has a shared JSON trace with fewer
outer parser continuations than source bytes. -/
theorem snapshot_parse_step_bound {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ document : Document capacity, ∃ steps initial cursor final last,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      JsonProtoSpec.Runtime.ParserSteps source limits .Alternate initial cursor steps final last ∧
      steps < source.val.length ∧ last.parent = NO_NODE ∧
      parse.finish source final last.position .Alternate = ok (.Ok document.index) := by
  obtain ⟨document, _, decoded, _, _⟩ := (translated_object_acceptance capacity source limits).mp ⟨doc, parsed⟩
  obtain ⟨steps, initial, cursor, final, last, trace, bounded, stopped, finish⟩ :=
    JsonProtoSpec.Runtime.document_step_bound
      (show decode_with capacity source limits .Alternate = ok (.Ok document) from decoded)
  exact ⟨document, steps, initial, cursor, final, last, decoded, trace, bounded, stopped, finish⟩

end JoseCodec
