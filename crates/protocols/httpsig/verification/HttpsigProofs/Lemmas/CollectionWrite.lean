module

public import HttpsigProofs.Lemmas.Collection
public import HttpsigProofs.Lemmas.MemberWrite
import all HttpsigProofs.Lemmas.ParameterWrite
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_collection_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_dict_member

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem implicit_member (input : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (node : sf.Node) (member : StructuredFields.Member)
    (represented : MemberNodeRepresents input used nodes index node member)
    (trueNode : node.value = .Item (.Boolean .True)) :
    ∃ params, member = .item ⟨.boolean true, params⟩ := by
  cases member with
  | inner items params =>
    obtain ⟨_, _, _, shape, _, _, _, _⟩ := represented
    rw [shape] at trueNode
    contradiction
  | item item =>
    obtain ⟨bare, _, model, shape, _, _, _⟩ := represented
    have eq : bare = .Boolean .True := sf.Value.Item.inj (shape.symm.trans trueNode)
    have valueTrue := (bare_true_iff input bare item.bare model).mp eq
    exact ⟨item.parameters, by cases item; simp_all⟩

private theorem serialize_explicit_member (key : List Char) (member : StructuredFields.Member)
    (explicit : ¬ ∃ params, member = .item ⟨.boolean true, params⟩) :
    (match member with
    | .item ⟨.boolean true, parameters⟩ => do
      let params ← StructuredFields.serializeParameters parameters
      some (key ++ params)
    | value => do
      let value ← StructuredFields.serializeMember value
      some (key ++ '=' :: value)) =
      (do
        let value ← StructuredFields.serializeMember member
        some (key ++ '=' :: value)) := by
  cases member with
  | inner => rfl
  | item item =>
    obtain ⟨bare, params⟩ := item
    cases bare <;> try rfl
    case boolean value =>
      cases value
      · rfl
      · exact (explicit ⟨params, rfl⟩).elim

private theorem dict_node_write (input : Slice U8) (used : Usize) (nodes : Slice sf.Node) (floor : Nat)
    (slots : List Usize) (node : sf.Node) (entry : StructuredFields.Key × StructuredFields.Member)
    (wire : List Char) (model : DictionaryValue input floor used nodes slots node entry)
    (serialized : StructuredFields.serializeEntry entry = some wire)
    (writer : sf.payload.Writer) (out : Slice U8)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_dict_member input nodes writer out node) := by
  obtain ⟨validKey, keyEq, origin, finish, _, _, _, valueModel⟩ := model
  unfold StructuredFields.serializeEntry at serialized
  obtain ⟨key, keyWire, body⟩ := Option.bind_eq_some_iff.mp serialized
  obtain ⟨source, readKey, writesKey⟩ := key_span_write input node.key entry.1 key validKey keyEq keyWire
  by_cases implicitTrue : ∃ params, entry.2 = .item ⟨.boolean true, params⟩
  · obtain ⟨parameters, member⟩ := implicitTrue
    rw [member] at body valueModel
    obtain ⟨paramWire, params, shape⟩ := Option.bind_eq_some_iff.mp body
    have wireEq : key ++ paramWire = wire := Option.some.inj shape
    obtain ⟨bare, chain, matchesBare, kind, _, paramHead, parametersModel⟩ := valueModel
    have trueValue := (bare_true_iff input bare (.boolean true) matchesBare).mpr rfl
    rw [trueValue] at kind
    have run : sf.serialize.emit_dict_member input nodes writer out node =
        emitThen (sf.serialize.emit_key writer out source)
          (fun next after => sf.serialize.emit_params input nodes next after node.params) := by
      simp [sf.serialize.emit_dict_member, readKey, branch_ok, kind, emitThen]
      rfl
    rw [run, ← wireEq]
    rw [← wireEq] at room
    apply emits_append writer out key paramWire _ _ room
    · apply writesKey
      simp only [List.length_append] at room
      omega
    · intro next after enough
      rw [paramHead]
      exact emit_parameters_refines input next after finish nodes _ _ chain parameters paramWire
        parametersModel params enough
  · have notTrue : node.value ≠ .Item (.Boolean .True) :=
      fun h => implicitTrue (implicit_member input finish nodes origin node entry.2 valueModel h)
    have writes : (do
        let member ← StructuredFields.serializeMember entry.2
        some (key ++ '=' :: member)) = some wire :=
      (serialize_explicit_member key entry.2 implicitTrue) ▸ body
    obtain ⟨memberWire, wroteMember, shape⟩ := Option.bind_eq_some_iff.mp writes
    have wireEq : key ++ '=' :: memberWire = wire := Option.some.inj shape
    have run : sf.serialize.emit_dict_member input nodes writer out node =
        emitThen (sf.serialize.emit_key writer out source) (fun next after =>
          emitThen (next.push after 61#u8) (fun start encoded =>
            sf.serialize.emit_member input nodes start encoded node)) := by
      simp only [sf.serialize.emit_dict_member, readKey, bind_ok, branch_ok, emitThen]
      cases kind : node.value with
      | Item bare =>
        cases bare <;> try rfl
        case Boolean truth =>
          cases truth
          · rfl
          · exact (notTrue kind).elim
      | List => rfl
      | Dictionary => rfl
      | InnerList => rfl
    rw [run, ← wireEq]
    rw [← wireEq] at room
    apply emits_append writer out key ('=' :: memberWire) _ _ room
    · apply writesKey
      simp only [List.length_append] at room
      omega
    · intro next after enough
      apply emits_append next after ['='] memberWire _ _ enough
      · exact emits_octet next after 61#u8 (by simp only [List.length_cons] at enough; omega)
      · intro start encoded available
        exact emit_member_refines input finish nodes origin node entry.2 memberWire valueModel wroteMember
          start encoded available

private def commaSlice : Slice U8 := Array.to_slice (Array.make 2#usize [44#u8, 32#u8])

private def comma (writer : sf.payload.Writer) (out : Slice U8) : EmitResult := writer.copy out commaSlice

private theorem emits_comma (writer : sf.payload.Writer) (out : Slice U8)
    (room : writer.at.val + ([',', ' '] : List Char).length ≤ out.val.length) :
    Emits writer out [',', ' '] (comma writer out) := by
  have size : commaSlice.val.length = 2 := rfl
  have copy := copy_capacity writer out commaSlice (by change writer.at.val + 2 ≤ _ at room; omega)
  have available : writer.at.val + commaSlice.val.length ≤ out.val.length := by
    rw [size]
    exact room
  rw [ite_eq_left available] at copy
  obtain ⟨stop, encoded, run, cursor, _, len, write⟩ := copy
  exact ⟨stop, encoded, commaSlice.val, run, cursor, rfl, len, write⟩

private def collectionLoop (input : Slice U8) (nodes : Slice sf.Node) (kind : sf.Value) : EmitChainLoop :=
  fun writer out first left => sf.serialize.emit_collection_loop input nodes writer out kind first left

private def collectionWriteMember (input : Slice U8) (nodes : Slice sf.Node) (kind : sf.Value)
    (node : sf.Node) (writer : sf.payload.Writer) (out : Slice U8) : EmitResult :=
  match kind with
  | .List => sf.serialize.emit_member input nodes writer out node
  | _ => sf.serialize.emit_dict_member input nodes writer out node

private theorem collection_loop_step (input : Slice U8) (nodes : Slice sf.Node) (kind : sf.Value)
    (isCollection : kind = .List ∨ kind = .Dictionary)
    (writer : sf.payload.Writer) (out : Slice U8) (index : Usize) (node : sf.Node)
    (left remaining : Usize) (live : index ≠ sf.NONE) (enough : left ≠ 0#usize)
    (found : nodes.val[index.val]? = some node) (decremented : left - 1#usize = Result.ok remaining) :
    collectionLoop input nodes kind writer out index left =
      emitThen (collectionWriteMember input nodes kind node writer out)
        (emitChainRest (collectionLoop input nodes kind) comma node.next remaining) := by
  have read := serialize_node_at nodes index node found
  have liveIndex : index.val ≠ sf.NONE.val := fun eq => live (UScalar.eq_imp _ _ eq)
  unfold collectionLoop
  rw [sf.serialize.emit_collection_loop]
  by_cases done : node.next = sf.NONE
  · rcases isCollection with rfl | rfl <;>
      (simp [liveIndex, enough, decremented, read, branch_ok, emitThen, emitChainRest, done,
        collectionWriteMember]; rfl)
  · have liveNext : node.next.val ≠ sf.NONE.val := fun eq => done (UScalar.eq_imp _ _ eq)
    rcases isCollection with rfl | rfl <;>
      (simp [liveIndex, enough, decremented, read, branch_ok, emitThen, emitChainRest,
        done, liveNext, collectionWriteMember, comma, commaSlice, lift]; rfl)

private theorem emit_collection_refines (input : Slice U8) (nodes : Slice sf.Node)
    (root : sf.Node) (kind : sf.Value) (isCollection : kind = .List ∨ kind = .Dictionary)
    (rootKind : root.value = kind) (render : α → Option (List Char)) (represents : sf.Node → α → Prop)
    (values : List α) (parts : List (List Char))
    (model : NodeValues nodes represents root.children values) (encoded : values.mapM render = some parts)
    (writesMember : ∀ node value wire writer out, represents node value → render value = some wire →
      writer.at.val + wire.length ≤ out.val.length →
        Emits writer out wire (collectionWriteMember input nodes kind node writer out))
    (writer : sf.payload.Writer) (out : Slice U8)
    (room : writer.at.val + (List.intercalate [',', ' '] parts).length ≤ out.val.length) :
    Emits writer out (List.intercalate [',', ' '] parts)
      (sf.serialize.emit_collection input nodes writer out root) := by
  have closes (next : sf.payload.Writer) (after : Slice U8) (left : Usize) :
      Emits next after [] (collectionLoop input nodes kind next after sf.NONE left) := by
    unfold collectionLoop
    rw [sf.serialize.emit_collection_loop]
    simpa using emits_empty next after
  have result := emit_chain_refines nodes render represents (collectionLoop input nodes kind)
    (collectionWriteMember input nodes kind) comma [',', ' '] [] writesMember emits_comma
    (fun next after left _ => closes next after left)
    (fun w o index node _ left remaining live enough read _ dec =>
      collection_loop_step input nodes kind isCollection w o index node left remaining live enough read dec)
    model writer out parts encoded (by simpa only [List.append_nil] using room)
  rw [sf.serialize.emit_collection, rootKind]
  simpa only [List.append_nil, collectionLoop] using result

/-- The public List writer emits exactly the RFC members and comma
    separators in arena order, or zero bytes for an empty List. -/
theorem write_list_refines (input out : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (values : List StructuredFields.Member) (wire : List Char)
    (represented : ListRepresents input used nodes index values)
    (serialized : StructuredFields.serialize (.list values) = some wire) (room : wire.length ≤ out.val.length) :
    FieldWritten input nodes index out wire := by
  obtain ⟨_, chain, root, represented⟩ := represented
  let rootNode : sf.Node := ⟨.List, sf.Span.EMPTY, chain.first, sf.NONE, sf.NONE⟩
  have read := serialize_node_at nodes index rootNode root
  obtain ⟨parts, encoded, rfl⟩ := Option.map_eq_some_iff.mp serialized
  apply write_field_prefix input nodes index out _ (sf.serialize.emit_collection input nodes ⟨0#usize⟩ out rootNode)
  · intro stop encoded run
    exact write_node_ok_collection input nodes index out encoded rootNode stop read (.inl rfl) run
  · apply emit_collection_refines input nodes rootNode .List (.inl rfl) rfl
      StructuredFields.serializeMember _ _ parts (arena_chain_values represented) encoded
    · intro node value wire writer out represented wrote enough
      obtain ⟨origin, finish, model⟩ := represented
      exact emit_member_refines input finish nodes origin node value wire model wrote writer out enough
    · simpa using room

/-- The public Dictionary writer emits the ordered RFC entries, including
    the omitted true form and Parameters, or zero bytes for an empty map. -/
theorem write_dictionary_refines (input out : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (values : StructuredFields.OrderedMap StructuredFields.Member) (wire : List Char)
    (represented : DictionaryRepresents input used nodes index values)
    (serialized : StructuredFields.serialize (.dictionary values) = some wire) (room : wire.length ≤ out.val.length) :
    FieldWritten input nodes index out wire := by
  obtain ⟨_, chain, root, indices, represented, _⟩ := represented
  let rootNode : sf.Node := ⟨.Dictionary, sf.Span.EMPTY, chain.first, sf.NONE, sf.NONE⟩
  have read := serialize_node_at nodes index rootNode root
  change (if StructuredFields.uniqueKeys values then
    List.intercalate [',', ' '] <$> values.mapM StructuredFields.serializeEntry else none) = some wire at serialized
  split at serialized
  · obtain ⟨parts, encoded, rfl⟩ := Option.map_eq_some_iff.mp serialized
    apply write_field_prefix input nodes index out _ (sf.serialize.emit_collection input nodes ⟨0#usize⟩ out rootNode)
    · intro stop encoded run
      exact write_node_ok_collection input nodes index out encoded rootNode stop read (.inr rfl) run
    · apply emit_collection_refines input nodes rootNode .Dictionary (.inr rfl) rfl
        StructuredFields.serializeEntry _ _ parts (ordered_chain_values represented) encoded
      · intro node value wire writer out represented wrote enough
        exact dict_node_write input used nodes (index.val + 1) indices node value wire represented
          wrote writer out enough
      · simpa using room
  · contradiction

theorem emit_dict_member_eq (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    sf.serialize.emit_dict_member input nodes w o node = (do
      let read ← sf.Span.of node.key input
      let branch ← core.result.Result.Insts.CoreOpsTry.branch read
      match branch with
      | .Continue source =>
        emitThen (sf.serialize.emit_key w o source) (fun w o =>
          match node.value with
          | .Item (.Boolean .True) => sf.serialize.emit_params input nodes w o node.params
          | _ => emitThen (w.push o 61#u8) (fun w o => sf.serialize.emit_member input nodes w o node))
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame sf.Error) residual
        .ok (error, w, o)) := by
  simp only [sf.serialize.emit_dict_member]
  congr 1; funext read; congr 1; funext branch
  cases branch with
  | Break => rfl
  | Continue source =>
    dsimp only
    cases node.value <;> try (simp [emitThen]; rfl)
    case Item bare =>
      cases bare <;> try (simp [emitThen]; rfl)
      case Boolean truth => cases truth <;> simp [emitThen] <;> rfl

theorem emit_collection_eq (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    sf.serialize.emit_collection input nodes w o node =
      sf.serialize.emit_collection_loop input nodes w o node.value node.children (Slice.len nodes) := by
  rw [sf.serialize.emit_collection]

theorem emit_collection_loop_none (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (kind : sf.Value) (left : Usize) :
    sf.serialize.emit_collection_loop input nodes w o kind sf.NONE left = .ok (.Ok (), w, o) := by
  rw [sf.serialize.emit_collection_loop]; simp

theorem emit_collection_loop_zero (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (kind : sf.Value) (index : Usize) (live : index ≠ sf.NONE) :
    sf.serialize.emit_collection_loop input nodes w o kind index 0#usize = .ok (.Err .Syntax, w, o) := by
  have ne : index.val ≠ sf.NONE.val := fun eq => live (UScalar.eq_imp _ _ eq)
  rw [sf.serialize.emit_collection_loop]; simp [ne]

theorem emit_collection_loop_step (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (kind : sf.Value) (index left rest : Usize)
    (live : index ≠ sf.NONE) (nz : left ≠ 0#usize) (dec : left - 1#usize = Result.ok rest) :
    sf.serialize.emit_collection_loop input nodes w o kind index left = (do
      let found ← sf.serialize.node_at nodes index
      let branch ← core.result.Result.Insts.CoreOpsTry.branch found
      match branch with
      | .Continue member =>
        (match (generalizing := false) kind with
        | .List =>
          emitThen (sf.serialize.emit_member input nodes w o member) (fun w o =>
            if member.next = sf.NONE then
              sf.serialize.emit_collection_loop input nodes w o .List member.next rest
            else
              emitThen (w.copy o (Array.to_slice (Array.make 2#usize [44#u8, 32#u8]))) (fun w o =>
                sf.serialize.emit_collection_loop input nodes w o .List member.next rest))
        | .Dictionary =>
          emitThen (sf.serialize.emit_dict_member input nodes w o member) (fun w o =>
            if member.next = sf.NONE then
              sf.serialize.emit_collection_loop input nodes w o .Dictionary member.next rest
            else
              emitThen (w.copy o (Array.to_slice (Array.make 2#usize [44#u8, 32#u8]))) (fun w o =>
                sf.serialize.emit_collection_loop input nodes w o .Dictionary member.next rest))
        | .InnerList => .ok (.Err .Syntax, w, o)
        | .Item _ => .ok (.Err .Syntax, w, o))
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame sf.Error) residual
        .ok (error, w, o)) := by
  have test : (index != sf.NONE) = true := by simpa using live
  rw [sf.serialize.emit_collection_loop]
  simp only [test, ↓reduceIte, nz, dec, bind_ok]
  congr 1; funext found; congr 1; funext branch
  cases branch with
  | Break => rfl
  | Continue member =>
    dsimp only
    cases kind <;> try rfl
    all_goals by_cases last : member.next = sf.NONE <;> simp [last, emitThen, lift] <;> rfl

end HttpsigInterface
