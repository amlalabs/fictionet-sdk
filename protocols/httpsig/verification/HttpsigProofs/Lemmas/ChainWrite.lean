module

public import HttpsigProofs.Lemmas.ItemWrite
public import HttpsigProofs.Lemmas.ItemChain

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- A finite sequence of arena nodes, paired with their ordered RFC values. -/
inductive NodeValues (nodes : Slice sf.Node) (represents : sf.Node → α → Prop) :
    Usize → List α → Prop where
  | empty : NodeValues nodes represents sf.NONE []
  | entry (index : Usize) (node : sf.Node) (value : α) (values : List α)
      (live : index ≠ sf.NONE) (read : nodes.val[index.val]? = some node)
      (valid : represents node value) (rest : NodeValues nodes represents node.next values) :
      NodeValues nodes represents index (value :: values)

private theorem node_values_bound (chain : NodeValues nodes represents index values) :
    values.length ≤ nodes.val.length := by
  have linked : ∃ slots, ComponentChain nodes index slots ∧ slots.length = values.length := by
    induction chain with
    | empty => exact ⟨[], .endOfChain, rfl⟩
    | entry index node value values live found model rest ih =>
      obtain ⟨slots, read, length⟩ := ih
      have selects : Slice.index_usize nodes index = .ok node := by simp [Slice.index_usize, found]
      exact ⟨index :: slots, .component _ _ _ live selects read, by simp [length]⟩
  obtain ⟨slots, linked, length⟩ := linked
  rw [← length]
  exact component_chain_bound linked

private theorem node_values_empty (chain : NodeValues nodes represents index values) :
    index = sf.NONE ↔ values = [] := by
  cases chain <;> simp_all

theorem arena_chain_values (chain : ArenaChain model input nodes used floor first last values) :
    NodeValues nodes (fun node value => ∃ index finish, model.represents input finish nodes index node value)
      first values := by
  induction chain with
  | empty => exact .empty
  | single floor index finish node item lower upper live read endLink value =>
    exact .entry index node item [] live read ⟨index, finish, value⟩
      (endLink.symm ▸ NodeValues.empty)
  | cons floor index finish last node value nextValue rest lower upper live read model tail ih =>
    exact .entry index node value (nextValue :: rest) live read ⟨index, finish, model⟩ ih

theorem ordered_chain_values (chain : OrderedArenaChain model used nodes first last slots values) :
    NodeValues nodes model first values := by
  induction chain with
  | empty => exact .empty
  | entry index node last slots value values live _ _ read model rest ih =>
    exact .entry index node value values live read model ih

private theorem mapM_count (encode : α → Option β) (values : List α) (parts : List β)
    (serialized : values.mapM encode = some parts) : values.length = parts.length := by
  induction values generalizing parts with
  | nil =>
    have empty : parts = [] := by simpa using serialized.symm
    simp [empty]
  | cons value rest ih =>
    rw [List.mapM_cons] at serialized
    obtain ⟨first, _, suffix⟩ := Option.bind_eq_some_iff.mp serialized
    obtain ⟨more, written, shape⟩ := Option.bind_eq_some_iff.mp suffix
    have partEq : first :: more = parts := Option.some.inj shape
    subst parts
    simp only [List.length_cons, ih more written]

abbrev EmitChainLoop := sf.payload.Writer → Slice U8 → Usize → Usize → EmitResult

def emitChainRest (loop : EmitChainLoop) (separator : sf.payload.Writer → Slice U8 → EmitResult)
    (index left : Usize) (writer : sf.payload.Writer) (out : Slice U8) : EmitResult :=
  if index = sf.NONE then loop writer out index left
  else emitThen (separator writer out) (fun next after => loop next after index left)

/-- A linked collection emits the values in traversal order, using the
    separator between members and the closing octets at the end. Each
    iteration consumes one unit of the arena-size loop bound. -/
theorem emit_chain_refines (nodes : Slice sf.Node) (render : α → Option (List Char))
    (represents : sf.Node → α → Prop) (loop : EmitChainLoop)
    (writeNode : sf.Node → sf.payload.Writer → Slice U8 → EmitResult)
    (separator : sf.payload.Writer → Slice U8 → EmitResult) (sep ending : List Char)
    (writesNode : ∀ node value wire writer out, represents node value → render value = some wire →
      writer.at.val + wire.length ≤ out.val.length → Emits writer out wire (writeNode node writer out))
    (writesSeparator : ∀ writer out, writer.at.val + sep.length ≤ out.val.length →
      Emits writer out sep (separator writer out))
    (closes : ∀ writer out left, writer.at.val + ending.length ≤ out.val.length →
      Emits writer out ending (loop writer out sf.NONE left))
    (unroll : ∀ writer out index node value left remaining,
      index ≠ sf.NONE → left ≠ 0#usize → nodes.val[index.val]? = some node → represents node value →
      left - 1#usize = Result.ok remaining →
      loop writer out index left =
        emitThen (writeNode node writer out) (emitChainRest loop separator node.next remaining))
    (chain : NodeValues nodes represents index values)
    (writer : sf.payload.Writer) (out : Slice U8) (parts : List (List Char))
    (encoded : values.mapM render = some parts)
    (room : writer.at.val + ((List.intercalate sep parts) ++ ending).length ≤ out.val.length) :
    Emits writer out (List.intercalate sep parts ++ ending) (loop writer out index (Slice.len nodes)) := by
  have toBound := node_values_bound chain
  suffices general : ∀ left : Usize, values.length ≤ left.val →
      Emits writer out (List.intercalate sep parts ++ ending) (loop writer out index left) by
    exact general _ (by simpa using toBound)
  clear toBound
  induction chain generalizing writer out parts with
  | empty =>
    intro left _
    have empty : parts = [] := by simpa using encoded.symm
    subst parts
    exact closes writer out left (by simpa using room)
  | entry index node value values live lookup valid tail ih =>
    intro left enough
    rw [List.mapM_cons] at encoded
    obtain ⟨first, firstWire, suffix⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨rest, tailWire, shape⟩ := Option.bind_eq_some_iff.mp suffix
    have partsEq : first :: rest = parts := Option.some.inj shape
    subst parts
    have leftPositive : 1 ≤ left.val := by simp only [List.length_cons] at enough; omega
    have leftLive : left ≠ 0#usize := by
      intro zero
      simp [zero] at leftPositive
    obtain ⟨remaining, decremented, remainingVal⟩ :=
      returns (Usize.sub_spec (x := left) (y := 1#usize) (by simpa))
    have fewer : values.length ≤ remaining.val := by
      have count : remaining.val = left.val - 1 := remainingVal.1
      simp only [List.length_cons] at enough
      omega
    have run := unroll writer out index node value left remaining live leftLive lookup valid decremented
    have lengths := mapM_count render values rest tailWire
    have atEnd : node.next = sf.NONE ↔ rest = [] := by
      rw [node_values_empty tail, ← List.length_eq_zero_iff, ← List.length_eq_zero_iff, lengths]
    rw [run]
    by_cases final : node.next = sf.NONE
    · have noParts := atEnd.mp final
      subst rest
      simp only [List.intercalate_singleton] at room ⊢
      apply emits_append writer out _ _ _ _ room
      · apply writesNode node value first writer out valid firstWire
        simp only [List.length_append] at room
        omega
      · intro next after fits
        rw [emitChainRest, ite_eq_left final]
        exact ih next after [] tailWire (by simpa using fits) remaining fewer
    · have more : rest ≠ [] := fun h => final (atEnd.mpr h)
      simp only [List.intercalate_cons_of_ne_nil more, List.append_assoc] at room ⊢
      apply emits_append writer out _ _ _ _ room
      · apply writesNode node value first writer out valid firstWire
        simp only [List.length_append] at room
        omega
      · intro next after fits
        rw [emitChainRest, ite_eq_right final]
        apply emits_append next after _ _ _ _ fits
        · apply writesSeparator
          simp only [List.length_append] at fits
          omega
        · intro start final capacity
          exact ih start final rest tailWire capacity remaining fewer

end HttpsigInterface
