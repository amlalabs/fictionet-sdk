module

public import HttpsigProofs.Lemmas.ParameterLoop
import all FictionetProtoHttpsig.Groups.sf_Chain_append
import all FictionetProtoHttpsig.Groups.sf_NONE

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def parameterKeyChars (input : Slice U8) (span : sf.Span) : List Char :=
  (input.val.slice span.start.val span.end.val).map charOf

def ParameterEntryRepresents (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (node : sf.Node) (entry : StructuredFields.Key × StructuredFields.Bare) : Prop :=
  KeySpanValid input node.key ∧ parameterKeyChars input node.key = entry.1 ∧
    ∃ wire, node.value = .Item wire ∧ represents wire entry.2

/-- A finite linked chain of distinct live arena slots interpreted as an
    ordered map. The entry predicate supplies the payload interpretation. -/
inductive OrderedArenaChain (model : sf.Node → StructuredFields.Key × α → Prop)
    (used : Usize) (nodes : Slice sf.Node) :
    Usize → Usize → List Usize → StructuredFields.OrderedMap α → Prop where
  | empty : OrderedArenaChain model used nodes sf.NONE sf.NONE [] []
  | entry (index : Usize) (node : sf.Node) (last : Usize) (indices : List Usize)
      (value : StructuredFields.Key × α) (entries : StructuredFields.OrderedMap α)
      (live : index ≠ sf.NONE) (bound : index.val < used.val) (fresh : index ∉ indices)
      (read : nodes.val[index.val]? = some node)
      (matchesEntry : model node value)
      (rest : OrderedArenaChain model used nodes node.next last indices entries) :
      OrderedArenaChain model used nodes index (if node.next = sf.NONE then index else last)
        (index :: indices) (value :: entries)

abbrev ParameterArenaChain (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) := OrderedArenaChain (ParameterEntryRepresents represents input)

/-- The arena chain stores RFC Parameters in order in the used slots at or
    above the prefix boundary. The lower arena prefix is preserved verbatim. -/
def ConcreteParameterArena (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (prefixLength : Nat) (saved : List sf.Node) : ParameterArena :=
  fun used nodes chain entries =>
    prefixLength ≤ used.val ∧ nodes.val.take prefixLength = saved ∧
      ∃ indices, ParameterArenaChain represents input used nodes chain.first chain.last indices entries ∧
        ∀ index ∈ indices, prefixLength ≤ index.val

theorem concrete_parameter_empty (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (used : Usize) (nodes : Slice sf.Node) (prefixLength : Nat)
    (prefixBound : prefixLength ≤ used.val) :
    ConcreteParameterArena represents input prefixLength (nodes.val.take prefixLength)
      used nodes ⟨sf.NONE, sf.NONE⟩ [] :=
  ⟨prefixBound, rfl, [], .empty, by simp⟩

theorem byte_char_injective : Function.Injective charOf := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256, (charOf (octet i)).toNat = i.val := by decide +kernel
  have inverse (x : U8) : (charOf x).toNat = x.val := by
    let i : Fin 256 := ⟨x.val, by scalar_tac⟩
    have eq : octet i = x := by
      apply UScalar.eq_imp
      simp [octet, i]
    simpa only [eq] using checked i
  intro a b eq
  apply UScalar.eq_imp
  simpa only [inverse] using congrArg Char.toNat eq

theorem key_bytes_eq (input : Slice U8) (a b : sf.Span) :
    input.val.slice a.start.val a.end.val = input.val.slice b.start.val b.end.val ↔
      parameterKeyChars input a = parameterKeyChars input b :=
  ⟨congrArg (List.map charOf), fun eq => (List.map_injective_iff.mpr byte_char_injective) eq⟩

private theorem slot_read {nodes : Slice sf.Node} {i : Usize} {node : sf.Node}
    (found : nodes.val[i.val]? = some node) : Slice.index_usize nodes i = .ok node := by
  simp [Slice.index_usize, found]

theorem ordered_indices_used
    (walk : OrderedArenaChain model used nodes first last indices entries) :
    ∀ i ∈ indices, i.val < used.val := by
  induction walk with
  | empty => simp
  | entry i node last indices value entries live bound fresh read matchValue rest ih =>
    intro actual member
    rcases List.mem_cons.mp member with rfl | later
    · exact bound
    · exact ih actual later

theorem ordered_components
    (walk : OrderedArenaChain model used nodes first last indices entries)
    (valid : ∀ node entry, model node entry → KeySpanValid input node.key) :
    ComponentChain nodes first indices ∧
      ∀ i ∈ indices, ∀ old, Slice.index_usize nodes i = .ok old → KeySpanValid input old.key := by
  induction walk with
  | empty => exact ⟨.endOfChain, by simp⟩
  | entry i node last indices value entries live bound fresh read matchValue rest ih =>
    refine ⟨.component i node indices live (slot_read read) ih.1, ?_⟩
    intro actual member old readOld
    rcases List.mem_cons.mp member with rfl | later
    · have eq : node = old := Result.ok_injective ((slot_read read).symm.trans readOld)
      exact eq ▸ valid node value matchValue
    · exact ih.2 actual later old readOld

theorem ordered_chain_congr
    (walk : OrderedArenaChain model used nodes first last indices entries)
    (grows : used.val ≤ nextUsed.val)
    (equal : ∀ i ∈ indices, out.val[i.val]? = nodes.val[i.val]?)
    (preserves : ∀ node entry, model node entry → nextModel node entry) :
    OrderedArenaChain nextModel nextUsed out first last indices entries := by
  induction walk with
  | empty => exact .empty
  | entry i node last indices value entries live bound fresh read matchValue rest ih =>
    exact .entry i node last indices value entries live (by omega) fresh
      ((equal i (by simp)).trans read) (preserves node value matchValue)
      (ih (fun j mem => equal j (List.mem_cons_of_mem _ mem)))

private theorem same_walk
    (walk : ParameterArenaChain represents input used nodes first last indices entries)
    (grows : used.val ≤ nextUsed.val)
    (equal : ∀ i ∈ indices, out.val[i.val]? = nodes.val[i.val]?) :
    ParameterArenaChain represents input nextUsed out first last indices entries :=
  ordered_chain_congr walk grows equal fun _ _ value => value

/-- Parameter nodes occupy only the interval from the prefix boundary to the
    used cursor. Reads outside that interval may change between arenas. -/
theorem concrete_parameter_congr (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (floor : Nat) (used : Usize) (nodes out : Slice sf.Node)
    (chain : sf.Chain) (entries : StructuredFields.Parameters)
    (model : ConcreteParameterArena represents input floor (nodes.val.take floor)
      used nodes chain entries)
    (agrees : ∀ i, floor ≤ i → i < used.val → out.val[i]? = nodes.val[i]?) :
    ConcreteParameterArena represents input floor (out.val.take floor) used out chain entries := by
  obtain ⟨bound, _, indices, walk, lower⟩ := model
  exact ⟨bound, rfl, indices, same_walk walk (Nat.le_refl _) fun i mem =>
    agrees i.val (lower i mem) (ordered_indices_used walk i mem), lower⟩

theorem set_other (nodes : Slice sf.Node) (index i : Usize) (node : sf.Node) (different : index ≠ i) :
    (nodes.set index node).val[i.val]? = nodes.val[i.val]? := by
  rw [Slice.set_val_eq, List.getElem?_set_ne]
  exact fun equal => different (by apply UScalar.eq_imp; exact equal)

theorem set_read (nodes : Slice sf.Node) (index : Usize) (node : sf.Node)
    (bound : index.val < nodes.val.length) :
    (nodes.set index node).val[index.val]? = some node := by
  rw [Slice.set_val_eq, List.getElem?_set_self bound]

/-- Updating a slot below the Parameters chain preserves its entries and
    records the updated arena prefix. -/
theorem concrete_parameter_set_prefix (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (prefixLength : Nat) (saved : List sf.Node)
    (used : Usize) (nodes : Slice sf.Node) (chain : sf.Chain)
    (entries : StructuredFields.Parameters) (index : Usize) (node : sf.Node)
    (model : ConcreteParameterArena represents input prefixLength saved used nodes chain entries)
    (below : index.val < prefixLength) :
    ConcreteParameterArena represents input prefixLength
      ((nodes.set index node).val.take prefixLength) used (nodes.set index node) chain entries := by
  obtain ⟨prefixBound, _, indices, walk, lowerBound⟩ := model
  refine ⟨prefixBound, rfl, indices, ?_, lowerBound⟩
  apply same_walk walk (Nat.le_refl _)
  intro i member
  apply set_other
  intro eq
  have bounded := lowerBound i member
  rw [eq] at below
  omega

theorem ordered_chain_last
    (walk : OrderedArenaChain model used nodes first last indices entries)
    (nonempty : first ≠ sf.NONE) :
    last ≠ sf.NONE ∧ last ∈ indices ∧ ∃ node, nodes.val[last.val]? = some node ∧ node.next = sf.NONE := by
  induction walk with
  | empty => exact (nonempty rfl).elim
  | entry i node last indices value entries live bound fresh read matchValue rest ih =>
    split
    · rename_i atEnd
      exact ⟨live, by simp, node, read, atEnd⟩
    · rename_i notEnd
      obtain ⟨liveLast, member, tailNode, tailRead, final⟩ := ih notEnd
      exact ⟨liveLast, List.mem_cons_of_mem _ member, tailNode, tailRead, final⟩

theorem find_mem (input : Slice U8) (nodes : Slice sf.Node) (span : sf.Span)
    (indices : List Usize) {i : Usize} {old : sf.Node}
    (found : firstMatchingKey input nodes span indices = some (i, old)) : i ∈ indices := by
  induction indices with
  | nil => simp [firstMatchingKey] at found
  | cons first rest ih =>
    rw [firstMatchingKey] at found
    split at found
    · split at found
      · simp only [Option.some.injEq, Prod.mk.injEq] at found
        exact List.mem_cons.mpr (.inl found.1.symm)
      · exact List.mem_cons_of_mem _ (ih found)
    · exact List.mem_cons_of_mem _ (ih found)

theorem ordered_chain_overwrite
    {α : Type} {model outModel : sf.Node → StructuredFields.Key × α → Prop}
    {newNode old : sf.Node} {key : StructuredFields.Key} {value : α}
    {entries : StructuredFields.OrderedMap α}
    (walk : OrderedArenaChain model used nodes first last indices entries)
    (keyEq : parameterKeyChars input newNode.key = key)
    (readKey : ∀ node entry, model node entry → parameterKeyChars input node.key = entry.1)
    (preserves : ∀ node entry, model node entry → outModel node entry)
    (replaces : ∀ next, outModel { newNode with next := next } (key, value))
    (found : firstMatchingKey input nodes newNode.key indices = some (index, old)) :
    OrderedArenaChain outModel used (nodes.set index { newNode with next := old.next })
      first last indices (StructuredFields.put key value entries) := by
  induction walk with
  | empty => simp [firstMatchingKey] at found
  | entry current node last indices entry entries live bound fresh read representation rest ih =>
    simp only [firstMatchingKey, read] at found
    have sameKey : input.val.slice node.key.start.val node.key.end.val =
        input.val.slice newNode.key.start.val newNode.key.end.val ↔ entry.1 = key := by
      rw [key_bytes_eq, readKey node entry representation, keyEq]
    by_cases same : entry.1 = key
    · rw [ite_eq_left (sameKey.mpr same)] at found
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      rw [StructuredFields.put, ite_eq_left same]
      have position := (List.getElem?_eq_some_iff.mp read).choose
      exact .entry current { newNode with next := node.next } last indices (key, value) entries
        live bound fresh (set_read _ _ _ position) (replaces node.next)
        (ordered_chain_congr rest (Nat.le_refl _)
          (fun j mem => set_other _ _ _ _ fun eq => fresh (eq ▸ mem)) preserves)
    · rw [ite_eq_right (fun equal => same (sameKey.mp equal))] at found
      rw [StructuredFields.put, ite_eq_right same]
      have different : index ≠ current := fun eq => fresh (eq ▸ find_mem _ _ _ _ found)
      exact .entry current node last indices entry _ live bound fresh
        ((set_other _ _ _ _ different).trans read) (preserves node entry representation) (ih found)

theorem ordered_put_missing
    (walk : OrderedArenaChain model used nodes first last indices entries)
    (readKey : ∀ node entry, model node entry → parameterKeyChars input node.key = entry.1)
    (keyEq : parameterKeyChars input span = key)
    (missing : firstMatchingKey input nodes span indices = none) :
    StructuredFields.put key value entries = entries ++ [(key, value)] := by
  induction walk with
  | empty => rfl
  | entry i node last indices entry entries live bound fresh read matchValue rest ih =>
    simp only [firstMatchingKey, read] at missing
    have sameKey : input.val.slice node.key.start.val node.key.end.val =
        input.val.slice span.start.val span.end.val ↔ entry.1 = key := by
      rw [key_bytes_eq, readKey node entry matchValue, keyEq]
    by_cases same : entry.1 = key
    · simp [sameKey.mpr same] at missing
    · rw [ite_eq_right (fun eq => same (sameKey.mp eq))] at missing
      simp [StructuredFields.put, same, ih missing]

theorem ordered_chain_empty
    (walk : OrderedArenaChain model used nodes first last indices entries)
    (atEnd : first = sf.NONE) : last = sf.NONE ∧ indices = [] ∧ entries = [] := by
  cases walk with
  | empty => exact ⟨rfl, rfl, rfl⟩
  | entry _ _ _ _ _ _ live _ _ _ _ _ => exact (live atEnd).elim

theorem ordered_chain_append
    (walk : OrderedArenaChain model used nodes first last indices entries)
    (newLive : newIndex ≠ sf.NONE) (newBound : newIndex.val < used.val)
    (fresh : newIndex ∉ indices)
    (newRead : out.val[newIndex.val]? = some newNode) (endLink : newNode.next = sf.NONE)
    (newValue : outModel newNode entry)
    (preserves : ∀ node entry, model node entry → outModel node entry)
    (links : ∀ node entry, model node entry → outModel { node with next := newIndex } entry)
    (unchanged : ∀ i ∈ indices, i ≠ last → out.val[i.val]? = nodes.val[i.val]?)
    (linked : ∀ old, nodes.val[last.val]? = some old →
      out.val[last.val]? = some { old with next := newIndex }) :
    OrderedArenaChain outModel used out (if first = sf.NONE then newIndex else first)
      newIndex (indices ++ [newIndex]) (entries ++ [entry]) := by
  have singleton : OrderedArenaChain outModel used out newIndex newIndex [newIndex] [entry] := by
    have item := OrderedArenaChain.entry newIndex newNode sf.NONE [] entry [] newLive newBound (by simp)
      newRead newValue (show OrderedArenaChain outModel used out newNode.next sf.NONE [] [] from
        endLink.symm ▸ OrderedArenaChain.empty)
    simpa only [endLink, ite_true] using item
  induction walk with
  | empty => simpa using singleton
  | entry i node last indices value entries live bound freshTail read matchValue rest ih =>
    by_cases closes : node.next = sf.NONE
    · obtain ⟨_, indicesEq, entriesEq⟩ := ordered_chain_empty rest closes
      subst indices entries
      have lastRead : out.val[i.val]? = some { node with next := newIndex } := by
        simpa only [closes, ite_true] using linked node (by simpa only [closes, ite_true] using read)
      have distinct : i ≠ newIndex := by
        intro eq
        exact fresh (by simp [eq])
      have item := OrderedArenaChain.entry i { node with next := newIndex } newIndex [newIndex] value [entry]
        live bound (by simp [distinct]) lastRead (links node value matchValue) singleton
      simpa [live, newLive] using item
    · have lastEq : (if node.next = sf.NONE then i else last) = last := ite_eq_right closes
      have tailLast := ordered_chain_last rest closes
      have other : i ≠ last := fun eq => freshTail (eq ▸ tailLast.2.1)
      have found : out.val[i.val]? = some node :=
        (unchanged i (by simp) (lastEq.symm ▸ other)).trans read
      have tailFresh : newIndex ∉ indices := fun mem => fresh (List.mem_cons_of_mem _ mem)
      have extension := ih tailFresh
        (fun j mem differs => unchanged j (List.mem_cons_of_mem _ mem) (lastEq.symm ▸ differs))
        (by simpa only [lastEq] using linked)
      rw [ite_eq_right closes] at extension
      have firstFresh : i ∉ indices ++ [newIndex] := by
        simp only [List.mem_append, List.mem_singleton]
        intro occurrence
        rcases occurrence with old | eq
        · exact freshTail old
        · exact fresh (by simp [eq])
      have item := OrderedArenaChain.entry i node newIndex (indices ++ [newIndex]) value (entries ++ [entry])
        live bound firstFresh found (preserves node value matchValue) extension
      simpa only [closes, live, ite_false, List.cons_append] using item

/-- Fresh allocation preserves the old chain, and the translated overwrite
    or append implements RFC ordered insertion in the concrete arena. -/
theorem concrete_parameter_insertion (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (prefixLength : Nat) (saved : List sf.Node) :
    ParameterInsertion represents (ConcreteParameterArena represents input prefixLength saved) input := by
  intro chain nodes out index used entries keySpan wire key value model room grows stored keyValid keyEq wireValue
  obtain ⟨prefixBound, prefixEq, indices, oldWalk, lowerBound⟩ := model
  have progress : index.val ≤ used.val := by omega
  have nextPrefixBound : prefixLength ≤ used.val := by omega
  have outPrefix : out.val.take prefixLength = saved := by
    rw [stored, List.take_set_of_le prefixBound, prefixEq]
  have fresh : index ∉ indices := fun member => (Nat.lt_irrefl _ (ordered_indices_used oldWalk _ member))
  have walk : ParameterArenaChain represents input used out chain.first chain.last indices entries := by
    apply same_walk oldWalk progress
    intro i member
    have different : index.val ≠ i.val := fun eq => fresh ((UScalar.eq_imp index i eq) ▸ member)
    rw [stored, List.getElem?_set_ne different]
  have outSize : out.val.length = nodes.val.length := by rw [stored, List.length_set]
  let node := parameterNode keySpan wire
  have newRead : out.val[index.val]? = some node := by rw [stored, List.getElem?_set_self room]
  have newValue : ParameterEntryRepresents represents input node (key, value) := ⟨keyValid, keyEq, wire, rfl, wireValue⟩
  obtain ⟨components, keysValid⟩ := ordered_components walk (fun _ _ entry => entry.1)
  refine ⟨indices, components, keysValid, ?_⟩
  change ∃ next final, (match firstMatchingKey input out node.key indices with
    | some (pos, old) => Aeneas.Std.Result.ok (chain, out.set pos { node with next := old.next })
    | none => sf.Chain.append chain out index) = .ok (next, final) ∧
    final.val.length = nodes.val.length ∧ ConcreteParameterArena represents input prefixLength saved used final next
      (StructuredFields.put key value entries)
  cases hit : firstMatchingKey input out node.key indices with
  | some pair =>
    obtain ⟨pos, old⟩ := pair
    have posBound : prefixLength ≤ pos.val := lowerBound pos (find_mem _ _ _ _ hit)
    refine ⟨chain, out.set pos { node with next := old.next }, rfl, ?_, nextPrefixBound,
      ?_, indices, ordered_chain_overwrite walk keyEq (fun _ _ entry => entry.2.1)
        (fun _ _ entry => entry) (fun _ => newValue) hit, lowerBound⟩
    · rw [Slice.set_val_eq, List.length_set, outSize]
    · rw [Slice.set_val_eq, List.take_set_of_le posBound, outPrefix]
  | none =>
    have newLive : index ≠ sf.NONE := by
      have limit := Slice.length_ineq nodes
      intro equal
      rw [equal] at room
      simp [sf.NONE] at room
      scalar_tac
    have newBound : index.val < used.val := by omega
    have resultEntries : StructuredFields.put key value entries = entries ++ [(key, value)] :=
      ordered_put_missing walk (fun _ _ entry => entry.2.1) keyEq hit
    have closes : node.next = sf.NONE := rfl
    by_cases nonempty : chain.first ≠ sf.NONE
    · obtain ⟨live, member, old, tailRead, _⟩ := ordered_chain_last walk nonempty
      have tailBound := (List.getElem?_eq_some_iff.mp tailRead).choose
      let linked := out.set chain.last { old with next := index }
      let next := { chain with last := index }
      have appended : sf.Chain.append chain out index = .ok (next, linked) := by
        rw [append_refines _ _ _ (.inr tailBound)]
        simp only [tailRead, ite_eq_right live, next, linked]
      have updated : ParameterArenaChain represents input used linked next.first next.last
          (indices ++ [index]) (entries ++ [(key, value)]) := by
        have readIndex : linked.val[index.val]? = some node := by
          have differs : chain.last ≠ index := fun eq => fresh (eq ▸ member)
          exact (set_other _ _ _ _ differs).trans newRead
        have unchanged : ∀ i ∈ indices, i ≠ chain.last → linked.val[i.val]? = out.val[i.val]? :=
          fun i _ diff => set_other _ _ _ _ (Ne.symm diff)
        have linkedTail (entry : sf.Node) (read : out.val[chain.last.val]? = some entry) :
            linked.val[chain.last.val]? = some { entry with next := index } := by
          have eq : old = entry := Option.some.inj (tailRead.symm.trans read)
          subst entry
          exact set_read _ _ _ tailBound
        simpa only [ite_eq_right nonempty] using
          ordered_chain_append walk newLive newBound fresh readIndex closes newValue
            (fun _ _ entry => entry) (fun _ _ entry => entry) unchanged linkedTail
      refine ⟨next, linked, appended, by simp [linked, Slice.set_val_eq, outSize], nextPrefixBound,
        ?_, indices ++ [index], resultEntries.symm ▸ updated, ?_⟩
      · simp only [linked, Slice.set_val_eq, List.take_set_of_le (lowerBound _ member), outPrefix]
      · intro i occurs
        rw [List.mem_append, List.mem_singleton] at occurs
        rcases occurs with earlier | rfl
        · exact lowerBound _ earlier
        · exact prefixBound
    · have endOfChain : chain.first = sf.NONE := not_ne_iff.mp nonempty
      obtain ⟨lastEq, indicesEq, entriesEq⟩ := ordered_chain_empty walk endOfChain
      subst indices entries
      refine ⟨⟨index, index⟩, out, ?_, outSize, nextPrefixBound, outPrefix, [index], ?_, ?_⟩
      · simp [sf.Chain.append, lastEq]
      · have item := OrderedArenaChain.entry index node sf.NONE [] (key, value) [] newLive newBound (by simp)
          newRead newValue (show ParameterArenaChain represents input used out node.next sf.NONE [] [] from
            closes.symm ▸ OrderedArenaChain.empty)
        simpa only [StructuredFields.put, closes, ite_true] using item
      · simpa only [List.mem_singleton, forall_eq] using prefixBound

end HttpsigInterface
