module

public import HttpsigProofs.Lemmas.DictionaryMember
public import HttpsigProofs.Lemmas.KeyWork

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def DictionaryValue (input : Slice U8) (floor : Nat) (used : Usize) (nodes : Slice sf.Node)
    (slots : List Usize) (node : sf.Node) (entry : StructuredFields.Key × StructuredFields.Member) : Prop :=
  KeySpanValid input node.key ∧ parameterKeyChars input node.key = entry.1 ∧
  ∃ origin finish : Usize, floor ≤ origin.val ∧ finish.val ≤ used.val ∧
    (∀ i ∈ slots, i.val ≤ origin.val ∨ finish.val ≤ i.val) ∧
    MemberNodeRepresents input finish nodes origin node entry.2

/-- A Dictionary keeps keys in first-occurrence order. When a newer value
    overwrites an older slot, its payload still points into the region
    allocated for the newer occurrence. Those regions separate each
    member's children and Parameters from the live Dictionary links. -/
def DictionaryArena (input : Slice U8) (floor : Nat)
    (used : Usize) (nodes : Slice sf.Node) (chain : sf.Chain)
    (members : StructuredFields.OrderedMap StructuredFields.Member) : Prop :=
  ∃ slots, OrderedArenaChain (DictionaryValue input floor used nodes slots) used nodes
    chain.first chain.last slots members ∧ ∀ i ∈ slots, floor ≤ i.val

theorem dictionary_arena_empty (input : Slice U8) (floor : Nat) (used : Usize) (nodes : Slice sf.Node) :
    DictionaryArena input floor used nodes ⟨sf.NONE, sf.NONE⟩ [] :=
  ⟨[], .empty, by simp⟩

private theorem dictionary_value_congr
    (value : DictionaryValue input floor used nodes slots node entry)
    (grows : used.val ≤ nextUsed.val) (link : Usize)
    (reads : ∀ origin finish : Usize, floor ≤ origin.val → finish.val ≤ used.val →
      (∀ i ∈ slots, i.val ≤ origin.val ∨ finish.val ≤ i.val) →
      ∀ i, origin.val < i → i < finish.val → out.val[i]? = nodes.val[i]?)
    (liveSlots : ∀ origin finish : Usize, finish.val ≤ used.val →
      (∀ i ∈ slots, i.val ≤ origin.val ∨ finish.val ≤ i.val) →
      ∀ i ∈ nextSlots, i.val ≤ origin.val ∨ finish.val ≤ i.val) :
    DictionaryValue input floor nextUsed out nextSlots { node with next := link } entry := by
  obtain ⟨valid, key, origin, finish, lower, upper, outside, model⟩ := value
  exact ⟨valid, key, origin, finish, lower, upper.trans grows, liveSlots origin finish upper outside,
    member_node_congr _ _ _ _ _ _ _ _ model rfl rfl rfl (reads origin finish lower upper outside)⟩

private theorem dictionary_value_set_slot (value : DictionaryValue input floor used nodes slots node entry)
    (slot : Usize) (updated : sf.Node) (present : slot ∈ slots) (link : Usize) :
    DictionaryValue input floor used (nodes.set slot updated) slots { node with next := link } entry := by
  apply dictionary_value_congr value (Nat.le_refl _) link _ (fun _ _ _ outside => outside)
  intro origin finish lower upper outside i lo hi
  have slotOutside := outside slot present
  rw [Slice.set_val_eq, List.getElem?_set_ne]
  omega

private theorem dictionary_value_set_before
    (value : DictionaryValue input floor used nodes slots node entry)
    (root : Usize) (updated : sf.Node) (below : root.val < floor) :
    DictionaryValue input floor used (nodes.set root updated) slots node entry := by
  apply dictionary_value_congr value (Nat.le_refl _) node.next _ (fun _ _ _ outside => outside)
  intro origin finish lower upper outside i lo hi
  rw [Slice.set_val_eq, List.getElem?_set_ne]
  omega

theorem dictionary_arena_set_before
    (model : DictionaryArena input floor used nodes chain values)
    (root : Usize) (node : sf.Node) (below : root.val < floor) :
    DictionaryArena input floor used (nodes.set root node) chain values := by
  obtain ⟨indices, walk, lower⟩ := model
  refine ⟨indices, ordered_chain_congr walk (Nat.le_refl _) ?_ ?_, lower⟩
  · intro i present
    have above := lower i present
    rw [Slice.set_val_eq, List.getElem?_set_ne]
    omega
  · intro old entry represented
    exact dictionary_value_set_before represented root node below

private theorem dictionary_value_append
    (value : DictionaryValue input floor used nodes slots node entry)
    (grows : used.val ≤ nextUsed.val) (fresh : used.val ≤ newIndex.val)
    (reads : ∀ origin finish : Usize, floor ≤ origin.val → finish.val ≤ used.val →
      (∀ i ∈ slots, i.val ≤ origin.val ∨ finish.val ≤ i.val) →
      ∀ i, origin.val < i → i < finish.val → out.val[i]? = nodes.val[i]?)
    (link : Usize) :
    DictionaryValue input floor nextUsed out (slots ++ [newIndex]) { node with next := link } entry := by
  apply dictionary_value_congr value grows link reads
  intro origin finish upper outside i present
  rw [List.mem_append, List.mem_singleton] at present
  rcases present with old | rfl
  · exact outside i old
  · exact .inr (upper.trans fresh)

private theorem dictionary_fresh_value
    (valid : KeySpanValid input node.key) (key : parameterKeyChars input node.key = entry.1)
    (lower : floor ≤ index.val) (slotsBefore : ∀ i ∈ slots, i.val ≤ index.val)
    (value : MemberNodeRepresents input used nodes index node entry.2) :
    DictionaryValue input floor used nodes slots node entry :=
  ⟨valid, key, index, used, lower, Nat.le_refl _, fun i present => .inl (slotsBefore i present), value⟩

private theorem append_missing_dictionary
    (input : Slice U8) (floor : Nat) (arena : Slice sf.Node)
    (prior used index : Usize) (chain : sf.Chain) (slots : List Usize)
    (values : StructuredFields.OrderedMap StructuredFields.Member) (entry : StructuredFields.Key × StructuredFields.Member)
    (node : sf.Node)
    (walk : OrderedArenaChain (DictionaryValue input floor prior arena slots) used arena
      chain.first chain.last slots values)
    (lower : ∀ i ∈ slots, floor ≤ i.val) (slotUsed : ∀ i ∈ slots, i.val < index.val)
    (ordered : prior.val ≤ index.val) (grows : prior.val ≤ used.val) (freshFloor : floor ≤ index.val)
    (newLive : index ≠ sf.NONE) (newBound : index.val < used.val)
    (newRead : arena.val[index.val]? = some node) (endLink : node.next = sf.NONE)
    (keyValid : KeySpanValid input node.key) (keyEq : parameterKeyChars input node.key = entry.1)
    (freshValue : MemberNodeRepresents input used arena index node entry.2) :
    ∃ next out, sf.Chain.append chain arena index = .ok (next, out) ∧ out.val.length = arena.val.length ∧
      DictionaryArena input floor used out next (values ++ [entry]) ∧
      out.val.take floor = arena.val.take floor := by
  have fresh : index ∉ slots := fun mem => (Nat.lt_irrefl _ (slotUsed index mem))
  let nextSlots := slots ++ [index]
  have slotsBelow : ∀ i ∈ nextSlots, i.val ≤ index.val := by
    intro i present
    rw [show nextSlots = slots ++ [index] by rfl, List.mem_append, List.mem_singleton] at present
    rcases present with old | rfl
    · exact (slotUsed i old).le
    · rfl
  have allAbove : ∀ i ∈ nextSlots, floor ≤ i.val := by
    intro i present
    rw [show nextSlots = slots ++ [index] by rfl, List.mem_append, List.mem_singleton] at present
    rcases present with old | rfl
    · exact lower i old
    · exact freshFloor
  have newest : DictionaryValue input floor used arena nextSlots node entry :=
    dictionary_fresh_value keyValid keyEq freshFloor slotsBelow freshValue
  by_cases nonempty : chain.first ≠ sf.NONE
  · obtain ⟨live, member, tail, found, _⟩ := ordered_chain_last walk nonempty
    have tailBound := (List.getElem?_eq_some_iff.mp found).choose
    let linked := { tail with next := index }
    let out := arena.set chain.last linked
    let next := { chain with last := index }
    have tailLower := lower chain.last member
    have tailBelow := slotUsed chain.last member
    have appendRun := append_refines chain arena index (.inr tailBound)
    simp only [found, ite_eq_right live] at appendRun
    have newReadAfter : out.val[index.val]? = some node := by
      refine (set_other _ _ _ _ ?_).trans newRead
      intro equal
      exact fresh (equal ▸ member)
    have updatedNew : DictionaryValue input floor used out nextSlots node entry :=
      dictionary_value_set_slot newest chain.last linked
        (List.mem_append_left _ member) node.next
    have preserves (old : sf.Node) (value : StructuredFields.Key × StructuredFields.Member)
        (rep : DictionaryValue input floor prior arena slots old value) (link : Usize) :
        DictionaryValue input floor used out nextSlots { old with next := link } value := by
      apply dictionary_value_append rep grows ordered (link := link)
      intro origin finish lo hi outside i after before
      have boundary := outside chain.last member
      rw [show out = arena.set chain.last linked by rfl, Slice.set_val_eq, List.getElem?_set_ne]
      omega
    have unchanged : ∀ i ∈ slots, i ≠ chain.last → out.val[i.val]? = arena.val[i.val]? :=
      fun i _ different => set_other _ _ _ _ (Ne.symm different)
    have tailLinked (old : sf.Node) (read : arena.val[chain.last.val]? = some old) :
        out.val[chain.last.val]? = some { old with next := index } := by
      have same : tail = old := Option.some.inj (found.symm.trans read)
      subst old
      exact set_read _ _ _ tailBound
    have extended := ordered_chain_append walk newLive newBound fresh newReadAfter endLink updatedNew
      (fun old value rep => preserves old value rep old.next)
      (fun old value rep => preserves old value rep index) unchanged tailLinked
    refine ⟨next, out, appendRun, by simp [out], ⟨nextSlots, ?_, allAbove⟩, ?_⟩
    · simpa only [ite_eq_right nonempty, next, nextSlots] using extended
    · simp [out, List.take_set_of_le tailLower]
  · have first : chain.first = sf.NONE := Classical.byContradiction nonempty
    obtain ⟨last, slotEq, valuesEq⟩ := ordered_chain_empty walk first
    subst slots values
    have run := append_refines chain arena index (.inl last)
    rw [last] at run
    refine ⟨⟨index, index⟩, arena, ?_, rfl,
      ⟨[index], ?_, allAbove⟩, rfl⟩
    · cases found : arena.val[sf.NONE.val]? <;> simpa [found] using run
    · have item := OrderedArenaChain.entry index node sf.NONE [] entry [] newLive newBound (by simp)
        newRead newest (show OrderedArenaChain (DictionaryValue input floor used arena [index]) used arena
          node.next sf.NONE [] [] from endLink.symm ▸ OrderedArenaChain.empty)
      simpa only [nextSlots, List.nil_append, endLink, ite_true] using item

/-- An insertion implements the RFC ordered map update and exposes the
    counted key search over the same arena and chain that the insertion reads. -/
theorem dictionary_arena_insert_with_work (input : Slice U8) (floor : Nat) (before parsed : Slice sf.Node)
    (index used : Usize) (chain : sf.Chain)
    (values : StructuredFields.OrderedMap StructuredFields.Member)
    (key : StructuredFields.Key) (value : StructuredFields.Member)
    (lower : floor ≤ index.val) (bounded : used.val ≤ parsed.val.length)
    (model : DictionaryArena input floor index before chain values)
    (newValue : DictionaryMemberRepresents input used parsed index (key, value))
    (frame : parsed.val.take index.val = before.val.take index.val) :
    ∃ linked final, sf.Chain.insert chain input parsed index .Overwrite = .ok (.Ok (), linked, final) ∧
      final.val.length = parsed.val.length ∧
      DictionaryArena input floor used final linked (StructuredFields.put key value values) ∧
      final.val.take floor = parsed.val.take floor ∧
      ∃ (node : sf.Node) (slots : List Usize),
        parsed.val[index.val]? = some node ∧ ComponentChain parsed chain.first slots ∧
        KeySpanValid input node.key ∧
        (∀ i ∈ slots, ∀ old, Slice.index_usize parsed i = .ok old → KeySpanValid input old.key) ∧
        let measured := searchKeysWithWork input parsed node.key slots
        measured.1 = firstMatchingKey input parsed node.key slots ∧
          measured.2 ≤ slots.length * ((keyOctets input node.key).length + 2) := by
  obtain ⟨slots, old, bases⟩ := model
  obtain ⟨node, stored, endLink, valid, keyEq, valueModel⟩ := newValue
  have advance := member_node_in_bounds valueModel
  have grow : index.val ≤ used.val := advance.le
  have belowSlot : ∀ i ∈ slots, i.val < index.val := ordered_indices_used old
  have walk : OrderedArenaChain (DictionaryValue input floor index parsed slots) used parsed
      chain.first chain.last slots values := by
    apply ordered_chain_congr old grow (fun i present => take_reads _ _ _ frame i.val (belowSlot i present))
    intro old entry rep
    apply dictionary_value_congr rep (Nat.le_refl _) old.next _ (fun _ _ _ outside => outside)
    exact fun _ finish _ bound _ i _ hi => take_reads _ _ _ frame i (hi.trans_le bound)
  obtain ⟨components, keys⟩ := ordered_components walk (fun _ _ entry => entry.1)
  have read : Slice.index_usize parsed index = .ok node := by simp [Slice.index_usize, stored]
  have insertion := chain_insert_refines chain input parsed index node .Overwrite slots components read valid keys
  have measured := search_keys_work_bound input parsed node.key slots
  have freshModel : DictionaryValue input floor used parsed slots node (key, value) :=
    dictionary_fresh_value valid keyEq lower (fun i mem => (belowSlot i mem).le) valueModel
  cases hit : firstMatchingKey input parsed node.key slots with
  | none =>
    have indexLive : index ≠ sf.NONE := by
      intro sentinel
      rw [sentinel] at advance
      have maxIndex : sf.NONE.val = Usize.max := none_val
      have capacity := Slice.length_ineq parsed
      omega
    obtain ⟨next, final, run, sameSize, model, preserved⟩ :=
      append_missing_dictionary input floor parsed index used index chain slots values (key, value)
        node walk bases belowSlot (Nat.le_refl _) grow lower indexLive advance stored endLink valid keyEq valueModel
    have specified := ordered_put_missing walk (fun _ _ entry => entry.2.1) keyEq (value := value) hit
    refine ⟨next, final, ?_, sameSize, ?_, preserved, node, slots, stored, components, valid, keys, measured⟩
    · simp [insertion, hit, run]
    · rwa [specified]
  | some pair =>
    obtain ⟨pos, replacedNode⟩ := pair
    let replacement := { node with next := replacedNode.next }
    let final := parsed.set pos replacement
    have isMember := find_mem input parsed node.key slots hit
    have preserves (old : sf.Node) (entry : StructuredFields.Key × StructuredFields.Member)
        (rep : DictionaryValue input floor index parsed slots old entry) :
        DictionaryValue input floor used final slots old entry := by
      apply dictionary_value_congr rep grow old.next _ (fun _ _ _ outside => outside)
      intro origin finish _ _ outside i lo hi
      have separate := outside pos isMember
      rw [show final = parsed.set pos replacement by rfl, Slice.set_val_eq, List.getElem?_set_ne]
      omega
    have replaced (next : Usize) :
        DictionaryValue input floor used final slots { node with next := next } (key, value) :=
      dictionary_value_set_slot freshModel pos replacement isMember next
    have updated : OrderedArenaChain (DictionaryValue input floor used final slots) used final
        chain.first chain.last slots (StructuredFields.put key value values) :=
      ordered_chain_overwrite walk keyEq (fun _ _ entry => entry.2.1) preserves replaced hit
    refine ⟨chain, final, ?_, by simp [final], ⟨slots, updated, bases⟩, ?_,
      node, slots, stored, components, valid, keys, measured⟩
    · simp [insertion, hit, final, replacement]
    · simp [final, List.take_set_of_le (bases pos isMember)]

/-- Inserting a freshly read Dictionary member implements the RFC ordered
    map update. An overwrite preserves the old position and sibling link. -/
theorem dictionary_arena_insert (input : Slice U8) (floor : Nat) (before parsed : Slice sf.Node)
    (index used : Usize) (chain : sf.Chain)
    (values : StructuredFields.OrderedMap StructuredFields.Member)
    (key : StructuredFields.Key) (value : StructuredFields.Member)
    (lower : floor ≤ index.val) (bounded : used.val ≤ parsed.val.length)
    (model : DictionaryArena input floor index before chain values)
    (newValue : DictionaryMemberRepresents input used parsed index (key, value))
    (frame : parsed.val.take index.val = before.val.take index.val) :
    ∃ linked final, sf.Chain.insert chain input parsed index .Overwrite = .ok (.Ok (), linked, final) ∧
      final.val.length = parsed.val.length ∧
      DictionaryArena input floor used final linked (StructuredFields.put key value values) ∧
      final.val.take floor = parsed.val.take floor := by
  obtain ⟨linked, final, run, sameSize, updated, preserved, _⟩ :=
    dictionary_arena_insert_with_work input floor before parsed index used chain values key value lower
      bounded model newValue frame
  exact ⟨linked, final, run, sameSize, updated, preserved⟩

/-- The Dictionary model uses only slots below its used cursor. -/
theorem dictionary_arena_congr
    (model : DictionaryArena input floor used nodes chain values)
    (reads : ∀ i, i < used.val → out.val[i]? = nodes.val[i]?) :
    DictionaryArena input floor used out chain values := by
  obtain ⟨indices, walk, lower⟩ := model
  refine ⟨indices, ordered_chain_congr walk (Nat.le_refl _) ?_ ?_, lower⟩
  · intro i present
    exact reads i.val (ordered_indices_used walk i present)
  · intro node entry value
    have stable := dictionary_value_congr value (Nat.le_refl _) node.next
      (fun _ _ _ upper _ i _ hi => reads i (hi.trans_le upper))
      (fun _ _ _ outside => outside)
    simpa only [show { node with next := node.next } = node by cases node; rfl] using stable


end HttpsigInterface
