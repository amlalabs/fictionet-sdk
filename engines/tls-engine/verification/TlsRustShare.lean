import TlsRustApplicationSend
import TlsRustReassembly
import Entropy
import Timers

open Aeneas Aeneas.Std Result
open fictionet_engine_tls share
open TableProofs (ok_of_spec)

namespace TlsRust.Share

def Phase.spec : share.Phase → TlsEngine.Phase
  | .Start => .start
  | .AnswerHello => .answerHello
  | .RetryHello => .retryHello
  | .EncryptedExtensions => .encryptedExtensions
  | .ServerAuth => .serverAuth
  | .ServerCertificate => .serverCertificate
  | .ServerVerify => .serverVerify
  | .ServerFinished => .serverFinished
  | .ClientStart => .clientStart
  | .ClientCertificate => .clientCertificate
  | .ClientVerify => .clientVerify
  | .ClientFinished => .clientFinished
  | .Connected => .connected

abbrev MayPrepare (p : TlsEngine.Phase) : Prop := p = .start ∨ p = .retryHello ∨ p = .answerHello

theorem phase_agrees (p : share.Phase) : p.can_prepare_share = ok (decide (MayPrepare (Phase.spec p))) := by
  cases p <;> rfl

/-- The entropy source serves the spec's draw at its own position. `position`
counts the TLS draws the source has served; the engine stores no counter, and
the spec's `randomCounter` is this position, unbounded. The law is stated for
one source state: a source with a finite keystream meets it while its next
block fits. -/
def DrawAgreement (inst : Entropy R) (k : TlsEngine.Crypto) (position : R → Nat) (source : R) : Prop :=
  inst.draw source ⦃ out =>
    out.1.val.map byte = k.fresh (position source) 64 ∧ position out.2 = position source + 1 ⦄

/-- Core's keystream as the source: a draw is the next 64 keystream octets,
and the stream advances by 64, whenever they fit in the keystream. -/
theorem stream_draw (inst : fictionet_core.entropy.Generator G) (gen : EntropySpec.Generator) (g : G)
    (computes : EntropyProofs.Computes inst gen g) (m : fictionet_core.entropy.Stream G)
    (inv : EntropyProofs.Inv gen g m)
    (fits : (EntropyProofs.view m).pos + 64 ≤ EntropySpec.keystreamLength) :
    ∃ block next, (fictionet_core.entropy.Stream.Insts.Fictionet_engine_tlsShareEntropy inst).draw m =
        ok (block, next) ∧ EntropyProofs.Inv gen g next ∧
      EntropyProofs.view next = (EntropyProofs.view m).skip 64 ∧
      block.val = gen.window (EntropyProofs.view m).seed (EntropyProofs.view m).pos 64 := by
  have filled := EntropyProofs.fill_spec inst gen g computes m inv (Array.to_slice (Array.repeat 64#usize 0#u8))
  have size : (Array.to_slice (Array.repeat 64#usize 0#u8)).val.length = 64 := by simp [Array.to_slice]
  rw [size, ite_eq_left fits] at filled
  obtain ⟨next, out, ran, kept, moved, octets⟩ := filled
  refine ⟨Array.from_slice (Array.repeat 64#usize 0#u8) out, next, ?_, kept, moved, ?_⟩
  · simp [
      fictionet_core.entropy.Stream.Insts.Fictionet_engine_tlsShareEntropy.draw, lift,
      Array.to_slice_mut, ran]
  · rw [Array.from_slice_val _ _ (by rw [octets]; simp), octets]

private theorem indexed {A : Type _} (v : alloc.vec.Vec A) (i : Usize) (inside : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice A) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, inside]

private theorem increment (i : Usize) (fits : i.val < Usize.max) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))

private theorem slot_loop (table : Shares K) (group : U16) (start : Usize)
    (within : start.val ≤ table.slots.val.length) :
    ∃ found, Shares.slot_loop table group start none = ok found ∧
      match found with
      | none => ∀ i (inside : i < table.slots.val.length), start.val ≤ i → table.slots.val[i].group ≠ group
      | some slot => start.val ≤ slot.val ∧ ∃ inside : slot.val < table.slots.val.length,
          table.slots.val[slot.val].group = group ∧
          ∀ i (before : i < slot.val), start.val ≤ i → (table.slots.val[i]'(before.trans inside)).group ≠ group := by
  by_cases more : start.val < table.slots.val.length
  · rw [Shares.slot_loop]
    have step : start < alloc.vec.Vec.len table.slots := by scalar_tac
    rw [ite_eq_left step, indexed table.slots start more, bind_ok]
    by_cases hit : table.slots.val[start.val].group = group
    · refine ⟨some start, ?_, Nat.le_refl _, more, hit, ?_⟩
      · split
        · rw [Shares.slot_loop]
          simp
        · next different => exact (different hit).elim
      · intro i lower upper
        omega
    · have upper : table.slots.val.length ≤ Usize.max := table.slots.property
      obtain ⟨next, advanced, nextVal⟩ := increment start (by omega)
      obtain ⟨found, ran, exactSlot⟩ := slot_loop table group next (by omega)
      refine ⟨found, ?_, ?_⟩
      · split
        · next same => exact (hit same).elim
        · simp [advanced, ran]
      · cases found with
        | none =>
          intro i inside first
          by_cases current : i = start.val
          · subst i
            exact hit
          · exact exactSlot i inside (by omega)
        | some slot =>
          obtain ⟨first, inside, named, before⟩ := exactSlot
          refine ⟨by omega, inside, named, ?_⟩
          intro i above firstIndex
          by_cases current : i = start.val
          · subst i
            exact hit
          · exact before i above (by omega)
  · refine ⟨none, ?_, ?_⟩
    · rw [Shares.slot_loop]
      have last : ¬ start < alloc.vec.Vec.len table.slots := by scalar_tac
      simp [last]
    · intro i inside firstIndex
      omega
termination_by table.slots.val.length - start.val
decreasing_by omega

/-- The lookup chooses the first matching slot, including when a trusted
configuration lists the same group more than once. -/
theorem slot_agrees (table : Shares K) (group : U16) : Shares.slot table group ⦃ found =>
    match found with
    | none => ∀ i (inside : i < table.slots.val.length), table.slots.val[i].group ≠ group
    | some slot => ∃ inside : slot.val < table.slots.val.length,
        table.slots.val[slot.val].group = group ∧
        ∀ i (before : i < slot.val), (table.slots.val[i]'(before.trans inside)).group ≠ group ⦄ := by
  obtain ⟨found, ran, valid⟩ := slot_loop table group 0#usize (by simp)
  rw [Shares.slot, ran]
  apply (WP.spec_ok _).mpr
  cases found with
  | none => exact fun i inside => valid i inside (by simp)
  | some slot =>
    obtain ⟨_, inside, named, before⟩ := valid
    exact ⟨inside, named, fun i lt => before i lt (by simp)⟩

private theorem mutable_slot {A : Type _} (v : alloc.vec.Vec A) (i : Usize) (inside : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice A) v i = ok (v.val[i.val], v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, inside]

private theorem shift_erase (xs : List Usize) (used i : Nat) (inside : i + 1 < used) (bound : used ≤ xs.length) :
    ((xs.set i xs[i + 1]).take used).eraseIdx (i + 1) = (xs.take used).eraseIdx i := by
  have valid : (xs.take used).length = used := by simp [Nat.min_eq_left bound]
  have after : ((xs.set i xs[i + 1]).take used).length = used := by simp [Nat.min_eq_left bound]
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt (by omega), List.length_eraseIdx_of_lt (by omega), after, valid]
  · intro j a b
    by_cases first : j < i
    · simp [List.getElem_eraseIdx, first, show j < i + 1 by omega]
      exact List.getElem_set_ne (i := i) (j := j) (by omega) _
    · by_cases same : j = i
      · subst j
        simp [List.getElem_eraseIdx]
      · have last : ¬ j < i + 1 := by omega
        simp [List.getElem_eraseIdx, first, last]
        exact List.getElem_set_ne (i := i) (j := j + 1) (by omega) _

/-- Only index entries move during preparation. Starting from one vacancy,
the scan removes its old position and stops at the final position. -/
private theorem shift_order (v : alloc.vec.Vec Usize) (used atIndex : Usize)
    (position : atIndex.val < used.val) (bound : used.val ≤ v.val.length) :
    ∃ order last, Shares.move_to_end_loop atIndex used v = ok (last, order) ∧
      order.val.length = v.val.length ∧ last.val + 1 = used.val ∧
      order.val.take last.val = (v.val.take used.val).eraseIdx atIndex.val := by
  have maximum : v.val.length ≤ Usize.max := v.property
  obtain ⟨next, moved, nextVal⟩ := increment atIndex (by omega)
  rw [Shares.move_to_end_loop, moved, bind_ok]
  by_cases shift : next.val < used.val
  · have room : next.val < v.val.length := by omega
    have first : atIndex.val < v.val.length := by omega
    let slid := v.set atIndex v.val[next.val]
    have length : slid.val.length = v.val.length := by simp [slid]
    obtain ⟨order, last, ran, sized, finish, content⟩ := shift_order slid used next shift (by omega)
    have head : next < used := by scalar_tac
    refine ⟨order, last, ?_, sized.trans length, finish, ?_⟩
    · rw [ite_eq_left head, indexed v next room, bind_ok, mutable_slot v atIndex first, bind_ok]
      exact ran
    · rw [content]
      have slide : (slid.val.take used.val).eraseIdx next.val = (v.val.take used.val).eraseIdx atIndex.val := by
        simpa only [slid, nextVal, alloc.vec.Vec.set_val_eq] using
          (shift_erase v.val used.val atIndex.val (by omega) bound)
      exact slide
  · have endAt : atIndex.val + 1 = used.val := by omega
    have noShift : ¬ next < used := by scalar_tac
    refine ⟨v, atIndex, by rw [ite_eq_right noShift], rfl, endAt, ?_⟩
    have count : (v.val.take used.val).length = used.val := by simp [Nat.min_eq_left bound]
    rw [List.eraseIdx_eq_take_drop_succ, endAt, List.drop_of_length_le count.le,
      List.append_nil, List.take_take, Nat.min_eq_left (Nat.le_of_lt position)]
termination_by used.val - atIndex.val
decreasing_by omega

def order (table : Shares K) : List Usize := table.order.val.take table.prepared.val

private theorem position_loop (v : alloc.vec.Vec Usize) (used slot start : Usize)
    (seen : start.val ≤ used.val) (bound : used.val ≤ v.val.length) :
    ∃ pos, Shares.position_loop v used slot start used = ok pos ∧
      pos.val = start.val + ((v.val.take used.val).drop start.val).idxOf slot := by
  have size : (v.val.take used.val).length = used.val := by simp [Nat.min_eq_left bound]
  by_cases more : start.val < used.val
  · have inside : start.val < v.val.length := by omega
    let row := v.val[start.val]
    have tail : (v.val.take used.val).drop start.val = row :: (v.val.take used.val).drop (start.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega : start.val < (v.val.take used.val).length)]
      simp [row]
    have scanning : start < used := by scalar_tac
    rw [Shares.position_loop, ite_eq_left scanning, indexed v start inside, bind_ok]
    by_cases hit : row = slot
    · refine ⟨start, ?_, ?_⟩
      · split
        · rw [Shares.position_loop]
          simp
        · next no => exact (no hit).elim
      · rw [tail, hit, List.idxOf_cons_self, Nat.add_zero]
    · have maximum : v.val.length ≤ Usize.max := v.property
      obtain ⟨next, advanced, val⟩ := increment start (by omega)
      obtain ⟨pos, ran, found⟩ := position_loop v used slot next (by omega) bound
      refine ⟨pos, ?_, ?_⟩
      · split
        · next good => exact (hit good).elim
        · simp [advanced, ran]
      · rw [found, tail, List.idxOf_cons_ne _ hit, val]
        omega
  · have exhausted : start.val = used.val := by omega
    have stop : ¬ start < used := by scalar_tac
    refine ⟨used, ?_, ?_⟩
    · rw [Shares.position_loop, ite_eq_right stop]
    · rw [exhausted, List.drop_of_length_le size.le]
      simp
termination_by used.val - start.val
decreasing_by omega

private theorem position_agrees (table : Shares K) (slot : Usize) (bound : table.prepared.val ≤ table.order.val.length) :
    Shares.position table slot ⦃ pos => pos.val = (order table).idxOf slot ⦄ := by
  obtain ⟨pos, located, correct⟩ := position_loop table.order table.prepared slot 0#usize (by simp) bound
  rw [Shares.position, located]
  exact (WP.spec_ok _).mpr (by simpa [order] using correct)

/-- Moving a prepared slot keeps the slots and the count. Its index leaves
its place in the ordered view and goes to the end; all other indices keep
their order. -/
private theorem move_to_end_agrees {K : Type} (table : Shares K) (slot : Usize)
    (bound : table.prepared.val ≤ table.order.val.length) (present : slot ∈ order table) :
    Shares.move_to_end table slot ⦃ next =>
      next.slots = table.slots ∧ next.prepared = table.prepared ∧
      next.order.val.length = table.order.val.length ∧
      order next = (order table).erase slot ++ [slot] ⦄ := by
  obtain ⟨pos, located, val⟩ := ok_of_spec (position_agrees table slot bound)
  have count : (order table).length = table.prepared.val := by simp [order, Nat.min_eq_left bound]
  have hit := List.idxOf_lt_length_of_mem present
  rw [← val, count] at hit
  obtain ⟨shifted, last, shiftedCall, extent, finalIndex, contents⟩ :=
    shift_order table.order table.prepared pos hit bound
  have lastRoom : last.val < shifted.val.length := by omega
  have erased : (table.order.val.take table.prepared.val).eraseIdx pos.val = (order table).erase slot := by
    change (order table).eraseIdx pos.val = _
    rw [val, List.erase_eq_eraseIdx_of_idxOf]
    rfl
  unfold Shares.move_to_end
  rw [located, bind_ok, shiftedCall, bind_ok]
  change (do
    let a ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) shifted last
    ok ({ table with order := a.2 slot } : Shares K)) ⦃ _ => _ ⦄
  rw [mutable_slot shifted last lastRoom, bind_ok]
  apply (WP.spec_ok _).mpr
  refine ⟨rfl, rfl, by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using extent, ?_⟩
  change ((shifted.set last slot).val.take table.prepared.val) = _
  rw [alloc.vec.Vec.set_val_eq, ← finalIndex,
    List.take_succ_eq_append_getElem (by rwa [List.length_set]), List.take_set_of_le (Nat.le_refl _),
    List.getElem_set_self, contents, erased]

/-- Appending writes the slot after the prepared prefix and counts it. -/
private theorem append_agrees {K : Type} (table : Shares K) (slot : Usize)
    (free : table.prepared.val < table.order.val.length) :
    Shares.append table slot ⦃ next =>
      next.slots = table.slots ∧ next.order.val.length = table.order.val.length ∧
      next.prepared.val ≤ next.order.val.length ∧ order next = order table ++ [slot] ⦄ := by
  have maximum : table.order.val.length ≤ Usize.max := table.order.property
  obtain ⟨used, countCall, count⟩ := increment table.prepared (by omega)
  unfold Shares.append
  rw [mutable_slot table.order table.prepared free, bind_ok]
  change (do
    let i ← table.prepared + 1#usize
    ok ({ table with order := table.order.set table.prepared slot, prepared := i } : Shares K)) ⦃ _ => _ ⦄
  rw [countCall, bind_ok]
  apply (WP.spec_ok _).mpr
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp [count]; omega
  · change ((table.order.set table.prepared slot).val.take used.val) = _
    rw [alloc.vec.Vec.set_val_eq, count, List.take_succ_eq_append_getElem (by rwa [List.length_set]),
      List.take_set_of_le (Nat.le_refl _), List.getElem_set_self]
    rfl

/-- A store replaces only the selected physical key. Its index moves to
the end of the ordered view and all other indices keep their order. A
first key is appended without a scan; `occupied` is the table's own
record of which slots hold a key. -/
theorem store_agrees {K : Type} (table : Shares K) (slot : Usize) (key : K)
    (valid : slot.val < table.slots.val.length) (bound : table.prepared.val ≤ table.order.val.length)
    (available : slot ∉ order table → table.prepared.val < table.order.val.length)
    (occupied : (table.slots.val[slot.val].key).isSome ↔ slot ∈ order table) :
    Shares.store table slot key ⦃ next =>
      next.slots = table.slots.set slot { table.slots.val[slot.val] with key := some key } ∧
      next.order.val.length = table.order.val.length ∧ next.prepared.val ≤ next.order.val.length ∧
      order next = (order table).erase slot ++ [slot] ⦄ := by
  unfold Shares.store
  rw [indexed table.slots slot valid, bind_ok]
  cases stored : table.slots.val[slot.val].key with
  | some held =>
    have present : slot ∈ order table := occupied.mp (by simp [stored])
    obtain ⟨moved, call, sameSlots, samePrepared, extent, reordered⟩ :=
      ok_of_spec (move_to_end_agrees table slot bound present)
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, call, bind_ok]
    rw [sameSlots, mutable_slot table.slots slot valid, bind_ok]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, extent, ?_, reordered⟩
    rw [extent, samePrepared]
    exact bound
  | none =>
    have vacant : slot ∉ order table := fun present => by simpa [stored] using occupied.mpr present
    obtain ⟨appended, call, sameSlots, extent, room, reordered⟩ :=
      ok_of_spec (append_agrees table slot (available vacant))
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, call, bind_ok]
    rw [sameSlots, mutable_slot table.slots slot valid, bind_ok]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, extent, room, ?_⟩
    change order appended = _
    rw [reordered, List.erase_of_not_mem vacant]

structure Storage (table : Shares K) : Prop where
  extent : table.order.val.length = table.slots.val.length
  used : table.prepared.val ≤ table.order.val.length
  distinct : (order table).Nodup
  valid : ∀ slot ∈ order table, slot.val < table.slots.val.length

private theorem storage_room (table : Shares K) (storage : Storage table) (slot : Usize)
    (valid : slot.val < table.slots.val.length) (pending : slot ∉ order table) :
    table.prepared.val < table.order.val.length := by
  have distinct : (slot :: order table).Nodup := .cons pending storage.distinct
  have injective : Function.Injective (fun i : Usize => i.val) := fun _ _ => UScalar.eq_of_val_eq
  have all := distinct.map injective
  have members : ((slot :: order table).map (fun i : Usize => i.val)) ⊆ List.range table.slots.val.length := by
    intro n has
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp has
    rcases List.mem_cons.mp hi with rfl | other
    · exact List.mem_range.mpr valid
    · exact List.mem_range.mpr (storage.valid i other)
  have total := all.length_le_of_subset members
  simpa [order, storage.extent, Nat.min_eq_left storage.used] using total

private def wireGroup (group : U16) : UInt16 := UInt16.ofNat group.val

private theorem group_injective : Function.Injective wireGroup := by
  intro a b same
  apply UScalar.eq_of_val_eq
  have eq := congrArg UInt16.toNat same
  simpa [wireGroup, UInt16.toNat_ofNat, Nat.mod_eq_of_lt a.lt_succ_max,
    Nat.mod_eq_of_lt b.lt_succ_max] using eq

private def groupAt (table : Shares K) (i : Nat) : Option U16 := table.slots.val[i]?.map ShareSlot.group

def FirstSlot (table : Shares K) (group : U16) (slot : Usize) : Prop :=
  groupAt table slot.val = some group ∧ ∀ i < slot.val, groupAt table i ≠ some group

private theorem first_unique {table : Shares K} {group : U16} {a b : Usize}
    (x : FirstSlot table group a) (y : FirstSlot table group b) : a = b := by
  apply UScalar.eq_of_val_eq
  exact Nat.le_antisymm (Nat.le_of_not_gt fun earlier => x.2 _ earlier y.1)
    (Nat.le_of_not_gt fun earlier => y.2 _ earlier x.1)

def privateAt (keyBytes : K → Tls.Bytes) (table : Shares K) (slot : Usize) : Option (UInt16 × Tls.Bytes) :=
  table.slots.val[slot.val]?.bind fun row => row.key.map fun key => (wireGroup row.group, keyBytes key)

def keys (keyBytes : K → Tls.Bytes) (table : Shares K) : List (UInt16 × Tls.Bytes) :=
  (order table).filterMap (privateAt keyBytes table)

structure TableRep (keyBytes : K → Tls.Bytes) (cfg : TlsEngine.Config) (table : Shares K)
    (expected : List (UInt16 × Tls.Bytes)) : Prop where
  storage : Storage table
  catalog : table.slots.val.map (wireGroup ∘ ShareSlot.group) = cfg.groups
  primary : ∀ slot ∈ order table, ∃ group, FirstSlot table group slot
  occupied : ∀ slot, (privateAt keyBytes table slot).isSome ↔ slot ∈ order table
  retained : keys keyBytes table = expected

private def unprepared {K : Type} (group : U16) : ShareSlot K := ⟨group, none⟩

private theorem initialize_slots {K : Type} (groups : Slice U16) (rows : alloc.vec.Vec (ShareSlot K)) (i : Usize)
    (count : rows.val.length = i.val) :
    Shares.new_loop groups rows i ⦃ next => next.val = rows.val ++ (groups.val.drop i.val).map unprepared ⦄ := by
  by_cases more : i.val < groups.length
  · have maximum : groups.length ≤ Usize.max := groups.property
    obtain ⟨row, read, exactRow⟩ := ok_of_spec (Slice.index_usize_spec groups i more)
    obtain ⟨kept, pushed, shape⟩ := ok_of_spec (alloc.vec.Vec.push_spec rows (unprepared row) (by omega))
    obtain ⟨next, advanced, val⟩ := increment i (by omega)
    have scanning : i < Slice.len groups := by scalar_tac
    have newLen : kept.val.length = next.val := by simp [shape, count, val]
    obtain ⟨built, ran, remaining⟩ := ok_of_spec (initialize_slots groups kept next newLen)
    rw [Shares.new_loop, ite_eq_left scanning, read, bind_ok]
    change (do let v ← rows.push (unprepared row); let j ← i + 1#usize; Shares.new_loop groups v j) ⦃ _ => _ ⦄
    rw [pushed, bind_ok, advanced, bind_ok, ran]
    apply (WP.spec_ok _).mpr
    rw [shape, val, exactRow, List.append_assoc] at remaining
    rw [List.drop_eq_getElem_cons more, List.map_cons]
    exact remaining
  · have stop : ¬ i < Slice.len groups := by scalar_tac
    have done : groups.val.length ≤ i.val := Nat.le_of_not_gt more
    rw [Shares.new_loop, ite_eq_right stop]
    simp [List.drop_of_length_le done]
termination_by groups.length - i.val
decreasing_by omega

/-- Start with a slot for every configured group and no retained keys. -/
theorem shares_start {K : Type} (keyBytes : K → Tls.Bytes) (cfg : TlsEngine.Config) (groups : Slice U16)
    (configured : groups.val.map wireGroup = cfg.groups) :
    Shares.new K groups ⦃ table => TableRep keyBytes cfg table [] ⦄ := by
  unfold Shares.new
  have size : (alloc.vec.Vec.with_capacity (ShareSlot K) (Slice.len groups)).val.length = (0#usize).val := rfl
  obtain ⟨rows, made, stored⟩ := ok_of_spec
    (initialize_slots groups (alloc.vec.Vec.with_capacity (ShareSlot K) (Slice.len groups)) 0#usize size)
  have layout : rows.val = groups.val.map unprepared := by simpa [alloc.vec.Vec.with_capacity] using stored
  change (do
    let slots ← Shares.new_loop groups (alloc.vec.Vec.with_capacity (ShareSlot K) (Slice.len groups)) 0#usize
    let order ← alloc.vec.from_elem core.clone.CloneUsize 0#usize (Slice.len groups)
    ok (⟨slots, order, 0#usize⟩ : Shares K)) ⦃ _ => _ ⦄
  rw [made, bind_ok]
  step as ⟨orderVec, initialized⟩
  refine ⟨⟨?_, by simp, by simp [order], by simp [order]⟩, ?_, ?_, ?_, by simp [keys, order]⟩
  · simp [initialized, layout]
  · rw [layout, List.map_map]
    exact configured
  · simp [order]
  · intro i
    simp [privateAt, order, layout, List.getElem?_map, unprepared]

private theorem primary_of_lookup (table : Shares K) (group : U16) (slot : Usize)
    (inside : slot.val < table.slots.val.length) (named : table.slots.val[slot.val].group = group)
    (before : ∀ i (earlier : i < slot.val), (table.slots.val[i]'(earlier.trans inside)).group ≠ group) :
    FirstSlot table group slot := by
  refine ⟨by simp [groupAt, List.getElem?_eq_getElem inside, named], ?_⟩
  intro i earlier
  simpa [groupAt, List.getElem?_eq_getElem (earlier.trans inside)] using before i earlier

private theorem group_member (cfg : TlsEngine.Config) (table : Shares K)
    (catalog : table.slots.val.map (wireGroup ∘ ShareSlot.group) = cfg.groups) (group : U16) :
    wireGroup group ∈ cfg.groups ↔ ∃ i, groupAt table i = some group := by
  rw [← catalog, List.mem_map]
  constructor
  · rintro ⟨row, found, equal⟩
    obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp found
    exact ⟨i, by simp [groupAt, List.getElem?_eq_getElem inside, group_injective equal]⟩
  · rintro ⟨i, found⟩
    by_cases inside : i < table.slots.val.length
    · refine ⟨table.slots.val[i], List.getElem_mem _, ?_⟩
      simp [groupAt, List.getElem?_eq_getElem inside] at found
      exact congrArg wireGroup found
    · simp [groupAt, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)] at found

private theorem updated_rows {K : Type} (table next : Shares K) (slot : Usize) (key : K)
    (inside : slot.val < table.slots.val.length)
    (update : next.slots = table.slots.set slot { table.slots.val[slot.val] with key := some key }) :
    next.slots.val.length = table.slots.val.length ∧
    next.slots.val.map (wireGroup ∘ ShareSlot.group) = table.slots.val.map (wireGroup ∘ ShareSlot.group) ∧
    ∀ i, groupAt next i = groupAt table i := by
  have same : next.slots.val.map ShareSlot.group = table.slots.val.map ShareSlot.group := by
    rw [update, alloc.vec.Vec.set_val_eq, List.map_set]
    let groups := table.slots.val.map ShareSlot.group
    have exactName : groups[slot.val]'(by simpa [groups] using inside) = table.slots.val[slot.val].group := by
      simp [groups]
    change groups.set slot.val table.slots.val[slot.val].group = groups
    rw [← exactName, List.set_getElem_self]
  refine ⟨by simp [update], ?_, ?_⟩
  · simpa only [List.map_map] using congrArg (List.map wireGroup) same
  · intro i
    simpa [groupAt, List.getElem?_map] using congrArg (fun rows : List U16 => rows[i]?) same

private theorem prepared_update {K : Type} (keyBytes : K → Tls.Bytes) (cfg : TlsEngine.Config)
    (table : Shares K) (expected : List (UInt16 × Tls.Bytes)) (rep : TableRep keyBytes cfg table expected)
    (slot : Usize) (group : U16) (selected : FirstSlot table group slot)
    (inside : slot.val < table.slots.val.length) (key : K) :
    Shares.store table slot key ⦃ next =>
      TableRep keyBytes cfg next (expected.filter (fun p => p.1 != wireGroup group) ++ [(wireGroup group, keyBytes key)]) ⦄ := by
  have occupied : (table.slots.val[slot.val].key).isSome ↔ slot ∈ order table := by
    rw [← rep.occupied slot]
    simp [privateAt, List.getElem?_eq_getElem inside, Option.isSome_map]
  obtain ⟨next, ran, slots, extent, bound, inserted⟩ := ok_of_spec
    (store_agrees table slot key inside rep.storage.used (storage_room table rep.storage slot inside) occupied)
  obtain ⟨rows, catalog, names⟩ := updated_rows table next slot key inside slots
  have first : ∀ g i, FirstSlot next g i ↔ FirstSlot table g i := by
    intro g i
    simp [FirstSlot, names]
  have keyAt : privateAt keyBytes next slot = some (wireGroup group, keyBytes key) := by
    have groupEq : table.slots.val[slot.val].group = group := by
      simpa [groupAt, List.getElem?_eq_getElem inside] using selected.1
    simp [privateAt, slots, alloc.vec.Vec.set_val_eq, inside, groupEq]
  have unedited : ∀ i, i ≠ slot → privateAt keyBytes next i = privateAt keyBytes table i := by
    intro i different
    have unequal : slot.val ≠ i.val := fun same => different (UScalar.eq_of_val_eq same.symm)
    simp [privateAt, slots, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne unequal]
  have stays : (order table).erase slot = (order table).filter (· != slot) := rep.storage.distinct.erase_eq_filter slot
  have slotGone : slot ∉ (order table).erase slot := by simp [stays]
  have oldName : ∀ i ∈ order table, (privateAt keyBytes table i).map Prod.fst =
      (groupAt table i).map wireGroup := by
    intro i present
    have occupied := (rep.occupied i).mpr present
    unfold privateAt groupAt at *
    cases atRow : table.slots.val[i.val]? with
    | none => simp [atRow] at occupied
    | some row =>
      cases stored : row.key with
      | none => simp [atRow, stored] at occupied
      | some _ => simp [stored]
  have matched : ∀ i ∈ order table, (groupAt table i).map wireGroup = some (wireGroup group) ↔ i = slot := by
    intro i present
    obtain ⟨other, firstAt⟩ := rep.primary i present
    rw [firstAt.1, Option.map_some, Option.some.injEq]
    constructor
    · intro same
      cases group_injective same
      exact first_unique firstAt selected
    · rintro rfl
      exact congrArg wireGroup (Option.some.inj (firstAt.1.symm.trans selected.1))
  rw [ran]
  apply (WP.spec_ok _).mpr
  refine ⟨⟨by rw [extent, rows, rep.storage.extent], bound, ?_, ?_⟩, catalog.trans rep.catalog, ?_, ?_, ?_⟩
  · rw [inserted, List.nodup_append]
    refine ⟨List.erase_sublist.nodup rep.storage.distinct, by simp, ?_⟩
    intro i present j atEnd same
    have exactSlot : j = slot := List.mem_singleton.mp atEnd
    exact slotGone ((same.trans exactSlot) ▸ present)
  · intro i present
    rw [inserted, List.mem_append, List.mem_singleton] at present
    rcases present with other | same
    · rw [rows]
      exact rep.storage.valid i (List.mem_of_mem_erase other)
    · simpa only [rows, same] using inside
  · intro i present
    rw [inserted, List.mem_append, List.mem_singleton] at present
    rcases present with other | same
    · obtain ⟨g, picked⟩ := rep.primary i (List.mem_of_mem_erase other)
      exact ⟨g, (first g i).mpr picked⟩
    · subst i
      exact ⟨group, (first group slot).mpr selected⟩
  · intro i
    by_cases same : i = slot
    · subst i
      simp [keyAt, inserted]
    · simp [unedited i same, inserted, stays, rep.occupied, same]
  · rw [keys, inserted, List.filterMap_append, List.filterMap_cons, keyAt, List.filterMap_nil, ← rep.retained]
    congr 1
    rw [keys, List.filter_filterMap, stays]
    rw [List.filterMap_filter]
    apply List.filterMap_congr
    intro i present
    by_cases same : i = slot
    · subst i
      have v := (oldName slot present).trans ((matched slot present).mpr rfl)
      cases row : privateAt keyBytes table slot with
      | none => simp [row] at v
      | some pair =>
        have eq : pair.1 = wireGroup group := by simpa [row] using v
        simp [Option.filter, eq]
    · have difference : (privateAt keyBytes table i).map Prod.fst ≠ some (wireGroup group) := by
        rw [oldName i present]
        exact fun h => same ((matched i present).mp h)
      rw [unedited i same]
      cases row : privateAt keyBytes table i with
      | none => simp
      | some pair =>
        have unequalGroup : pair.1 ≠ wireGroup group := by simpa [row] using difference
        have unequalIndex : i.val ≠ slot.val := fun eq => same (UScalar.eq_of_val_eq eq)
        simp [Option.filter, unequalGroup, unequalIndex]

def preparedState (k : TlsEngine.Crypto) (c : TlsEngine.State) (group : UInt16) : TlsEngine.State :=
  { c with localShares := c.localShares.filter (fun p => p.1 != group) ++
      [(group, k.privateKey group (k.fresh c.randomCounter 64))]
           randomCounter := c.randomCounter + 1 }

/-- The hello state stands for the spec state: the phase, the prepared keys
in order, and the source's position as the spec's draw index. -/
structure HelloRep (keyBytes : K → Tls.Bytes) (cfg : TlsEngine.Config) (position : R → Nat)
    (rust : HelloState R K) (c : TlsEngine.State) : Prop where
  phase : Phase.spec rust.phase = c.phase
  shares : TableRep keyBytes cfg rust.shares c.localShares
  draws : position rust.entropy = c.randomCounter

def ShareService (inst : PrivateShare S K) (k : TlsEngine.Crypto) (service : S)
    (keyBytes : K → Tls.Bytes) : Prop :=
  ∀ group fresh, inst.private_key service group fresh ⦃ key =>
    keyBytes key = k.privateKey (wireGroup group) (fresh.val.map byte) ⦄

/-- At a live hello phase a configured group is prepared exactly once, with
the source's one next block. Refusal preserves the table, phase, and
source, and one of the guards of the spec step is false. -/
theorem prepare_local {R K S : Type} (source : Entropy R) (inst : PrivateShare S K)
    (k : TlsEngine.Crypto) (cfg : TlsEngine.Config) (position : R → Nat) (rust : HelloState R K)
    (c : TlsEngine.State) (keyBytes : K → Tls.Bytes) (rep : HelloRep keyBytes cfg position rust c)
    (entropy : DrawAgreement source k position rust.entropy) (service : S)
    (crypto : ShareService inst k service keyBytes) (group : U16) :
    HelloState.prepare source inst rust service group ⦃ out =>
      if out.1 then
        MayPrepare c.phase ∧ wireGroup group ∈ cfg.groups ∧
          HelloRep keyBytes cfg position out.2 (preparedState k c (wireGroup group)) ∧
          ∃ block, source.draw rust.entropy = ok (block, out.2.entropy)
      else out.2 = rust ∧ ¬ (MayPrepare c.phase ∧ wireGroup group ∈ cfg.groups) ⦄ := by
  unfold HelloState.prepare
  rw [phase_agrees, rep.phase, bind_ok]
  by_cases may : MayPrepare c.phase
  swap
  · simp [may]
  simp only [may, decide_true, ite_true]
  obtain ⟨found, searched, meaning⟩ := ok_of_spec (slot_agrees rust.shares group)
  rw [searched, bind_ok]
  have member := group_member cfg rust.shares rep.shares.catalog group
  cases found with
  | none =>
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, fun h => ?_⟩
    obtain ⟨i, named⟩ := member.mp h.2
    by_cases inside : i < rust.shares.slots.val.length
    · exact meaning i inside (by simpa [groupAt, List.getElem?_eq_getElem inside] using named)
    · simp [groupAt, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)] at named
  | some slot =>
    obtain ⟨inside, named, earlier⟩ := meaning
    have selected := primary_of_lookup rust.shares group slot inside named earlier
    have configured := member.mpr ⟨_, selected.1⟩
    obtain ⟨⟨fresh, after⟩, drew, freshEq, count⟩ := ok_of_spec entropy
    obtain ⟨key, derived, material⟩ := ok_of_spec (crypto group fresh)
    obtain ⟨table, stored, preserved⟩ := ok_of_spec
      (prepared_update keyBytes cfg rust.shares c.localShares rep.shares slot group selected inside key)
    have materialEq : keyBytes key = k.privateKey (wireGroup group) (k.fresh c.randomCounter 64) := by
      rw [material, freshEq, rep.draws]
    have updatedTable : TableRep keyBytes cfg table (preparedState k c (wireGroup group)).localShares := by
      simpa [preparedState, materialEq] using preserved
    change (do
      let pair ← source.draw rust.entropy
      let key ← inst.private_key service group pair.1
      let table ← rust.shares.store slot key
      ok (true, { rust with shares := table, entropy := pair.2 })) ⦃ _ => _ ⦄
    rw [drew, bind_ok, derived, bind_ok, stored, bind_ok]
    exact (WP.spec_ok _).mpr ⟨trivial, configured,
      ⟨rep.phase, updatedTable, count.trans (by rw [rep.draws]; rfl)⟩, fresh, rfl⟩

open control delivery read send transport write

abbrev Directions (A R K : Type) := ApplicationSend.Directions A (HelloState R K)
abbrev Endpoint (B A R K P E : Type) (T N : Usize) :=
  Transport (Session (Connection B (Directions A R K)) P T) (Output E) N

private def hello (tx : Directions A R K) : HelloState R K := tx.state.state.handshake.handshake

private def withHello (tx : Directions A R K) (hello : HelloState R K) : Directions A R K :=
  { tx with state := { tx.state with state := { tx.state.state with handshake :=
      { tx.state.state.handshake with handshake := hello } } } }

private theorem no_prepare (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (group : UInt16) (spec : TlsEngine.Endpoint)
    (excluded : ¬ (spec.connection.failed = false ∧ MayPrepare spec.connection.phase ∧ group ∈ cfg.groups)) :
    ∀ target, ¬ TlsEngine.Transition w k cfg spec (.input (.prepareShare group)) .silent target := by
  intro target step
  cases step with
  | input _ _ _ _ _ moved _ =>
    cases moved with
    | share _ active phase configured => exact excluded ⟨active, phase, configured⟩

variable {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Directions A R K → tickets.Tickets P T → TlsEngine.State → Prop} {other : E → TlsEngine.Effect}
  {cfg : TlsEngine.Config} {rust : Endpoint B A R K P E T N} {spec : TlsEngine.Endpoint}

private def withLive (rust : Endpoint B A R K P E T N)
    (session : Session (Connection B (Directions A R K)) P T) : Endpoint B A R K P E T N :=
  { rust with read := match rust.read with
    | .Open _ => .Open session
    | .Closed _ => .Closed session
    | .Failed => .Failed }

private theorem prepared_relation (k : TlsEngine.Crypto) (group : UInt16)
    (rep : Control.Related octets rest other cfg rust spec)
    (session : Session (Connection B (Directions A R K)) P T)
    (live : rust.read = .Open session ∨ rust.read = .Closed session)
    (result : HelloState R K)
    (keep : rest session.state.state session.tickets spec.connection →
      rest (withHello session.state.state result) session.tickets (preparedState k spec.connection group)) :
    Control.Related octets rest other cfg
      (withLive rust { session with state := { session.state with state := withHello session.state.state result } })
      ⟨preparedState k spec.connection group, spec.output⟩ := by
  obtain ⟨capacity, space, ⟨clock, held⟩, effects, queue, shape, cursor⟩ := rep
  refine ⟨capacity, space, ⟨clock, ?_⟩, effects, queue, shape, cursor⟩
  rcases live with pos | pos <;> simp only [withLive, pos] at held ⊢
  all_goals
    obtain ⟨active, closed, side, first, client, server, writeClosed, reply, exports, component⟩ := held
    exact ⟨active, closed, side, first, client, server, writeClosed, reply, exports, keep component⟩

/-- Both sides of preparing a share at the public endpoint call. The
taken side emits no effect, takes the source's next block, and is the spec
step to the prepared state. The refused side preserves the endpoint and no
spec transition exists. There is no domain premise on the draw index: the
engine stores none, and the spec's `randomCounter` is unbounded. -/
theorem prepare_share_step {S : Type} (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (source : Entropy R) (inst : PrivateShare S K) (position : R → Nat)
    (rep : Control.Related octets rest other cfg rust spec) (service : S) (group : U16)
    (keyBytes : K → Tls.Bytes) (crypto : ShareService inst k service keyBytes)
    (held : ∀ tx cache, rest tx cache spec.connection →
      HelloRep keyBytes cfg position (hello tx) spec.connection ∧
        DrawAgreement source k position (hello tx).entropy)
    (keep : ∀ tx cache next, rest tx cache spec.connection →
      HelloRep keyBytes cfg position next (preparedState k spec.connection (wireGroup group)) →
      (∃ block, source.draw (hello tx).entropy = ok (block, next.entropy)) →
      rest (withHello tx next) cache (preparedState k spec.connection (wireGroup group))) :
    let ran := TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share
      source inst rust service group
    (∃ next, ran = ok (true, next) ∧
      TlsEngine.Transition w k cfg spec (.input (.prepareShare (wireGroup group))) .silent
        ⟨preparedState k spec.connection (wireGroup group), spec.output⟩ ∧
      Control.Related octets rest other cfg next ⟨preparedState k spec.connection (wireGroup group), spec.output⟩) ∨
    (ran = ok (false, rust) ∧ ∀ next,
      ¬ TlsEngine.Transition w k cfg spec (.input (.prepareShare (wireGroup group))) .silent next) := by
  dsimp only
  have live := rep.2.2.1.2
  cases status : rust.read with
  | Failed =>
    have erased : spec.connection = TlsEngine.erase spec.connection := by simpa only [status] using live
    have dead : spec.connection.failed = true := congrArg TlsEngine.State.failed erased
    refine Or.inr ⟨?_, no_prepare w k cfg _ spec (by simp [dead])⟩
    simp [TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share, Transport.live_mut, status]
  | Open session | Closed session =>
    all_goals
      simp only [status] at live
      have present : rust.read = .Open session ∨ rust.read = .Closed session := by simp [status]
      obtain ⟨current, entropy⟩ := held _ _ live.2.2.2.2.2.2.2.2.2
      obtain ⟨⟨take, changed⟩, ran, result⟩ := ok_of_spec
        (prepare_local source inst k cfg position (hello session.state.state) spec.connection keyBytes
          current entropy service crypto group)
      simp only [hello] at ran
      cases take with
      | false =>
        obtain ⟨unchanged, reason⟩ : changed = hello session.state.state ∧ _ := result
        subst changed
        have same : withLive rust session = rust := by unfold withLive; rw [status]; cases rust; simp_all
        refine Or.inr ⟨?_, no_prepare w k cfg _ spec (fun h => reason ⟨h.2.1, h.2.2⟩)⟩
        unfold withLive at same
        simp [TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share,
          Transport.live_mut, status, ran, hello] at same ⊢
        exact same
      | true =>
        obtain ⟨may, groupReady, now, drawn⟩ := result
        let next := withLive rust { session with state := { session.state with state := withHello session.state.state changed } }
        have step := TlsEngine.Step.share (w := w) (k := k) (cfg := cfg) spec.connection
          (wireGroup group) live.1 may groupReady
        refine Or.inl ⟨next, ?_, ?_, prepared_relation k _ rep session present changed
          (fun before => keep _ _ _ before now drawn)⟩
        · simp [TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share,
            Transport.live_mut, status, ran, next, withLive, withHello]
        · simpa [TlsEngine.queueAfter, preparedState, live.1] using
            (TlsEngine.Transition.input _ _ spec.output [] _ step
              (by simpa [TlsEngine.queueAfter, preparedState, live.1] using Control.pending_bound rep))

section Witness

open TlsEngine.HandshakeExample (codec config crypto supported)
open EntropyProofs (view)

private abbrev PrivateKey := Array U8 64#usize
private abbrev Source := fictionet_core.entropy.Stream Unit
private abbrev ExampleSession := Session (Connection Unit (Directions Empty Source PrivateKey)) Unit 4#usize
private abbrev ExampleEndpoint := Endpoint Unit Empty Source PrivateKey Unit Unit 4#usize 16#usize

private def seed := Array.repeat 32#usize 42#u8
private def gen := fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator
private def source : Entropy Source := fictionet_core.entropy.Stream.Insts.Fictionet_engine_tlsShareEntropy gen
private def privateShare : PrivateShare Unit PrivateKey := ⟨fun _ _ fresh => ok fresh⟩
private def keyOctets (p : PrivateKey) : Tls.Bytes := p.val.map byte

/-- The keystream serves 64 octets per TLS draw. -/
private def position (m : Source) : Nat := (view m).pos / 64

/-- Draw `index` reads the keystream from the start of the `index`-th 64-octet
block, as many octets as asked. -/
private noncomputable def witnessCrypto : TlsEngine.Crypto :=
  { crypto with fresh := fun index bytes =>
    (EntropySpec.Generator.chacha20.window (EntropyProofs.seedOf seed) (64 * index) bytes).map byte }

/-- The stream is core's ChaCha20 keystream of the witness seed, at a draw
boundary. -/
private def StreamAt (m : Source) : Prop :=
  EntropyProofs.Inv EntropySpec.Generator.chacha20 () m ∧
    view m = ⟨EntropyProofs.seedOf seed, 64 * position m⟩

private theorem seeded_draw (m : Source) (here : StreamAt m)
    (fits : 64 * position m + 64 ≤ EntropySpec.keystreamLength) :
    DrawAgreement source witnessCrypto position m ∧
      ∀ block next, source.draw m = ok (block, next) → StreamAt next := by
  obtain ⟨block, next, ran, kept, moved, octets⟩ :=
    stream_draw gen EntropySpec.Generator.chacha20 () EntropyProofs.chacha20_computes m here.1
      (by rw [here.2]; exact fits)
  rw [here.2] at moved octets
  have advanced : position next = position m + 1 := by
    simp only [position, moved, EntropySpec.Stream.skip]
    omega
  refine ⟨?_, fun b n drew => ?_⟩
  · change source.draw m ⦃ _ => _ ⦄
    rw [show source.draw m = ok (block, next) from ran]
    apply (WP.spec_ok _).mpr
    refine ⟨?_, advanced⟩
    simp [witnessCrypto, octets]
  · have same : next = n := by
      have := ran.symm.trans drew
      simp only [ok.injEq, Prod.mk.injEq] at this
      exact this.2
    subst same
    refine ⟨kept, ?_⟩
    rw [moved, advanced]
    simp only [EntropySpec.Stream.skip, Nat.mul_succ]

private def fixtureGroups : Slice U16 := Slice.from [23#u16, 29#u16] (by scalar_tac)

/-- From the translated TLS constructor and core's translated ChaCha20
stream, prepare X25519 on the default client. The share is the stream's
first 64 octets, the stream moves to the next draw, and the FIFO is
unchanged. -/
theorem prepare_share_witness :
    TlsEngine.Supported codec witnessCrypto config ∧
    ∃ (stream : Source) (table : Shares PrivateKey) (session live : ExampleSession) (start next : ExampleEndpoint),
      fictionet_core.entropy.Stream.with_generator gen () seed = ok stream ∧
      Shares.new PrivateKey fixtureGroups = ok table ∧
      Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) ∧
      TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share
        source privateShare start () 29#u16 = ok (true, next) ∧
      TlsEngine.Transition codec witnessCrypto config (TlsEngine.initial config) (.input (.prepareShare 29))
        .silent ⟨preparedState witnessCrypto (TlsEngine.initial config).connection 29, []⟩ ∧
      next.read = .Open live ∧ position (hello live.state.state).entropy = 1 ∧
      keys keyOctets (hello live.state.state).shares = [(29, witnessCrypto.fresh 0 64)] := by
  refine ⟨?_, ?_⟩
  · have original : TlsEngine.RecordServicesOk codec crypto :=
      supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have revised : TlsEngine.RecordServicesOk codec witnessCrypto :=
      ⟨original.recordBytes, original.header, original.expandLength, original.hashLength,
        original.hmacLength, original.nonceParameters, original.suiteHash⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      _, a22, a23, a24, _⟩ := supported
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      revised, a22, a23, a24, fun index bytes => by simp [witnessCrypto]⟩
  let origin := TlsEngine.initial config
  obtain ⟨stream, seeded, streamInv, streamView⟩ :=
    EntropyProofs.with_generator_spec gen EntropySpec.Generator.chacha20 () EntropyProofs.chacha20_computes seed
  have startAt : StreamAt stream := ⟨streamInv, by simp [streamView, position, EntropySpec.Stream.new]⟩
  have startPosition : position stream = 0 := by simp [position, streamView, EntropySpec.Stream.new]
  obtain ⟨table, created, empty⟩ := ok_of_spec (shares_start keyOctets config fixtureGroups rfl)
  obtain ⟨rows, _, _⟩ := TableProofs.new_spec Unit Unit 4#usize
  obtain ⟨timers, _, _⟩ := TimersProofs.new_spec 4#usize 4#usize
  obtain ⟨fragments, _, _⟩ := ok_of_spec (Reassembly.starts (alloc.vec.Vec.new U8))
  let initialHello : HelloState Source PrivateKey := ⟨.Start, table, stream⟩
  let exports : exporter.Exporters := ⟨none, none⟩
  let rx : Read Empty (Receive (SendState (HelloState Source PrivateKey))) :=
    ⟨.Plaintext, none, .Regular, 0#u64, 0#u64,
      ⟨⟨fragments, .Plaintext⟩, false, false, false, 0#u64, 0#u64, ⟨false, 0#u64, initialHello⟩⟩⟩
  let session : ExampleSession := ⟨⟨⟨.Client, none, false, false, false, .Settled⟩, exports,
    ⟨.Plaintext, false, rx, .Unavailable⟩⟩, ⟨rows, timers, Array.repeat 4#usize 0#usize, 0#usize⟩⟩
  let octets : fictionet_core.byte_stream.octets.Octets Unit → Tls.Bytes := fun _ => []
  let other : Unit → TlsEngine.Effect := fun _ => .log 0
  let rest : Directions Empty Source PrivateKey → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun tx cache c => HelloRep keyOctets config position (hello tx) c ∧ StreamAt (hello tx).entropy ∧
      cache.len.val = c.tickets.length
  have live : Control.Live octets rest config session origin.connection := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, by
      change (HelloReply.Settled = .Owed ↔ TlsEngine.Side.client = .server ∧ _)
      simp, ⟨rfl, rfl⟩,
      ⟨rfl, empty, startPosition⟩, startAt, rfl⟩
  obtain ⟨start, built, _, rep⟩ := TransportProofs.transport_starts (N := 16#usize)
    (Control.Live octets rest config) (Control.output other) config session 0#u64 rfl rfl (by decide) live
  have derive : ShareService privateShare witnessCrypto () keyOctets := by
    intro group fresh
    apply (WP.spec_ok _).mpr
    have size : (List.map byte fresh.val).length ≤ TlsEngine.privateKeyLimit := by
      simp [TlsEngine.privateKeyLimit]
    simp [keyOctets, witnessCrypto, TlsEngine.HandshakeExample.crypto, List.take_of_length_le size]
  have room : ∀ m : Source, position m = origin.connection.randomCounter →
      64 * position m + 64 ≤ EntropySpec.keystreamLength := by
    intro m here
    rw [here]
    change 64 * 0 + 64 ≤ 64 * 2 ^ 64
    decide
  have held : ∀ tx table, rest tx table origin.connection →
      HelloRep keyOctets config position (hello tx) origin.connection ∧
        DrawAgreement source witnessCrypto position (hello tx).entropy :=
    fun tx table tracked =>
      ⟨tracked.1, (seeded_draw _ tracked.2.1 (room _ tracked.1.draws)).1⟩
  have keep : ∀ tx table after, rest tx table origin.connection →
      HelloRep keyOctets config position after (preparedState witnessCrypto origin.connection 29) →
      (∃ block, source.draw (hello tx).entropy = ok (block, after.entropy)) →
      rest (withHello tx after) table (preparedState witnessCrypto origin.connection 29) := by
    intro tx table after tracked afterRep ⟨block, drew⟩
    exact ⟨afterRep, (seeded_draw _ tracked.2.1 (room _ tracked.1.draws)).2 block _ drew, tracked.2.2⟩
  have step := prepare_share_step codec witnessCrypto source privateShare position rep () 29#u16 keyOctets
    derive held keep
  rcases step with ⟨next, ran, moved, related⟩ | ⟨_, refused⟩
  · have state := related.2.2.1.2
    cases status : next.read with
    | Open live =>
      simp only [status] at state
      have tracked : HelloRep keyOctets config position (hello live.state.state)
          (preparedState witnessCrypto origin.connection 29) :=
        state.2.2.2.2.2.2.2.2.2.1
      exact ⟨stream, table, session, live, start, next, seeded, created, built, ran, moved, status,
        tracked.draws, tracked.shares.retained⟩
    | Closed _ =>
      simp only [status] at state
      cases state.2.1
    | Failed =>
      simp only [status] at state
      have failed := congrArg TlsEngine.State.failed state
      cases failed
  · exact (refused _ (.input _ _ [] [] _ (.share _ 29 rfl (.inl rfl) (by decide)) (by simp))).elim

end Witness

#print axioms stream_draw
#print axioms slot_agrees
#print axioms store_agrees
#print axioms prepare_share_step
#print axioms prepare_share_witness

end TlsRust.Share
