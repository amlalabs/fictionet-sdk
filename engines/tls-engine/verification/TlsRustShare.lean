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

/-- The core generator's block belongs to this TLS draw index. The seed
and generator remain private to the caller and fixed for the connection. -/
def DrawAgreement (inst : fictionet_core.entropy.Generator G) (k : TlsEngine.Crypto) (draws : Draws G) : Prop :=
  ∀ index, inst.block draws.generator draws.seed index ⦃ out =>
    out.val.map byte = k.fresh index.val 64 ⦄

/-- Draw one full block, using its index exactly once. At the last
representable next index, refuse unchanged instead of wrapping. -/
theorem draw_agrees (inst : fictionet_core.entropy.Generator G) (k : TlsEngine.Crypto) (draws : Draws G)
    (agreement : DrawAgreement inst k draws) : Draws.draw inst draws ⦃ out =>
    match out.1 with
    | none => out.2 = draws ∧ draws.next.val + 1 = 2 ^ 64
    | some fresh => fresh.val.map byte = k.fresh draws.next.val 64 ∧
        ∃ next, out.2 = { draws with next } ∧ next.val = draws.next.val + 1 ⦄ := by
  unfold Draws.draw
  split
  · next max =>
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, ?_⟩
    rw [max]
    rfl
  · next below =>
    obtain ⟨block, generated, law⟩ := ok_of_spec (agreement draws.next)
    have maximum : core.num.U64.MAX.val = U64.max := by rw [U64.max_eq]; rfl
    have notLast : draws.next.val ≠ U64.max := fun eq => below (UScalar.eq_of_val_eq (eq.trans maximum.symm))
    have fits : draws.next.val + (1#u64).val ≤ U64.max := by scalar_tac
    obtain ⟨next, bumped, count⟩ := ok_of_spec (U64.add_spec (x := draws.next) (y := 1#u64) fits)
    rw [generated, bind_ok, bumped, bind_ok]
    exact (WP.spec_ok _).mpr ⟨law, next, rfl, count⟩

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
    ∃ order last, Shares.store_loop v used atIndex = ok (order, last) ∧
      order.val.length = v.val.length ∧ last.val + 1 = used.val ∧
      order.val.take last.val = (v.val.take used.val).eraseIdx atIndex.val := by
  have maximum : v.val.length ≤ Usize.max := v.property
  obtain ⟨next, moved, nextVal⟩ := increment atIndex (by omega)
  rw [Shares.store_loop, moved, bind_ok]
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

/-- A store replaces only the selected physical key. Its index moves to
the end of the ordered view and all other indices keep their order. -/
theorem store_agrees {K : Type} (table : Shares K) (slot : Usize) (key : K)
    (valid : slot.val < table.slots.val.length) (bound : table.prepared.val ≤ table.order.val.length)
    (available : slot ∉ order table → table.prepared.val < table.order.val.length) :
    Shares.store table slot key ⦃ next =>
      next.slots = table.slots.set slot { table.slots.val[slot.val] with key := some key } ∧
      next.order.val.length = table.order.val.length ∧ next.prepared.val ≤ next.order.val.length ∧
      order next = (order table).erase slot ++ [slot] ⦄ := by
  obtain ⟨pos, located, val⟩ := ok_of_spec (position_agrees table slot bound)
  have count : (order table).length = table.prepared.val := by simp [order, Nat.min_eq_left bound]
  have update : ∃ used, (if pos = table.prepared then table.prepared + 1#usize else ok table.prepared) = ok used ∧
      pos.val < used.val ∧ used.val ≤ table.order.val.length ∧
      (table.order.val.take used.val).eraseIdx pos.val = (order table).erase slot := by
    by_cases missing : slot ∈ order table
    · have hit := List.idxOf_lt_length_of_mem missing
      rw [← val, count] at hit
      have already : pos ≠ table.prepared := by scalar_tac
      refine ⟨table.prepared, by simp [already], hit, bound, ?_⟩
      change (order table).eraseIdx pos.val = _
      rw [val, List.erase_eq_eraseIdx_of_idxOf]
      rfl
    · have absent := (List.idxOf_eq_length_iff.mpr missing : (order table).idxOf slot = (order table).length)
      have follows : pos.val = table.prepared.val := val.trans (absent.trans count)
      have fresh : pos = table.prepared := UScalar.eq_of_val_eq follows
      have maxLen : table.order.val.length ≤ Usize.max := table.order.property
      obtain ⟨used, appended, add⟩ := increment table.prepared (by have := available missing; omega)
      have fits : used.val ≤ table.order.val.length := by have := available missing; omega
      refine ⟨used, by simp [fresh, appended], by omega, fits, ?_⟩
      have cap : (table.order.val.take used.val).length = used.val := by simp [Nat.min_eq_left fits]
      have last : pos.val + 1 = used.val := by omega
      rw [List.eraseIdx_eq_take_drop_succ, last, List.drop_of_length_le cap.le, List.append_nil, List.take_take,
        Nat.min_eq_left (by omega : pos.val ≤ used.val), follows]
      exact (List.erase_of_not_mem missing).symm
  obtain ⟨used, budget, capacity, bounded, erased⟩ := update
  obtain ⟨shifted, last, shiftedCall, extent, finalIndex, contents⟩ :=
    shift_order table.order used pos capacity bounded
  have lastRoom : last.val < shifted.val.length := by omega
  unfold Shares.store
  rw [located, bind_ok, budget, bind_ok, shiftedCall, bind_ok]
  change (do
    let a ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) shifted last
    let b ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (ShareSlot K)) table.slots slot
    ok (⟨b.2 { b.1 with key := some key }, a.2 slot, used⟩ : Shares K)) ⦃ _ => _ ⦄
  rw [mutable_slot shifted last lastRoom, bind_ok, mutable_slot table.slots slot valid, bind_ok]
  apply (WP.spec_ok _).mpr
  refine ⟨rfl, by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using extent, ?_, ?_⟩
  · simpa only [alloc.vec.Vec.set_val_eq, List.length_set, extent] using bounded
  · change ((shifted.set last slot).val.take used.val) = _
    rw [alloc.vec.Vec.set_val_eq, ← finalIndex,
      List.take_succ_eq_append_getElem (by rwa [List.length_set]), List.take_set_of_le (Nat.le_refl _),
      List.getElem_set_self, contents, erased]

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
  obtain ⟨next, ran, slots, extent, bound, inserted⟩ := ok_of_spec
    (store_agrees table slot key inside rep.storage.used (storage_room table rep.storage slot inside))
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

def Fits (c : TlsEngine.State) : Prop := c.randomCounter + 1 < 2 ^ 64

def preparedState (k : TlsEngine.Crypto) (c : TlsEngine.State) (group : UInt16) : TlsEngine.State :=
  { c with localShares := c.localShares.filter (fun p => p.1 != group) ++
      [(group, k.privateKey group (k.fresh c.randomCounter 64))]
           randomCounter := c.randomCounter + 1 }

structure HelloRep (keyBytes : K → Tls.Bytes) (cfg : TlsEngine.Config) (rust : HelloState G K)
    (c : TlsEngine.State) : Prop where
  phase : Phase.spec rust.phase = c.phase
  shares : TableRep keyBytes cfg rust.shares c.localShares
  draws : rust.draws.next.val = c.randomCounter

def ShareService (inst : PrivateShare S K) (k : TlsEngine.Crypto) (service : S)
    (keyBytes : K → Tls.Bytes) : Prop :=
  ∀ group fresh, inst.private_key service group fresh ⦃ key =>
    keyBytes key = k.privateKey (wireGroup group) (fresh.val.map byte) ⦄

/-- At a live hello phase a configured group is prepared exactly once.
Refusal preserves the table, phase, and entropy state, and one of the
guards in the restricted step is false. -/
theorem prepare_local {G K S : Type} (gen : fictionet_core.entropy.Generator G) (inst : PrivateShare S K)
    (k : TlsEngine.Crypto) (cfg : TlsEngine.Config) (rust : HelloState G K) (c : TlsEngine.State)
    (keyBytes : K → Tls.Bytes) (rep : HelloRep keyBytes cfg rust c)
    (entropy : DrawAgreement gen k rust.draws) (service : S) (crypto : ShareService inst k service keyBytes)
    (group : U16) :
    HelloState.prepare gen inst rust service group ⦃ out =>
      if out.1 then
        MayPrepare c.phase ∧ wireGroup group ∈ cfg.groups ∧ Fits c ∧
          HelloRep keyBytes cfg out.2 (preparedState k c (wireGroup group)) ∧
          out.2.draws.generator = rust.draws.generator ∧ out.2.draws.seed = rust.draws.seed
      else out.2 = rust ∧ ¬ (MayPrepare c.phase ∧ wireGroup group ∈ cfg.groups ∧ Fits c) ⦄ := by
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
    obtain ⟨i, named⟩ := member.mp h.2.1
    by_cases inside : i < rust.shares.slots.val.length
    · exact meaning i inside (by simpa [groupAt, List.getElem?_eq_getElem inside] using named)
    · simp [groupAt, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)] at named
  | some slot =>
    obtain ⟨inside, named, earlier⟩ := meaning
    have selected := primary_of_lookup rust.shares group slot inside named earlier
    have configured := member.mpr ⟨_, selected.1⟩
    obtain ⟨⟨drawn, updated⟩, drew, shape⟩ := ok_of_spec (draw_agrees gen k rust.draws entropy)
    change (do
      let pair ← Draws.draw gen rust.draws
      match pair.1 with
      | none => ok (false, { rust with draws := pair.2 })
      | some fresh => do
        let key ← inst.private_key service group fresh
        let table ← rust.shares.store slot key
        ok (true, { rust with shares := table, draws := pair.2 })) ⦃ _ => _ ⦄
    rw [drew, bind_ok]
    cases drawn with
    | none =>
      obtain ⟨rfl, limit⟩ := shape
      have cannot : ¬ Fits c := by simp [Fits, ← rep.draws, limit]
      simp [configured, cannot]
    | some fresh =>
      obtain ⟨freshEq, after, rfl, count⟩ := shape
      obtain ⟨key, derived, material⟩ := ok_of_spec (crypto group fresh)
      obtain ⟨table, stored, preserved⟩ := ok_of_spec
        (prepared_update keyBytes cfg rust.shares c.localShares rep.shares slot group selected inside key)
      have countFits : Fits c := by
        unfold Fits
        rw [← rep.draws, ← count]
        exact after.lt_succ_max
      have materialEq : keyBytes key = k.privateKey (wireGroup group) (k.fresh c.randomCounter 64) := by
        rw [material, freshEq, rep.draws]
      have updatedTable : TableRep keyBytes cfg table (preparedState k c (wireGroup group)).localShares := by
        simpa [preparedState, materialEq] using preserved
      simp only [derived, bind_ok, stored]
      exact (WP.spec_ok _).mpr ⟨trivial, configured, countFits,
        ⟨rep.phase, updatedTable, count.trans (by rw [rep.draws]; rfl)⟩, rfl, rfl⟩

open control delivery read send transport write

abbrev Directions (A G K : Type) := ApplicationSend.Directions A (HelloState G K)
abbrev Endpoint (B A G K P E : Type) (T N : Usize) :=
  Transport (Session (Connection B (Directions A G K)) P T) (Output E) N

private def hello (tx : Directions A G K) : HelloState G K := tx.state.state.handshake.handshake

private def withHello (tx : Directions A G K) (hello : HelloState G K) : Directions A G K :=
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
  {rest : Directions A G K → tickets.Tickets P T → TlsEngine.State → Prop} {other : E → TlsEngine.Effect}
  {cfg : TlsEngine.Config} {rust : Endpoint B A G K P E T N} {spec : TlsEngine.Endpoint}

private def withLive (rust : Endpoint B A G K P E T N)
    (session : Session (Connection B (Directions A G K)) P T) : Endpoint B A G K P E T N :=
  { rust with read := match rust.read with
    | .Open _ => .Open session
    | .Closed _ => .Closed session
    | .Failed => .Failed }

private theorem prepared_relation (k : TlsEngine.Crypto) (group : UInt16)
    (rep : Control.Related octets rest other cfg rust spec)
    (session : Session (Connection B (Directions A G K)) P T)
    (live : rust.read = .Open session ∨ rust.read = .Closed session)
    (result : HelloState G K)
    (keep : rest session.state.state session.tickets spec.connection →
      rest (withHello session.state.state result) session.tickets (preparedState k spec.connection group)) :
    Control.Related octets rest other cfg
      (withLive rust { session with state := { session.state with state := withHello session.state.state result } })
      ⟨preparedState k spec.connection group, spec.output⟩ := by
  obtain ⟨capacity, space, ⟨clock, held⟩, effects, queue, shape, cursor⟩ := rep
  refine ⟨capacity, space, ⟨clock, ?_⟩, effects, queue, shape, cursor⟩
  rcases live with pos | pos <;> simp only [withLive, pos] at held ⊢
  all_goals
    obtain ⟨active, closed, side, first, client, server, writeClosed, exports, component⟩ := held
    exact ⟨active, closed, side, first, client, server, writeClosed, exports, keep component⟩

/-- Both sides of preparing a share at the public endpoint call. The
taken side emits no effect and advances the entropy index once. The
refused side preserves the endpoint and excludes every spec transition
inside the explicit run domain for the next draw. -/
theorem prepare_share_step {S : Type} (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (gen : fictionet_core.entropy.Generator G) (inst : PrivateShare S K)
    (rep : Control.Related octets rest other cfg rust spec) (service : S) (group : U16)
    (keyBytes : K → Tls.Bytes) (crypto : ShareService inst k service keyBytes)
    (held : ∀ tx cache, rest tx cache spec.connection →
      HelloRep keyBytes cfg (hello tx) spec.connection ∧ DrawAgreement gen k (hello tx).draws)
    (keep : ∀ tx cache next, rest tx cache spec.connection →
      HelloRep keyBytes cfg next (preparedState k spec.connection (wireGroup group)) →
      next.draws.generator = (hello tx).draws.generator → next.draws.seed = (hello tx).draws.seed →
      rest (withHello tx next) cache (preparedState k spec.connection (wireGroup group))) :
    let ran := TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share
      gen inst rust service group
    (∃ next, ran = ok (true, next) ∧ Fits spec.connection ∧
      TlsEngine.Transition w k cfg spec (.input (.prepareShare (wireGroup group))) .silent
        ⟨preparedState k spec.connection (wireGroup group), spec.output⟩ ∧
      Control.Related octets rest other cfg next ⟨preparedState k spec.connection (wireGroup group), spec.output⟩) ∨
    (ran = ok (false, rust) ∧ (Fits spec.connection → ∀ next,
      ¬ TlsEngine.Transition w k cfg spec (.input (.prepareShare (wireGroup group))) .silent next)) := by
  dsimp only
  have live := rep.2.2.1.2
  cases status : rust.read with
  | Failed =>
    have erased : spec.connection = TlsEngine.erase spec.connection := by simpa only [status] using live
    have dead : spec.connection.failed = true := congrArg TlsEngine.State.failed erased
    refine Or.inr ⟨?_, fun _ => no_prepare w k cfg _ spec (by simp [dead])⟩
    simp [TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share, Transport.live_mut, status]
  | Open session | Closed session =>
    all_goals
      simp only [status] at live
      have present : rust.read = .Open session ∨ rust.read = .Closed session := by simp [status]
      obtain ⟨current, entropy⟩ := held _ _ live.2.2.2.2.2.2.2.2
      obtain ⟨⟨take, changed⟩, ran, result⟩ := ok_of_spec
        (prepare_local gen inst k cfg (hello session.state.state) spec.connection keyBytes current entropy service crypto group)
      simp only [hello] at ran
      cases take with
      | false =>
        obtain ⟨unchanged, reason⟩ : changed = hello session.state.state ∧ _ := result
        subst changed
        have same : withLive rust session = rust := by unfold withLive; rw [status]; cases rust; simp_all
        refine Or.inr ⟨?_, fun fits => no_prepare w k cfg _ spec (fun h => reason ⟨h.2.1, h.2.2, fits⟩)⟩
        unfold withLive at same
        simp [TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share,
          Transport.live_mut, status, ran, hello] at same ⊢
        exact same
      | true =>
        obtain ⟨may, groupReady, fits, now, generator, seed⟩ := result
        let next := withLive rust { session with state := { session.state with state := withHello session.state.state changed } }
        have step := TlsEngine.Step.share (w := w) (k := k) (cfg := cfg) spec.connection
          (wireGroup group) live.1 may groupReady
        refine Or.inl ⟨next, ?_, fits, ?_, prepared_relation k _ rep session present changed
          (fun before => keep _ _ _ before now generator seed)⟩
        · simp [TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share,
            Transport.live_mut, status, ran, next, withLive, withHello]
        · simpa [preparedState, live.1] using
            (TlsEngine.Transition.input _ _ spec.output [] _ step
              (by simpa [live.1] using Control.pending_bound rep))

/-- The current raw transition admits another prepare operation at the last
machine index. The run used by the Rust refinement must bound this draw. -/
theorem spec_prepare_at_limit (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (group : UInt16) (configured : group ∈ cfg.groups) :
    let c : TlsEngine.State := { (TlsEngine.initial cfg).connection with randomCounter := 2 ^ 64 - 1 }
    ∃ d, TlsEngine.Transition w k cfg ⟨c, []⟩ (.input (.prepareShare group)) .silent d ∧
      d.connection.randomCounter = 2 ^ 64 := by
  dsimp only
  let c : TlsEngine.State := { (TlsEngine.initial cfg).connection with randomCounter := 2 ^ 64 - 1 }
  have moved := TlsEngine.Step.share (w := w) (k := k) c group rfl (.inl rfl) configured
  refine ⟨_, .input _ _ [] [] _ moved (by simp), ?_⟩
  change (2 ^ 64 - 1) + 1 = (2 : Nat) ^ 64
  decide

section Witness

open TlsEngine.HandshakeExample (codec config crypto supported)

private abbrev PrivateKey := Array U8 64#usize
private abbrev ExampleSession := Session (Connection Unit (Directions Empty Unit PrivateKey)) Unit 4#usize
private abbrev ExampleEndpoint := Endpoint Unit Empty Unit PrivateKey Unit Unit 4#usize 16#usize

private def seed := Array.repeat 32#usize 42#u8
private def gen := fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator
private def privateShare : PrivateShare Unit PrivateKey := ⟨fun _ _ fresh => ok fresh⟩
private def keyOctets (p : PrivateKey) : Tls.Bytes := p.val.map byte

private noncomputable def witnessCrypto : TlsEngine.Crypto :=
  { crypto with fresh := fun index bytes =>
    ((EntropySpec.Generator.chacha20.block (EntropyProofs.seedOf seed) index).map byte).take bytes }

private theorem seeded_draw (draws : Draws Unit) (known : draws.seed = seed) : DrawAgreement gen witnessCrypto draws := by
  intro index
  obtain ⟨block, call, exactBlock⟩ := EntropyProofs.chacha20_computes.1 draws.seed index
  have ran : gen.block draws.generator draws.seed index = ok block := call
  rw [ran]
  apply (WP.spec_ok _).mpr
  rw [known] at exactBlock
  have size : (EntropySpec.Generator.chacha20.block (EntropyProofs.seedOf seed) index.val).length = 64 :=
    (congrArg List.length exactBlock).symm.trans (by simp)
  simp [exactBlock, witnessCrypto, size]

private def fixtureGroups : Slice U16 := Slice.from [23#u16, 29#u16] (by scalar_tac)

/-- From the translated TLS constructor, prepare X25519 on the default
client using core's translated ChaCha20 entropy, increment the draw index
and keep the FIFO unchanged. -/
theorem prepare_share_witness :
    TlsEngine.Supported codec witnessCrypto config ∧
    ∃ (table : Shares PrivateKey) (session live : ExampleSession) (start next : ExampleEndpoint),
      Shares.new PrivateKey fixtureGroups = ok table ∧
      Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) ∧
      TransportSessionConnectionBWriteAReadAReceiveSendStateHelloStatePTOutputN.prepare_share
        gen privateShare start () 29#u16 = ok (true, next) ∧
      TlsEngine.Transition codec witnessCrypto config (TlsEngine.initial config) (.input (.prepareShare 29))
        .silent ⟨preparedState witnessCrypto (TlsEngine.initial config).connection 29, []⟩ ∧
      next.read = .Open live ∧ (hello live.state.state).draws.next.val = 1 ∧
      keys keyOctets (hello live.state.state).shares = [(29, witnessCrypto.fresh 0 64)] := by
  refine ⟨?_, ?_⟩
  · have original : TlsEngine.RecordServicesOk codec crypto :=
      supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have revised : TlsEngine.RecordServicesOk codec witnessCrypto :=
      ⟨original.recordBytes, original.header, original.expandLength, original.hashLength,
        original.hmacLength, original.nonceParameters, original.suiteHash⟩
    unfold TlsEngine.Supported
    rw [show TlsEngine.RecordServicesOk codec witnessCrypto = TlsEngine.RecordServicesOk codec crypto from
      propext ⟨fun _ => original, fun _ => revised⟩]
    simpa only [TlsEngine.Supported, TlsEngine.GroupServicesOk, TlsEngine.CertificateServicesOk,
      TlsEngine.AeadServicesOk, TlsEngine.CredentialsOk, witnessCrypto] using supported
  let origin := TlsEngine.initial config
  obtain ⟨table, created, empty⟩ := ok_of_spec (shares_start keyOctets config fixtureGroups rfl)
  obtain ⟨rows, _, _⟩ := TableProofs.new_spec Unit Unit 4#usize
  obtain ⟨timers, _, _⟩ := TimersProofs.new_spec 4#usize 4#usize
  obtain ⟨fragments, _, _⟩ := ok_of_spec (Reassembly.starts (alloc.vec.Vec.new U8))
  let draws : Draws Unit := ⟨(), seed, 0#u64⟩
  let initialHello : HelloState Unit PrivateKey := ⟨.Start, table, draws⟩
  let exports : exporter.Exporters := ⟨⟨.Sha256, none⟩, ⟨.Sha256, none⟩⟩
  let rx : Read Empty (Receive (SendState (HelloState Unit PrivateKey))) :=
    ⟨.Plaintext, none, .Regular, 0#u64, 0#u64,
      ⟨⟨fragments, .Plaintext⟩, false, false, false, 0#u64, 0#u64, ⟨false, 0#u64, initialHello⟩⟩⟩
  let session : ExampleSession := ⟨⟨⟨.Client, none, false, false, false⟩, exports,
    ⟨.Plaintext, false, rx, .Unavailable⟩⟩, ⟨rows, timers, Array.repeat 4#usize 0#usize, 0#usize⟩⟩
  let octets : fictionet_core.byte_stream.octets.Octets Unit → Tls.Bytes := fun _ => []
  let other : Unit → TlsEngine.Effect := fun _ => .log 0
  let rest : Directions Empty Unit PrivateKey → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun tx cache c => HelloRep keyOctets config (hello tx) c ∧ (hello tx).draws.seed = seed ∧
      cache.len.val = c.tickets.length
  have live : Control.Live octets rest config session origin.connection := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩,
      ⟨rfl, empty, rfl⟩, rfl, rfl⟩
    · intro h; cases h
    · intro h; exact (h rfl).elim
  obtain ⟨start, built, _, rep⟩ := TransportProofs.transport_starts (N := 16#usize)
    (Control.Live octets rest config) (Control.output other) config session 0#u64 rfl rfl (by decide) live
  have derive : ShareService privateShare witnessCrypto () keyOctets := by
    intro group fresh
    exact (WP.spec_ok _).mpr rfl
  have keep : ∀ tx table after, rest tx table origin.connection →
      HelloRep keyOctets config after (preparedState witnessCrypto origin.connection 29) →
      after.draws.generator = (hello tx).draws.generator → after.draws.seed = (hello tx).draws.seed →
      rest (withHello tx after) table (preparedState witnessCrypto origin.connection 29) := by
    intro tx table after tracked afterRep _ same
    exact ⟨afterRep, same.trans tracked.2.1, tracked.2.2⟩
  have step := prepare_share_step codec witnessCrypto gen privateShare rep () 29#u16 keyOctets derive
    (fun tx table held => ⟨held.1, seeded_draw (hello tx).draws held.2.1⟩) keep
  have fits : Fits origin.connection := by
    change 0 + 1 < (2 : Nat) ^ 64
    decide
  rcases step with ⟨next, ran, _, moved, related⟩ | ⟨_, refused⟩
  · have state := related.2.2.1.2
    cases status : next.read with
    | Open live =>
      simp only [status] at state
      have tracked : HelloRep keyOctets config (hello live.state.state) (preparedState witnessCrypto origin.connection 29) :=
        state.2.2.2.2.2.2.2.2.1
      exact ⟨table, session, live, start, next, created, built, ran, moved, status, tracked.draws, tracked.shares.retained⟩
    | Closed _ =>
      simp only [status] at state
      cases state.2.1
    | Failed =>
      simp only [status] at state
      have failed := congrArg TlsEngine.State.failed state
      cases failed
  · exact (refused fits _ (.input _ _ [] [] _ (.share _ 29 rfl (.inl rfl) (by decide)) (by simp))).elim

end Witness

#print axioms draw_agrees
#print axioms slot_agrees
#print axioms prepare_share_step
#print axioms spec_prepare_at_limit
#print axioms prepare_share_witness

end TlsRust.Share
