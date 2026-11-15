import QpackRules

open Aeneas Aeneas.Std Result fictionet_protocols

namespace QpackTableProofs

private def weight (entry : qpack.Slot) : Nat :=
  entry.name.val.length + entry.value.val.length + 32

private def total (entries : List qpack.Slot) : Nat := (entries.map weight).sum

private theorem sat_add (x y : U64) :
    (core.num.U64.saturating_add x y).val = min U64.max (x.val + y.val) := by
  have hm : UScalar.max .U64 = U64.max := by simp [U64.max, U64.numBits]
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat]
  rw [hm]
  apply Nat.mod_eq_of_lt
  have hb : U64.max < 2 ^ UScalarTy.U64.numBits := by simp [U64.max, U64.numBits]
  exact lt_of_le_of_lt (min_le_left _ _) hb

/-- Entry size is the decoded name length, value length and overhead,
as required by RFC 9204 section 3.2.1. -/
theorem entry_size (entry : qpack.Slot) (h : weight entry ≤ U64.max) :
    ∃ size, qpack.Slot.size entry = ok size ∧ size.val = weight entry := by
  have hm : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have hn : (UScalar.cast .U64 (alloc.vec.Vec.len entry.name)).val = entry.name.val.length := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, alloc.vec.Vec.len_val,
      alloc.vec.Vec.length]
    apply Nat.mod_eq_of_lt
    unfold weight at h
    omega
  have hv : (UScalar.cast .U64 (alloc.vec.Vec.len entry.value)).val = entry.value.val.length := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, alloc.vec.Vec.len_val,
      alloc.vec.Vec.length]
    apply Nat.mod_eq_of_lt
    unfold weight at h
    omega
  simp only [qpack.Slot.size, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [sat_add, sat_add, hn, hv]
  have ho : qpack.ENTRY_OVERHEAD.val = 32 := by simp [qpack.ENTRY_OVERHEAD]
  rw [ho]
  unfold weight at *
  omega

private theorem evict_done (s : qpack.Table) (room : U64) (h : s.size ≤ room) :
    qpack.Table.evict_to s room = ok s := by
  unfold qpack.Table.evict_to qpack.Table.evict_to_loop
  rw [loop]
  simp [qpack.Table.evict_to_loop.body, not_lt.mpr h]

private theorem evict_step (s : qpack.Table) (room : U64) (entry : qpack.Slot)
    (slots : alloc.collections.vec_deque.VecDeque qpack.Slot alloc.alloc.Global)
    (size : U64) (h : room < s.size)
    (hp : alloc.collections.vec_deque.VecDeque.pop_front s.slots = ok (some entry, slots))
    (hw : qpack.Slot.size entry = ok size) :
    qpack.Table.evict_to s room =
      qpack.Table.evict_to {s with slots, size := core.num.U64.saturating_sub s.size size} room := by
  let next := {s with slots, size := core.num.U64.saturating_sub s.size size}
  have hb : qpack.Table.evict_to_loop.body room s = ok (.cont next) := by
    simp [qpack.Table.evict_to_loop.body, h, hp, hw, lift, next]
  have hl : qpack.Table.evict_to_loop s room = qpack.Table.evict_to_loop next room := by
    conv_lhs => unfold qpack.Table.evict_to_loop; rw [loop]
    simp only [hb, bind_ok]
    rfl
  unfold qpack.Table.evict_to
  rw [hl]

/-- Assuming the standard deque front removal law, eviction terminates,
keeps a suffix in order, fits the requested room, and preserves the
absolute insert count and negotiated limits. RFC 9204 section 3.2.2. -/
theorem eviction
    (contents : alloc.collections.vec_deque.VecDeque qpack.Slot alloc.alloc.Global →
      List qpack.Slot)
    (pop : ∀ slots, ∃ rest,
      alloc.collections.vec_deque.VecDeque.pop_front slots = ok ((contents slots).head?, rest) ∧
      contents rest = (contents slots).tail)
    (entries : List qpack.Slot) (s : qpack.Table) (room : U64)
    (hc : contents s.slots = entries) (hs : s.size.val = total entries) :
    ∃ last removed,
      qpack.Table.evict_to s room = ok last ∧
      entries = removed ++ contents last.slots ∧
      last.size.val = total (contents last.slots) ∧ last.size ≤ room ∧
      last.capacity = s.capacity ∧ last.maximum = s.maximum ∧ last.inserted = s.inserted := by
  induction entries generalizing s with
  | nil =>
    have hz : s.size.val = 0 := by simpa [total] using hs
    have hr : s.size ≤ room := by scalar_tac
    exact ⟨s, [], evict_done s room hr, by simpa using hc.symm,
      by simpa [hc] using hs, hr, rfl, rfl, rfl⟩
  | cons entry rest ih =>
    by_cases fits : s.size ≤ room
    · exact ⟨s, [], evict_done s room fits, by simpa using hc.symm,
        by simpa [hc] using hs, fits, rfl, rfl, rfl⟩
    · have hsum : s.size.val = weight entry + total rest := by simpa [total] using hs
      have hw : weight entry ≤ U64.max := by scalar_tac
      obtain ⟨size, hsize, hweight⟩ := entry_size entry hw
      obtain ⟨slots, hp, hrest⟩ := pop s.slots
      rw [hc] at hp hrest
      simp only [List.head?_cons, List.tail_cons] at hp hrest
      let next := {s with slots, size := core.num.U64.saturating_sub s.size size}
      have hn : next.size.val = total rest := by
        simp only [next, Feed.u64_sat_sub_val]
        omega
      obtain ⟨last, removed, he, hr, ht, hfit, hcap, hmax, hins⟩ :=
        ih next hrest hn
      refine ⟨last, entry :: removed, ?_, ?_, ht, hfit, hcap, hmax, hins⟩
      · rw [evict_step s room entry slots size (by scalar_tac) hp hsize]
        exact he
      · simpa using congrArg (List.cons entry) hr

/-- A capacity above the negotiated maximum is rejected without changing
the table. This needs no deque or allocation law. RFC 9204 section 4.3.1. -/
theorem capacity_rejected (s : qpack.Table) (capacity : U64) (h : s.maximum < capacity) :
    qpack.Table.set_capacity s capacity = ok (.Err (.Capacity capacity), s) := by
  simp [qpack.Table.set_capacity, h]

/-- Under the deque's reserve, front removal and append laws, inserting
a sized entry either reports allocation failure without logical changes,
or evicts an oldest prefix, appends the entry, and advances the absolute
index once. RFC 9204 sections 3.2.2, 3.2.4 and 4.3. -/
theorem insertion
    (contents : alloc.collections.vec_deque.VecDeque qpack.Slot alloc.alloc.Global →
      List qpack.Slot)
    (pop : ∀ slots, ∃ rest,
      alloc.collections.vec_deque.VecDeque.pop_front slots = ok ((contents slots).head?, rest) ∧
      contents rest = (contents slots).tail)
    (reserve : ∀ slots, ∃ result rest,
      alloc.collections.vec_deque.VecDeque.try_reserve slots 1#usize = ok (result, rest) ∧
      contents rest = contents slots)
    (push : ∀ slots entry, ∃ rest,
      alloc.collections.vec_deque.VecDeque.push_back slots entry = ok rest ∧
      contents rest = contents slots ++ [entry])
    (s : qpack.Table) (entry : qpack.Slot)
    (hs : s.size.val = total (contents s.slots))
    (hentry : weight entry ≤ s.capacity.val) (hcount : s.inserted.val < U64.max) :
    ∃ result last, qpack.Table.place s entry = ok (result, last) ∧
      match result with
      | .Err error => error = .Memory ∧ contents last.slots = contents s.slots ∧
          last.size = s.size ∧ last.inserted = s.inserted ∧
          last.capacity = s.capacity ∧ last.maximum = s.maximum
      | .Ok index => ∃ removed retained,
          contents s.slots = removed ++ retained ∧ contents last.slots = retained ++ [entry] ∧
          last.size.val = total (contents last.slots) ∧ last.size ≤ last.capacity ∧
          last.inserted.val = s.inserted.val + 1 ∧ index = s.inserted ∧
          last.capacity = s.capacity ∧ last.maximum = s.maximum := by
  have hin := U64.checked_add_bv_spec s.inserted 1#u64
  cases hi : U64.checked_add s.inserted 1#u64 with
  | none => rw [hi] at hin; scalar_tac
  | some inserted =>
    rw [hi] at hin
    obtain ⟨size, hsize, hw⟩ := entry_size entry (by scalar_tac)
    obtain ⟨reservedResult, reserved, hreserve, hc⟩ := reserve s.slots
    cases reservedResult with
    | Err error =>
      refine ⟨.Err .Memory, {s with slots := reserved}, ?_, ?_⟩
      · simp [qpack.Table.place, hi, hreserve, core.option.Option.ok_or,
          core.result.Result.map_err,
          qpack.Table.place.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, lift]
      · exact ⟨rfl, hc, rfl, rfl, rfl, rfl⟩
    | Ok result =>
      cases result
      let room := core.num.U64.saturating_sub s.capacity size
      let before := {s with slots := reserved}
      obtain ⟨evicted, removed, he, hc', hs', hf, hcap, hmax, hins⟩ :=
        eviction contents pop (contents s.slots) before room hc hs
      obtain ⟨appended, hp, ha⟩ := push evicted.slots entry
      let last := {evicted with
        slots := appended
        size := core.num.U64.saturating_add evicted.size size
        inserted}
      refine ⟨.Ok s.inserted, last, ?_, removed, contents evicted.slots, hc', ha, ?_, ?_,
        ?_, rfl, hcap, hmax⟩
      · simp [qpack.Table.place, hi, hreserve, hsize, he, hp, last, room, before,
          core.option.Option.ok_or, core.result.Result.map_err,
          core.result.Result.Insts.CoreOpsTry.branch, lift]
      · change (core.num.U64.saturating_add evicted.size size).val = total (contents appended)
        rw [sat_add, hw, ha]
        simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero] at hs' ⊢
        have hr : room.val = s.capacity.val - size.val := Feed.u64_sat_sub_val _ _
        have hecap : evicted.capacity = s.capacity := hcap
        scalar_tac
      · change core.num.U64.saturating_add evicted.size size ≤ evicted.capacity
        have hr : room.val = s.capacity.val - size.val := Feed.u64_sat_sub_val _ _
        have hecap : evicted.capacity = s.capacity := hcap
        rw [UScalar.le_equiv, sat_add, hw]
        scalar_tac
      · change inserted.val = s.inserted.val + 1
        scalar_tac

private theorem usize_cast (target : System.Platform.numBits = 64) (value : Usize) :
    (UScalar.cast .U64 value).val = value.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have hm : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, target]
  scalar_tac

/-- Absolute lookup finds exactly the retained entry at that absolute
index. Expired indices return none. A future index is beyond the list.
RFC 9204 sections 2.2.3 and 3.2.4. The target width and the standard deque
length, lookup and Result conversion laws are explicit hypotheses. -/
theorem lookup
    (target : System.Platform.numBits = 64)
    (contents : alloc.collections.vec_deque.VecDeque qpack.Slot alloc.alloc.Global →
      List qpack.Slot)
    (length : ∀ slots, ∃ count, alloc.collections.vec_deque.VecDeque.len slots = ok count ∧
      count.val = (contents slots).length)
    (get : ∀ slots index,
      alloc.collections.vec_deque.VecDeque.get slots index = ok ((contents slots)[index.val]?))
    (okLaw : ∀ value : core.result.Result Usize core.num.error.TryFromIntError,
      core.result.Result.ok value = ok (match value with | .Ok n => some n | .Err _ => none))
    (s : qpack.Table) (absolute : U64) (valid : (contents s.slots).length ≤ s.inserted.val) :
    qpack.Table.slot s absolute = ok (
      if s.inserted.val - (contents s.slots).length ≤ absolute.val
      then (contents s.slots)[absolute.val - (s.inserted.val - (contents s.slots).length)]?
      else none) := by
  obtain ⟨count, hlen, hc⟩ := length s.slots
  have hcast := usize_cast target count
  have hs := U64.checked_sub_bv_spec s.inserted (UScalar.cast .U64 count)
  cases hstart : U64.checked_sub s.inserted (UScalar.cast .U64 count) with
  | none => rw [hstart] at hs; omega
  | some start =>
    rw [hstart] at hs
    have hstartval : start.val = s.inserted.val - (contents s.slots).length := by omega
    have ho := U64.checked_sub_bv_spec absolute start
    cases hoffset : U64.checked_sub absolute start with
    | none =>
      rw [hoffset] at ho
      have hbefore : ¬s.inserted.val - (contents s.slots).length ≤ absolute.val := by omega
      simp [qpack.Table.slot, hlen, hstart, hoffset, hbefore,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, lift]
    | some offset =>
      rw [hoffset] at ho
      have hafter : s.inserted.val - (contents s.slots).length ≤ absolute.val := by omega
      have hoffval : offset.val = absolute.val - (s.inserted.val - (contents s.slots).length) := by omega
      simp [qpack.Table.slot, hlen, hstart, hoffset, hafter,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, okLaw,
        lift, get, hoffval, target]

/-- Public lookup returns the name and value slices of that same entry.
RFC 9204 sections 2.2.3 and 3.2.4. -/
theorem lookup_fields (s : qpack.Table) (absolute : U64) (entry : Option qpack.Slot)
    (h : qpack.Table.slot s absolute = ok entry) :
    qpack.Table.get s absolute = ok (entry.map fun value =>
      (alloc.vec.Vec.deref value.name, alloc.vec.Vec.deref value.value)) := by
  cases entry <;> simp [qpack.Table.get, h,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

end QpackTableProofs
