import QpackRules

open Aeneas Aeneas.Std Result fictionet_proto_qpack

namespace QpackTableProofs

def weight (entry : qpack.Slot) : Nat :=
  entry.name.val.length + entry.value.val.length + 32

def total (entries : List qpack.Slot) : Nat := (entries.map weight).sum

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


/-- RFC 9204 sections 3.2.1 and 3.2.2: discard the oldest entry only
while the current decoded size is larger than the available room. -/
def retained (room : Nat) : List qpack.Slot → List qpack.Slot
  | [] => []
  | entry :: rest =>
      if weight entry + total rest ≤ room then entry :: rest
      else retained room rest

/-- RFC 9204 section 3.2.2: capacity already sufficient for every entry
must retain all entries, including their original order. -/
theorem retained_all (room : Nat) (entries : List qpack.Slot)
    (h : total entries ≤ room) : retained room entries = entries := by
  cases entries with
  | nil => rfl
  | cons entry rest =>
    have hc : weight entry + total rest ≤ room := by simpa [total] using h
    simp only [retained, hc, ite_true]

/-- The real eviction loop removes exactly the shortest oldest prefix
needed to fit the room. Its remaining size is the RFC decoded size.
The standard deque front-removal law is an explicit dependency parameter. -/
theorem eviction_refinement
    (contents : alloc.collections.vec_deque.VecDeque qpack.Slot alloc.alloc.Global →
      List qpack.Slot)
    (pop : ∀ slots, ∃ rest,
      alloc.collections.vec_deque.VecDeque.pop_front slots = ok ((contents slots).head?, rest) ∧
      contents rest = (contents slots).tail)
    (entries : List qpack.Slot) (s : qpack.Table) (room : U64)
    (hc : contents s.slots = entries) (hs : s.size.val = total entries) :
    ∃ last,
      qpack.Table.evict_to s room = ok last ∧
      contents last.slots = retained room.val entries ∧
      last.size.val = total (contents last.slots) ∧ last.size ≤ room ∧
      last.capacity = s.capacity ∧ last.maximum = s.maximum ∧ last.inserted = s.inserted := by
  induction entries generalizing s with
  | nil =>
    have hz : s.size.val = 0 := by simpa [total] using hs
    have hr : s.size ≤ room := by scalar_tac
    exact ⟨s, evict_done s room hr, by simpa [retained] using hc,
      by simpa [hc] using hs, hr, rfl, rfl, rfl⟩
  | cons entry rest ih =>
    by_cases fits : s.size ≤ room
    · have ht : total (entry :: rest) ≤ room.val := by scalar_tac
      exact ⟨s, evict_done s room fits, by simpa [retained_all _ _ ht] using hc,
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
      obtain ⟨last, he, hr, ht, hfit, hcap, hmax, hins⟩ := ih next hrest hn
      refine ⟨last, ?_, ?_, ht, hfit, hcap, hmax, hins⟩
      · rw [evict_step s room entry slots size (by scalar_tac) hp hsize]
        exact he
      · have hnot : ¬weight entry + total rest ≤ room.val := by scalar_tac
        simpa only [retained, hnot, ite_false] using hr

/-- RFC 9204 section 4.3.1: reject a capacity larger than the negotiated
maximum; otherwise evict by the same oldest-first rule. -/
def capacitySpec (maximum : Nat) (capacity : U64) (entries : List qpack.Slot) :
    Except qpack.Error (List qpack.Slot) :=
  if maximum < capacity.val then .error (.Capacity capacity)
  else .ok (retained capacity.val entries)

theorem capacity_refinement
    (contents : alloc.collections.vec_deque.VecDeque qpack.Slot alloc.alloc.Global →
      List qpack.Slot)
    (pop : ∀ slots, ∃ rest,
      alloc.collections.vec_deque.VecDeque.pop_front slots = ok ((contents slots).head?, rest) ∧
      contents rest = (contents slots).tail)
    (s : qpack.Table) (capacity : U64) (hs : s.size.val = total (contents s.slots)) :
    ∃ result last, qpack.Table.set_capacity s capacity = ok (result, last) ∧
      match capacitySpec s.maximum.val capacity (contents s.slots) with
      | .error error => result = .Err error ∧ last = s
      | .ok entries => result = .Ok () ∧ contents last.slots = entries ∧
          last.size.val = total entries ∧ last.size ≤ capacity ∧
          last.capacity = capacity ∧ last.maximum = s.maximum ∧ last.inserted = s.inserted := by
  by_cases h : s.maximum < capacity
  · refine ⟨.Err (.Capacity capacity), s, ?_, ?_⟩
    · simp [qpack.Table.set_capacity, h]
    · simp [capacitySpec, show s.maximum.val < capacity.val by scalar_tac]
  · obtain ⟨last, he, hc, ht, hf, hcap, hmax, hins⟩ :=
      eviction_refinement contents pop (contents s.slots) {s with capacity} capacity rfl hs
    refine ⟨.Ok (), last, ?_, ?_⟩
    · simp [qpack.Table.set_capacity, h, he]
    · simp only [capacitySpec, show ¬s.maximum.val < capacity.val by scalar_tac, ite_false]
      exact ⟨True.intro, hc, by rw [← hc]; exact ht, hf, hcap, hmax, hins⟩

/-- RFC 9204 sections 3.2.2 and 3.2.4: make exactly enough room by
oldest-first eviction, then append the entry at the next absolute index. -/
def inserted (capacity : Nat) (entries : List qpack.Slot) (entry : qpack.Slot) :
    List qpack.Slot := retained (capacity - weight entry) entries ++ [entry]

/-- The real insertion body refines the exact list specification. Failure
to reserve storage preserves logical contents; success performs precisely
the RFC eviction and append and advances the absolute index once.
Standard deque operations are dependency parameters, not added axioms. -/
private theorem place_below_limit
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
      | .Ok index =>
          contents last.slots = inserted s.capacity.val (contents s.slots) entry ∧
          last.size.val = total (contents last.slots) ∧ last.size ≤ last.capacity ∧
          last.inserted.val = s.inserted.val + 1 ∧ index = s.inserted ∧
          last.capacity = s.capacity ∧ last.maximum = s.maximum := by
  have hin := U64.checked_add_bv_spec s.inserted 1#u64
  cases hi : U64.checked_add s.inserted 1#u64 with
  | none => rw [hi] at hin; scalar_tac
  | some insertedCount =>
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
      obtain ⟨evicted, he, hc', hs', hf, hcap, hmax, hins⟩ :=
        eviction_refinement contents pop (contents s.slots) before room hc hs
      obtain ⟨appended, hp, ha⟩ := push evicted.slots entry
      let last := {evicted with
        slots := appended
        size := core.num.U64.saturating_add evicted.size size
        inserted := insertedCount}
      refine ⟨.Ok s.inserted, last, ?_, ?_, ?_, ?_, ?_, rfl, hcap, hmax⟩
      · simp [qpack.Table.place, hi, hreserve, hsize, he, hp, last, room, before,
          core.option.Option.ok_or, core.result.Result.map_err,
          core.result.Result.Insts.CoreOpsTry.branch, lift]
      · change contents appended = _
        rw [ha, hc']
        have hr : room.val = s.capacity.val - weight entry := by
          rw [Feed.u64_sat_sub_val, hw]
        rw [hr]
        rfl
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
      · change insertedCount.val = s.inserted.val + 1
        scalar_tac

/-- The named machine limit on the absolute insert count is checked before
any storage mutation. At that limit insertion returns a distinct size
failure and leaves the complete table unchanged. -/
theorem insertion_count_limit (s : qpack.Table) (entry : qpack.Slot)
    (h : s.inserted.val = U64.max) :
    qpack.Table.place s entry = ok (.Err .TooLong, s) := by
  have hi : U64.checked_add s.inserted 1#u64 = none := by
    have hs := U64.checked_add_bv_spec s.inserted 1#u64
    cases he : U64.checked_add s.inserted 1#u64 with
    | none => rfl
    | some next => rw [he] at hs; scalar_tac
  simp [qpack.Table.place, hi, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, lift]

/-- RFC 9204 sections 3.2.2 and 3.2.4, with a named implementation limit
on absolute insertion counts. The allocation outcome is supplied by the
storage dependency. The entry has already passed its capacity check. -/
def insertSpec (countLimit capacity count : Nat) (allocationFailed : Bool)
    (entries : List qpack.Slot) (entry : qpack.Slot) :
    Except qpack.Error (List qpack.Slot × Nat) :=
  if countLimit ≤ count then .error .TooLong
  else if allocationFailed then .error .Memory
  else .ok (inserted capacity entries entry, count)

theorem insertion_refinement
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
    (hentry : weight entry ≤ s.capacity.val) :
    ∃ failed result last, qpack.Table.place s entry = ok (result, last) ∧
      match insertSpec U64.max s.capacity.val s.inserted.val failed (contents s.slots) entry with
      | .error error => result = .Err error ∧ contents last.slots = contents s.slots ∧
          last.size = s.size ∧ last.inserted = s.inserted ∧
          last.capacity = s.capacity ∧ last.maximum = s.maximum
      | .ok (entries, index) => result = .Ok s.inserted ∧ index = s.inserted.val ∧
          contents last.slots = entries ∧ last.size.val = total entries ∧
          last.size ≤ last.capacity ∧ last.inserted.val = s.inserted.val + 1 ∧
          last.capacity = s.capacity ∧ last.maximum = s.maximum := by
  by_cases hcount : s.inserted.val < U64.max
  · obtain ⟨result, last, he, hp⟩ :=
      place_below_limit contents pop reserve push s entry hs hentry hcount
    cases result with
    | Err error =>
      obtain ⟨rfl, hc, hz, hi, hcap, hm⟩ := hp
      refine ⟨true, .Err .Memory, last, he, ?_⟩
      simp only [insertSpec, show ¬U64.max ≤ s.inserted.val by omega, ite_false, ite_true]
      exact ⟨True.intro, hc, hz, hi, hcap, hm⟩
    | Ok index =>
      obtain ⟨hc, hz, hf, hi, rfl, hcap, hm⟩ := hp
      refine ⟨false, .Ok s.inserted, last, he, ?_⟩
      simp only [insertSpec, show ¬U64.max ≤ s.inserted.val by omega, ite_false,
        Bool.false_eq_true]
      exact ⟨True.intro, True.intro, hc, by rw [← hc]; exact hz, hf, hi, hcap, hm⟩
  · have hmax : s.inserted.val = U64.max := by scalar_tac
    refine ⟨false, .Err .TooLong, s, insertion_count_limit s entry hmax, ?_⟩
    simp [insertSpec, hmax]

private theorem usize_cast (target : System.Platform.numBits = 64) (value : Usize) :
    (UScalar.cast .U64 value).val = value.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have hm : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, target]
  scalar_tac

private theorem copy_empty (empty : alloc.vec.Vec U8) (input : Slice U8)
    (he : empty.val = []) :
    ∃ copied, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 empty input = ok copied ∧
      copied.val = input.val := by
  have hroom : empty.length + input.length ≤ Usize.max := by
    simp [alloc.vec.Vec.length, he]
  obtain ⟨cloned, hc, hv, _⟩ := Feed.ok_of_spec
    (List.clone_spec (clone := core.clone.CloneU8.clone) (l := input.val) (by intros; rfl))
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left hroom, hc]
  simp [he, hv]

/-- RFC 9204 section 3.2.1: a fitting entry owns precisely the supplied
decoded name and value, or reports allocation failure. Reserving vector
storage preserves its logical contents; this is the only allocation law. -/
theorem entry_refinement
    (target : System.Platform.numBits = 64)
    (reserve : ∀ (vector : alloc.vec.Vec U8) (extra : Usize), ∃ result reserved,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global vector extra = ok (result, reserved) ∧
      reserved.val = vector.val)
    (textName value : Slice U8) (capacity : U64)
    (hfit : textName.val.length + value.val.length + 32 ≤ capacity.val) :
    ∃ result, qpack.Slot.new textName value capacity = ok result ∧
      (result = .Err .Memory ∨ ∃ entry, result = .Ok entry ∧
        entry.name.val = textName.val ∧ entry.value.val = value.val ∧ weight entry ≤ capacity.val) := by
  have hm : Usize.max = U64.max := by simp [Usize.max, Usize.numBits, target, U64.max, U64.numBits]
  have hb := Usize.checked_add_bv_spec (Slice.len textName) (Slice.len value)
  cases hadd : Usize.checked_add (Slice.len textName) (Slice.len value) with
  | none => rw [hadd] at hb; simp only [Slice.len_val] at hb; scalar_tac
  | some count =>
    rw [hadd] at hb
    have hc := usize_cast target count
    have ha := U64.checked_add_bv_spec (UScalar.cast .U64 count) qpack.ENTRY_OVERHEAD
    cases hsize : U64.checked_add (UScalar.cast .U64 count) qpack.ENTRY_OVERHEAD with
    | none =>
      rw [hsize] at ha
      have ho : qpack.ENTRY_OVERHEAD.val = 32 := by simp [qpack.ENTRY_OVERHEAD]
      scalar_tac
    | some size =>
      rw [hsize] at ha
      have ho : qpack.ENTRY_OVERHEAD.val = 32 := by simp [qpack.ENTRY_OVERHEAD]
      have hcap : ¬size > capacity := by scalar_tac
      obtain ⟨nameResult, ownedName, hn, hnval⟩ := reserve (alloc.vec.Vec.new U8) (Slice.len textName)
      obtain ⟨valueResult, ownedValue, hv, hvval⟩ := reserve (alloc.vec.Vec.new U8) (Slice.len value)
      have hnempty : ownedName.val = [] := by simpa using hnval
      have hvempty : ownedValue.val = [] := by simpa using hvval
      obtain ⟨nameCopy, hncopy, hnbytes⟩ := copy_empty ownedName textName hnempty
      obtain ⟨valueCopy, hvcopy, hvbytes⟩ := copy_empty ownedValue value hvempty
      cases nameResult <;> cases valueResult <;>
        simp only [qpack.Slot.new, hadd, lift, bind_ok, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch,
          U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
          core.result.Result.map_err,
          qpack.Slot.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
          hsize, hcap, ite_false, hn, hv,
          qpack.Slot.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
          qpack.Slot.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      all_goals simp [hncopy, hvcopy, weight, hnbytes, hvbytes, hfit]

/-- RFC 9204 section 3.2.1: an entry larger than the current capacity is
rejected before allocating its strings. Integer overflow cannot admit it. -/
theorem entry_rejected (target : System.Platform.numBits = 64)
    (textName value : Slice U8) (capacity : U64)
    (hlarge : capacity.val < textName.val.length + value.val.length + 32) :
    qpack.Slot.new textName value capacity = ok (.Err .EntryTooLarge) := by
  cases hadd : Usize.checked_add (Slice.len textName) (Slice.len value) with
  | none =>
    simp [qpack.Slot.new, hadd, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, lift]
  | some count =>
    have hb := Usize.checked_add_bv_spec (Slice.len textName) (Slice.len value)
    rw [hadd] at hb
    have hc := usize_cast target count
    cases hsize : U64.checked_add (UScalar.cast .U64 count) qpack.ENTRY_OVERHEAD with
    | none =>
      simp [qpack.Slot.new, hadd,
        U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, hsize,
        core.result.Result.map_err, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, lift]
    | some size =>
      have ha := U64.checked_add_bv_spec (UScalar.cast .U64 count) qpack.ENTRY_OVERHEAD
      rw [hsize] at ha
      have ho : qpack.ENTRY_OVERHEAD.val = 32 := by simp [qpack.ENTRY_OVERHEAD]
      have hbig : size > capacity := by scalar_tac
      simp [qpack.Slot.new, hadd,
        U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, hsize,
        core.result.Result.map_err, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, lift]
      intro hle
      exfalso
      scalar_tac

/-- The public insertion operation owns the supplied fields and implements
the exact eviction and append specification. The absolute index advances
only on success. Allocation failure preserves every logical table field.
RFC 9204 sections 3.2.1, 3.2.2 and 3.2.4. -/
theorem insert_refinement
    (target : System.Platform.numBits = 64)
    (reserveFields : ∀ (vector : alloc.vec.Vec U8) (extra : Usize), ∃ result reserved,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global vector extra = ok (result, reserved) ∧
      reserved.val = vector.val)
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
    (s : qpack.Table) (textName value : Slice U8)
    (hs : s.size.val = total (contents s.slots))
    (hfit : textName.val.length + value.val.length + 32 ≤ s.capacity.val)
    (hcount : s.inserted.val < U64.max) :
    ∃ result last, qpack.Table.insert s textName value = ok (result, last) ∧
      match result with
      | .Err error => error = .Memory ∧ contents last.slots = contents s.slots ∧
          last.size = s.size ∧ last.inserted = s.inserted ∧
          last.capacity = s.capacity ∧ last.maximum = s.maximum
      | .Ok index => ∃ entry,
          entry.name.val = textName.val ∧ entry.value.val = value.val ∧
          contents last.slots = inserted s.capacity.val (contents s.slots) entry ∧
          last.size.val = total (contents last.slots) ∧ last.size ≤ last.capacity ∧
          last.inserted.val = s.inserted.val + 1 ∧ index = s.inserted ∧
          last.capacity = s.capacity ∧ last.maximum = s.maximum := by
  obtain ⟨fieldResult, he, hm | ⟨entry, rfl, hn, hv, hentry⟩⟩ :=
    entry_refinement target reserveFields textName value s.capacity hfit
  · subst fieldResult
    refine ⟨.Err .Memory, s, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [qpack.Table.insert, he, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · obtain ⟨result, last, hp, hresult⟩ :=
      place_below_limit contents pop reserve push s entry hs hentry hcount
    refine ⟨result, last, ?_, ?_⟩
    · simp [qpack.Table.insert, he, core.result.Result.Insts.CoreOpsTry.branch, hp]
    · cases result with
      | Err error => exact hresult
      | Ok index => exact ⟨entry, hn, hv, hresult⟩

theorem insert_rejected (target : System.Platform.numBits = 64)
    (s : qpack.Table) (textName value : Slice U8)
    (hlarge : s.capacity.val < textName.val.length + value.val.length + 32) :
    qpack.Table.insert s textName value = ok (.Err .EntryTooLarge, s) := by
  simp [qpack.Table.insert, entry_rejected target textName value s.capacity hlarge,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem insert_count_exhausted
    (target : System.Platform.numBits = 64)
    (reserveFields : ∀ (vector : alloc.vec.Vec U8) (extra : Usize), ∃ result reserved,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global vector extra = ok (result, reserved) ∧
      reserved.val = vector.val)
    (s : qpack.Table) (textName value : Slice U8)
    (hfit : textName.val.length + value.val.length + 32 ≤ s.capacity.val)
    (hcount : s.inserted.val = U64.max) :
    ∃ error, qpack.Table.insert s textName value = ok (.Err error, s) ∧
      (error = .Memory ∨ error = .TooLong) := by
  obtain ⟨fieldResult, he, hm | ⟨entry, rfl, _, _, _⟩⟩ :=
    entry_refinement target reserveFields textName value s.capacity hfit
  · subst fieldResult
    refine ⟨.Memory, ?_, Or.inl rfl⟩
    simp [qpack.Table.insert, he, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · refine ⟨.TooLong, ?_, Or.inr rfl⟩
    simp [qpack.Table.insert, he, core.result.Result.Insts.CoreOpsTry.branch,
      insertion_count_limit s entry hcount]

/-- Absolute lookup finds exactly the retained entry at that absolute
index. Expired indices return none. A future index is beyond the list.
RFC 9204 sections 2.2.3 and 3.2.4. The target width and the standard deque
length and lookup laws are explicit hypotheses. -/
theorem lookup
    (target : System.Platform.numBits = 64)
    (contents : alloc.collections.vec_deque.VecDeque qpack.Slot alloc.alloc.Global →
      List qpack.Slot)
    (length : ∀ slots, ∃ count, alloc.collections.vec_deque.VecDeque.len slots = ok count ∧
      count.val = (contents slots).length)
    (get : ∀ slots index,
      alloc.collections.vec_deque.VecDeque.get slots index = ok ((contents slots)[index.val]?))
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
        Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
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

#print axioms QpackTableProofs.eviction_refinement
#print axioms QpackTableProofs.capacity_refinement
#print axioms QpackTableProofs.insertion_refinement
#print axioms QpackTableProofs.entry_refinement
#print axioms QpackTableProofs.entry_rejected
#print axioms QpackTableProofs.insert_refinement
#print axioms QpackTableProofs.insert_count_exhausted
#print axioms QpackTableProofs.lookup
#print axioms QpackTableProofs.lookup_fields
