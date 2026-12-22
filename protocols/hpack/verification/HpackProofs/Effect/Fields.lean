module

public import HpackProofs.Lemmas.Fields
import all FictionetProtoHpack.Groups.decoder_FieldRow
import all FictionetProtoHpack.Groups.decoder_Fields_clear
import all FictionetProtoHpack.Groups.decoder_Fields_close
import all FictionetProtoHpack.Groups.decoder_Fields_end
import all FictionetProtoHpack.Groups.decoder_Fields_extend
import all FictionetProtoHpack.Groups.decoder_Fields_impl_octets
import all FictionetProtoHpack.Groups.decoder_Fields_len
import all FictionetProtoHpack.Groups.decoder_Fields_push
import all FictionetProtoHpack.Groups.decoder_Fields_push_field
import all FictionetProtoHpack.Groups.decoder_Fields_row
import all FictionetProtoHpack.Groups.hpack_ENTRY_OVERHEAD

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for `decoder.Fields` and `hpack.ENTRY_OVERHEAD`

Single owning `Effect` module for `hpack.ENTRY_OVERHEAD` and
`decoder.Fields.{clear, with_budget, push, extend, close, len, row,
impl.octets, end, push_field}`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

theorem entry_overhead : hpack.ENTRY_OVERHEAD = 32#usize := by
  unfold hpack.ENTRY_OVERHEAD; rfl

theorem fields_len (f : decoder.Fields) : decoder.Fields.len f = ok f.count := by rfl

theorem clear_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) :
    ∃ f', decoder.Fields.clear f = ok f' ∧ Arena f' [] [] ∧ f'.budget = f.budget := by
  refine ⟨_, rfl, ?_, rfl⟩
  exact {
    octets := h.octets
    rows := h.rows
    count := rfl
    charged := rfl
    within := Nat.zero_le _
    used := rfl
    room := Nat.zero_le _
    content := by simp [written, octs, flat]
    row := fun i hi => by simp at hi
  }

theorem clear_holds (f : decoder.Fields) (h : FieldsHolds f) :
    ∃ f', decoder.Fields.clear f = ok f' ∧ Arena f' [] [] ∧ f'.budget = f.budget := by
  obtain ⟨cur, h⟩ := h
  exact clear_spec f h

/-- Named result of `decoder.Fields.with_budget`. -/
structure WithBudgetOut (budget : Usize) where
  fields : decoder.Fields
  eq : decoder.Fields.with_budget budget = ok fields
  arena : Arena fields [] []
  budget_eq : fields.budget = budget
  fields_eq : fieldsOf fields = []

theorem with_budget_spec (budget : Usize) : Nonempty (WithBudgetOut budget) := by
  obtain ⟨v, hv, hvv, hvl⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 budget rfl)
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec budget (y := hpack.ENTRY_OVERHEAD)
    (by rw [entry_overhead]; decide))
  have h32 : hpack.ENTRY_OVERHEAD.val = 32 := by rw [entry_overhead]; rfl
  have hex : ∃ (f : decoder.Fields),
      (do
        let octets ← alloc.vec.from_elem core.clone.CloneU8 0#u8 budget
        let i ← budget / hpack.ENTRY_OVERHEAD
        let rows ← alloc.vec.from_elem decoder.FieldRow.Insts.CoreCloneClone
          (decoder.FieldRow.mk 0#usize 0#usize 0#usize false) i
        ok (decoder.Fields.mk octets 0#usize rows 0#usize 0#usize budget)) = ok f ∧
      Arena f [] [] ∧ f.budget = budget := by
    obtain ⟨w, hw, hwv, hwl⟩ := ok_of_spec (alloc.vec.from_elem_spec
      decoder.FieldRow.Insts.CoreCloneClone
      (decoder.FieldRow.mk 0#usize 0#usize 0#usize false) q rfl)
    simp only [hv, hq, hw, bind_ok]
    refine ⟨_, rfl, ?_, rfl⟩
    exact {
      octets := hvl
      rows := by show w.length = _; rw [hwl, hqv, h32]
      count := rfl
      charged := rfl
      within := Nat.zero_le _
      used := rfl
      room := Nat.zero_le _
      content := by simp [written, octs, flat]
      row := fun i hi => by simp at hi
    }
  obtain ⟨f, hf, ha, hb⟩ := hex
  exact ⟨{
    fields := f
    eq := by unfold decoder.Fields.with_budget; exact hf
    arena := ha
    budget_eq := hb
    fields_eq := ha.fieldsOf_eq
  }⟩

/-- Named result of `decoder.Fields.push`. -/
structure FieldsPushOut (f : decoder.Fields) (done : List Hpack.Decoded) (cur : List UInt8)
    (b : U8) where
  res : core.result.Result Unit decoder.DecodeError
  fields' : decoder.Fields
  eq : decoder.Fields.push f b = ok (res, fields')
  budget_eq : fields'.budget = f.budget
  outcome : ((flat done).length + cur.length < f.budget.val ∧ res = .Ok () ∧
      Arena fields' done (cur ++ [oct b])) ∨
    (f.budget.val ≤ (flat done).length + cur.length ∧ res = .Err .TooLarge ∧ fields' = f)

theorem push_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8} (b : U8)
    (h : Arena f done cur) : Nonempty (FieldsPushOut f done cur b) := by
  have ho := h.octets
  have hu := h.used
  by_cases full : f.budget.val ≤ (flat done).length + cur.length
  · have c : f.used ≥ alloc.vec.Vec.len f.octets := by
      apply (UScalar.le_equiv _ _).mpr
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      omega
    exact ⟨{
      res := .Err .TooLarge
      fields' := f
      eq := by unfold decoder.Fields.push; simp only [c, ↓reduceIte]
      budget_eq := rfl
      outcome := Or.inr ⟨full, rfl, rfl⟩
    }⟩
  · have lt : f.used.val < f.octets.val.length := by omega
    have c : ¬ f.used ≥ alloc.vec.Vec.len f.octets := by
      intro c
      have := (UScalar.le_equiv _ _).mp c
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
      omega
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec f.octets f.used lt)
    obtain ⟨u1, hu1, hu1v⟩ := ok_of_spec (Usize.add_spec (x := f.used) (y := 1#usize)
      (by have := f.octets.property; scalar_tac))
    have h1 : (1#usize).val = 1 := rfl
    rw [h1] at hu1v
    obtain ⟨px, pback⟩ := p
    obtain ⟨_, rfl⟩ := hpv
    refine ⟨{
      res := .Ok ()
      fields' := { f with octets := f.octets.set f.used b, used := u1 }
      eq := by
        unfold decoder.Fields.push
        simp only [c, ↓reduceIte, alloc.vec.Vec.index_mut_slice_index, hp, bind_ok, hu1, uncurry_apply_pair]
      budget_eq := rfl
      outcome := Or.inl ⟨by omega, rfl, {
        octets := by show (f.octets.set f.used b).val.length = f.budget.val; simp [ho]
        rows := h.rows
        count := h.count
        charged := h.charged
        within := h.within
        used := by show u1.val = _; simp only [List.length_append, List.length_singleton]; omega
        room := by show u1.val ≤ f.budget.val; omega
        content := by
          show octs ((f.octets.set f.used b).val.take u1.val) = _
          rw [hu1v, alloc.vec.Vec.set_val_eq, written_set _ _ b lt]
          have hc := h.content
          unfold written at hc
          rw [hc, List.append_assoc]
        row := fun i hi => by
          obtain ⟨ra⟩ := h.row i hi
          exact ⟨{
            row := ra.row, get := ra.get, start_eq := ra.start_eq
            name_eq := ra.name_eq, value_eq := ra.value_eq, never_eq := ra.never_eq
          }⟩
      }⟩
    }⟩

/-- Writing `bytes` at the arena's next octet, through a range of it. -/
theorem write_range (f : decoder.Fields) (u1 : Usize) (bytes : Slice U8)
    (hu1 : u1.val = f.used.val + bytes.length) (hfit : u1.val ≤ f.octets.val.length) :
    ∃ v : alloc.vec.Vec U8,
      (∀ {β : Type} (k : alloc.vec.Vec U8 → Result β), (do
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) f.octets
            { start := f.used, «end» := u1 }
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes
        k (index_mut_back s1)) = k v) ∧
      v.val.length = f.octets.val.length ∧
      octs (v.val.take u1.val) = octs (f.octets.val.take f.used.val) ++ octs bytes.val := by
  have hspec := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := f.used, «end» := u1 } f.octets.slice
      (by show f.used.val ≤ u1.val; omega) hfit)
  obtain ⟨p, hp, hrest⟩ := hspec
  have hs2 := hrest.2.1
  have hback := hrest.2.2
  obtain ⟨s1, hs, hse⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 p.1 bytes
      (by simp only [Slice.length] at hs2 hu1 ⊢; rw [hs2]; omega))
  rw [hse] at hs
  refine ⟨{ slice := p.2 bytes }, ?_, ?_, ?_⟩
  · intro β k
    simp only [alloc.vec.Vec.index_mut, hp, bind_tc_ok, pure_tc_eq, bind_ok]
    show (do let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 p.1 bytes
             k { slice := p.2 s1 }) = _
    rw [hs, bind_tc_ok]
  · show (p.2 bytes).val.length = _
    rw [hback]; simp [List.length_setSlice!]; rfl
  · show octs ((p.2 bytes).val.take u1.val) = _
    rw [hback, Slice.setSlice!_val, hu1]
    exact written_setSlice _ _ _ (by rw [← hu1]; exact hfit)

/-- Named result of `decoder.Fields.extend`. -/
structure FieldsExtendOut (f : decoder.Fields) (done : List Hpack.Decoded) (cur : List UInt8)
    (bytes : Slice U8) where
  res : core.result.Result Unit decoder.DecodeError
  fields' : decoder.Fields
  eq : decoder.Fields.extend f bytes = ok (res, fields')
  budget_eq : fields'.budget = f.budget
  outcome : ((flat done).length + cur.length + bytes.length ≤ f.budget.val ∧ res = .Ok () ∧
      Arena fields' done (cur ++ octs bytes.val)) ∨
    (f.budget.val < (flat done).length + cur.length + bytes.length ∧ res = .Err .TooLarge ∧
      fields' = f)

theorem extend_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (bytes : Slice U8) (h : Arena f done cur) : Nonempty (FieldsExtendOut f done cur bytes) := by
  have ho := h.octets
  have hu := h.used
  have hr := h.room
  obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (Usize.sub_spec (x := alloc.vec.Vec.len f.octets)
    (y := f.used) (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega))
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hdv
  by_cases big : f.budget.val < (flat done).length + cur.length + bytes.length
  · have c : Slice.len bytes > d := by
      apply (UScalar.lt_equiv _ _).mpr
      simp only [Slice.len_val]
      omega
    exact ⟨{
      res := .Err .TooLarge
      fields' := f
      eq := by unfold decoder.Fields.extend; simp only [hd, bind_ok, c, ↓reduceIte]
      budget_eq := rfl
      outcome := Or.inr ⟨big, rfl, rfl⟩
    }⟩
  · have c : ¬ Slice.len bytes > d := by
      intro c
      have := (UScalar.lt_equiv _ _).mp c
      simp only [Slice.len_val] at this
      omega
    obtain ⟨u1, hu1, hu1v⟩ := ok_of_spec (Usize.add_spec (x := f.used) (y := Slice.len bytes)
      (by have := f.octets.property; simp only [Slice.len_val]; scalar_tac))
    simp only [Slice.len_val] at hu1v
    obtain ⟨v, hv, hvl, hvc⟩ := write_range f u1 bytes hu1v (by omega)
    have hk := hv (fun (w : alloc.vec.Vec U8) =>
      (ok (core.result.Result.Ok (), { f with octets := w, used := u1 }) :
        Result (core.result.Result Unit decoder.DecodeError × decoder.Fields)))
    have hbl : bytes.length = bytes.val.length := rfl
    exact ⟨{
      res := .Ok ()
      fields' := { f with octets := v, used := u1 }
      eq := by
        unfold decoder.Fields.extend
        simp only [hd, bind_ok, c, ↓reduceIte, hu1, hk]
      budget_eq := rfl
      outcome := Or.inl ⟨by omega, rfl, {
        octets := by show v.val.length = f.budget.val; omega
        rows := h.rows
        count := h.count
        charged := h.charged
        within := h.within
        used := by show u1.val = _; simp only [List.length_append, octs, List.length_map]; omega
        room := by show u1.val ≤ f.budget.val; omega
        content := by
          show octs (v.val.take u1.val) = _
          rw [hvc]
          have hc := h.content
          unfold written at hc
          rw [hc, List.append_assoc]
        row := fun i hi => by
          obtain ⟨ra⟩ := h.row i hi
          exact ⟨{
            row := ra.row, get := ra.get, start_eq := ra.start_eq
            name_eq := ra.name_eq, value_eq := ra.value_eq, never_eq := ra.never_eq
          }⟩
      }⟩
    }⟩

/-- Named result of `decoder.Fields.close`. -/
structure FieldsCloseOut (f : decoder.Fields) (done : List Hpack.Decoded) (cur : List UInt8)
    (start nm : Usize) (never : Bool) where
  res : core.result.Result Unit decoder.DecodeError
  fields' : decoder.Fields
  eq : decoder.Fields.close f start nm never = ok (res, fields')
  budget_eq : fields'.budget = f.budget
  outcome : (charge done + cur.length + 32 ≤ f.budget.val ∧ res = .Ok () ∧
      Arena fields' (done ++ [pending cur nm.val never]) []) ∨
    (f.budget.val < charge done + cur.length + 32 ∧ res = .Err .TooLarge ∧ fields' = f)

theorem close_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (start nm : Usize) (never : Bool) (h : Arena f done cur)
    (hs : start.val = (flat done).length) (hn : nm.val ≤ cur.length) :
    Nonempty (FieldsCloseOut f done cur start nm never) := by
  have ho := h.octets
  have hu := h.used
  have hw := h.within
  have hc := h.charged
  have hro := h.rows
  have hfl := flat_length_add done
  have hcnt := h.count
  have h32 : hpack.ENTRY_OVERHEAD.val = 32 := by rw [entry_overhead]; rfl
  obtain ⟨o, ho1, ho2, -⟩ := ok_of_spec (Usize.sub_spec (x := f.used) (y := start) (by omega))
  obtain ⟨rm, hr1, hr2, -⟩ := ok_of_spec (Usize.sub_spec (x := f.budget) (y := f.charged)
    (by omega))
  by_cases small : rm.val < 32
  · have c : rm < hpack.ENTRY_OVERHEAD := (UScalar.lt_equiv _ _).mpr (by omega)
    exact ⟨{
      res := .Err .TooLarge
      fields' := f
      eq := by unfold decoder.Fields.close; simp only [ho1, hr1, bind_ok, c, ↓reduceIte]
      budget_eq := rfl
      outcome := Or.inr ⟨by omega, rfl, rfl⟩
    }⟩
  have c : ¬ rm < hpack.ENTRY_OVERHEAD := fun c => small (by
    have := (UScalar.lt_equiv _ _).mp c; omega)
  obtain ⟨i, hi1, hi2, -⟩ := ok_of_spec (Usize.sub_spec (x := rm) (y := hpack.ENTRY_OVERHEAD)
    (by omega))
  by_cases big : o.val > i.val
  · have c2 : o > i := (UScalar.lt_equiv _ _).mpr big
    exact ⟨{
      res := .Err .TooLarge
      fields' := f
      eq := by unfold decoder.Fields.close; simp only [ho1, hr1, bind_ok, c, ↓reduceIte, hi1, c2]
      budget_eq := rfl
      outcome := Or.inr ⟨by omega, rfl, rfl⟩
    }⟩
  have c2 : ¬ o > i := fun c2 => big ((UScalar.lt_equiv _ _).mp c2)
  have fits : charge done + cur.length + 32 ≤ f.budget.val := by omega
  have hlt : f.count.val < f.rows.val.length := by
    rw [hro, hcnt]
    apply (Nat.lt_div_iff_mul_lt (by decide)).mpr
    omega
  have c3 : ¬ f.count ≥ alloc.vec.Vec.len f.rows := by
    intro c3
    have := (UScalar.le_equiv _ _).mp c3
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
    omega
  obtain ⟨v, hv1, hv2, -⟩ := ok_of_spec (Usize.sub_spec (x := o) (y := nm) (by omega))
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec f.rows f.count hlt)
  obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := f.count) (y := 1#usize)
    (by have := f.rows.property; scalar_tac))
  obtain ⟨e4, he4, he4v⟩ := ok_of_spec (Usize.add_spec (x := o) (y := hpack.ENTRY_OVERHEAD)
    (by have := f.octets.property; scalar_tac))
  obtain ⟨e5, he5, he5v⟩ := ok_of_spec (Usize.add_spec (x := f.charged) (y := e4)
    (by have := f.octets.property; scalar_tac))
  have h1 : (1#usize).val = 1 := rfl
  rw [h1] at hc1v
  obtain ⟨px, pback⟩ := p
  obtain ⟨_, rfl⟩ := hpv
  have hd : (done ++ [pending cur nm.val never]).length = done.length + 1 := by simp
  let newRow : decoder.FieldRow := decoder.FieldRow.mk start nm v never
  let f' : decoder.Fields := { f with rows := f.rows.set f.count newRow, count := c1, charged := e5 }
  exact ⟨{
    res := .Ok ()
    fields' := f'
    eq := by
      unfold decoder.Fields.close
      simp only [ho1, hr1, bind_ok, c, ↓reduceIte, hi1, c2, c3, alloc.vec.Vec.index_mut_slice_index,
        hv1, hp, hc1, he4, he5]
      rfl
    budget_eq := rfl
    outcome := Or.inl ⟨fits, rfl, {
      octets := ho
      rows := by show (f.rows.set f.count newRow).val.length = _; simp [f', hro]
      count := by show c1.val = _; rw [hd]; omega
      charged := by
        show e5.val = _
        rw [charge_append, charge_singleton, entrySize_pending cur nm.val never hn]
        omega
      within := by
        rw [charge_append, charge_singleton, entrySize_pending cur nm.val never hn]
        omega
      used := by
        show f.used.val = _
        simp only [flat_append, flat_singleton, pending, List.length_append, List.length_nil]
        simp only [List.length_take, List.length_drop]
        omega
      room := h.room
      content := by
        show written f = _
        rw [h.content, flat_append, flat_singleton]
        simp [pending]
      row := by
        intro j hj
        rw [hd] at hj
        by_cases hjl : j < done.length
        · obtain ⟨ra⟩ := h.row j hjl
          exact ⟨{
            row := ra.row
            get := by
              show (f.rows.set f.count newRow).val[j]? = some ra.row
              rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
              exact ra.get
            start_eq := by rw [List.take_append_of_le_length (by omega)]; exact ra.start_eq
            name_eq := by rw [List.getElem_append_left hjl]; exact ra.name_eq
            value_eq := by rw [List.getElem_append_left hjl]; exact ra.value_eq
            never_eq := by rw [List.getElem_append_left hjl]; exact ra.never_eq
          }⟩
        · have hj' : j = done.length := by omega
          subst hj'
          exact ⟨{
            row := newRow
            get := by
              show (f.rows.set f.count newRow).val[done.length]? = some newRow
              rw [alloc.vec.Vec.set_val_eq, ← hcnt]
              exact List.getElem?_set_self (by omega)
            start_eq := by
              show start.val = _
              rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
              exact hs
            name_eq := by
              simp only [newRow, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero, pending, List.length_take]
              omega
            value_eq := by
              show v.val = _
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero, pending, List.length_drop]
              omega
            never_eq := by simp [newRow, pending]
          }⟩
    }⟩
  }⟩

/-- Named result of `decoder.Fields.row`. -/
structure FieldsRowOut (f : decoder.Fields) (done : List Hpack.Decoded) (i : Usize)
    (hi : i.val < done.length) where
  row : decoder.FieldRow
  eq : decoder.Fields.row f i = ok (some row)
  get : f.rows.val[i.val]? = some row
  start_eq : row.start.val = (flat (done.take i.val)).length
  name_eq : row.name.val = done[i.val].field.name.length
  value_eq : row.value.val = done[i.val].field.value.length
  never_eq : row.never = done[i.val].neverIndexed

/-- The `i`th row of an arena holding `done` is the `i`th field's. -/
theorem row_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) (i : Usize) (hi : i.val < done.length) :
    Nonempty (FieldsRowOut f done i hi) := by
  obtain ⟨ra⟩ := h.row i.val hi
  have hle := h.length_le
  have hri : i.val < f.rows.val.length := by omega
  have hr' : f.rows.val[i.val] = ra.row := by
    have hr := ra.get
    rw [List.getElem?_eq_getElem hri] at hr; exact Option.some.inj hr
  have c : ¬ i ≥ f.count := by
    intro c; have := (UScalar.le_equiv _ _).mp c; rw [h.count] at this; omega
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec f.rows i hri)
  exact ⟨{
    row := ra.row
    eq := by
      unfold decoder.Fields.row
      simp only [c, ↓reduceIte, alloc.vec.Vec.index_slice_index, hx, bind_ok, hxv.trans hr']
    get := ra.get
    start_eq := ra.start_eq
    name_eq := ra.name_eq
    value_eq := ra.value_eq
    never_eq := ra.never_eq
  }⟩

/-- The octets of the `i`th field of an arena holding `done`: its name then
its value. -/
theorem octets_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) (i : Usize) (hi : i.val < done.length) :
    ∃ s : Slice U8, decoder.Fields.impl.octets f i = ok s ∧
      octs s.val = done[i.val].field.name ++ done[i.val].field.value := by
  obtain ⟨ro⟩ := row_spec f h i hi
  have hle := h.length_le
  have hri : i.val < f.rows.val.length := by omega
  have hr' : f.rows.val[i.val] = ro.row := by
    have hr := ro.get
    rw [List.getElem?_eq_getElem hri] at hr; exact Option.some.inj hr
  have c : ¬ i ≥ f.count := by
    intro c; have := (UScalar.le_equiv _ _).mp c; rw [h.count] at this; omega
  have hsplit := flat_split done i.val hi
  have hcont := h.content
  unfold written at hcont
  have hend : (flat (done.take i.val)).length + done[i.val].field.name.length +
      done[i.val].field.value.length ≤ f.used.val := by
    rw [h.used, hsplit]; simp only [List.length_append]; omega
  have hu := h.room
  have ho := h.octets
  unfold decoder.Fields.impl.octets
  simp only [c, ↓reduceIte, alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec f.rows i hri)
  have hxr : x = ro.row := hxv.trans hr'
  rw [hx, bind_ok, hxr]
  have hs := ro.start_eq; have hn := ro.name_eq; have hv := ro.value_eq
  obtain ⟨a, ha, hav⟩ := ok_of_spec (Usize.add_spec (x := ro.row.start) (y := ro.row.name)
    (by have := f.octets.property; scalar_tac))
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := ro.row.value)
    (by have := f.octets.property; scalar_tac))
  simp only [ha, hb, bind_ok]
  obtain ⟨s, hs', hsv, -⟩ := ok_of_spec (alloc.vec.Vec.index_Range_spec f.octets
    { start := ro.row.start, «end» := b } (by show ro.row.start.val ≤ b.val; omega)
    (by show b.val ≤ f.octets.length; simp [alloc.vec.Vec.length]; omega))
  refine ⟨s, hs', ?_⟩
  have hname : flat done ++ cur = flat (done.take i.val) ++
      (done[i.val].field.name ++ done[i.val].field.value) ++
      (flat (done.drop (i.val + 1)) ++ cur) := by
    rw [hsplit]; simp only [List.append_assoc]
  rw [hsv]
  have hw := octs_window f.octets.val f.used.val ro.row.start.val
    (ro.row.name.val + ro.row.value.val) (by omega)
  simp only [List.slice] at *
  rw [show b.val - ro.row.start.val = ro.row.name.val + ro.row.value.val by omega,
    hw, hcont, hname, hs, hn, hv]
  have e := window (flat (done.take i.val)) (done[i.val].field.name ++ done[i.val].field.value)
    (flat (done.drop (i.val + 1)) ++ cur)
  simp only [List.length_append] at e
  exact e

/-- Where the octets of the fields an arena holds end. -/
theorem end_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) : ∃ s : Usize, decoder.Fields.end f = ok s ∧ s.val = (flat done).length := by
  unfold decoder.Fields.end
  by_cases c0 : f.count = 0#usize
  · have hd : done = [] := by
      have := h.count; rw [c0] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
    subst hd
    simp only [c0, ↓reduceIte]
    exact ⟨_, rfl, by simp [flat]⟩
  · have hpos : 0 < done.length := by
      have := h.count
      have : f.count.val ≠ 0 := fun e => c0 (by scalar_tac)
      omega
    simp only [c0, ↓reduceIte]
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.sub_spec (x := f.count) (y := 1#usize)
      (by have := h.count; show 1 ≤ f.count.val; omega))
    have h1 : (1#usize : Usize).val = 1 := rfl
    rw [h1, h.count] at hjv
    have hjl : j.val < done.length := by omega
    obtain ⟨ro⟩ := row_spec f h j hjl
    have hle := h.length_le
    have hri : j.val < f.rows.val.length := by omega
    have hr' : f.rows.val[j.val] = ro.row := by
      have hr := ro.get
      rw [List.getElem?_eq_getElem hri] at hr; exact Option.some.inj hr
    have hsplit := flat_split done j.val hjl
    have hdrop : done.drop (j.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop] at hsplit
    have hfl : (flat done).length = ro.row.start.val + ro.row.name.val + ro.row.value.val := by
      rw [hsplit, ro.start_eq, ro.name_eq, ro.value_eq]; simp [flat]; omega
    have hu := h.room
    have hul : (flat done).length ≤ f.used.val := by rw [h.used]; omega
    simp only [hj, bind_ok, alloc.vec.Vec.index_slice_index]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec f.rows j hri)
    rw [hx, bind_ok, hxv.trans hr']
    obtain ⟨a, ha, hav⟩ := ok_of_spec (Usize.add_spec (x := ro.row.start) (y := ro.row.name)
      (by have := f.octets.property; have := h.octets; scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := ro.row.value)
      (by have := f.octets.property; have := h.octets; scalar_tac))
    simp only [ha, hb, bind_ok]
    exact ⟨b, rfl, by omega⟩

/-- Named result of `decoder.Fields.push_field`. -/
structure PushFieldOut (f : decoder.Fields) (nm vl : Slice U8) (never : Bool) where
  res : core.result.Result Unit decoder.DecodeError
  fields' : decoder.Fields
  eq : decoder.Fields.push_field f nm vl never = ok (res, fields')
  holds : FieldsHolds fields'
  budget_eq : fields'.budget = f.budget
  fields_eq : match res with
    | .Ok () => fieldsOf fields' = fieldsOf f ++ [⟨⟨octs nm.val, octs vl.val⟩, never⟩]
    | .Err _ => fieldsOf fields' = fieldsOf f

/-- `Fields::push_field`: the arena then holds its fields and the new one,
or, when that does not fit its budget, its fields as they were. -/
theorem push_field_spec (f : decoder.Fields) (hf : FieldsHolds f) (nm vl : Slice U8)
    (never : Bool) : Nonempty (PushFieldOut f nm vl never) := by
  obtain ⟨cur, h⟩ := hf
  obtain ⟨st, hst, hstv⟩ := end_spec f h
  have h0 := h.reset st hstv
  obtain ⟨e1⟩ := extend_spec _ nm h0
  rcases e1.outcome with ⟨-, hr1, h1⟩ | ⟨-, hr1, hf1⟩
  · obtain ⟨e2⟩ := extend_spec _ vl h1
    rcases e2.outcome with ⟨-, hr2, h2⟩ | ⟨-, hr2, hf2⟩
    · obtain ⟨c3⟩ := close_spec e2.fields' st (Slice.len nm) never h2 hstv (by simp [octs])
      rcases c3.outcome with ⟨-, hr3, h3⟩ | ⟨-, hr3, hf3⟩
      · exact ⟨{
          res := .Ok ()
          fields' := c3.fields'
          eq := by
            unfold decoder.Fields.push_field
            simp only [hst, bind_ok, e1.eq, hr1, e2.eq, hr2, uncurry_apply_pair, c3.eq, hr3]
          holds := h3.holds
          budget_eq := by rw [c3.budget_eq, e2.budget_eq, e1.budget_eq]
          fields_eq := by
            simp only
            rw [h3.fieldsOf_eq, h.fieldsOf_eq]
            simp [pending, octs]
        }⟩
      · exact ⟨{
          res := .Err .TooLarge
          fields' := { e2.fields' with used := st }
          eq := by
            unfold decoder.Fields.push_field
            simp only [hst, bind_ok, e1.eq, hr1, e2.eq, hr2, uncurry_apply_pair, c3.eq, hr3, hf3]
          holds := (h2.reset st hstv).holds
          budget_eq := by simp [e2.budget_eq, e1.budget_eq]
          fields_eq := by simp only; rw [(h2.reset st hstv).fieldsOf_eq, h.fieldsOf_eq]
        }⟩
    · exact ⟨{
        res := .Err .TooLarge
        fields' := { e1.fields' with used := st }
        eq := by
          unfold decoder.Fields.push_field
          simp only [hst, bind_ok, e1.eq, hr1, e2.eq, hr2, hf2, uncurry_apply_pair]
        holds := (h1.reset st hstv).holds
        budget_eq := by simp [e1.budget_eq]
        fields_eq := by simp only; rw [(h1.reset st hstv).fieldsOf_eq, h.fieldsOf_eq]
      }⟩
  · exact ⟨{
      res := .Err .TooLarge
      fields' := { f with used := st }
      eq := by
        unfold decoder.Fields.push_field
        simp only [hst, bind_ok, e1.eq, hr1, hf1, uncurry_apply_pair]
      holds := h0.holds
      budget_eq := rfl
      fields_eq := by simp only; rw [h0.fieldsOf_eq, h.fieldsOf_eq]
    }⟩

end HpackRefines
