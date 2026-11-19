module

public import HpackRefines.Integer

@[expose] public section

set_option autoImplicit false

/-! # The decoded fields' arena

`decoder::Fields` holds the fields of one block: their octets one after
another, a row per field (where its octets start, its name and value
lengths, whether it was never-indexed), and the fields' sizes summed against
a budget. `fieldsOf f` reads the fields from the rows and the octets.
`Arena f done cur` says `f` holds the fields `done` and, after them, the
octets `cur` of the field being written; `FieldsHolds f` says it holds
`fieldsOf f` and possibly some octets after them. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

/-- The fields' octets, one after another. -/
def flat (done : List Hpack.Decoded) : List UInt8 :=
  done.flatMap fun d => d.field.name ++ d.field.value

/-- The octets written to the arena so far. -/
def written (f : decoder.Fields) : List UInt8 := octs (f.octets.val.take f.used.val)

/-- The fields' sizes summed (RFC 7541 section 4.1), as `Exceeds` charges them. -/
abbrev charge (done : List Hpack.Decoded) : Nat := Hpack.tableSize (done.map (·.field))

/-- The field a row describes, read from the arena's octets. -/
def rowField (f : decoder.Fields) (r : decoder.FieldRow) : Hpack.Decoded :=
  ⟨⟨octs ((f.octets.val.drop r.start.val).take r.name.val),
    octs ((f.octets.val.drop (r.start.val + r.name.val)).take r.value.val)⟩, r.never⟩

/-- The decoded fields, read from the rows and the octets. -/
def fieldsOf (f : decoder.Fields) : List Hpack.Decoded :=
  (f.rows.val.take f.count.val).map (rowField f)

/-- `f` holds the fields `done`, then the octets `cur` of the field being
written. -/
structure Arena (f : decoder.Fields) (done : List Hpack.Decoded) (cur : List UInt8) : Prop where
  octets : f.octets.val.length = f.budget.val
  rows : f.rows.val.length = f.budget.val / 32
  count : f.count.val = done.length
  charged : f.charged.val = charge done
  within : charge done ≤ f.budget.val
  used : f.used.val = (flat done).length + cur.length
  room : f.used.val ≤ f.budget.val
  content : written f = flat done ++ cur
  row : ∀ i (hi : i < done.length), ∃ r, f.rows.val[i]? = some r ∧
    r.start.val = (flat (done.take i)).length ∧
    r.name.val = done[i].field.name.length ∧ r.value.val = done[i].field.value.length ∧
    r.never = done[i].neverIndexed

/-- The arena invariant: the arena holds the fields it describes, and
possibly octets of an unfinished field after them. -/
def FieldsHolds (f : decoder.Fields) : Prop := ∃ cur, Arena f (fieldsOf f) cur

theorem entry_overhead : hpack.ENTRY_OVERHEAD = 32#usize := by
  unfold hpack.ENTRY_OVERHEAD; rfl

theorem flat_nil : flat [] = [] := rfl

theorem flat_append (a b : List Hpack.Decoded) : flat (a ++ b) = flat a ++ flat b := by
  simp [flat]

theorem flat_singleton (d : Hpack.Decoded) : flat [d] = d.field.name ++ d.field.value := by
  simp [flat]

theorem charge_nil : charge [] = 0 := rfl

theorem charge_append (a b : List Hpack.Decoded) : charge (a ++ b) = charge a + charge b := by
  simp [charge, Hpack.tableSize, Admission.charge]

theorem charge_singleton (d : Hpack.Decoded) : charge [d] = Hpack.entrySize d.field := by
  simp [charge, Hpack.tableSize, Admission.charge]

/-- Each field costs its octets plus 32. -/
theorem flat_length_add (done : List Hpack.Decoded) :
    (flat done).length + 32 * done.length = charge done := by
  induction done with
  | nil => rfl
  | cons d rest ih =>
    have e1 : flat (d :: rest) = flat [d] ++ flat rest := flat_append [d] rest
    have e2 : charge (d :: rest) = charge [d] + charge rest := charge_append [d] rest
    rw [e1, e2, charge_singleton, flat_singleton]
    simp only [List.length_append, List.length_cons, Hpack.entrySize]
    omega

/-- The octets at `[s, s + n)` of a list, read through a prefix holding them. -/
theorem octs_window (l : List U8) (u s n : Nat) (h : s + n ≤ u) :
    octs ((l.drop s).take n) = ((octs (l.take u)).drop s).take n := by
  simp only [octs, List.map_take, List.map_drop]
  rw [List.drop_take, List.take_take]
  congr 1
  omega

/-- The octets of the fields before and after the `i`th. -/
theorem flat_split (done : List Hpack.Decoded) (i : Nat) (hi : i < done.length) :
    flat done = flat (done.take i) ++ (done[i].field.name ++ done[i].field.value) ++
      flat (done.drop (i + 1)) := by
  have e : done.drop i = done[i] :: done.drop (i + 1) := List.drop_eq_getElem_cons hi
  calc flat done = flat (done.take i) ++ flat (done.drop i) := by
        rw [← flat_append, List.take_append_drop]
    _ = _ := by rw [e]; simp only [flat, List.flatMap_cons, List.append_assoc]

theorem window {α : Type} (A B C : List α) : ((A ++ B ++ C).drop A.length).take B.length = B := by
  simp

theorem Arena.length_le {f : decoder.Fields} {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) : done.length ≤ f.rows.val.length := by
  rw [h.rows]
  have := flat_length_add done
  have := h.within
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  omega

/-- The arena's rows describe exactly the fields it holds. -/
theorem Arena.fieldsOf_eq {f : decoder.Fields} {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) : fieldsOf f = done := by
  have hle := h.length_le
  apply List.ext_getElem
  · simp [fieldsOf, h.count, hle]
  · intro i h1 h2
    obtain ⟨r, hr, hs, hn, hv, hnv⟩ := h.row i h2
    have hri : i < f.rows.val.length := by omega
    have hr' : f.rows.val[i] = r := by
      rw [List.getElem?_eq_getElem hri] at hr; exact Option.some.inj hr
    simp only [fieldsOf, List.getElem_map, List.getElem_take, hr']
    have hsplit := flat_split done i h2
    have hcont := h.content
    unfold written at hcont
    have hlen : (flat (done.take i)).length + done[i].field.name.length +
        done[i].field.value.length ≤ f.used.val := by
      rw [h.used, hsplit]; simp only [List.length_append]; omega
    have hname : flat done ++ cur = flat (done.take i) ++ done[i].field.name ++
        (done[i].field.value ++ flat (done.drop (i + 1)) ++ cur) := by
      rw [hsplit]; simp only [List.append_assoc]
    have hval : flat done ++ cur = (flat (done.take i) ++ done[i].field.name) ++
        done[i].field.value ++ (flat (done.drop (i + 1)) ++ cur) := by
      rw [hsplit]; simp only [List.append_assoc]
    unfold rowField
    rw [octs_window _ f.used.val _ _ (by omega), octs_window _ f.used.val _ _ (by omega), hcont,
      hs, hn, hv, hnv]
    have e1 := window (flat (done.take i)) done[i].field.name
      (done[i].field.value ++ flat (done.drop (i + 1)) ++ cur)
    have e2 := window (flat (done.take i) ++ done[i].field.name) done[i].field.value
      (flat (done.drop (i + 1)) ++ cur)
    rw [← hname] at e1
    rw [← hval, List.length_append] at e2
    rw [e1, e2]

theorem Arena.holds {f : decoder.Fields} {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) : FieldsHolds f :=
  ⟨cur, h.fieldsOf_eq ▸ h⟩

theorem FieldsHolds.arena {f : decoder.Fields} (h : FieldsHolds f) :
    ∃ cur, Arena f (fieldsOf f) cur := h

/-! ## `clear` and `with_budget` -/

theorem clear_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) :
    ∃ f', decoder.Fields.clear f = ok f' ∧ Arena f' [] [] ∧ f'.budget = f.budget := by
  refine ⟨_, rfl, ?_, rfl⟩
  refine ⟨h.octets, h.rows, rfl, rfl, Nat.zero_le _, rfl, Nat.zero_le _, ?_, ?_⟩
  · simp [written, octs, flat]
  · intro i hi; simp at hi

theorem clear_holds (f : decoder.Fields) (h : FieldsHolds f) :
    ∃ f', decoder.Fields.clear f = ok f' ∧ Arena f' [] [] ∧ f'.budget = f.budget := by
  obtain ⟨cur, h⟩ := h
  exact clear_spec f h

theorem with_budget_spec (budget : Usize) :
    ∃ f, decoder.Fields.with_budget budget = ok f ∧ Arena f [] [] ∧ f.budget = budget ∧
      fieldsOf f = [] := by
  unfold decoder.Fields.with_budget
  obtain ⟨v, hv, hvv, hvl⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 budget rfl)
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec budget (y := hpack.ENTRY_OVERHEAD)
    (by rw [entry_overhead]; decide))
  obtain ⟨w, hw, hwv, hwl⟩ := ok_of_spec (alloc.vec.from_elem_spec
    decoder.FieldRow.Insts.CoreCloneClone
    { start := 0#usize, «name» := 0#usize, value := 0#usize, never := false } q rfl)
  simp only [hv, hq, hw, bind_ok]
  have h32 : hpack.ENTRY_OVERHEAD.val = 32 := by rw [entry_overhead]; rfl
  refine ⟨_, rfl, ?_, rfl, ?_⟩
  · refine ⟨hvl, ?_, rfl, rfl, Nat.zero_le _, rfl, Nat.zero_le _, ?_, ?_⟩
    · show w.length = _; rw [hwl, hqv, h32]
    · simp [written, octs, flat]
    · intro i hi; simp at hi
  · simp [fieldsOf]

/-! ## Writing octets -/

theorem written_set (l : List U8) (u : Nat) (b : U8) (h : u < l.length) :
    octs ((l.set u b).take (u + 1)) = octs (l.take u) ++ [oct b] := by
  simp only [octs]
  rw [List.take_add_one, List.getElem?_set_self h]
  simp [List.take_set_of_le (Nat.le_refl _)]

theorem written_setSlice (l s : List U8) (u : Nat) (h : u + s.length ≤ l.length) :
    octs ((l.setSlice! u s).take (u + s.length)) = octs (l.take u) ++ octs s := by
  have hm : min s.length (l.length - u) = s.length := by omega
  simp only [List.setSlice!]
  rw [hm, List.take_of_length_le (Nat.le_refl _), List.take_left' (by simp; omega)]
  simp [octs]

theorem push_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8} (b : U8)
    (h : Arena f done cur) :
    ∃ r f', decoder.Fields.push f b = ok (r, f') ∧ f'.budget = f.budget ∧
      (((flat done).length + cur.length < f.budget.val ∧ r = .Ok () ∧
          Arena f' done (cur ++ [oct b])) ∨
       (f.budget.val ≤ (flat done).length + cur.length ∧ r = .Err .TooLarge ∧ f' = f)) := by
  unfold decoder.Fields.push
  have ho := h.octets
  have hu := h.used
  by_cases full : f.budget.val ≤ (flat done).length + cur.length
  · have c : f.used ≥ alloc.vec.Vec.len f.octets := by
      apply (UScalar.le_equiv _ _).mpr
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      omega
    simp only [c, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, Or.inr ⟨full, rfl, rfl⟩⟩
  · have lt : f.used.val < f.octets.val.length := by omega
    have c : ¬ f.used ≥ alloc.vec.Vec.len f.octets := by
      intro c
      have := (UScalar.le_equiv _ _).mp c
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
      omega
    simp only [c, ↓reduceIte, alloc.vec.Vec.index_mut_slice_index]
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec f.octets f.used lt)
    obtain ⟨u1, hu1, hu1v⟩ := ok_of_spec (Usize.add_spec (x := f.used) (y := 1#usize)
      (by have := f.octets.property; scalar_tac))
    have h1 : (1#usize).val = 1 := rfl
    rw [h1] at hu1v
    obtain ⟨px, pback⟩ := p
    obtain ⟨_, rfl⟩ := hpv
    simp only [hp, bind_ok, hu1]
    refine ⟨_, _, rfl, rfl, Or.inl ⟨by omega, rfl, ?_⟩⟩
    refine ⟨?_, h.rows, h.count, h.charged, h.within, ?_, ?_, ?_, h.row⟩
    · show (f.octets.set f.used b).val.length = f.budget.val
      simp [ho]
    · show u1.val = _
      simp only [List.length_append, List.length_singleton]
      omega
    · show u1.val ≤ f.budget.val
      omega
    · show octs ((f.octets.set f.used b).val.take u1.val) = _
      rw [hu1v, alloc.vec.Vec.set_val_eq, written_set _ _ b lt]
      have hc := h.content
      unfold written at hc
      rw [hc, List.append_assoc]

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
  obtain ⟨p, hp, hs1, hs2, hback⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := f.used, «end» := u1 } f.octets.slice
      (by show f.used.val ≤ u1.val; omega) hfit)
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

theorem extend_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (bytes : Slice U8) (h : Arena f done cur) :
    ∃ r f', decoder.Fields.extend f bytes = ok (r, f') ∧ f'.budget = f.budget ∧
      (((flat done).length + cur.length + bytes.length ≤ f.budget.val ∧ r = .Ok () ∧
          Arena f' done (cur ++ octs bytes.val)) ∨
       (f.budget.val < (flat done).length + cur.length + bytes.length ∧ r = .Err .TooLarge ∧
          f' = f)) := by
  unfold decoder.Fields.extend
  have ho := h.octets
  have hu := h.used
  have hr := h.room
  obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (Usize.sub_spec (x := alloc.vec.Vec.len f.octets)
    (y := f.used) (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega))
  simp only [hd, bind_ok]
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hdv
  by_cases big : f.budget.val < (flat done).length + cur.length + bytes.length
  · have c : Slice.len bytes > d := by
      apply (UScalar.lt_equiv _ _).mpr
      simp only [Slice.len_val]
      omega
    simp only [c, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, Or.inr ⟨big, rfl, rfl⟩⟩
  · have c : ¬ Slice.len bytes > d := by
      intro c
      have := (UScalar.lt_equiv _ _).mp c
      simp only [Slice.len_val] at this
      omega
    simp only [c, ↓reduceIte]
    obtain ⟨u1, hu1, hu1v⟩ := ok_of_spec (Usize.add_spec (x := f.used) (y := Slice.len bytes)
      (by have := f.octets.property; simp only [Slice.len_val]; scalar_tac))
    simp only [Slice.len_val] at hu1v
    obtain ⟨v, hv, hvl, hvc⟩ := write_range f u1 bytes hu1v (by omega)
    have hk := hv (fun (w : alloc.vec.Vec U8) => (ok (core.result.Result.Ok (), ({
        octets := w, used := u1, rows := f.rows, count := f.count, charged := f.charged,
        budget := f.budget } : decoder.Fields)) :
          Result (core.result.Result Unit decoder.DecodeError × decoder.Fields)))
    simp only [hu1, bind_ok, hk]
    refine ⟨_, _, rfl, rfl, Or.inl ⟨by omega, rfl, ?_⟩⟩
    have hbl : bytes.length = bytes.val.length := rfl
    refine ⟨by show v.val.length = f.budget.val; omega, h.rows, h.count, h.charged, h.within, ?_, ?_, ?_,
      h.row⟩
    · show u1.val = _
      simp only [List.length_append, octs, List.length_map]
      omega
    · show u1.val ≤ f.budget.val
      omega
    · show octs (v.val.take u1.val) = _
      rw [hvc]
      have hc := h.content
      unfold written at hc
      rw [hc, List.append_assoc]


/-- The field whose octets `cur` the arena holds after its fields, its first
`n` octets the name. -/
def pending (cur : List UInt8) (n : Nat) (never : Bool) : Hpack.Decoded :=
  ⟨⟨cur.take n, cur.drop n⟩, never⟩

theorem entrySize_pending (cur : List UInt8) (n : Nat) (never : Bool) (h : n ≤ cur.length) :
    Hpack.entrySize (pending cur n never).field = cur.length + 32 := by
  simp only [pending, Hpack.entrySize, List.length_take, List.length_drop]
  omega

theorem close_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (start nm : Usize) (never : Bool) (h : Arena f done cur)
    (hs : start.val = (flat done).length) (hn : nm.val ≤ cur.length) :
    ∃ r f', decoder.Fields.close f start nm never = ok (r, f') ∧ f'.budget = f.budget ∧
      ((charge done + cur.length + 32 ≤ f.budget.val ∧ r = .Ok () ∧
          Arena f' (done ++ [pending cur nm.val never]) []) ∨
       (f.budget.val < charge done + cur.length + 32 ∧ r = .Err .TooLarge ∧ f' = f)) := by
  unfold decoder.Fields.close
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
  simp only [ho1, hr1, bind_ok]
  by_cases small : rm.val < 32
  · have c : rm < hpack.ENTRY_OVERHEAD := (UScalar.lt_equiv _ _).mpr (by omega)
    simp only [c, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, Or.inr ⟨by omega, rfl, rfl⟩⟩
  have c : ¬ rm < hpack.ENTRY_OVERHEAD := fun c => small (by
    have := (UScalar.lt_equiv _ _).mp c; omega)
  simp only [c, ↓reduceIte]
  obtain ⟨i, hi1, hi2, -⟩ := ok_of_spec (Usize.sub_spec (x := rm) (y := hpack.ENTRY_OVERHEAD)
    (by omega))
  simp only [hi1, bind_ok]
  by_cases big : o.val > i.val
  · have c2 : o > i := (UScalar.lt_equiv _ _).mpr big
    simp only [c2, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, Or.inr ⟨by omega, rfl, rfl⟩⟩
  have c2 : ¬ o > i := fun c2 => big ((UScalar.lt_equiv _ _).mp c2)
  simp only [c2, ↓reduceIte]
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
  simp only [c3, ↓reduceIte, alloc.vec.Vec.index_mut_slice_index]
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
  simp only [hv1, hp, hc1, he4, he5, bind_ok]
  refine ⟨_, _, rfl, rfl, Or.inl ⟨fits, rfl, ?_⟩⟩
  have hd : (done ++ [pending cur nm.val never]).length = done.length + 1 := by simp
  refine ⟨ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (f.rows.set f.count _).val.length = _
    simp [hro]
  · show c1.val = _
    rw [hd]; omega
  · show e5.val = _
    rw [charge_append, charge_singleton, entrySize_pending cur nm.val never hn]
    omega
  · rw [charge_append, charge_singleton, entrySize_pending cur nm.val never hn]
    omega
  · show f.used.val = _
    simp only [flat_append, flat_singleton, pending, List.length_append, List.length_nil]
    simp only [List.length_take, List.length_drop]
    omega
  · show f.used.val ≤ f.budget.val
    exact h.room
  · show written f = _
    rw [h.content, flat_append, flat_singleton]
    simp [pending]
  · intro j hj
    rw [hd] at hj
    show ∃ r, (f.rows.set f.count _).val[j]? = some r ∧ _
    rw [alloc.vec.Vec.set_val_eq]
    by_cases hjl : j < done.length
    · obtain ⟨r, hr, hrs, hrn, hrv, hrnv⟩ := h.row j hjl
      refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem?_set_ne (by omega)]; exact hr
      · rw [List.take_append_of_le_length (by omega)]; exact hrs
      · rw [List.getElem_append_left hjl]; exact hrn
      · rw [List.getElem_append_left hjl]; exact hrv
      · rw [List.getElem_append_left hjl]; exact hrnv
    · have hj' : j = done.length := by omega
      subst hj'
      refine ⟨_, by rw [← hcnt]; exact List.getElem?_set_self (by omega), ?_, ?_, ?_, ?_⟩
      · show start.val = _
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hs
      · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero, pending, List.length_take]
        omega
      · show v.val = _
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero, pending, List.length_drop]
        omega
      · simp [pending]

end HpackRefines
