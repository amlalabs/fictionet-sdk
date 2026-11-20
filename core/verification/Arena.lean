module

public import FictionetCore
public import Table
public import Queue

@[expose] public section

/-! # Arenas

Theorems about the Aeneas translation of `core/src/arena.rs` and
`core/src/arena/example.rs`.

* `stack_need`: a stack's need is the `and` of its two machines' needs, for
  any two machines that implement `Build`.
* `make_refused`, `make_queued`, `make_spec`: the toy engine `Maker`, over
  ANY storage whose packet arena meets `ArenaLaw` and whose table meets
  `SlotsLaw`. When `take` gives nothing, the engine is unchanged and answers
  `NoRoom`. When `take` gives a draft, the queue holds one more handle, and
  reading that handle gives the two octets written.
-/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open QueueProofs (Holds push_spec)

namespace ArenaProofs

/-! ## Needs -/

/-- A bind that ends in a value ran both of its halves to a value. -/
theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m <;> simp_all

/-- An addition that gives a value gives the sum. -/
theorem add_ok {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have equiv := UScalar.add_equiv x y
  rw [h] at equiv
  exact equiv.2.1

/-- `and` adds field by field. -/
theorem and_fields (a b n : arena.Need) (h : arena.Need.and a b = ok n) :
    n.table_bytes.val = a.table_bytes.val + b.table_bytes.val ∧
    n.buffer_bytes.val = a.buffer_bytes.val + b.buffer_bytes.val ∧
    n.builds.val = a.builds.val + b.builds.val ∧
    n.holds.val = a.holds.val + b.holds.val ∧
    n.packet_bytes.val = a.packet_bytes.val + b.packet_bytes.val := by
  unfold arena.Need.and at h
  obtain ⟨i, h0, h⟩ := bind_ok_inv h
  obtain ⟨i1, h1, h⟩ := bind_ok_inv h
  obtain ⟨i2, h2, h⟩ := bind_ok_inv h
  obtain ⟨i3, h3, h⟩ := bind_ok_inv h
  obtain ⟨i4, h4, h⟩ := bind_ok_inv h
  have same := Result.ok_injective h
  subst same
  exact ⟨add_ok h0, add_ok h1, add_ok h2, add_ok h3, add_ok h4⟩

variable {L U CL AL CU AU : Type}

/-- The need of a stack is the `and` of its lower and upper machines' needs,
for any two machines that implement `Build`. -/
theorem stack_need (LG UT UG LT : Type) (lower : arena.Build L CL AL)
    (upper : arena.Build U CU AU) (config : CL × CU) :
    (stack.StackLUConvert.Insts.Fictionet_coreArenaBuildPairPair LG UT UG LT lower upper).need
        config =
      (do
        let a ← lower.need config.1
        let b ← upper.need config.2
        arena.Need.and a b) := by
  obtain ⟨lower_config, upper_config⟩ := config
  rfl

/-- The same in numbers: when a stack's need is `n`, its machines' needs are
some `a` and `b`, and each field of `n` is the sum of theirs. -/
theorem stack_need_fields (LG UT UG LT : Type) (lower : arena.Build L CL AL)
    (upper : arena.Build U CU AU) (config : CL × CU) (n : arena.Need)
    (h : (stack.StackLUConvert.Insts.Fictionet_coreArenaBuildPairPair LG UT UG LT lower
      upper).need config = ok n) :
    ∃ a b, lower.need config.1 = ok a ∧ upper.need config.2 = ok b ∧
      arena.Need.and a b = ok n ∧
      n.table_bytes.val = a.table_bytes.val + b.table_bytes.val ∧
      n.buffer_bytes.val = a.buffer_bytes.val + b.buffer_bytes.val ∧
      n.builds.val = a.builds.val + b.builds.val ∧
      n.holds.val = a.holds.val + b.holds.val ∧
      n.packet_bytes.val = a.packet_bytes.val + b.packet_bytes.val := by
  rw [stack_need] at h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  exact ⟨a, b, ha, hb, h, and_fields a b n h⟩

/-! ## The laws an engine's proof asks of its arenas -/

/-- What an engine may rely on from a packet arena. `take` always answers.
A refusal leaves the arena as it was. A draft it gives shows `len` octets
to write, and after any `len` octets are written into it, `seal` gives a
handle that reads back exactly those octets. -/
structure ArenaLaw {P H D : Type} (bytes : arena.Bytes H) (packets : arena.Arena P H D) :
    Prop where
  takes : ∀ a len, ∃ o a', packets.take a len = ok (o, a')
  refusal_keeps : ∀ a len a', packets.take a len = ok (none, a') → a' = a
  taken : ∀ a len d a', packets.take a len = ok (some d, a') →
    ∃ b back, packets.coreconvertAsMutSelf_DraftSliceU8Inst.as_mut d = ok (b, back) ∧
      b.length = len.val ∧
      ∀ b' : Slice U8, b'.length = len.val →
        ∃ h, packets.«seal» (back b') = ok h ∧
          bytes.coreconvertAsRefSelfSliceU8Inst.as_ref h = ok b'

/-- What an engine may rely on from a table or byte arena: `all` and
`all_mut` show the same slots. -/
structure SlotsLaw {X T : Type} (slots : arena.Slots X T) : Prop where
  shows : ∀ x, ∃ s back, slots.all x = ok s ∧ slots.all_mut x = ok (s, back)

/-- An inline array meets `SlotsLaw`. -/
theorem array_slots (T : Type) (N : Usize) :
    SlotsLaw (Array.Insts.Fictionet_coreArenaSlots T N) := by
  refine ⟨fun x => ⟨Array.to_slice x, (Array.to_slice_mut x).2, rfl, rfl⟩⟩

/-- The toy arena `Stock` always answers. -/
theorem stock_takes (K : Usize) (a : arena.example.Stock K) (len : Usize) :
    ∃ o a', (arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf K).take a len =
      ok (o, a') := by
  change ∃ o a', arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf.take a len = ok (o, a')
  unfold arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf.take
  by_cases empty : a.free = 0#usize
  · refine ⟨none, a, ?_⟩
    simp [empty]
  · by_cases long : len > arena.example.BUF_BYTES
    · refine ⟨none, a, ?_⟩
      simp [empty, long]
    · obtain ⟨i, hi, _⟩ := ok_of_spec
        (Usize.sub_spec (x := a.free) (y := 1#usize) (by scalar_tac))
      refine ⟨some { bytes := Array.repeat 64#usize 0#u8, start := 0#usize, «end» := len },
        { free := i }, ?_⟩
      simp [empty, long, hi]

/-- A refusal by the toy arena `Stock` leaves it as it was. -/
theorem stock_refusal_keeps (K : Usize) (a a' : arena.example.Stock K) (len : Usize)
    (h : (arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf K).take a len =
      ok (none, a')) : a' = a := by
  change arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf.take a len = ok (none, a') at h
  unfold arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf.take at h
  by_cases empty : a.free = 0#usize
  · simp [empty] at h
    exact h.symm
  · by_cases long : len > arena.example.BUF_BYTES
    · simp [empty, long] at h
      exact h.symm
    · simp only [empty, long, ↓reduceIte] at h
      obtain ⟨i, _, h⟩ := bind_ok_inv h
      simp at h

/-- Octets written over the front of a longer list read back as written. -/
theorem written_front (l b : List U8) (hn : b.length ≤ l.length) :
    (l.setSlice! 0 b).slice 0 b.length = b := by
  simp [List.setSlice!, List.slice, Nat.min_eq_left hn]

/-- A draft of `len` octets from the toy arena `Stock` shows `len` octets
to write, and once written and sealed the handle reads back exactly them. -/
theorem stock_taken (K : Usize) (a : arena.example.Stock K) (len : Usize)
    (d : arena.example.Buf) (a' : arena.example.Stock K)
    (h : (arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf K).take a len =
      ok (some d, a')) :
    ∃ b back,
      (arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf
        K).coreconvertAsMutSelf_DraftSliceU8Inst.as_mut d = ok (b, back) ∧
      b.length = len.val ∧
      ∀ b' : Slice U8, b'.length = len.val →
        ∃ hd, (arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf K).«seal» (back b') =
            ok hd ∧
          arena.example.Buf.Insts.Fictionet_coreArenaBytes.coreconvertAsRefSelfSliceU8Inst.as_ref
            hd = ok b' := by
  change arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf.take a len = ok (some d, a') at h
  unfold arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf.take at h
  by_cases empty : a.free = 0#usize
  · simp [empty] at h
  · by_cases long : len > arena.example.BUF_BYTES
    · simp [empty, long] at h
    · simp only [empty, long, ↓reduceIte] at h
      obtain ⟨i, _, h⟩ := bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have fits : len.val ≤ 64 := by
        have : ¬ (arena.example.BUF_BYTES).val < len.val :=
          fun g => long ((UScalar.lt_equiv _ _).mpr g)
        simp [arena.example.BUF_BYTES] at this
        omega
      have whole : (Array.repeat 64#usize 0#u8).val.length = 64 := by simp
      have c1 : (0#usize) ≤ len := (UScalar.le_equiv _ _).mpr (by simp)
      have c2 : len ≤ Slice.len (Array.to_slice (Array.repeat 64#usize 0#u8)) :=
        (UScalar.le_equiv _ _).mpr (by simp [Array.to_slice]; omega)
      have c3 : (0#usize) ≤ len ∧ len.val ≤ (Array.to_slice (Array.repeat 64#usize 0#u8)).length :=
        ⟨c1, by simp [Array.to_slice]; omega⟩
      -- What `as_mut` gives for the fresh draft: the first `len` octets,
      -- and a way back that writes them over the front of the octets.
      have hm : ∃ b back, arena.example.Buf.Insts.CoreConvertAsMutSliceU8.as_mut
            { bytes := Array.repeat 64#usize 0#u8, start := 0#usize, «end» := len } =
            ok (b, back) ∧
          b.val = (Array.repeat 64#usize 0#u8).val.slice 0 len.val ∧
          ∀ s2 : Slice U8,
            (back s2).bytes.val = (Array.repeat 64#usize 0#u8).val.setSlice! 0 s2.val ∧
            (back s2).start = 0#usize ∧ (back s2).«end» = len := by
        unfold arena.example.Buf.Insts.CoreConvertAsMutSliceU8.as_mut
        simp only [lift, Array.to_slice_mut, bind_ok]
        simp [fits, Slice.index_mut_SliceIndexRangeUsizeSliceInst,
          core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
      obtain ⟨b, back, hm, hb, hback⟩ := hm
      refine ⟨b, back, hm, ?_, fun b' wrote => ⟨back b', rfl, ?_⟩⟩
      · have : b.val.length = len.val := by
          rw [hb]
          simp [List.slice]
          omega
        exact this
      · obtain ⟨bytes, start, stop⟩ := hback b'
        have lb : b'.val.length = len.val := wrote
        have c4 : (back b').start ≤ (back b').«end» ∧
            (back b').«end».val ≤ (Array.to_slice (back b').bytes).length := by
          refine ⟨by rw [start, stop]; exact c1, ?_⟩
          rw [stop]
          simp [Array.to_slice, bytes]
          omega
        change arena.example.Buf.Insts.CoreConvertAsRefSliceU8.as_ref (back b') = ok b'
        unfold arena.example.Buf.Insts.CoreConvertAsRefSliceU8.as_ref
        simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
          c4, and_self, ↓reduceIte, ok.injEq]
        rw [Slice.eq_iff]
        have front := written_front (Array.repeat 64#usize 0#u8).val b'.val
          (by rw [whole]; omega)
        rw [lb] at front
        simpa [Array.to_slice, bytes, start, stop] using front

/-- The toy arena `Stock` meets the whole arena law, with the toy handle's
`Bytes`. -/
theorem stock_law (K : Usize) :
    ArenaLaw arena.example.Buf.Insts.Fictionet_coreArenaBytes
      (arena.example.Stock.Insts.Fictionet_coreArenaArenaBufBuf K) :=
  ⟨stock_takes K, fun a len a' h => stock_refusal_keeps K a a' len h, stock_taken K⟩

/-! ## The maker, over any lawful storage -/

variable {S H R W P D : Type}

/-- A slice of two octets, after both are written, is the two written. -/
theorem two_written (b : Slice U8) (len : b.length = 2) (kind value : U8) :
    ((b.set 0#usize kind).set 1#usize value).val = [kind, value] := by
  have two : b.val.length = 2 := len
  simp only [Slice.set_val_eq]
  generalize b.val = l at two
  match l, two with
  | [x, y], _ => simp

/-- When the packet arena gives nothing, `make` leaves the engine as it was
and answers `NoRoom`. -/
theorem make_refused (storage : arena.example.Storage S H R W P D)
    (law : ArenaLaw storage.BytesInst storage.ArenaInst)
    (m : arena.example.maker.Maker S H R W P D) (xs : List H) (held : Holds m.queue xs)
    (room : xs.length < 4) (s : Slice arena.example.Row)
    (all : storage.SlotsSelf_RowsRowInst.all m.rows = ok s)
    (row : Usize) (inside : row.val < s.length) (kind value : U8) (p : P)
    (take : storage.ArenaInst.take m.packets 2#usize = ok (none, p)) :
    arena.example.maker.Maker.make storage m row kind value =
      ok (arena.example.maker.Made.NoRoom, m) := by
  have same : p = m.packets := law.refusal_keeps _ _ _ take
  subst same
  have not_full : ¬ 4 ≤ m.queue.len.val := by
    have := held.1
    omega
  have has_row : row.val < s.val.length := inside
  unfold arena.example.maker.Maker.make
  simp [queue.Queue.impl.len, arena.example.maker.QUEUE, arena.example.maker.PACKET_BYTES,
    not_full, all, has_row, take]

/-- When the packet arena gives a draft, `make` answers `Queued`; the queue
holds one more handle, the newest, and reading it gives `[kind, value]`;
the arena is as `take` left it; and the row holds `value`. -/
theorem make_queued (storage : arena.example.Storage S H R W P D)
    (law : ArenaLaw storage.BytesInst storage.ArenaInst)
    (m : arena.example.maker.Maker S H R W P D) (xs : List H) (held : Holds m.queue xs)
    (room : xs.length < 4) (s : Slice arena.example.Row)
    (back : Slice arena.example.Row → R)
    (all : storage.SlotsSelf_RowsRowInst.all m.rows = ok s)
    (all_mut : storage.SlotsSelf_RowsRowInst.all_mut m.rows = ok (s, back))
    (row : Usize) (inside : row.val < s.length) (kind value : U8) (d : D) (p : P)
    (take : storage.ArenaInst.take m.packets 2#usize = ok (some d, p)) :
    ∃ h q b, arena.example.maker.Maker.make storage m row kind value =
        ok (arena.example.maker.Made.Queued,
          { rows := back (s.set row { last := value }), packets := p, queue := q }) ∧
      Holds q (xs ++ [h]) ∧
      storage.BytesInst.coreconvertAsRefSelfSliceU8Inst.as_ref h = ok b ∧
      b.val = [kind, value] := by
  obtain ⟨b, write, as_mut, len, sealed⟩ := law.taken _ _ _ _ take
  have len2 : b.length = 2 := len
  obtain ⟨b1, hb1, eb1⟩ := ok_of_spec (Slice.update_spec b 0#usize kind (by scalar_tac))
  obtain ⟨b2, hb2, eb2⟩ := ok_of_spec (Slice.update_spec b1 1#usize value (by
    subst eb1
    simp only [Slice.set_length]
    scalar_tac))
  subst eb1 eb2
  obtain ⟨h, hseal, hread⟩ := sealed ((b.set 0#usize kind).set 1#usize value) (by
    simp only [Slice.set_length]
    exact len)
  obtain ⟨o, hindex, _, eindex⟩ := ok_of_spec (Slice.index_mut_usize_spec s row inside)
  obtain ⟨old, set⟩ := o
  simp only at eindex
  subst eindex
  obtain ⟨r, q, hpush, outcome⟩ := push_spec m.queue xs held h
  have not_full : ¬ 4 ≤ m.queue.len.val := by
    have := held.1
    omega
  have has_row : ¬ s.val.length ≤ row.val := Nat.not_le.mpr inside
  have long : ¬ b.val.length ≤ 1 := by
    have : b.val.length = 2 := len2
    omega
  rcases outcome with ⟨_, rfl, holds⟩ | ⟨full, _, _⟩
  · refine ⟨h, q, _, ?_, holds, hread, two_written b len2 kind value⟩
    unfold arena.example.maker.Maker.make
    simp [queue.Queue.impl.len, arena.example.maker.QUEUE, arena.example.maker.PACKET_BYTES,
      not_full, all, has_row, take, as_mut, long, hb1, hb2, hseal, all_mut, hindex, hpush]
  · exact absurd full (by
      have : (4#usize).val = 4 := rfl
      omega)

/-- `make` over any lawful storage, in one statement. It always answers.
Either the arena gave nothing, the engine is unchanged and the answer is
`NoRoom`; or the answer is `Queued`, the queue holds one more handle, and
reading that handle gives the octets written. -/
theorem make_spec (storage : arena.example.Storage S H R W P D)
    (law : ArenaLaw storage.BytesInst storage.ArenaInst) (rows : SlotsLaw storage.SlotsSelf_RowsRowInst)
    (m : arena.example.maker.Maker S H R W P D) (xs : List H) (held : Holds m.queue xs)
    (room : xs.length < 4) (s : Slice arena.example.Row)
    (all : storage.SlotsSelf_RowsRowInst.all m.rows = ok s)
    (row : Usize) (inside : row.val < s.length) (kind value : U8) :
    ∃ r m', arena.example.maker.Maker.make storage m row kind value = ok (r, m') ∧
      ((r = arena.example.maker.Made.NoRoom ∧ m' = m) ∨
       (r = arena.example.maker.Made.Queued ∧
        ∃ h b, Holds m'.queue (xs ++ [h]) ∧
          storage.BytesInst.coreconvertAsRefSelfSliceU8Inst.as_ref h = ok b ∧
          b.val = [kind, value])) := by
  obtain ⟨o, p, take⟩ := law.takes m.packets 2#usize
  obtain ⟨s', back, all', all_mut⟩ := rows.shows m.rows
  have same : s' = s := by
    rw [all] at all'
    exact (Result.ok_injective all').symm
  subst same
  cases o with
  | none =>
    exact ⟨_, _, make_refused storage law m xs held room s' all row inside kind value p take,
      Or.inl ⟨rfl, rfl⟩⟩
  | some d =>
    obtain ⟨h, q, b, made, holds, read, written⟩ :=
      make_queued storage law m xs held room s' back all all_mut row inside kind value d p take
    exact ⟨_, _, made, Or.inr ⟨rfl, h, b, holds, read, written⟩⟩

#print axioms stack_need
#print axioms stack_need_fields
#print axioms make_refused
#print axioms make_queued
#print axioms make_spec
#print axioms array_slots
#print axioms stock_takes
#print axioms stock_refusal_keeps
#print axioms stock_taken
#print axioms stock_law

end ArenaProofs
