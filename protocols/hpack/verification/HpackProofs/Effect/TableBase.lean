module

public import HpackProofs.Lemmas.Table
public import HpackProofs.Effect.Fields
import all FictionetProtoHpack.Groups.table_Layout
import all FictionetProtoHpack.Groups.table_Row
import all FictionetProtoHpack.Groups.table_Table_len
import all FictionetProtoHpack.Groups.table_Table_new
import all FictionetProtoHpack.Groups.table_Table_room
import all FictionetProtoHpack.Groups.table_Table_row
import all FictionetProtoHpack.Groups.table_Table_slot
import all FictionetProtoHpack.Groups.table_Table_tail
import all FictionetProtoHpack.Groups.table_Table_value_start
import all FictionetProtoHpack.Groups.table_Table_wrap
import all FictionetProtoHpack.Groups.table_Table_write

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for base `table.Table` operations

Single owning `Effect` module for `table.layout`, `table.Table.{new, room,
len, wrap, slot, tail, write, read, row, value_start}`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_hpack

namespace HpackRefines

theorem layout_ok (room : Usize) (h : room.val / 32 + 1 ≤ Usize.max) :
    ∃ l, table.layout room = ok l ∧ l.octets = room ∧ l.rows.val = room.val / 32 + 1 := by
  unfold table.layout
  rw [entry_overhead]
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec room (y := 32#usize) (by decide)
  simp only [hq, bind_ok]
  have hqv' : q.val = room.val / 32 := by rw [hqv]; rfl
  obtain ⟨q1, hq1, hq1v⟩ := add_ok q 1#usize (by scalar_tac)
  simp only [hq1, bind_ok]
  exact ⟨_, rfl, rfl, by rw [hq1v, hqv']; rfl⟩

section
variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

theorem wrap_ok (t : table.Table O R) (start offset : Usize)
    (hs : start.val < (so.view t.octets).length) (ho : offset.val ≤ (so.view t.octets).length) :
    ∃ s : Usize, table.Table.wrap so.r so.m sr.r sr.m t start offset = ok s ∧
      s.val = (start.val + offset.val) % (so.view t.octets).length := by
  have hmax := (so.view t.octets).property
  unfold table.Table.wrap
  rw [so.as_ref]
  simp only [bind_ok]
  obtain ⟨room, hroom, hrv⟩ := sub_ok (Slice.len (so.view t.octets)) start
    (by rw [Slice.len_val]; lomega)
  rw [Slice.len_val] at hrv
  simp only [hroom, bind_ok]
  by_cases lt : offset < room
  · simp only [lt, ↓reduceIte]
    have ltv : offset.val < room.val := by scalar_tac
    obtain ⟨s, hs', hsv⟩ := add_ok start offset (by lomega)
    refine ⟨s, hs', ?_⟩
    rw [hsv, Nat.mod_eq_of_lt (by lomega)]
  · simp only [lt, ↓reduceIte]
    have gev : room.val ≤ offset.val := by scalar_tac
    obtain ⟨s, hs', hsv⟩ := sub_ok offset room gev
    refine ⟨s, hs', ?_⟩
    rw [hsv, mod_of_lt_two _ _ (by lomega) (by lomega)]
    lomega

theorem slot_ok (t : table.Table O R) (newer : Usize)
    (ho : t.oldest.val < (sr.view t.rows).length) (hn : newer.val < (sr.view t.rows).length) :
    ∃ s : Usize, table.Table.slot so.r so.m sr.r sr.m t newer = ok s ∧
      s.val = (t.oldest.val + newer.val) % (sr.view t.rows).length := by
  have hmax := (sr.view t.rows).property
  unfold table.Table.slot
  rw [sr.as_ref]
  simp only [bind_ok]
  obtain ⟨room, hroom, hrv⟩ := sub_ok (Slice.len (sr.view t.rows)) t.oldest
    (by rw [Slice.len_val]; lomega)
  rw [Slice.len_val] at hrv
  simp only [hroom, bind_ok]
  by_cases lt : newer < room
  · simp only [lt, ↓reduceIte]
    have ltv : newer.val < room.val := by scalar_tac
    obtain ⟨s, hs', hsv⟩ := add_ok t.oldest newer (by lomega)
    refine ⟨s, hs', ?_⟩
    rw [hsv, Nat.mod_eq_of_lt (by lomega)]
  · simp only [lt, ↓reduceIte]
    have gev : room.val ≤ newer.val := by scalar_tac
    obtain ⟨s, hs', hsv⟩ := sub_ok newer room gev
    refine ⟨s, hs', ?_⟩
    rw [hsv, mod_of_lt_two _ _ (by lomega) (by lomega)]
    lomega

/-- Named result of `table.Table.tail`. -/
structure TableTailOut (t : table.Table O R) (es : List Hpack.Field) where
  base : Nat
  placed : Placed t es base
  pos : Usize
  tail_eq : table.Table.tail so.r so.m sr.r sr.m t = ok pos
  pos_val : pos.val = (base + octetsOf es) % (so.view t.octets).length

/-- The tail is the cell just past the newest entry's octets. -/
theorem tail_ok {t : table.Table O R} {es} (h : TableHolds t es)
    (hR : 0 < (so.view t.octets).length) : Nonempty (TableTailOut t es) := by
  by_cases h0 : t.count = 0#usize
  · have hes : es = [] := by
      have hc := h.count
      rw [h0] at hc
      exact List.eq_nil_of_length_eq_zero (by simpa using hc.symm)
    subst hes
    exact ⟨{
      base := 0
      placed := fun j e he => by simp at he
      pos := 0#usize
      tail_eq := by unfold table.Table.tail; simp [h0]
      pos_val := by simp [octetsOf_nil]
    }⟩
  · obtain ⟨b, hb⟩ := h.placed
    have hc := h.count
    have hpos : 0 < es.length := by scalar_tac
    have hlt := h.count_lt
    have hfits := h.fits
    have hmax := (so.view t.octets).property
    obtain ⟨c1, hc1, hc1v⟩ := sub_ok t.count 1#usize (by scalar_tac)
    obtain ⟨sl, hsl, hslv⟩ := slot_ok t c1 h.oldest_lt (by scalar_tac)
    have he0 : es[0]? = some es[0] := List.getElem?_eq_getElem hpos
    obtain ⟨row, hrow, ⟨hn, hv, hst, -⟩, hrs⟩ := hb 0 _ he0
    simp only [Nat.zero_add] at hrs
    have hidx : sl.val = (t.oldest.val + (es.length - 1 - 0)) % (sr.view t.rows).length := by
      rw [hslv, hc1v]; congr 2; scalar_tac
    have hsize := entrySize_le_of_mem (List.getElem_mem hpos)
    simp only [Hpack.entrySize] at hsize
    obtain ⟨len, hlen, hlenv⟩ := add_ok row.name row.value (by lomega)
    obtain ⟨s, hs, hsv⟩ := wrap_ok t row.start len (hst hR) (by lomega)
    have split : es = es[0] :: es.drop 1 := by
      rw [← List.drop_eq_getElem_cons hpos]; rfl
    exact ⟨{
      base := b
      placed := hb
      pos := s
      tail_eq := by
        unfold table.Table.tail
        simp only [h0, ↓reduceIte, sr.as_ref, bind_ok, hc1, hsl,
          index_row_ok (sr.view t.rows) sl row (by rw [hidx]; exact hrow), hlen, hs]
      pos_val := by
        rw [hsv, hrs, hlenv, hn, hv, Nat.mod_add_mod]
        conv_rhs => rw [split, octetsOf_cons]
        congr 1; lomega
    }⟩

/-- Named result of `table.Table.write`. -/
structure TableWriteOut (t : table.Table O R) (here : Usize) (bytes : Slice U8) where
  table' : table.Table O R
  write_eq : table.Table.write so.r so.m sr.r sr.m t here bytes = ok table'
  octets_eq : (so.view table'.octets).val = Ring.write (so.view t.octets).val here.val bytes.val
  rows_eq : table'.rows = t.rows
  oldest_eq : table'.oldest = t.oldest
  count_eq : table'.count = t.count
  size_eq : table'.size = t.size

/-- Writing octets into the ring from a cell. -/
theorem write_ok (t : table.Table O R) (here : Usize) (bytes : Slice U8)
    (hh : here.val < (so.view t.octets).length) (hb : bytes.length ≤ (so.view t.octets).length) :
    Nonempty (TableWriteOut t here bytes) := by
  have hR := (so.view t.octets).property
  obtain ⟨back, hm, hback⟩ := so.as_mut t.octets
  obtain ⟨room, hroom, hrv⟩ := sub_ok (Slice.len (so.view t.octets)) here
    (by rw [Slice.len_val]; lomega)
  rw [Slice.len_val] at hrv
  by_cases fit : Slice.len bytes ≤ room
  · have fitv : bytes.length ≤ room.val := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := add_ok here (Slice.len bytes) (by rw [Slice.len_val]; lomega)
    rw [Slice.len_val] at hi1v
    obtain ⟨⟨s, back1⟩, hs, hrest⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := here, «end» := i1 } (so.view t.octets)
        (by simp only; scalar_tac) (by simp only; scalar_tac))
    obtain ⟨hsv, hsl, hback1⟩ := hrest
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s bytes (by scalar_tac))
    exact ⟨{
      table' := { t with octets := back (back1 s1) }
      write_eq := by
        unfold table.Table.write
        rw [hm]
        simp only [bind_ok, uncurry_apply_pair, hroom, fit, ↓reduceIte, hi1,
          Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs, hs1]
      octets_eq := by
        show (so.view (back (back1 s1))).val = _
        rw [hback _ (by rw [Slice.length, Slice.length, hback1, Slice.setSlice!_val, List.length_setSlice!]),
          hback1, hs1v, write_eq_setSlice _ _ _ hh (by lomega)]
        simp
      rows_eq := rfl
      oldest_eq := rfl
      count_eq := rfl
      size_eq := rfl
    }⟩
  · have fitv : room.val < bytes.length := by scalar_tac
    obtain ⟨p1, hs, hrest⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := here }
        (so.view t.octets) (by simp only; lomega))
    have hsl := hrest.2.1
    have hback1 := hrest.2.2
    obtain ⟨s, back1⟩ := p1
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := room } bytes
        (by simp only; lomega))
    obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1 (by scalar_tac))
    obtain ⟨i1, hi1, hi1v⟩ := sub_ok (Slice.len bytes) room (by rw [Slice.len_val]; lomega)
    rw [Slice.len_val] at hi1v
    obtain ⟨p2, hs3, hrest2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i1 }
        (back1 s2) (by simp only [Slice.length, hback1]; simp; lomega))
    have hs3l := hrest2.2.1
    have hback2 := hrest2.2.2
    obtain ⟨s3, back2⟩ := p2
    obtain ⟨s4, hs4, hs4v, hs4l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := room } bytes
        (by simp only; lomega))
    obtain ⟨s5, hs5, hs5v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 s4 (by
        simp only at hs3l hs4l; scalar_tac))
    exact ⟨{
      table' := { t with octets := back (back2 s5) }
      write_eq := by
        unfold table.Table.write
        rw [hm]
        simp only [bind_ok, uncurry_apply_pair, hroom, fit, ↓reduceIte,
          Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs,
          Slice.index_SliceIndexRangeToUsizeSliceInst, hs1, hs2, hi1,
          Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs3,
          Slice.index_SliceIndexRangeFromUsizeSliceInst, hs4, hs5]
      octets_eq := by
        show (so.view (back (back2 s5))).val = _
        rw [hback _ (by simp only [Slice.length, hback2, hback1]; simp), hback2, hback1, hs5v, hs4v,
          hs2v, hs1v, write_eq_setSlice_wrap _ _ _ hh (by lomega) hb]
        simp [hrv]
      rows_eq := rfl
      oldest_eq := rfl
      count_eq := rfl
      size_eq := rfl
    }⟩

/-- Reading octets out of the ring from a cell. -/
theorem table_read_spec (t : table.Table O R) (start : Usize) («to» : Slice U8)
    (hs : start.val < (so.view t.octets).length) (hl : «to».length ≤ (so.view t.octets).length) :
    table.Table.read so.r so.m sr.r sr.m t start «to» ⦃ to' =>
      to'.val = Ring.read (so.view t.octets).val start.val «to».length ⦄ := by
  have hR := (so.view t.octets).property
  unfold table.Table.read
  rw [so.as_ref]
  simp only [bind_ok]
  obtain ⟨room, hroom, hrv⟩ := sub_ok (Slice.len (so.view t.octets)) start
    (by rw [Slice.len_val]; lomega)
  rw [Slice.len_val] at hrv
  simp only [hroom, bind_ok]
  by_cases fit : Slice.len «to» ≤ room
  · simp only [fit, ↓reduceIte]
    have fitv : «to».length ≤ room.val := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := add_ok start (Slice.len «to») (by rw [Slice.len_val]; lomega)
    rw [Slice.len_val] at hi1v
    simp only [hi1, bind_ok]
    obtain ⟨s, hs', hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := start, «end» := i1 } (so.view t.octets)
        (by simp only; scalar_tac) (by simp only; scalar_tac))
    simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hs', bind_ok]
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 «to» s (by scalar_tac))
    refine spec_of_ok s1 hs1 ?_
    rw [hs1v, hsv, read_eq_slice _ _ _ (by lomega), hi1v]
  · simp only [fit, ↓reduceIte]
    have fitv : room.val < «to».length := by scalar_tac
    obtain ⟨p1, hs', hrest1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := room } «to»
        (by simp only; lomega))
    have hsl := hrest1.2.1
    have hback := hrest1.2.2
    obtain ⟨s, back⟩ := p1
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs', bind_ok, uncurry_apply_pair]
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := start }
        (so.view t.octets) (by simp only; lomega))
    simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst, hs1, bind_ok]
    obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1 (by scalar_tac))
    simp only [hs2, bind_ok, hs2v]
    obtain ⟨p2, hs3, hrest2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := room }
        (back s1) (by simp only; have := hback s1; simp [this]; lomega))
    have hs3l := hrest2.2.1
    have hback1 := hrest2.2.2
    obtain ⟨s3, back1⟩ := p2
    simp only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3, bind_ok, uncurry_apply_pair]
    obtain ⟨i1, hi1, hi1v⟩ := sub_ok (Slice.len «to») room (by rw [Slice.len_val]; lomega)
    rw [Slice.len_val] at hi1v
    simp only [hi1, bind_ok]
    obtain ⟨s4, hs4, hs4v, hs4l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i1 }
        (so.view t.octets) (by simp only; lomega))
    simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, hs4, bind_ok]
    obtain ⟨s5, hs5, hs5v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 s4 (by
        have := hback s1; simp [this] at hs3l; scalar_tac))
    simp only [hs5, bind_ok, hs5v]
    refine (spec_ok _).mpr ?_
    rw [hback1, hback s1, hs4v, hs1v, read_eq_wrap _ _ _ hs (by lomega) hl]
    have := setSlice_two «to».val ((so.view t.octets).val.drop start.val)
      ((so.view t.octets).val.take («to».length - ((so.view t.octets).length - start.val)))
      (by simp; lomega)
    simp only [List.length_drop] at this
    simpa [hrv, hi1v] using this

/-- `Table::new`: on octets of any length and rows of the length `layout`
gives for it, an empty table; on rows of another length, none. -/
theorem table_new_spec (octets : O) (rows : R) :
    table.Table.new so.r so.m sr.r sr.m octets rows ⦃ r =>
      ((sr.view rows).length = (so.view octets).length / 32 + 1 →
        ∃ t, r = some t ∧ TableHolds t [] ∧ t.octets = octets) ∧
      ((sr.view rows).length ≠ (so.view octets).length / 32 + 1 → r = none) ⦄ := by
  unfold table.Table.new
  rw [so.as_ref, sr.as_ref]
  simp only [bind_ok]
  have hmax := (so.view octets).property
  obtain ⟨l, hl, -, hlr⟩ := layout_ok (Slice.len (so.view octets))
    (by rw [Slice.len_val]; have : (so.view octets).length / 32 ≤ (so.view octets).length :=
      Nat.div_le_self _ _; scalar_tac)
  rw [Slice.len_val] at hlr
  simp only [hl, bind_ok]
  by_cases ne : Slice.len (sr.view rows) != l.rows
  · simp only [ne]
    refine (spec_ok _).mpr ⟨fun heq => ?_, fun _ => rfl⟩
    exfalso
    simp only [bne_iff_ne, ne_eq] at ne
    apply ne
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hlr]; exact heq
  · simp only [ne]
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at ne
    have heq : (sr.view rows).length = (so.view octets).length / 32 + 1 := by
      rw [← hlr, ← ne, Slice.len_val]
    refine (spec_ok _).mpr ⟨fun _ => ⟨_, rfl, ?_, rfl⟩, fun hne => absurd heq hne⟩
    exact {
      rows_length := heq
      oldest_lt := by show (0#usize).val < (sr.view rows).length; rw [heq]; simp
      count := rfl
      size := rfl
      fits := Nat.zero_le _
      placed := ⟨0, fun j e he => by simp at he⟩
    }

theorem table_room_eq (t : table.Table O R) :
    table.Table.room so.r so.m sr.r sr.m t = ok (Slice.len (so.view t.octets)) := by
  unfold table.Table.room
  rw [so.as_ref]
  simp only [bind_ok]

theorem table_room_spec (t : table.Table O R) :
    table.Table.room so.r so.m sr.r sr.m t ⦃ n => n.val = (so.view t.octets).length ⦄ := by
  rw [table_room_eq]
  exact (spec_ok _).mpr (Slice.len_val _)

theorem table_len_eq (t : table.Table O R) :
    table.Table.len so.r so.m sr.r sr.m t = ok t.count := by
  unfold table.Table.len; rfl

theorem table_len_spec {t : table.Table O R} {es} (h : TableHolds t es) :
    table.Table.len so.r so.m sr.r sr.m t ⦃ n => n.val = es.length ⦄ := by
  rw [table_len_eq]
  exact (spec_ok _).mpr h.count

theorem row_ok {t : table.Table O R} {es : List Hpack.Field} (h : TableHolds t es) (i : Usize)
    (hi : i.val < t.count.val) : table.Table.row so.r so.m sr.r sr.m t i = ok (some (rowAt t i.val)) := by
  have hc := h.count_lt
  have hcn := h.count
  have ho := h.oldest_lt
  unfold table.Table.row
  have c : ¬ i ≥ t.count := fun c => by have := (UScalar.le_equiv _ _).mp c; omega
  simp only [c, ↓reduceIte]
  obtain ⟨a, ha, hav⟩ := sub_ok t.count 1#usize (by show 1 ≤ _; omega)
  obtain ⟨b, hb, hbv⟩ := sub_ok a i (by rw [hav]; show i.val ≤ t.count.val - 1; omega)
  obtain ⟨s, hs, hsv⟩ := slot_ok t b ho (by
    rw [hbv, hav]; simp only [Slice.length] at hc ⊢; show _ - 1 - _ < _; omega)
  have hsl : s.val < (sr.view t.rows).val.length := by
    rw [hsv]; exact Nat.mod_lt _ (by simp only [Slice.length] at hc; omega)
  have hget : (sr.view t.rows).val[s.val]? = some (rowAt t i.val) := by
    rw [List.getElem?_eq_getElem hsl]
    unfold rowAt
    rw [List.getD_eq_getElem?_getD]
    have e : (t.oldest.val + (t.count.val - 1 - i.val)) % (sr.view t.rows).val.length = s.val := by
      rw [hsv, hbv, hav]; rfl
    rw [e, List.getElem?_eq_getElem hsl]; rfl
  simp only [sr.as_ref, ha, hb, hs, bind_ok, index_row_ok (sr.view t.rows) s _ hget]

theorem table_row_spec {t : table.Table O R} {es} (h : TableHolds t es) (i : Usize) :
    table.Table.row so.r so.m sr.r sr.m t i ⦃ r => (es.length ≤ i.val ∧ r = none) ∨
      ∃ row e, r = some row ∧ es[i.val]? = some e ∧ RowHolds t row e ⦄ := by
  have hc := h.count
  unfold table.Table.row
  by_cases ge : i ≥ t.count
  · simp only [ge, ↓reduceIte]
    exact (spec_ok _).mpr (Or.inl ⟨by scalar_tac, rfl⟩)
  · simp only [ge, ↓reduceIte]
    rw [sr.as_ref]
    simp only [bind_ok]
    have hlt : i.val < es.length := by scalar_tac
    have hN := h.count_lt
    obtain ⟨b, hb⟩ := h.placed
    obtain ⟨c1, hc1, hc1v⟩ := sub_ok t.count 1#usize (by scalar_tac)
    simp only [hc1, bind_ok]
    obtain ⟨c2, hc2, hc2v⟩ := sub_ok c1 i (by scalar_tac)
    simp only [hc2, bind_ok]
    obtain ⟨sl, hsl, hslv⟩ := slot_ok t c2 h.oldest_lt (by scalar_tac)
    simp only [hsl, bind_ok]
    have he : es[i.val]? = some es[i.val] := List.getElem?_eq_getElem hlt
    obtain ⟨row, hrow, hrh, -⟩ := hb i.val _ he
    have hidx : sl.val = (t.oldest.val + (es.length - 1 - i.val)) % (sr.view t.rows).length := by
      rw [hslv, hc2v, hc1v, hc]; rfl
    rw [index_row_ok (sr.view t.rows) sl row (by rw [hidx]; exact hrow)]
    simp only [bind_ok]
    refine (spec_ok _).mpr (Or.inr ?_)
    exists row, es[i.val]

/-- Named result of `table.Table.value_start`. -/
structure TableValueStartOut (t : table.Table O R) (row : table.Row) (e : Hpack.Field) where
  start : Usize
  eq : table.Table.value_start so.r so.m sr.r sr.m t row = ok start
  in_bounds : 0 < (so.view t.octets).length → start.val < (so.view t.octets).length
  name_eq : octs (Ring.read (so.view t.octets).val row.start.val row.name.val) = e.name
  value_eq : octs (Ring.read (so.view t.octets).val start.val row.value.val) = e.value

/-- The value of an entry of the table starts where its name ends. -/
theorem table_value_start_spec {t : table.Table O R} {es row e} (h : TableHolds t es)
    (hr : RowHolds t row e) (he : e ∈ es) :
    Nonempty (TableValueStartOut t row e) := by
  obtain ⟨hn, hv, hst, hread⟩ := hr
  have hsize := entrySize_le_of_mem he
  have hfits := h.fits
  simp only [Hpack.entrySize] at hsize
  have hR : 0 < (so.view t.octets).length := by lomega
  obtain ⟨s, hs, hsv⟩ := wrap_ok t row.start row.name (hst hR) (by lomega)
  have parts := hread
  simp only [octs] at parts
  rw [Ring.read_append, List.map_append] at parts
  have hl : ((Ring.read (so.view t.octets).val row.start.val row.name.val).map
      PrefixIntRefines.oct).length = e.name.length := by simp [Ring.length_read, hn]
  obtain ⟨p1, p2⟩ := List.append_inj parts hl
  exact ⟨{
    start := s
    eq := by unfold table.Table.value_start; exact hs
    in_bounds := fun _ => by rw [hsv]; exact Nat.mod_lt _ hR
    name_eq := p1
    value_eq := by
      rw [hsv]
      show (Ring.read (so.view t.octets).val ((row.start.val + row.name.val) %
        (so.view t.octets).val.length) row.value.val).map PrefixIntRefines.oct = e.value
      rw [Ring.read_mod]
      exact p2
  }⟩

end

end HpackRefines
