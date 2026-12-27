module

public import HpackProofs.Lemmas.Integer
public import HpackProofs.Lemmas.Ring
public import HpackProofs.Lemmas.Evict
public import HpackProofs.Lemmas.Store

@[expose] public section

set_option autoImplicit false

/-! # The dynamic table's rings: pure definitions and ring lemmas

Pure definitions (`RowHolds`, `octetsOf`, `Placed`, `TableHolds`, `emptyRow`,
`rowAt`) and pure size/ring/slice lemmas for `table::Table`. Effect lemmas
live in `HpackProofs.Effect.TableBase` and `HpackProofs.Effect.TableEvict`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_hpack

namespace HpackRefines

section
variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-- `row` is the row of entry `e` in `t`: its lengths are `e`'s, its start is
a cell of the octet ring, and the cells from there hold `e`'s name and then
its value. -/
def RowHolds (t : table.Table O R) (row : table.Row) (e : Hpack.Field) : Prop :=
  row.name.val = e.name.length ∧ row.value.val = e.value.length ∧
  (0 < (so.view t.octets).length → row.start.val < (so.view t.octets).length) ∧
  octs (Ring.read (so.view t.octets).val row.start.val (row.name.val + row.value.val)) =
    e.name ++ e.value

/-- The name and value octets of the entries, without the 32 each adds to
the table size. -/
def octetsOf (es : List Hpack.Field) : Nat := (es.map fun e => e.name.length + e.value.length).sum

/-- The entries `es` sit in `t` from base `b`: the row of the `j`th newest is
`es.length - 1 - j` rows after the oldest, and its octets start at virtual
position `b` plus the octets of the entries older than it. -/
def Placed (t : table.Table O R) (es : List Hpack.Field) (b : Nat) : Prop :=
  ∀ (j : Nat) (e : Hpack.Field), es[j]? = some e →
    ∃ row, (sr.view t.rows).val[(t.oldest.val + (es.length - 1 - j)) %
        (sr.view t.rows).length]? = some row ∧
      RowHolds t row e ∧
      row.start.val = (b + octetsOf (es.drop (j + 1))) % (so.view t.octets).length

/-- The table `t` holds the entries `es`, newest first. -/
structure TableHolds (t : table.Table O R) (es : List Hpack.Field) : Prop where
  rows_length : (sr.view t.rows).length = (so.view t.octets).length / 32 + 1
  oldest_lt : t.oldest.val < (sr.view t.rows).length
  count : t.count.val = es.length
  size : t.size.val = Hpack.tableSize es
  fits : Hpack.tableSize es ≤ (so.view t.octets).length
  placed : ∃ b, Placed t es b

theorem TableHolds.count_eq {t : table.Table O R} {es} (h : TableHolds t es) :
    t.count.val = es.length := h.count
theorem TableHolds.size_eq {t : table.Table O R} {es} (h : TableHolds t es) :
    t.size.val = Hpack.tableSize es := h.size
theorem TableHolds.size_le {t : table.Table O R} {es} (h : TableHolds t es) :
    Hpack.tableSize es ≤ (so.view t.octets).length :=
  h.fits

/-- A row with nothing in it. -/
def emptyRow : table.Row := table.Row.mk 0#usize 0#usize 0#usize

/-- The row of the `j`th newest entry: `count - 1 - j` rows after the
oldest, around the row ring. -/
def rowAt (t : table.Table O R) (j : Nat) : table.Row :=
  (sr.view t.rows).val.getD ((t.oldest.val + (t.count.val - 1 - j)) % (sr.view t.rows).val.length) emptyRow

end

/-! ## Sizes -/

theorem octetsOf_nil : octetsOf [] = 0 := rfl

theorem octetsOf_cons (e : Hpack.Field) (es : List Hpack.Field) :
    octetsOf (e :: es) = e.name.length + e.value.length + octetsOf es := by
  simp [octetsOf]

theorem octetsOf_append (xs ys : List Hpack.Field) :
    octetsOf (xs ++ ys) = octetsOf xs + octetsOf ys := by
  simp [octetsOf, List.sum_append]

theorem tableSize_cons (e : Hpack.Field) (es : List Hpack.Field) :
    Hpack.tableSize (e :: es) = Hpack.entrySize e + Hpack.tableSize es := by
  simp [Hpack.tableSize]

theorem tableSize_append (xs ys : List Hpack.Field) :
    Hpack.tableSize (xs ++ ys) = Hpack.tableSize xs + Hpack.tableSize ys := by
  simp [Hpack.tableSize, List.sum_append]

/-- The table size is the entries' octets plus 32 for each. -/
theorem tableSize_eq (es : List Hpack.Field) :
    Hpack.tableSize es = octetsOf es + 32 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [tableSize_cons, octetsOf_cons, ih]
    simp only [Hpack.entrySize, List.length_cons]
    omega

/-- The octets of an entry and of all entries older than it are within the
octets of the table. -/
theorem octetsOf_drop_le {es : List Hpack.Field} {j : Nat} {e : Hpack.Field}
    (he : es[j]? = some e) :
    octetsOf (es.drop (j + 1)) + (e.name.length + e.value.length) ≤ octetsOf es := by
  have hj : j < es.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at he
    cases he
  have hget : es[j] = e := by
    rw [List.getElem?_eq_getElem hj] at he
    exact Option.some.inj he
  have split : es = es.take j ++ es.drop j := (List.take_append_drop j es).symm
  have hd : es.drop j = e :: es.drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hj, hget]
  have total : octetsOf es = octetsOf (es.take j) + octetsOf (es.drop j) := by
    conv_lhs => rw [split]
    exact octetsOf_append _ _
  rw [total, hd, octetsOf_cons]
  omega

theorem entrySize_le_of_mem {es : List Hpack.Field} {e : Hpack.Field} (he : e ∈ es) :
    Hpack.entrySize e ≤ Hpack.tableSize es := by
  induction es with
  | nil => cases he
  | cons x xs ih =>
    rw [tableSize_cons]
    rcases List.mem_cons.mp he with same | rest
    · subst same; omega
    · have := ih rest; omega

theorem tableSize_dropLast {es : List Hpack.Field} (hne : es ≠ []) :
    Hpack.tableSize es = Hpack.tableSize es.dropLast + Hpack.entrySize (es.getLast hne) := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [tableSize_append, tableSize_cons]
  simp [Hpack.tableSize]

/-- Nothing fits under a budget of zero: every entry weighs at least 32. -/
theorem evictTo_zero (es : List Hpack.Field) : Hpack.evictTo 0 es = [] := by
  have h := Hpack.evictTo_fits 0 es
  cases hk : Hpack.evictTo 0 es with
  | nil => rfl
  | cons e es' =>
    rw [hk] at h
    simp [Hpack.tableSize, Hpack.entrySize] at h

/-! ## Ring arithmetic -/

theorem mod_of_lt_two (x R : Nat) (h1 : R ≤ x) (h2 : x < 2 * R) : x % R = x - R := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- Distinct offsets below the ring size reach distinct cells. -/
theorem mod_ne_of_lt (N a x y : Nat) (hy : y < N) (hxy : x < y) :
    (a + x) % N ≠ (a + y) % N := by
  intro same
  have hN : 0 < N := by omega
  have := Ring.cell_offset N a x y hN (Nat.le_of_lt hxy) (by omega)
  rw [same, Nat.add_sub_cancel_left, Nat.mod_self] at this
  omega

/-- The cell `p` positions after `b` is at least `R - (T - p)` cells after
the cell `T` positions after `b`, when `p < T ≤ p + R`. -/
theorem offset_behind (R b p T : Nat) (hR : 0 < R) (hp : p < T) (hT : T ≤ p + R) :
    ((b + p) % R + R - (b + T) % R) % R = p + R - T := by
  have := Ring.cell_offset R b T (p + R) hR (by omega) (by omega)
  rwa [show b + (p + R) = b + p + R by omega, Nat.add_mod_right] at this

/-- Writing the ring without wrapping is a slice write. -/
theorem write_eq_setSlice {α : Type} [Inhabited α] (buf bs : List α) (here : Nat)
    (hh : here < buf.length) (hb : bs.length ≤ buf.length - here) :
    Ring.write buf here bs = buf.setSlice! here bs := by
  apply List.ext_getElem?
  intro c
  by_cases hc : c < buf.length
  · have hc' : c < (buf.setSlice! here bs).length := by simp [hc]
    rw [List.getElem?_eq_getElem hc', List.getElem?_eq_getElem (by simp [Ring.length_write, hc])]
    congr 1
    have hw := Ring.getD_write buf here bs c hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (show c < (Ring.write buf here bs).length by simp [Ring.length_write, hc]),
      Option.getD_some] at hw
    rw [hw]
    by_cases lo : here ≤ c
    · have hi : (c + buf.length - here) % buf.length = c - here := by
        rw [mod_of_lt_two _ _ (by omega) (by omega)]; omega
      simp only [hi]
      by_cases mid : c - here < bs.length
      · have := List.setSlice!_getElem?_middle buf bs here c ⟨lo, mid, hc⟩
        rw [List.getElem?_eq_getElem hc', List.getElem?_eq_getElem mid] at this
        rw [Option.some.inj this]
        simp [mid]
      · have := List.setSlice!_getElem?_suffix buf bs here c (by omega)
        rw [List.getElem?_eq_getElem hc', List.getElem?_eq_getElem hc] at this
        rw [Option.some.inj this]
        simp [mid, List.getElem?_eq_getElem hc]
    · have hi : (c + buf.length - here) % buf.length = c + buf.length - here :=
        Nat.mod_eq_of_lt (by omega)
      simp only [hi, show ¬ c + buf.length - here < bs.length by omega, ↓reduceIte]
      have := List.setSlice!_getElem?_prefix buf bs here c (by omega)
      rw [List.getElem?_eq_getElem hc', List.getElem?_eq_getElem hc] at this
      rw [Option.some.inj this]
      simp [List.getElem?_eq_getElem hc]
  · rw [List.getElem?_eq_none (by simp [Ring.length_write]; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- Writing the ring with a wrap is a slice write to the end, then one from
the first cell. -/
theorem write_eq_setSlice_wrap {α : Type} [Inhabited α] (buf bs : List α) (here : Nat)
    (hh : here < buf.length) (hb1 : buf.length - here < bs.length) (hb2 : bs.length ≤ buf.length) :
    Ring.write buf here bs =
      (buf.setSlice! here (bs.take (buf.length - here))).setSlice! 0 (bs.drop (buf.length - here)) := by
  apply List.ext_getElem?
  intro c
  by_cases hc : c < buf.length
  · have hlen1 : (buf.setSlice! here (bs.take (buf.length - here))).length = buf.length := by simp
    have hc' : c < ((buf.setSlice! here (bs.take (buf.length - here))).setSlice! 0
        (bs.drop (buf.length - here))).length := by simp [hc]
    rw [List.getElem?_eq_getElem hc', List.getElem?_eq_getElem (by simp [Ring.length_write, hc])]
    congr 1
    have hw := Ring.getD_write buf here bs c hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (show c < (Ring.write buf here bs).length by simp [Ring.length_write, hc]),
      Option.getD_some] at hw
    rw [hw]
    by_cases lo : here ≤ c
    · have hi : (c + buf.length - here) % buf.length = c - here := by
        rw [mod_of_lt_two _ _ (by omega) (by omega)]; omega
      simp only [hi, show c - here < bs.length by omega, ↓reduceIte]
      have outer := List.setSlice!_getElem?_suffix (buf.setSlice! here (bs.take (buf.length - here)))
        (bs.drop (buf.length - here)) 0 c (by simp; omega)
      have inner := List.setSlice!_getElem?_middle buf (bs.take (buf.length - here)) here c
        ⟨lo, by simp; omega, hc⟩
      rw [inner, List.getElem?_eq_getElem hc', List.getElem?_take] at outer
      simp only [show c - here < buf.length - here by omega, ↓reduceIte,
        List.getElem?_eq_getElem (show c - here < bs.length by omega)] at outer
      rw [Option.some.inj outer]
      simp [List.getElem?_eq_getElem (show c - here < bs.length by omega)]
    · have hi : (c + buf.length - here) % buf.length = c + buf.length - here :=
        Nat.mod_eq_of_lt (by omega)
      simp only [hi]
      by_cases head : c < bs.length - (buf.length - here)
      · simp only [show c + buf.length - here < bs.length by omega, ↓reduceIte]
        have outer := List.setSlice!_getElem?_middle (buf.setSlice! here (bs.take (buf.length - here)))
          (bs.drop (buf.length - here)) 0 c ⟨Nat.zero_le _, by simp; omega, by rw [hlen1]; exact hc⟩
        rw [Nat.sub_zero, List.getElem?_drop, List.getElem?_eq_getElem hc',
          List.getElem?_eq_getElem (show buf.length - here + c < bs.length by omega)] at outer
        rw [Option.some.inj outer]
        have same : buf.length - here + c = c + buf.length - here := by omega
        simp only [same,
          List.getElem?_eq_getElem (show c + buf.length - here < bs.length by omega), Option.getD_some]
      · simp only [show ¬ c + buf.length - here < bs.length by omega, ↓reduceIte]
        have outer := List.setSlice!_getElem?_suffix (buf.setSlice! here (bs.take (buf.length - here)))
          (bs.drop (buf.length - here)) 0 c (by simp; omega)
        have inner := List.setSlice!_getElem?_prefix buf (bs.take (buf.length - here)) here c
          (by omega)
        rw [inner, List.getElem?_eq_getElem hc', List.getElem?_eq_getElem hc] at outer
        rw [Option.some.inj outer]
        simp [List.getElem?_eq_getElem hc]
  · rw [List.getElem?_eq_none (by simp [Ring.length_write]; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- Reading the ring without wrapping is a slice. -/
theorem read_eq_slice {α : Type} [Inhabited α] (buf : List α) (start len : Nat)
    (hl : start + len ≤ buf.length) :
    Ring.read buf start len = buf.slice start (start + len) := by
  apply List.ext_getElem
  · simp [Ring.length_read, List.slice_length]; omega
  · intro i h1 h2
    simp only [Ring.length_read] at h1
    have hs := List.getElem?_slice start (start + len) i buf ⟨hl, by omega⟩
    rw [List.getElem?_eq_getElem h2, List.getElem?_eq_getElem (by omega)] at hs
    rw [Option.some.inj hs]
    simp [Ring.read, Nat.mod_eq_of_lt (show start + i < buf.length by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show start + i < buf.length by omega)]

/-- Reading the ring with a wrap is the cells to the end, then the cells
from the first. -/
theorem read_eq_wrap {α : Type} [Inhabited α] (buf : List α) (start len : Nat)
    (hs : start < buf.length) (hl1 : buf.length - start < len) (hl2 : len ≤ buf.length) :
    Ring.read buf start len = buf.drop start ++ buf.take (len - (buf.length - start)) := by
  apply List.ext_getElem
  · simp [Ring.length_read]; omega
  · intro i h1 h2
    simp only [Ring.length_read] at h1
    simp only [Ring.read, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    by_cases lo : start + i < buf.length
    · rw [List.getElem_append_left (by simp; omega)]
      simp [Nat.mod_eq_of_lt lo, List.getElem?_eq_getElem lo]
    · rw [List.getElem_append_right (by simp; omega)]
      rw [mod_of_lt_two _ _ (by omega) (by omega)]
      simp [List.getElem?_eq_getElem (show start + i - buf.length < buf.length by omega)]
      congr 1
      omega

/-- Two slice writes from the front that cover the list are the list of the
two parts. -/
theorem setSlice_two {α : Type} (l a b : List α) (h : a.length + b.length = l.length) :
    (l.setSlice! 0 a).setSlice! a.length b = a ++ b := by
  apply List.ext_getElem?
  intro c
  by_cases hc : c < a.length
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ hc,
      List.setSlice!_getElem?_middle _ _ _ _ ⟨Nat.zero_le _, by simpa using hc, by omega⟩,
      List.getElem?_append_left hc, Nat.sub_zero]
  · by_cases hc2 : c < l.length
    · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩,
        List.getElem?_append_right (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

macro "lomega" : tactic =>
  `(tactic| ((try simp only [alloc.vec.Vec.length, Aeneas.Std.Slice.length] at *) <;> omega))

theorem spec_of_ok {α : Type} {m : Result α} {P : α → Prop} (x : α) (hm : m = ok x) (hp : P x) :
    m ⦃ P ⦄ := by
  rw [hm]; exact (spec_ok x).mpr hp

theorem add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (Usize.add_spec h)

theorem sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z : Usize, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, -⟩ := ok_of_spec (Usize.sub_spec h)
  exact ⟨z, hz, hv⟩

section
variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

theorem TableHolds.count_lt {t : table.Table O R} {es} (h : TableHolds t es) :
    es.length < (sr.view t.rows).length := by
  have := tableSize_eq es
  have := h.fits
  rw [h.rows_length]
  have : es.length ≤ (so.view t.octets).length / 32 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by lomega)
  lomega

end

theorem index_row_ok (v : Slice table.Row) (i : Usize) (row : table.Row)
    (h : v.val[i.val]? = some row) :
    Slice.index_usize v i = ok row := by
  have hi : i.val < v.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by lomega)] at h
    cases h
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec v i hi)
  rw [hx, hxv]
  rw [List.getElem?_eq_getElem hi] at h
  rw [Option.some.inj h]

section
variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-- The table after the new entry's octets are written at the tail and its
row is placed after the newest: it holds the new entry, then the old ones. -/
theorem holds_after_insert {t1 : table.Table O R} {es1 : List Hpack.Field} {b : Nat}
    (e : Hpack.Field)
    (h1 : TableHolds t1 es1) (hb : Placed t1 es1 b) (hR : 0 < (so.view t1.octets).length)
    (hfit : Hpack.tableSize es1 + Hpack.entrySize e ≤ (so.view t1.octets).length)
    (here : Usize) (hhere : here.val = (b + octetsOf es1) % (so.view t1.octets).length)
    (bytes : List U8) (hbytes : octs bytes = e.name ++ e.value)
    (octets' : O) (ho' : (so.view octets').val = Ring.write (so.view t1.octets).val here.val bytes)
    (sl : Usize) (hsl : sl.val = (t1.oldest.val + t1.count.val) % (sr.view t1.rows).length)
    (n v : Usize) (hn : n.val = e.name.length) (hv : v.val = e.value.length)
    (rows' : R)
    (hr' : (sr.view rows').val = (sr.view t1.rows).val.set sl.val (table.Row.mk here n v))
    (count' size' : Usize) (hc : count'.val = t1.count.val + 1)
    (hs : size'.val = t1.size.val + Hpack.entrySize e) :
    TableHolds (table.Table.mk octets' rows' t1.oldest count' size') (e :: es1) := by
  have hR' : (so.view octets').val.length = (so.view t1.octets).val.length := by
    rw [ho', Ring.length_write]
  have hblen : bytes.length = e.name.length + e.value.length := by
    have := congrArg List.length hbytes
    simp only [octs, List.length_map, List.length_append] at this
    exact this
  have hT := tableSize_eq es1
  have hc1 := h1.count
  have hN := h1.rows_length
  simp only [Hpack.entrySize] at hfit hs
  have hcount : es1.length + 1 < (sr.view t1.rows).length := by
    have : es1.length + 1 ≤ (so.view t1.octets).length / 32 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by lomega)
    lomega
  have hsl_lt : sl.val < (sr.view t1.rows).length := by
    rw [hsl]; exact Nat.mod_lt _ (by lomega)
  have hhere_lt : here.val < (so.view t1.octets).length := by
    rw [hhere]; exact Nat.mod_lt _ hR
  have hsetlen : (sr.view rows').val.length = (sr.view t1.rows).val.length := by
    rw [hr']; simp
  refine {
    rows_length := by show (sr.view rows').val.length = (so.view octets').val.length / 32 + 1
                      rw [hsetlen, hR']; exact hN
    oldest_lt := by show t1.oldest.val < (sr.view rows').val.length; rw [hsetlen]; exact h1.oldest_lt
    count := by show count'.val = (e :: es1).length; simp [hc, hc1]
    size := by show size'.val = Hpack.tableSize (e :: es1)
               rw [hs, h1.size, tableSize_cons, Hpack.entrySize]; lomega
    fits := by show Hpack.tableSize (e :: es1) ≤ (so.view octets').val.length
               rw [tableSize_cons, Hpack.entrySize, hR']; lomega
    placed := ⟨b, ?_⟩
  }
  intro j e' he'
  cases j with
  | zero =>
    have same : e' = e := by simpa using he'.symm
    subst same
    refine ⟨table.Row.mk here n v, ?_, ⟨hn, hv, ?_, ?_⟩, ?_⟩
    · show (sr.view rows').val[(t1.oldest.val + ((e' :: es1).length - 1 - 0)) %
        (sr.view rows').val.length]? = some _
      rw [hsetlen, hr']
      have hidx : (t1.oldest.val + ((e' :: es1).length - 1 - 0)) %
          (sr.view t1.rows).val.length = sl.val := by
        rw [hsl, hc1]; simp
      rw [hidx, List.getElem?_set_self hsl_lt]
    · intro _
      show here.val < (so.view octets').val.length
      rw [hR']; exact hhere_lt
    · show octs (Ring.read (so.view octets').val here.val (n.val + v.val)) = e'.name ++ e'.value
      rw [ho', hn, hv, ← hblen, Ring.read_write_self _ _ _ hhere_lt (by lomega)]
      exact hbytes
    · show here.val = (b + octetsOf ((e' :: es1).drop (0 + 1))) % (so.view octets').val.length
      rw [hR']; simpa using hhere
  | succ j =>
    have he1 : es1[j]? = some e' := by simpa using he'
    have hj : j < es1.length := by
      by_contra hn'
      rw [List.getElem?_eq_none (by lomega)] at he1
      cases he1
    obtain ⟨r, hr, ⟨rn, rv, rst, rread⟩, rs⟩ := hb j e' he1
    have hO := octetsOf_drop_le he1
    have hne : sl.val ≠ (t1.oldest.val + (es1.length - 1 - j)) % (sr.view t1.rows).length := by
      rw [hsl, hc1]
      exact (mod_ne_of_lt _ _ _ _ (by lomega) (by lomega)).symm
    have clear : ∀ i < r.name.val + r.value.val, bytes.length ≤
        ((r.start.val + i) % (so.view t1.octets).val.length + (so.view t1.octets).val.length -
          here.val) % (so.view t1.octets).val.length := by
      intro i hi
      rw [rs, Nat.mod_add_mod, hhere, Nat.add_assoc,
        offset_behind _ b (octetsOf (es1.drop (j + 1)) + i) (octetsOf es1) hR (by lomega)
          (by lomega)]
      lomega
    refine ⟨r, ?_, ⟨rn, rv, ?_, ?_⟩, ?_⟩
    · show (sr.view rows').val[(t1.oldest.val + ((e :: es1).length - 1 - (j + 1))) %
        (sr.view rows').val.length]? = some r
      rw [hsetlen, hr']
      have hidx : t1.oldest.val + ((e :: es1).length - 1 - (j + 1)) =
          t1.oldest.val + (es1.length - 1 - j) := by simp; lomega
      rw [hidx, List.getElem?_set_ne hne]
      exact hr
    · intro _
      show r.start.val < (so.view octets').val.length
      rw [hR']; exact rst hR
    · show octs (Ring.read (so.view octets').val r.start.val (r.name.val + r.value.val)) =
        e'.name ++ e'.value
      rw [ho', Ring.read_write_other _ _ _ _ _ clear]
      exact rread
    · show r.start.val = (b + octetsOf ((e :: es1).drop (j + 1 + 1))) %
        (so.view octets').val.length
      rw [hR', rs]; simp

end

end HpackRefines
