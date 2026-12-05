module

public import HpackProofs.Lemmas.Integer
public import HpackProofs.Lemmas.Ring
public import HpackProofs.Lemmas.Evict
public import HpackProofs.Lemmas.Store

@[expose] public section

set_option autoImplicit false

/-! # The dynamic table's rings

`table::Table` keeps the entries' octets in a ring of `R` cells and each
entry's place and lengths in a ring of rows, both in memory the caller
provides: `so` is the octets' store and `sr` the rows'. `TableHolds t es`: the table
`t` holds the entries `es`, newest first, as `Hpack.insertEntry` and
`Hpack.evictTo` (RFC 7541 sections 4.3 and 4.4) keep them.

The layout is the virtual-position view of `Ring`: there is a base `b` such
that the octets of the entries, oldest first, sit at consecutive virtual
positions from `b`, and virtual position `x` is cell `x % R`. The row of the
`j`th newest entry is `count - 1 - j` rows after the oldest. -/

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


/-! ## Steps of the translated functions -/

theorem overhead : hpack.ENTRY_OVERHEAD = 32#usize := by
  unfold hpack.ENTRY_OVERHEAD; rfl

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

/-- The tail is the cell just past the newest entry's octets. -/
theorem tail_ok {t : table.Table O R} {es} (h : TableHolds t es)
    (hR : 0 < (so.view t.octets).length) :
    ∃ b, Placed t es b ∧ ∃ s : Usize, table.Table.tail so.r so.m sr.r sr.m t = ok s ∧
      s.val = (b + octetsOf es) % (so.view t.octets).length := by
  unfold table.Table.tail
  by_cases h0 : t.count = 0#usize
  · have hes : es = [] := by
      have hc := h.count
      rw [h0] at hc
      exact List.eq_nil_of_length_eq_zero (by simpa using hc.symm)
    subst hes
    refine ⟨0, fun j e he => by simp at he, 0#usize, by simp [h0], ?_⟩
    simp [octetsOf_nil]
  · simp only [h0, ↓reduceIte]
    rw [sr.as_ref]
    simp only [bind_ok]
    obtain ⟨b, hb⟩ := h.placed
    have hc := h.count
    have hpos : 0 < es.length := by scalar_tac
    have hlt := h.count_lt
    have hfits := h.fits
    have hmax := (so.view t.octets).property
    refine ⟨b, hb, ?_⟩
    obtain ⟨c1, hc1, hc1v⟩ := sub_ok t.count 1#usize (by scalar_tac)
    simp only [hc1, bind_ok]
    obtain ⟨sl, hsl, hslv⟩ := slot_ok t c1 h.oldest_lt (by scalar_tac)
    simp only [hsl, bind_ok]
    have he0 : es[0]? = some es[0] := List.getElem?_eq_getElem hpos
    obtain ⟨row, hrow, ⟨hn, hv, hst, -⟩, hrs⟩ := hb 0 _ he0
    simp only [Nat.zero_add] at hrs
    have hidx : sl.val = (t.oldest.val + (es.length - 1 - 0)) % (sr.view t.rows).length := by
      rw [hslv, hc1v]; congr 2; scalar_tac
    rw [index_row_ok (sr.view t.rows) sl row (by rw [hidx]; exact hrow)]
    simp only [bind_ok]
    have hsize := entrySize_le_of_mem (List.getElem_mem hpos)
    simp only [Hpack.entrySize] at hsize
    obtain ⟨len, hlen, hlenv⟩ := add_ok row.name row.value (by lomega)
    simp only [hlen, bind_ok]
    obtain ⟨s, hs, hsv⟩ := wrap_ok t row.start len (hst hR) (by lomega)
    refine ⟨s, hs, ?_⟩
    have split : es = es[0] :: es.drop 1 := by
      rw [← List.drop_eq_getElem_cons hpos]; rfl
    rw [hsv, hrs, hlenv, hn, hv, Nat.mod_add_mod]
    conv_rhs => rw [split, octetsOf_cons]
    congr 1
    lomega

/-- Dropping the oldest entry. -/
theorem evict_oldest_ok {t : table.Table O R} {es} (h : TableHolds t es) (hne : es ≠ []) :
    ∃ t', table.Table.evict_oldest so.r so.m sr.r sr.m t = ok t' ∧
      TableHolds t' es.dropLast ∧ t'.octets = t.octets ∧ t'.rows = t.rows := by
  obtain ⟨b, hb⟩ := h.placed
  have hlen : 0 < es.length := List.length_pos_of_ne_nil hne
  have hc := h.count
  have hR := (so.view t.octets).property
  have hN := (sr.view t.rows).property
  have ho := h.oldest_lt
  have hsz := h.size
  have hfits := h.fits
  have hlast : es[es.length - 1]? = some (es.getLast hne) := by
    rw [List.getLast_eq_getElem]; exact List.getElem?_eq_getElem _
  obtain ⟨row, hrow, ⟨hn, hv, -, -⟩, -⟩ := hb _ _ hlast
  rw [show es.length - 1 - (es.length - 1) = 0 by lomega, Nat.add_zero, Nat.mod_eq_of_lt ho]
    at hrow
  have hsize := tableSize_dropLast hne
  have hle : Hpack.tableSize es.dropLast ≤ Hpack.tableSize es := by lomega
  have esz : Hpack.entrySize (es.getLast hne) = row.name.val + row.value.val + 32 := by
    simp [Hpack.entrySize, hn, hv]
  unfold table.Table.evict_oldest
  have h0 : ¬ t.count = 0#usize := by scalar_tac
  simp only [h0, ↓reduceIte]
  rw [sr.as_ref]
  simp only [bind_ok]
  rw [index_row_ok (sr.view t.rows) t.oldest row hrow]
  simp only [bind_ok]
  rw [overhead]
  obtain ⟨i, hi, hiv⟩ := add_ok row.name row.value (by lomega)
  simp only [hi, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := add_ok i 32#usize (by scalar_tac)
  simp only [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := sub_ok t.size i1 (by scalar_tac)
  simp only [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := add_ok t.oldest 1#usize (by scalar_tac)
  simp only [hi3, bind_ok]
  have next : ∃ i5 : Usize,
      (if i3 = Slice.len (sr.view t.rows) then ok 0#usize else ok i3) = ok i5 ∧
      i5.val = (t.oldest.val + 1) % (sr.view t.rows).length := by
    by_cases eq : i3 = Slice.len (sr.view t.rows)
    · simp only [eq, ↓reduceIte]
      refine ⟨0#usize, rfl, ?_⟩
      have : i3.val = (sr.view t.rows).length := by rw [eq, Slice.len_val]
      rw [show t.oldest.val + 1 = (sr.view t.rows).length by scalar_tac, Nat.mod_self]
      rfl
    · simp only [eq, ↓reduceIte]
      refine ⟨i3, rfl, ?_⟩
      have : i3.val ≠ (sr.view t.rows).length := by
        intro same; apply eq; apply UScalar.eq_of_val_eq; rw [Slice.len_val]; exact same
      rw [Nat.mod_eq_of_lt (by scalar_tac)]
      scalar_tac
  obtain ⟨i5, hi5, hi5v⟩ := next
  simp only [hi5, bind_ok]
  obtain ⟨i6, hi6, hi6v⟩ := sub_ok t.count 1#usize (by scalar_tac)
  simp only [hi6, bind_ok]
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  have hdl : es.dropLast.length = es.length - 1 := List.length_dropLast
  refine ⟨h.rows_length, ?_, ?_, ?_, ?_, ?_⟩
  · show i5.val < (sr.view t.rows).length
    rw [hi5v]; exact Nat.mod_lt _ (by lomega)
  · show i6.val = es.dropLast.length
    rw [hi6v, hdl]; scalar_tac
  · show i2.val = Hpack.tableSize es.dropLast
    rw [hi2v, hi1v, hiv]; scalar_tac
  · show Hpack.tableSize es.dropLast ≤ (so.view t.octets).length
    lomega
  · refine ⟨b + (row.name.val + row.value.val), ?_⟩
    intro j e he
    have hj : j < es.length - 1 := by
      by_contra hn'
      rw [List.getElem?_eq_none (by lomega)] at he
      cases he
    have hes : es[j]? = some e := by
      rw [List.dropLast_eq_take, List.getElem?_take] at he
      simpa [hj] using he
    obtain ⟨r, hr, hrh, hrs⟩ := hb j e hes
    refine ⟨r, ?_, hrh, ?_⟩
    · show (sr.view t.rows).val[(i5.val + (es.dropLast.length - 1 - j)) %
        (sr.view t.rows).length]? = some r
      rw [hi5v, Nat.mod_add_mod, hdl]
      rw [show t.oldest.val + 1 + (es.length - 1 - 1 - j) = t.oldest.val + (es.length - 1 - j) by
        lomega]
      exact hr
    · show r.start.val = (b + (row.name.val + row.value.val) +
        octetsOf (es.dropLast.drop (j + 1))) % (so.view t.octets).length
      rw [hrs]
      have split : es = es.dropLast ++ [es.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hd : es.drop (j + 1) = es.dropLast.drop (j + 1) ++ [es.getLast hne] := by
        conv_lhs => rw [split]
        exact List.drop_append_of_le_length (by lomega)
      rw [hd, octetsOf_append, octetsOf_cons, octetsOf_nil, ← hn, ← hv]
      congr 1
      lomega

/-- The eviction loop: it drops the oldest entry while the size is over
`max`, by induction on the number of entries. -/
theorem evict_to_loop_ok (max : Usize) : ∀ (n : Nat) (t : table.Table O R) (es : List Hpack.Field),
    es.length = n → TableHolds t es →
    ∃ t' : table.Table O R,
      table.Table.evict_to_loop so.r so.m sr.r sr.m t max =
        ok (t'.octets, t'.rows, t'.oldest, t'.count, t'.size) ∧
      TableHolds t' (Hpack.evictTo max.val es) ∧ t'.octets = t.octets ∧
      t'.rows = t.rows := by
  intro n
  induction n with
  | zero =>
    intro t es hn h
    have hes : es = [] := List.eq_nil_of_length_eq_zero hn
    subst hes
    have hs := h.size
    have hz : ¬ t.size > max := by
      have : t.size.val = 0 := hs
      scalar_tac
    rw [table.Table.evict_to_loop]
    simp only [hz, ↓reduceIte]
    exact ⟨t, rfl, h, rfl, rfl⟩
  | succ k ih =>
    intro t es hn h
    have hs := h.size
    rw [table.Table.evict_to_loop]
    by_cases over : t.size > max
    · simp only [over, ↓reduceIte]
      have hne : es ≠ [] := by intro e; subst e; simp at hn
      obtain ⟨t1, h1, ht1, ho1, hr1⟩ := evict_oldest_ok h hne
      simp only [h1, bind_ok]
      obtain ⟨t', h', ht', ho', hr'⟩ := ih t1 es.dropLast (by simp [hn]) ht1
      refine ⟨t', h', ?_, ho'.trans ho1, hr'.trans hr1⟩
      have overv : max.val < Hpack.tableSize es := by
        have : t.size.val = Hpack.tableSize es := hs
        scalar_tac
      rwa [evictTo_dropLast overv]
    · simp only [over, ↓reduceIte]
      refine ⟨t, rfl, ?_, rfl, rfl⟩
      have fits : Hpack.tableSize es ≤ max.val := by
        have : t.size.val = Hpack.tableSize es := hs
        scalar_tac
      rw [evictTo_of_fits fits]
      exact h

theorem evict_to_ok {t : table.Table O R} {es} (h : TableHolds t es) (max : Usize) :
    ∃ t', table.Table.evict_to so.r so.m sr.r sr.m t max = ok t' ∧
      TableHolds t' (Hpack.evictTo max.val es) ∧ t'.octets = t.octets ∧
      t'.rows = t.rows := by
  obtain ⟨t', hl, ht', ho', hr'⟩ := evict_to_loop_ok max es.length t es rfl h
  refine ⟨t', ?_, ht', ho', hr'⟩
  rw [table.Table.evict_to, hl]
  simp only [bind_ok]
  rfl

/-- Writing octets into the ring from a cell. -/
theorem write_ok (t : table.Table O R) (here : Usize) (bytes : Slice U8)
    (hh : here.val < (so.view t.octets).length) (hb : bytes.length ≤ (so.view t.octets).length) :
    ∃ t', table.Table.write so.r so.m sr.r sr.m t here bytes = ok t' ∧
      (so.view t'.octets).val = Ring.write (so.view t.octets).val here.val bytes.val ∧
      t'.rows = t.rows ∧ t'.oldest = t.oldest ∧ t'.count = t.count ∧ t'.size = t.size := by
  have hR := (so.view t.octets).property
  unfold table.Table.write
  obtain ⟨back, hm, hback⟩ := so.as_mut t.octets
  rw [hm]
  simp only [bind_ok, uncurry_apply_pair]
  obtain ⟨room, hroom, hrv⟩ := sub_ok (Slice.len (so.view t.octets)) here
    (by rw [Slice.len_val]; lomega)
  rw [Slice.len_val] at hrv
  simp only [hroom, bind_ok]
  by_cases fit : Slice.len bytes ≤ room
  · simp only [fit, ↓reduceIte]
    have fitv : bytes.length ≤ room.val := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := add_ok here (Slice.len bytes) (by rw [Slice.len_val]; lomega)
    rw [Slice.len_val] at hi1v
    simp only [hi1, bind_ok]
    obtain ⟨⟨s, back1⟩, hs, hsv, hsl, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := here, «end» := i1 } (so.view t.octets)
        (by simp only; scalar_tac) (by simp only; scalar_tac))
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs, bind_ok, uncurry_apply_pair]
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s bytes (by scalar_tac))
    simp only [hs1, bind_ok]
    refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl⟩
    show (so.view (back (back1 s1))).val = _
    rw [hback _ (by simp only [Slice.length, hback1]; simp), hback1, hs1v,
      write_eq_setSlice _ _ _ hh (by lomega)]
    simp
  · simp only [fit, ↓reduceIte]
    have fitv : room.val < bytes.length := by scalar_tac
    obtain ⟨⟨s, back1⟩, hs, hsv, hsl, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := here }
        (so.view t.octets) (by simp only; lomega))
    simp only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs, bind_ok, uncurry_apply_pair]
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := room } bytes
        (by simp only; lomega))
    simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, hs1, bind_ok]
    obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1 (by scalar_tac))
    simp only [hs2, bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := sub_ok (Slice.len bytes) room (by rw [Slice.len_val]; lomega)
    rw [Slice.len_val] at hi1v
    simp only [hi1, bind_ok]
    obtain ⟨⟨s3, back2⟩, hs3, hs3v, hs3l, hback2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i1 }
        (back1 s2) (by simp only [Slice.length, hback1]; simp; lomega))
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs3, bind_ok, uncurry_apply_pair]
    obtain ⟨s4, hs4, hs4v, hs4l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := room } bytes
        (by simp only; lomega))
    simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst, hs4, bind_ok]
    obtain ⟨s5, hs5, hs5v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 s4 (by
        simp only at hs3l hs4l; scalar_tac))
    simp only [hs5, bind_ok]
    refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl⟩
    show (so.view (back (back2 s5))).val = _
    rw [hback _ (by simp only [Slice.length, hback2, hback1]; simp), hback2, hback1, hs5v, hs4v,
      hs2v, hs1v,
      write_eq_setSlice_wrap _ _ _ hh (by lomega) hb]
    simp [hrv]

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
    obtain ⟨⟨s, back⟩, hs', hsv, hsl, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := room } «to»
        (by simp only; lomega))
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs', bind_ok, uncurry_apply_pair]
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := start }
        (so.view t.octets) (by simp only; lomega))
    simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst, hs1, bind_ok]
    obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1 (by scalar_tac))
    simp only [hs2, bind_ok, hs2v]
    obtain ⟨⟨s3, back1⟩, hs3, hs3v, hs3l, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := room }
        (back s1) (by simp only; have := hback s1; simp [this]; lomega))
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
  refine ⟨?_, ?_, ?_, ?_, ?_, b, ?_⟩
  · show (sr.view rows').val.length = (so.view octets').val.length / 32 + 1
    rw [hsetlen, hR']; exact hN
  · show t1.oldest.val < (sr.view rows').val.length
    rw [hsetlen]; exact h1.oldest_lt
  · show count'.val = (e :: es1).length
    simp [hc, hc1]
  · show size'.val = Hpack.tableSize (e :: es1)
    rw [hs, h1.size, tableSize_cons, Hpack.entrySize]; lomega
  · show Hpack.tableSize (e :: es1) ≤ (so.view octets').val.length
    rw [tableSize_cons, Hpack.entrySize, hR']; lomega
  · intro j e' he'
    cases j with
    | zero =>
      have same : e' = e := by simpa using he'.symm
      subst same
      refine ⟨(table.Row.mk here n v), ?_, ⟨hn, hv, ?_, ?_⟩, ?_⟩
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

/-! ## The table's functions -/

theorem layout_ok (room : Usize) (h : room.val / 32 + 1 ≤ Usize.max) :
    ∃ l, table.layout room = ok l ∧ l.octets = room ∧ l.rows.val = room.val / 32 + 1 := by
  unfold table.layout
  rw [overhead]
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec room (y := 32#usize) (by decide)
  simp only [hq, bind_ok]
  have hqv' : q.val = room.val / 32 := by rw [hqv]; rfl
  obtain ⟨q1, hq1, hq1v⟩ := add_ok q 1#usize (by scalar_tac)
  simp only [hq1, bind_ok]
  exact ⟨_, rfl, rfl, by rw [hq1v, hqv']; rfl⟩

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
    refine ⟨heq, ?_, rfl, rfl, Nat.zero_le _, ⟨0, fun j e he => by simp at he⟩⟩
    show (0#usize).val < (sr.view rows).length
    rw [heq]; simp

theorem table_room_spec (t : table.Table O R) :
    table.Table.room so.r so.m sr.r sr.m t ⦃ n => n.val = (so.view t.octets).length ⦄ := by
  unfold table.Table.room
  rw [so.as_ref]
  simp only [bind_ok]
  exact (spec_ok _).mpr (Slice.len_val _)

theorem table_len_spec {t : table.Table O R} {es} (h : TableHolds t es) :
    table.Table.len so.r so.m sr.r sr.m t ⦃ n => n.val = es.length ⦄ := by
  unfold table.Table.len
  exact (spec_ok _).mpr h.count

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
    exact (spec_ok _).mpr (Or.inr ⟨row, _, rfl, he, hrh⟩)

/-- The value of an entry of the table starts where its name ends. The row
must be the row of an entry of the table (`he`): see the report for a row
that meets `RowHolds` alone and makes `wrap` leave the ring. -/
theorem table_value_start_spec {t : table.Table O R} {es row e} (h : TableHolds t es)
    (hr : RowHolds t row e) (he : e ∈ es) :
    table.Table.value_start so.r so.m sr.r sr.m t row ⦃ s =>
      (0 < (so.view t.octets).length → s.val < (so.view t.octets).length) ∧
      octs (Ring.read (so.view t.octets).val row.start.val row.name.val) = e.name ∧
      octs (Ring.read (so.view t.octets).val s.val row.value.val) = e.value ⦄ := by
  obtain ⟨hn, hv, hst, hread⟩ := hr
  have hsize := entrySize_le_of_mem he
  have hfits := h.fits
  simp only [Hpack.entrySize] at hsize
  have hR : 0 < (so.view t.octets).length := by lomega
  unfold table.Table.value_start
  obtain ⟨s, hs, hsv⟩ := wrap_ok t row.start row.name (hst hR) (by lomega)
  have parts := hread
  simp only [octs] at parts
  rw [Ring.read_append, List.map_append] at parts
  have hl : ((Ring.read (so.view t.octets).val row.start.val row.name.val).map
      PrefixIntRefines.oct).length = e.name.length := by simp [Ring.length_read, hn]
  obtain ⟨p1, p2⟩ := List.append_inj parts hl
  refine spec_of_ok s hs ⟨fun _ => by rw [hsv]; exact Nat.mod_lt _ hR, p1, ?_⟩
  rw [hsv]
  show (Ring.read (so.view t.octets).val ((row.start.val + row.name.val) %
    (so.view t.octets).val.length) row.value.val).map PrefixIntRefines.oct = e.value
  rw [Ring.read_mod]
  exact p2

theorem table_evict_to_spec {t : table.Table O R} {es} (h : TableHolds t es) (max : Usize) :
    table.Table.evict_to so.r so.m sr.r sr.m t max ⦃ t' =>
      TableHolds t' (Hpack.evictTo max.val es) ∧
      (so.view t'.octets).length = (so.view t.octets).length ⦄ := by
  obtain ⟨t', h', ht', ho', -⟩ := evict_to_ok h max
  exact spec_of_ok t' h' ⟨ht', by rw [ho']⟩

theorem table_insert_spec {t : table.Table O R} {es} (h : TableHolds t es) (max : Usize)
    (hmax : max.val ≤ (so.view t.octets).length) (source : Slice U8) (start «name» value : Usize)
    (hsrc : start.val + «name».val + value.val ≤ source.length) :
    table.Table.insert so.r so.m sr.r sr.m t max source start «name» value ⦃ t' =>
      TableHolds t' (Hpack.insertEntry max.val
        ⟨octs ((source.val.drop start.val).take «name».val),
         octs ((source.val.drop (start.val + «name».val)).take value.val)⟩ es) ∧
      (so.view t'.octets).length = (so.view t.octets).length ⦄ := by
  have hsrcmax := source.property
  have hRmax := (so.view t.octets).property
  have hbytes : octs ((source.val.drop start.val).take («name».val + value.val)) =
      octs ((source.val.drop start.val).take «name».val) ++
        octs ((source.val.drop (start.val + «name».val)).take value.val) := by
    rw [List.take_add, octs, List.map_append, List.drop_drop]
    rfl
  generalize he : (⟨octs ((source.val.drop start.val).take «name».val),
      octs ((source.val.drop (start.val + «name».val)).take value.val)⟩ : Hpack.Field) = e
  have hen : e.name.length = «name».val := by
    rw [← he]; simp only [octs, List.length_map, List.length_take, List.length_drop]; lomega
  have hev : e.value.length = value.val := by
    rw [← he]; simp only [octs, List.length_map, List.length_take, List.length_drop]; lomega
  have hbytes' : octs ((source.val.drop start.val).take («name».val + value.val)) =
      e.name ++ e.value := by rw [hbytes, ← he]
  have hsize : Hpack.entrySize e = «name».val + value.val + 32 := by
    simp [Hpack.entrySize, hen, hev]
  have empty : ∀ t' : table.Table O R, TableHolds t' (Hpack.evictTo (0#usize).val es) →
      max.val < Hpack.entrySize e → TableHolds t' (Hpack.insertEntry max.val e es) := by
    intro t' ht' big
    have : Hpack.insertEntry max.val e es = [] := by
      simp only [Hpack.insertEntry, show ¬ Hpack.entrySize e ≤ max.val by lomega, ↓reduceIte]
    rw [this]
    have z : Hpack.evictTo (0#usize).val es = [] := evictTo_zero es
    rwa [z] at ht'
  unfold table.Table.insert
  obtain ⟨length, hl, hlv⟩ := add_ok «name» value (by scalar_tac)
  simp only [hl, bind_ok]
  by_cases big : length > max
  · simp only [big, ↓reduceIte]
    obtain ⟨t', h', ht', ho', -⟩ := evict_to_ok h 0#usize
    exact spec_of_ok t' h' ⟨empty t' ht' (by scalar_tac), by rw [ho']⟩
  · simp only [big, ↓reduceIte]
    obtain ⟨left, hleft, hleftv⟩ := sub_ok max length (by scalar_tac)
    simp only [hleft, bind_ok]
    rw [overhead]
    by_cases small : left < 32#usize
    · simp only [small, ↓reduceIte]
      obtain ⟨t', h', ht', ho', -⟩ := evict_to_ok h 0#usize
      exact spec_of_ok t' h' ⟨empty t' ht' (by scalar_tac), by rw [ho']⟩
    · simp only [small, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := sub_ok left 32#usize (by scalar_tac)
      simp only [hi, bind_ok]
      obtain ⟨t1, h1, ht1, ho1, -⟩ := evict_to_ok h i
      simp only [h1, bind_ok]
      have hiv' : i.val = max.val - Hpack.entrySize e := by scalar_tac
      have hin : Hpack.entrySize e ≤ max.val := by scalar_tac
      have hfit1 : Hpack.tableSize (Hpack.evictTo i.val es) ≤ i.val := by
        exact Hpack.evictTo_fits i.val es
      have hR1 : (so.view t1.octets).val.length = (so.view t.octets).val.length := by rw [ho1]
      have hpos : 0 < (so.view t1.octets).length := by
        show 0 < (so.view t1.octets).val.length; rw [hR1]; lomega
      obtain ⟨b, hb, here, hhere, hherev⟩ := tail_ok ht1 hpos
      simp only [hhere, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := add_ok start length (by scalar_tac)
      simp only [hi1, bind_ok]
      obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := start, «end» := i1 }
          source (by simp only; scalar_tac) (by simp only; scalar_tac))
      simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hs, bind_ok]
      have hherelt : here.val < (so.view t1.octets).length := by
        rw [hherev]; exact Nat.mod_lt _ hpos
      obtain ⟨t2, h2, ht2o, ht2r, ht2old, ht2c, ht2s⟩ :=
        write_ok t1 here s hherelt (by scalar_tac)
      simp only [h2, bind_ok]
      have hcnt := ht1.count_lt
      have hc1 := ht1.count
      obtain ⟨sl, hsl', hslv⟩ := slot_ok t2 t2.count
        (by rw [ht2old, ht2r]; exact ht1.oldest_lt) (by rw [ht2c, ht2r, hc1]; exact hcnt)
      simp only [hsl', bind_ok]
      rw [ht2old, ht2c, ht2r] at hslv
      obtain ⟨back, hm, hback⟩ := sr.as_mut t2.rows
      rw [hm]
      simp only [bind_ok, uncurry_apply_pair]
      have hslt : sl.val < (sr.view t2.rows).length := by
        rw [hslv, ht2r]; exact Nat.mod_lt _ (by lomega)
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (Slice.update_spec (sr.view t2.rows) sl
        ({ start := here, «name» := «name», value := value } : table.Row) hslt)
      simp only [hs2, bind_ok]
      have hsz1 := ht1.size
      have hT1 := ht1.fits
      obtain ⟨c, hc, hcv⟩ := add_ok t2.count 1#usize (by scalar_tac)
      simp only [hc, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := add_ok length 32#usize (by scalar_tac)
      simp only [hi3, bind_ok]
      obtain ⟨i4, hi4, hi4v⟩ := add_ok t2.size i3 (by rw [ht2s, hi3v, hsz1]; scalar_tac)
      simp only [hi4, bind_ok]
      have hins : Hpack.insertEntry max.val e es = e :: Hpack.evictTo i.val es := by
        simp only [Hpack.insertEntry, hin, ↓reduceIte, hiv']
      have hrows' : (sr.view (back s2)).val =
          (sr.view t1.rows).val.set sl.val (table.Row.mk here «name» value) := by
        rw [hback s2 (by rw [hs2v]; simp), hs2v, ← ht2r]
        simp
      refine (spec_ok _).mpr ⟨?_, ?_⟩
      · rw [hins]
        have hsv' : s.val = (source.val.drop start.val).take («name».val + value.val) := by
          rw [hsv, List.slice]; congr 1; scalar_tac
        have := holds_after_insert e ht1 hb hpos (by lomega) here hherev s.val
          (by rw [hsv']; exact hbytes') t2.octets ht2o sl hslv «name» value hen.symm hev.symm
          (back s2) hrows' c i4
          (by rw [hcv, ht2c]; rfl) (by rw [hi4v, ht2s, hi3v, hlv, hsize]; rfl)
        rw [← ht2old] at this
        exact this
      · show (so.view t2.octets).val.length = (so.view t.octets).val.length
        rw [ht2o, Ring.length_write, hR1]

end

end HpackRefines
