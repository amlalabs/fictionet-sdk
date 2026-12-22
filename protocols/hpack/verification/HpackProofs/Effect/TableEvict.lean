module

public import HpackProofs.Effect.TableBase
import all FictionetProtoHpack.Groups.table_Table_evict_oldest
import all FictionetProtoHpack.Groups.table_Table_evict_to_loop
import all FictionetProtoHpack.Groups.table_Table_insert

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for `table.Table` eviction and insertion

Single owning `Effect` module for `table.Table.evict_oldest`,
`table.Table.evict_to_loop`, `table.Table.evict_to`, and
`table.Table.insert`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_hpack

namespace HpackRefines

section
variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-- Named result of `evict_oldest` / `evict_to`. -/
structure TableEvictOut (t : table.Table O R) (es' : List Hpack.Field)
    (call : Result (table.Table O R)) where
  table' : table.Table O R
  eq : call = ok table'
  holds : TableHolds table' es'
  octets_eq : table'.octets = t.octets
  rows_eq : table'.rows = t.rows

/-- Named result of `table.Table.evict_to_loop`. -/
structure TableEvictLoopOut (t : table.Table O R) (max : Usize) (es' : List Hpack.Field) where
  table' : table.Table O R
  loop_eq : table.Table.evict_to_loop so.r so.m sr.r sr.m t max =
    ok (table'.octets, table'.rows, table'.oldest, table'.count, table'.size)
  holds : TableHolds table' es'
  octets_eq : table'.octets = t.octets
  rows_eq : table'.rows = t.rows

/-- Dropping the oldest entry. -/
theorem evict_oldest_ok {t : table.Table O R} {es} (h : TableHolds t es) (hne : es ≠ []) :
    Nonempty (TableEvictOut t es.dropLast (table.Table.evict_oldest so.r so.m sr.r sr.m t)) := by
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
  have h0 : ¬ t.count = 0#usize := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := add_ok row.name row.value (by lomega)
  obtain ⟨i1, hi1, hi1v⟩ := add_ok i 32#usize (by scalar_tac)
  obtain ⟨i2, hi2, hi2v⟩ := sub_ok t.size i1 (by scalar_tac)
  obtain ⟨i3, hi3, hi3v⟩ := add_ok t.oldest 1#usize (by scalar_tac)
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
  obtain ⟨i6, hi6, hi6v⟩ := sub_ok t.count 1#usize (by scalar_tac)
  have hdl : es.dropLast.length = es.length - 1 := List.length_dropLast
  let t' : table.Table O R := { t with oldest := i5, count := i6, size := i2 }
  refine ⟨{
    table' := t'
    eq := by
      unfold table.Table.evict_oldest
      simp only [h0, ↓reduceIte, sr.as_ref, bind_ok, index_row_ok (sr.view t.rows) t.oldest row hrow,
        entry_overhead, hi, hi1, hi2, hi3, hi5, hi6, t']
    holds := {
      rows_length := h.rows_length
      oldest_lt := by show i5.val < (sr.view t.rows).length; rw [hi5v]; exact Nat.mod_lt _ (by lomega)
      count := by show i6.val = es.dropLast.length; rw [hi6v, hdl]; scalar_tac
      size := by show i2.val = Hpack.tableSize es.dropLast; rw [hi2v, hi1v, hiv]; scalar_tac
      fits := by show Hpack.tableSize es.dropLast ≤ (so.view t.octets).length; lomega
      placed := ⟨b + (row.name.val + row.value.val), ?_⟩
    }
    octets_eq := rfl
    rows_eq := rfl
  }⟩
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
    Nonempty (TableEvictLoopOut t max (Hpack.evictTo max.val es)) := by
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
    exact ⟨{
      table' := t
      loop_eq := by rw [table.Table.evict_to_loop]; simp only [hz, ↓reduceIte]
      holds := h
      octets_eq := rfl
      rows_eq := rfl
    }⟩
  | succ k ih =>
    intro t es hn h
    have hs := h.size
    by_cases over : t.size > max
    · have hne : es ≠ [] := by intro e; subst e; simp at hn
      obtain ⟨e1⟩ := evict_oldest_ok h hne
      obtain ⟨e2⟩ := ih e1.table' es.dropLast (by simp [hn]) e1.holds
      have overv : max.val < Hpack.tableSize es := by
        have : t.size.val = Hpack.tableSize es := hs
        scalar_tac
      exact ⟨{
        table' := e2.table'
        loop_eq := by
          rw [table.Table.evict_to_loop]
          simp only [over, ↓reduceIte, e1.eq, bind_ok, e2.loop_eq]
        holds := by rw [evictTo_dropLast overv]; exact e2.holds
        octets_eq := e2.octets_eq.trans e1.octets_eq
        rows_eq := e2.rows_eq.trans e1.rows_eq
      }⟩
    · have fits : Hpack.tableSize es ≤ max.val := by
        have : t.size.val = Hpack.tableSize es := hs
        scalar_tac
      exact ⟨{
        table' := t
        loop_eq := by rw [table.Table.evict_to_loop]; simp only [over, ↓reduceIte]
        holds := by rw [evictTo_of_fits fits]; exact h
        octets_eq := rfl
        rows_eq := rfl
      }⟩

theorem evict_to_ok {t : table.Table O R} {es} (h : TableHolds t es) (max : Usize) :
    Nonempty (TableEvictOut t (Hpack.evictTo max.val es)
      (table.Table.evict_to so.r so.m sr.r sr.m t max)) := by
  obtain ⟨el⟩ := evict_to_loop_ok max es.length t es rfl h
  exact ⟨{
    table' := el.table'
    eq := by rw [table.Table.evict_to, el.loop_eq]; simp only [bind_ok]; rfl
    holds := el.holds
    octets_eq := el.octets_eq
    rows_eq := el.rows_eq
  }⟩

theorem table_evict_to_spec {t : table.Table O R} {es} (h : TableHolds t es) (max : Usize) :
    table.Table.evict_to so.r so.m sr.r sr.m t max ⦃ t' =>
      TableHolds t' (Hpack.evictTo max.val es) ∧
      (so.view t'.octets).length = (so.view t.octets).length ⦄ := by
  obtain ⟨ev⟩ := evict_to_ok h max
  exact spec_of_ok ev.table' ev.eq ⟨ev.holds, by rw [ev.octets_eq]⟩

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
    obtain ⟨ev⟩ := evict_to_ok h 0#usize
    exact spec_of_ok ev.table' ev.eq ⟨empty ev.table' ev.holds (by scalar_tac), by rw [ev.octets_eq]⟩
  · simp only [big, ↓reduceIte]
    obtain ⟨left, hleft, hleftv⟩ := sub_ok max length (by scalar_tac)
    simp only [hleft, bind_ok]
    rw [entry_overhead]
    by_cases small : left < 32#usize
    · simp only [small, ↓reduceIte]
      obtain ⟨ev⟩ := evict_to_ok h 0#usize
      exact spec_of_ok ev.table' ev.eq ⟨empty ev.table' ev.holds (by scalar_tac), by rw [ev.octets_eq]⟩
    · simp only [small, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := sub_ok left 32#usize (by scalar_tac)
      simp only [hi, bind_ok]
      obtain ⟨e1⟩ := evict_to_ok h i
      simp only [e1.eq, bind_ok]
      have hiv' : i.val = max.val - Hpack.entrySize e := by scalar_tac
      have hin : Hpack.entrySize e ≤ max.val := by scalar_tac
      have hfit1 : Hpack.tableSize (Hpack.evictTo i.val es) ≤ i.val :=
        Hpack.evictTo_fits i.val es
      have hR1 : (so.view e1.table'.octets).val.length = (so.view t.octets).val.length := by
        rw [e1.octets_eq]
      have hpos : 0 < (so.view e1.table'.octets).length := by
        show 0 < (so.view e1.table'.octets).val.length; rw [hR1]; lomega
      obtain ⟨tl⟩ := tail_ok e1.holds hpos
      simp only [tl.tail_eq, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := add_ok start length (by scalar_tac)
      simp only [hi1, bind_ok]
      obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := start, «end» := i1 }
          source (by simp only; scalar_tac) (by simp only; scalar_tac))
      simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hs, bind_ok]
      have hherelt : tl.pos.val < (so.view e1.table'.octets).length := by
        rw [tl.pos_val]; exact Nat.mod_lt _ hpos
      obtain ⟨wr⟩ := write_ok e1.table' tl.pos s hherelt (by scalar_tac)
      simp only [wr.write_eq, bind_ok]
      have hcnt := e1.holds.count_lt
      have hc1 := e1.holds.count
      obtain ⟨sl, hsl', hslv⟩ := slot_ok wr.table' wr.table'.count
        (by rw [wr.oldest_eq, wr.rows_eq]; exact e1.holds.oldest_lt)
        (by rw [wr.count_eq, wr.rows_eq, hc1]; exact hcnt)
      simp only [hsl', bind_ok]
      rw [wr.oldest_eq, wr.count_eq, wr.rows_eq] at hslv
      obtain ⟨back, hm, hback⟩ := sr.as_mut wr.table'.rows
      rw [hm]
      simp only [bind_ok, uncurry_apply_pair]
      have hslt : sl.val < (sr.view wr.table'.rows).length := by
        rw [hslv, wr.rows_eq]; exact Nat.mod_lt _ (by lomega)
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (Slice.update_spec (sr.view wr.table'.rows) sl
        (table.Row.mk tl.pos «name» value) hslt)
      simp only [hs2, bind_ok]
      have hsz1 := e1.holds.size
      have hT1 := e1.holds.fits
      obtain ⟨c, hc, hcv⟩ := add_ok wr.table'.count 1#usize (by rw [wr.count_eq, hc1]; scalar_tac)
      simp only [hc, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := add_ok length 32#usize (by scalar_tac)
      simp only [hi3, bind_ok]
      obtain ⟨i4, hi4, hi4v⟩ := add_ok wr.table'.size i3 (by rw [wr.size_eq, hi3v, hsz1]; scalar_tac)
      simp only [hi4, bind_ok]
      have hins : Hpack.insertEntry max.val e es = e :: Hpack.evictTo i.val es := by
        simp only [Hpack.insertEntry, hin, ↓reduceIte, hiv']
      have hrows' : (sr.view (back s2)).val =
          (sr.view e1.table'.rows).val.set sl.val (table.Row.mk tl.pos «name» value) := by
        rw [hback s2 (by rw [hs2v]; simp), hs2v, ← wr.rows_eq]
        simp
      refine (spec_ok _).mpr ⟨?_, ?_⟩
      · rw [hins]
        have hsv' : s.val = (source.val.drop start.val).take («name».val + value.val) := by
          rw [hsv, List.slice]; congr 1; scalar_tac
        have := holds_after_insert e e1.holds tl.placed hpos (by lomega) tl.pos tl.pos_val s.val
          (by rw [hsv']; exact hbytes') wr.table'.octets wr.octets_eq sl hslv «name» value
          hen.symm hev.symm (back s2) hrows' c i4
          (by rw [hcv, wr.count_eq]; rfl) (by rw [hi4v, wr.size_eq, hi3v, hlv, hsize]; rfl)
        rw [← wr.oldest_eq] at this
        exact this
      · show (so.view wr.table'.octets).val.length = (so.view t.octets).val.length
        rw [wr.octets_eq, Ring.length_write, hR1]

/-! ## Loop work characterization (`evict_to_loop`) -/

namespace Work

/-- Count component of the 5-tuple returned by `table.Table.evict_to_loop`. -/
def evictOutCount (r : O × R × Usize × Usize × Usize) : Usize :=
  match r with
  | (_, _, _, c, _) => c

/-- The iterations of `evict_to_loop`, the final check included. -/
inductive EvictRun (max : Usize) : table.Table O R → Nat →
    (O × R × Usize × Usize × Usize) → Prop
  | done (t : table.Table O R) (h : ¬ t.size > max) :
      EvictRun max t 1 (t.octets, t.rows, t.oldest, t.count, t.size)
  | step {t t1 : table.Table O R} {n : Nat}
      {r : O × R × Usize × Usize × Usize}
      (h : t.size > max) (he : table.Table.evict_oldest so.r so.m sr.r sr.m t = ok t1) (rest : EvictRun max t1 n r) :
      EvictRun max t (n + 1) r

theorem EvictRun.realizes {max : Usize} {t : table.Table O R} {n : Nat}
    {r : O × R × Usize × Usize × Usize}
    (run : EvictRun max t n r) : table.Table.evict_to_loop so.r so.m sr.r sr.m t max = ok r := by
  induction run with
  | done t h => rw [table.Table.evict_to_loop]; simp [h]
  | step h he rest ih => rw [table.Table.evict_to_loop]; simp [h, he, ih]

/-- Evicting from an empty table changes nothing. -/
theorem evict_oldest_empty (t t1 : table.Table O R) (hc : t.count = 0#usize)
    (he : table.Table.evict_oldest so.r so.m sr.r sr.m t = ok t1) : t1 = t := by
  unfold table.Table.evict_oldest at he
  simp only [hc, ↓reduceIte] at he
  exact (Result.ok_injective he).symm

/-- Evicting from a table with entries drops one. -/
theorem evict_oldest_count (t t1 : table.Table O R) (hc : t.count ≠ 0#usize)
    (he : table.Table.evict_oldest so.r so.m sr.r sr.m t = ok t1) : t1.count.val + 1 = t.count.val := by
  unfold table.Table.evict_oldest at he
  simp only [hc, ↓reduceIte] at he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨c, hcs, he⟩ := bind_ok_inv he
  have hpos : 1 ≤ t.count.val := by
    have : t.count.val ≠ 0 := fun h => hc (UScalar.val_eq_imp _ _ (by rw [h]; rfl))
    omega
  obtain ⟨c', hc', hcv, -⟩ := ok_of_spec (Usize.sub_spec (x := t.count) (y := 1#usize)
    (by show 1 ≤ _; exact hpos))
  rw [hc'] at hcs
  have := Result.ok_injective hcs
  subst this
  have := Result.ok_injective he
  subst this
  show c'.val + 1 = _
  have h1 : (1#usize).val = 1 := rfl
  rw [hcv, h1]
  omega

/-- A run never reaches an empty table that is over the maximum: evicting
from it would change nothing, forever. -/
theorem EvictRun.stops {max : Usize} {t : table.Table O R} {n : Nat}
    {r : O × R × Usize × Usize × Usize}
    (run : EvictRun max t n r) (hc : t.count = 0#usize) : ¬ t.size > max := by
  induction run with
  | done t h => exact h
  | @step t t1 n r h he rest ih =>
    have := evict_oldest_empty t t1 hc he
    subst this
    exact absurd h (ih hc)

/-- Each iteration but the last evicts one entry. -/
theorem EvictRun.count {max : Usize} {t : table.Table O R} {n : Nat}
    {r : O × R × Usize × Usize × Usize}
    (run : EvictRun max t n r) : (evictOutCount r).val ≤ t.count.val ∧
      n = t.count.val - (evictOutCount r).val + 1 := by
  induction run with
  | done => simp [evictOutCount]
  | @step t t1 n r h he rest ih =>
    by_cases hc : t.count = 0#usize
    · have := evict_oldest_empty t t1 hc he
      subst this
      exact absurd h (rest.stops hc)
    · have := evict_oldest_count t t1 hc he
      omega

theorem EvictRun.of_ok (max : Usize) : ∀ (k : Nat) (t : table.Table O R) (es : List Hpack.Field)
    (r : O × R × Usize × Usize × Usize),
    es.length = k → TableHolds t es → table.Table.evict_to_loop so.r so.m sr.r sr.m t max = ok r →
    ∃ n, EvictRun max t n r := by
  intro k
  induction k with
  | zero =>
    intro t es r hk ht h
    have hes : es = [] := List.eq_nil_of_length_eq_zero hk
    have c : ¬ t.size > max := by
      intro c
      have := ht.size
      rw [hes] at this
      have := (UScalar.lt_equiv _ _).mp c
      simp [Hpack.tableSize] at *
      omega
    rw [table.Table.evict_to_loop] at h
    simp only [c, ↓reduceIte] at h
    exact ⟨1, Result.ok_injective h ▸ EvictRun.done t c⟩
  | succ k ih =>
    intro t es r hk ht h
    rw [table.Table.evict_to_loop] at h
    by_cases c : t.size > max
    · simp only [c, ↓reduceIte] at h
      obtain ⟨t1, he, h⟩ := bind_ok_inv h
      have hne : es ≠ [] := fun e => by rw [e] at hk; cases hk
      obtain ⟨ev⟩ := evict_oldest_ok ht hne
      rw [ev.eq] at he
      have := Result.ok_injective he
      subst this
      obtain ⟨n, run⟩ := ih ev.table' es.dropLast r (by simp [hk]) ev.holds h
      exact ⟨n + 1, EvictRun.step c ev.eq run⟩
    · simp only [c, ↓reduceIte] at h
      exact ⟨1, Result.ok_injective h ▸ EvictRun.done t c⟩

end Work

end

end HpackRefines
