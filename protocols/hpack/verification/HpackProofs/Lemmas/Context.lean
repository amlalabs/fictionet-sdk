module

public import HpackProofs.Lemmas.Strings
public import HpackProofs.Lemmas.Table

@[expose] public section

set_option autoImplicit false

/-! # The decoding context

`decoder::Decoder` is the spec's `Hpack.Ctx`: `ctxOf d` reads the table's
entries from its rings (`tableOf`), its maximum size, the protocol's limit
and the pending reduction; `limitsOf` reads the integer limits.

`DecoderHolds d` is the invariant a decoder keeps between blocks: the rings
hold `tableOf`, the table fits the maximum size, the maximum size and the
limit fit the room the rings were made with, a pending reduction is below
the maximum size and at most the limit, with none pending the maximum is at
most the limit, and the name index limits admit one octet.
`BlockHolds d` is the part of it that also holds part way through a block. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-! ## Reading the table from its rings -/

/-- A row with nothing in it. -/
def emptyRow : table.Row := ⟨0#usize, 0#usize, 0#usize⟩

/-- The row of the `j`th newest entry: `count - 1 - j` rows after the
oldest, around the row ring. -/
def rowAt (t : table.Table O R) (j : Nat) : table.Row :=
  (sr.view t.rows).val.getD ((t.oldest.val + (t.count.val - 1 - j)) % (sr.view t.rows).val.length) emptyRow

/-- The entry a row describes, read from the octet ring. -/
def entryOf (t : table.Table O R) (r : table.Row) : Hpack.Field :=
  ⟨octs (Ring.read (so.view t.octets).val r.start.val r.name.val),
    octs (Ring.read (so.view t.octets).val (r.start.val + r.name.val) r.value.val)⟩

/-- The table's entries, newest first, read from the rings. -/
def tableOf (t : table.Table O R) : List Hpack.Field :=
  (List.range t.count.val).map fun j => entryOf t (rowAt t j)

/-- The integer limits, as the spec's. -/
def limitsOf (l : decoder.Limits) : Hpack.Limits where
  maxValue
    | .fieldIndex => l.field_index.value_max.val
    | .nameIndex => l.name_index.value_max.val
    | .stringLength => l.string_length.value_max.val
    | .maxSize => l.max_size.value_max.val
  maxOctets
    | .fieldIndex => l.field_index.octets_max.val
    | .nameIndex => l.name_index.octets_max.val
    | .stringLength => l.string_length.octets_max.val
    | .maxSize => l.max_size.octets_max.val

/-- The decoding context a decoder is. -/
def ctxOf (d : decoder.Decoder O R) : Hpack.Ctx where
  table := tableOf d.table
  maxSize := d.max_size.val
  limit := d.limit.val
  pendingMin := d.pending_min.map (·.val)

/-- The invariant of a decoder part way through a block. -/
structure BlockHolds (d : decoder.Decoder O R) : Prop where
  table : TableHolds d.table (tableOf d.table)
  size : Hpack.tableSize (tableOf d.table) ≤ d.max_size.val
  max_room : d.max_size.val ≤ (so.view d.table.octets).val.length
  limit_room : d.limit.val ≤ (so.view d.table.octets).val.length
  pending_le : ∀ m, d.pending_min = some m → m.val ≤ d.limit.val
  one : 1 ≤ d.limits.name_index.octets_max.val

/-- The invariant of a decoder between blocks. -/
structure DecoderHolds (d : decoder.Decoder O R) : Prop extends BlockHolds d where
  settled : d.pending_min = none → d.max_size.val ≤ d.limit.val
  below : ∀ m, d.pending_min = some m → m.val < d.max_size.val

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

omit sr in
theorem entryOf_of_rowHolds (t : table.Table O R) (r : table.Row) (e : Hpack.Field)
    (h : RowHolds t r e) : entryOf t r = e := by
  obtain ⟨hn, hv, -, hr⟩ := h
  have := hr
  rw [Ring.read_append] at this
  simp only [octs, List.map_append] at this
  have hl : ((Ring.read (so.view t.octets).val r.start.val r.name.val).map oct).length = e.name.length := by
    simp [Ring.length_read, hn]
  obtain ⟨h1, h2⟩ := List.append_inj this hl
  exact congrArg₂ Hpack.Field.mk h1 h2

/-- The rings hold exactly the entries `tableOf` reads. -/
theorem TableHolds.tableOf_eq {t : table.Table O R} {es : List Hpack.Field} (h : TableHolds t es) :
    tableOf t = es := by
  have hcn := h.count
  have hc := h.count_lt
  apply List.ext_getElem
  · simp [tableOf, hcn]
  · intro j h1 h2
    have hj : j ≤ Usize.max := by
      have := (sr.view t.rows).property; simp only [Slice.length] at hc; omega
    obtain ⟨i, hiv⟩ : ∃ i : Usize, i.val = j :=
      ⟨UScalar.ofNatCore j (by have := (sr.view t.rows).property; simp only [Usize.max] at hj; scalar_tac), rfl⟩
    have hjc : j < t.count.val := by simp [tableOf] at h1; omega
    obtain ⟨r, hr, hcase⟩ := ok_of_spec (table_row_spec h i)
    rw [row_ok h i (by omega)] at hr
    have hr := Result.ok_injective hr
    subst hr
    rcases hcase with ⟨hle, hn⟩ | ⟨row, e, hrow, he, hrh⟩
    · omega
    · simp only [Option.some.injEq] at hrow
      simp only [tableOf, List.getElem_map, List.getElem_range]
      subst hiv
      rw [hrow, entryOf_of_rowHolds t row e hrh]
      rw [List.getElem?_eq_getElem h2] at he
      exact (Option.some.inj he).symm

theorem TableHolds.self {t : table.Table O R} {es : List Hpack.Field} (h : TableHolds t es) :
    TableHolds t (tableOf t) := h.tableOf_eq ▸ h

/-- A table with entries has room. -/
theorem TableHolds.room_pos {t : table.Table O R} {es : List Hpack.Field} (h : TableHolds t es)
    {e : Hpack.Field} (he : e ∈ es) : 32 ≤ (so.view t.octets).val.length ∧
      Hpack.entrySize e ≤ (so.view t.octets).val.length := by
  have := entrySize_le_of_mem he
  have := h.fits
  simp only [Hpack.entrySize] at *
  simp only [Slice.length] at *
  omega

/-! ## Copying table octets into the arena -/

theorem extend_from_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (ring : table.Table O R) (start length : Usize) (hs : start.val < (so.view ring.octets).val.length)
    (hl : length.val ≤ (so.view ring.octets).val.length) (h : Arena f done cur) :
    ∃ r f', decoder.Fields.extend_from so.r so.m sr.r sr.m f ring start length = ok (r, f') ∧ f'.budget = f.budget ∧
      (((flat done).length + cur.length + length.val ≤ f.budget.val ∧ r = .Ok () ∧
          Arena f' done (cur ++ octs (Ring.read (so.view ring.octets).val start.val length.val))) ∨
       (f.budget.val < (flat done).length + cur.length + length.val ∧ r = .Err .TooLarge ∧
          f' = f)) := by
  unfold decoder.Fields.extend_from
  have ho := h.octets
  have hu := h.used
  have hr := h.room
  obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (Usize.sub_spec (x := alloc.vec.Vec.len f.octets)
    (y := f.used) (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega))
  simp only [hd, bind_ok]
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hdv
  by_cases big : f.budget.val < (flat done).length + cur.length + length.val
  · have c : length > d := (UScalar.lt_equiv _ _).mpr (by omega)
    simp only [c, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, Or.inr ⟨big, rfl, rfl⟩⟩
  have c : ¬ length > d := fun c => big (by have := (UScalar.lt_equiv _ _).mp c; omega)
  simp only [c, ↓reduceIte]
  obtain ⟨u1, hu1, hu1v⟩ := ok_of_spec (Usize.add_spec (x := f.used) (y := length)
    (by have := f.octets.property; scalar_tac))
  simp only [hu1, bind_ok, alloc.vec.Vec.index_mut]
  have hfit : u1.val ≤ f.octets.val.length := by omega
  obtain ⟨p, hp, hs1, hs2, hback⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := f.used, «end» := u1 } f.octets.slice
      (by show f.used.val ≤ u1.val; omega) hfit)
  have hpl : p.1.length = length.val := by
    simp only [Slice.length] at hs2 ⊢; rw [hs2]; omega
  obtain ⟨s1, hrd, hs1v⟩ := ok_of_spec (table_read_spec ring start p.1 hs
    (by rw [hpl]; exact hl))
  simp only [hp, bind_tc_ok, pure_tc_eq, bind_ok, uncurry_apply_pair, hrd]
  have hs1l : s1.val.length = length.val := by rw [hs1v, Ring.length_read, ← hpl]
  refine ⟨_, _, rfl, rfl, Or.inl ⟨by omega, rfl, ?_⟩⟩
  have hw := written_setSlice f.octets.val s1.val f.used.val (by omega)
  refine ⟨?_, h.rows, h.count, h.charged, h.within, ?_, ?_, ?_, h.row⟩
  · show (p.2 s1).val.length = f.budget.val
    rw [hback]; simp [List.length_setSlice!]; exact ho
  · show u1.val = _
    simp only [List.length_append, octs, List.length_map, Ring.length_read]
    omega
  · show u1.val ≤ f.budget.val
    omega
  · show octs ((p.2 s1).val.take u1.val) = _
    rw [hback, Slice.setSlice!_val]
    rw [show u1.val = f.used.val + s1.val.length by omega] at *
    have hc := h.content
    unfold written at hc
    rw [show f.octets.slice.val = f.octets.val from rfl, hw, hc, hs1v, List.append_assoc, ← hpl]

/-! ## Indexed entries -/

theorem static_last : decoder.STATIC_LAST = 61#u64 := by
  unfold decoder.STATIC_LAST; rfl

theorem cast_usize_u64 (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  have := UScalar.cast_inBounds_spec .Usize x (by rw [UScalar.max_USize_eq]; exact h)
  simpa [lift] using this

theorem put_indexed_spec (d : decoder.Decoder O R) {es : List Hpack.Field} (ht : TableHolds d.table es)
    (i : U64) (whole : Bool) (out : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (ha : Arena out done cur) :
    ∃ r out', decoder.Decoder.put_indexed so.r so.m sr.r sr.m d i whole out = ok (r, out') ∧
      out'.budget = out.budget ∧ (∃ c', Arena out' done c') ∧
      IdxResult (Hpack.lookup es i.val) whole out.budget.val (flat done).length cur done out' r := by
  unfold decoder.Decoder.put_indexed
  by_cases hs : i.val ≤ 61
  · have c : i ≤ decoder.STATIC_LAST := (UScalar.le_equiv _ _).mpr (by rw [static_last]; exact hs)
    simp only [c, ↓reduceIte]
    exact put_static_spec i whole es out hs ha
  have c : ¬ i ≤ decoder.STATIC_LAST := fun c => hs (by
    have := (UScalar.le_equiv _ _).mp c; rw [static_last] at this; exact this)
  simp only [c, ↓reduceIte]
  have h61 : (decoder.STATIC_LAST).val = 61 := by rw [static_last]; rfl
  obtain ⟨a, ha1, ha2, -⟩ := ok_of_spec (U64.sub_spec (x := i) (y := decoder.STATIC_LAST)
    (by rw [h61]; omega))
  obtain ⟨nw, hn1, hn2, -⟩ := ok_of_spec (U64.sub_spec (x := a) (y := 1#u64)
    (by rw [ha2, h61]; show 1 ≤ _; omega))
  have hnw : nw.val = i.val - 62 := by rw [hn2, ha2, h61]; rfl
  simp only [ha1, hn1, bind_ok, table.Table.len, lift]
  have hcl : (UScalar.cast .U64 d.table.count).val = es.length := by
    rw [cast_u64_usize, ht.count]
  have hlook : Hpack.lookup es i.val = es[i.val - 62]? := lookup_dynamic es i.val (by omega)
  by_cases big : es.length ≤ nw.val
  · have c2 : nw ≥ UScalar.cast .U64 d.table.count := (UScalar.le_equiv _ _).mpr (by omega)
    simp only [c2, ↓reduceIte]
    refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, ?_⟩
    show Hpack.lookup es i.val = none
    rw [hlook, List.getElem?_eq_none (by omega)]
  have c2 : ¬ nw ≥ UScalar.cast .U64 d.table.count := fun c2 => big (by
    have := (UScalar.le_equiv _ _).mp c2; omega)
  simp only [c2, ↓reduceIte]
  have hcnt := ht.count_lt
  have hmax : nw.val ≤ Usize.max := by
    have := (sr.view d.table.rows).property; simp only [Slice.length] at hcnt; omega
  have hcv := cast_usize_u64 nw hmax
  obtain ⟨r, hr, hcase⟩ := ok_of_spec (table_row_spec ht (UScalar.cast .Usize nw))
  simp only [hr, bind_ok]
  rcases hcase with ⟨hle, rfl⟩ | ⟨row, e, rfl, he, hrh⟩
  · omega
  rw [hcv] at he
  have hmem : e ∈ es := List.mem_of_getElem? he
  have hlook' : Hpack.lookup es i.val = some e := by rw [hlook, ← hnw]; exact he
  rw [hlook']
  simp only
  have hrh' := hrh
  obtain ⟨hrn, hrv, hrs, -⟩ := hrh'
  obtain ⟨h32, hsz⟩ := ht.room_pos hmem
  have hst : row.start.val < (so.view d.table.octets).val.length := hrs (by simp only [Slice.length]; omega)
  have hnl : row.name.val ≤ (so.view d.table.octets).val.length := by
    rw [hrn]; unfold Hpack.entrySize at hsz; omega
  have hvl : row.value.val ≤ (so.view d.table.octets).val.length := by
    rw [hrv]; unfold Hpack.entrySize at hsz; omega
  obtain ⟨s, hvs, hs1, hnm, hvm⟩ := ok_of_spec (table_value_start_spec ht hrh hmem)
  obtain ⟨r1, out1, hef, hb1, hcase⟩ := extend_from_spec out d.table row.start row.name hst hnl ha
  simp only [hef, bind_ok, uncurry_apply_pair]
  rcases hcase with ⟨hfit, rfl, ha1⟩ | ⟨hov, rfl, rfl⟩
  · rw [hnm] at ha1
    cases whole with
    | true =>
      simp only [↓reduceIte, hvs, bind_ok]
      obtain ⟨r2, out2, hef2, hb2, hcase2⟩ := extend_from_spec out1 d.table s row.value
        (hs1 (by simp only [Slice.length]; omega)) hvl ha1
      simp only [hef2, bind_ok, uncurry_apply_pair]
      rcases hcase2 with ⟨hfit2, rfl, ha2⟩ | ⟨hov2, rfl, rfl⟩
      · rw [hvm] at ha2
        exact ⟨_, _, rfl, hb2.trans hb1, ⟨_, ha2⟩, e, rfl, hrn, by simpa using ha2⟩
      · refine ⟨_, _, rfl, hb1, ⟨_, ha1⟩, e, rfl, ?_⟩
        rw [hb1] at hov2
        have := hrv
        simp only [↓reduceIte, List.length_append] at hov2 ⊢
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, rfl, hb1, ⟨_, ha1⟩, e, rfl, hrn, by simpa using ha1⟩
  · refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, e, rfl, ?_⟩
    cases whole <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ## Making a decoder and changing its limit -/

theorem DecoderHolds.block {d : decoder.Decoder O R} (h : DecoderHolds d) : BlockHolds d :=
  h.toBlockHolds

/-- RFC 7541 section 4.2 (`Ctx.setLimit`): the limit changes exactly when
it is within the room the table was made with. -/
theorem set_limit_spec (d : decoder.Decoder O R) (hd : DecoderHolds d) (limit : Usize) :
    ∃ b d', decoder.Decoder.set_limit so.r so.m sr.r sr.m d limit = ok (b, d') ∧
      (b = true ↔ limit.val ≤ (so.view d.table.octets).val.length) ∧
      (b = true → ctxOf d' = (ctxOf d).setLimit limit.val ∧ DecoderHolds d') ∧
      (b = false → d' = d) := by
  unfold decoder.Decoder.set_limit table.Table.room
  simp only [so.as_ref, bind_ok]
  by_cases big : (so.view d.table.octets).val.length < limit.val
  · have c : limit > Slice.len (so.view d.table.octets) :=
      (UScalar.lt_equiv _ _).mpr (by simpa using big)
    simp only [c, ↓reduceIte]
    refine ⟨false, d, rfl, ?_, fun h => absurd h (by decide), fun _ => rfl⟩
    simp only [Bool.false_eq_true, false_iff]; omega
  have c : ¬ limit > Slice.len (so.view d.table.octets) := fun c => big (by
    have := (UScalar.lt_equiv _ _).mp c; simpa using this)
  simp only [c, ↓reduceIte]
  by_cases low : limit.val < d.max_size.val
  · have c2 : limit < d.max_size := (UScalar.lt_equiv _ _).mpr low
    simp only [c2, ↓reduceIte]
    have hlow : ∀ p : Option Usize, ∃ m, decoder.lower p limit = ok m ∧
        m.val = (match p.map (·.val) with | some m => min m limit.val | none => limit.val) := by
      intro p
      cases p with
      | none => exact ⟨_, rfl, rfl⟩
      | some least =>
        by_cases hl : limit < least
        · refine ⟨limit, by simp [decoder.lower, hl], ?_⟩
          have := (UScalar.lt_equiv _ _).mp hl
          simp only [Option.map_some, Nat.min_def]; split <;> omega
        · refine ⟨least, by simp [decoder.lower, hl], ?_⟩
          have : ¬ limit.val < least.val := fun h => hl ((UScalar.lt_equiv _ _).mpr h)
          simp only [Option.map_some, Nat.min_def]; split <;> omega
    obtain ⟨m, hm, hmv⟩ := hlow d.pending_min
    simp only [hm, bind_ok]
    have hroom : limit.val ≤ (so.view d.table.octets).val.length := by omega
    have hb : BlockHolds { d with limit := limit, pending_min := some m } := by
      refine ⟨hd.table, hd.size, hd.max_room, hroom, ?_, hd.one⟩
      intro m' hm'
      simp only [Option.some.injEq] at hm'
      subst hm'
      show m.val ≤ limit.val
      rw [hmv]; split <;> simp only [Nat.min_le_right, Nat.le_refl]
    have hbelow : m.val < d.max_size.val := by
      rw [hmv]
      cases hp : d.pending_min with
      | none => simp only [Option.map_none]; omega
      | some least =>
        have := hd.below least hp
        simp only [Option.map_some, Nat.min_def]; split <;> omega
    refine ⟨true, _, rfl, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd h (by decide)⟩
    · simp only [true_iff]; omega
    · simp only [ctxOf, Hpack.Ctx.setLimit, low, ↓reduceIte, Option.map_some, hmv]
      rfl
    · refine ⟨hb, fun h => absurd h (by simp), ?_⟩
      intro m' hm'
      simp only [Option.some.injEq] at hm'
      subst hm'
      exact hbelow
  · have c2 : ¬ limit < d.max_size := fun c2 => low ((UScalar.lt_equiv _ _).mp c2)
    simp only [c2, ↓reduceIte]
    have hroom : limit.val ≤ (so.view d.table.octets).val.length := by omega
    have hb : BlockHolds { d with limit := limit } := by
      refine ⟨hd.table, hd.size, hd.max_room, hroom, ?_, hd.one⟩
      intro m hm
      have := hd.below m hm
      show m.val ≤ limit.val
      omega
    refine ⟨true, _, rfl, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd h (by decide)⟩
    · simp only [true_iff]; omega
    · simp only [ctxOf, Hpack.Ctx.setLimit, low, ↓reduceIte]
    · refine ⟨hb, ?_, hd.below⟩
      intro _
      show d.max_size.val ≤ limit.val
      omega

/-- `Decoder::new`: an empty context (`Ctx.initial limit`) on the caller's
octets and rows, made exactly when the rows are as many as `layout` gives for
the octets, the limit is within the octets, and the name index limits admit
one octet. -/
theorem new_spec (octets : O) (rows : R) (limit : Usize) (limits : decoder.Limits) :
    ∃ o, decoder.Decoder.new so.r so.m sr.r sr.m octets rows limit limits = ok o ∧
      (o.isSome = true ↔ (sr.view rows).length = (so.view octets).length / 32 + 1 ∧
        limit.val ≤ (so.view octets).length ∧ 1 ≤ limits.name_index.octets_max.val) ∧
      ∀ d, o = some d → ctxOf d = Hpack.Ctx.initial limit.val ∧ DecoderHolds d ∧
        d.limits = limits ∧ d.table.octets = octets := by
  unfold decoder.Decoder.new
  obtain ⟨o, ho, hsome, hnone⟩ := ok_of_spec (table_new_spec octets rows)
  simp only [ho, bind_ok]
  by_cases hl : (sr.view rows).length = (so.view octets).length / 32 + 1
  swap
  · rw [hnone hl]
    exact ⟨_, rfl, by simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega,
      fun d h => by cases h⟩
  obtain ⟨t, rfl, hth, hto⟩ := hsome hl
  simp only
  obtain ⟨n, hn, hnv⟩ := ok_of_spec (table_room_spec t)
  simp only [hn, bind_ok]
  rw [hto] at hnv
  by_cases big : (so.view octets).length < limit.val
  · have c : limit > n := (UScalar.lt_equiv _ _).mpr (by omega)
    simp only [c, ↓reduceIte]
    exact ⟨_, rfl, by simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega,
      fun d h => by cases h⟩
  have c : ¬ limit > n := fun c => big (by have := (UScalar.lt_equiv _ _).mp c; omega)
  simp only [c, ↓reduceIte]
  by_cases z : limits.name_index.octets_max.val = 0
  · have c2 : limits.name_index.octets_max = 0#usize := UScalar.val_eq_imp _ _ (by rw [z]; rfl)
    simp only [c2, ↓reduceIte]
    exact ⟨_, rfl, by simp, fun d h => by cases h⟩
  have c2 : ¬ limits.name_index.octets_max = 0#usize := fun e => z (by rw [e]; rfl)
  simp only [c2, ↓reduceIte]
  have hte := hth.tableOf_eq
  refine ⟨_, rfl, by simp only [Option.isSome_some, true_iff]; omega, fun d hd => ?_⟩
  simp only [Option.some.injEq] at hd
  subst hd
  have htl' : (so.view t.octets).val.length = (so.view octets).length := by rw [hto]
  refine ⟨?_, ⟨⟨hth.self, ?_, ?_, ?_, fun m h => absurd h (by simp),
    by show 1 ≤ limits.name_index.octets_max.val; omega⟩, fun _ => Nat.le_refl _,
    fun m h => absurd h (by simp)⟩, rfl, hto⟩
  · simp [ctxOf, Hpack.Ctx.initial, hte]
  · show Hpack.tableSize (tableOf t) ≤ limit.val
    rw [hte]; exact Nat.zero_le _
  · show limit.val ≤ (so.view t.octets).val.length; simp only [Slice.length] at big htl'; omega
  · show limit.val ≤ (so.view t.octets).val.length; simp only [Slice.length] at big htl'; omega

/-! ## Bounds -/

/-- The table never exceeds its maximum size, the maximum size never
exceeds the room the table was made with, and with no reduction pending
(after every decoded block) the maximum size is at most the limit, the last
acknowledged SETTINGS_HEADER_TABLE_SIZE. -/
theorem table_bound (d : decoder.Decoder O R) (hd : DecoderHolds d) :
    Hpack.tableSize (ctxOf d).table ≤ (ctxOf d).maxSize ∧
      (ctxOf d).maxSize ≤ (so.view d.table.octets).val.length ∧
      (ctxOf d).limit ≤ (so.view d.table.octets).val.length ∧
      ((ctxOf d).pendingMin = none → (ctxOf d).maxSize ≤ (ctxOf d).limit) := by
  refine ⟨hd.size, hd.max_room, hd.limit_room, fun h => hd.settled ?_⟩
  simpa [ctxOf] using h

end HpackRefines
