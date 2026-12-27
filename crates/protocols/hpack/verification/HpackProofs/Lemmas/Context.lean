module

public import HpackProofs.Effect.Strings
public import HpackProofs.Effect.TableEvict

@[expose] public section

set_option autoImplicit false

/-! # The decoding context

Pure definitions and invariants for `decoder::Decoder` as `Hpack.Ctx`:
`tableOf`, `limitsOf`, `ctxOf`, `BlockHolds`, and `DecoderHolds`. Effect
lemmas live in `HpackProofs.Effect.Context`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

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
    rcases hcase with ⟨hle, hn⟩ | hsome
    · omega
    · casesm* ∃ _, _
      casesm* _ ∧ _
      rename_i row e hrow he hrh
      simp only [Option.some.injEq] at hrow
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

theorem cast_usize_u64 (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  have := UScalar.cast_inBounds_spec .Usize x (by rw [UScalar.max_USize_eq]; exact h)
  simpa [lift] using this

theorem DecoderHolds.block {d : decoder.Decoder O R} (h : DecoderHolds d) : BlockHolds d :=
  h.toBlockHolds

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
