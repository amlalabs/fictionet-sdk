module

public import QpackRefines.Ring
public import QpackRefines.HeldRows
public import QpackRefines.HeldView
public import QpackRefines.Read
public import QpackRefines.Prefix

@[expose] public section

set_option autoImplicit false

/-! # The decoder and the spec's decoder state

`DecoderHolds d st`: the translated decoder `d` is the spec's decoder state
`st` (RFC 9204 sections 2.1 to 2.2 and 3.2). Its table is `st.table` on the
ring (entries newest first, the capacity, the insert count), its settings are
the ones `st` advertised, and its held rows are `st.blocked` without the
representations, which the caller keeps. The feedback the decoder owes
(`knownReceived`, `toAck`, `abandoned`) is the caller's to send and is not
part of the decoder. The insert count stays below 2^62: reaching it would
take 2^62 inserts of at least two octets each. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

/-- The policy the decoder's `Excess` is. -/
def policyOf : decoder.Excess → Qpack.DecoderPolicy
  | .Accept => ⟨false⟩
  | .Reject => ⟨true⟩

/-- The largest insert count the decoder is proved for. -/
abbrev insertedMax : Nat := 2 ^ 62

/-- A section prefix the decoder computed: its Required Insert Count is at
most the insert count plus MaxEntries, and its Base at most that plus a
62-bit Delta Base. -/
def PrefixOk (p : decoder.Prefix) : Prop :=
  p.required.val < 2 ^ 63 ∧ p.base.val < 2 ^ 63 + 2 ^ 62

structure DecoderHolds (d : decoder.Decoder) (st : Qpack.DecoderState) : Prop where
  table : HpackRefines.TableHolds d.table (ringOf st.table)
  room : d.table.octets.length = d.max_capacity.val
  scratch : d.scratch.length = d.max_capacity.val
  max : d.max_capacity.val = st.maxTableCapacity
  capacity : d.capacity.val = st.table.capacity
  capacity_le : st.table.capacity ≤ st.maxTableCapacity
  size_le : st.table.size ≤ st.table.capacity
  inserted : d.inserted.val = st.table.insertCount
  inserted_lt : st.table.insertCount < insertedMax
  live : st.table.entries.length ≤ st.table.insertCount
  blocked : d.blocked_streams.val = st.blockedStreams
  held : HeldOk d
  rows : HeldMatch (rows d) st.blocked
  limits : Valid d.limits
  held_room : d.held.length < Usize.max
  held_bounds : ∀ r ∈ QpackRefines.rows d, PrefixOk ⟨r.required, r.base⟩

/-- The scope of a decoder failure as the spec's error. -/
def scopeError : decoder.Scope → Qpack.QpackError
  | .Connection => Qpack.dfConnection
  | .Stream => ⟨.decompressionFailed, .stream⟩
  | .Either => Qpack.dfEither

def isRequest : decoder.Carrier → Bool
  | .Request => true
  | .Push => false

theorem section_fail_spec (f : decoder.Fail) (c : decoder.Carrier) :
    ∃ s, decoder.section_fail f c = ok s ∧
      scopeError s = Qpack.sectionFail (failOf f) (isRequest c) := by
  cases f <;> cases c <;> exact ⟨_, rfl, rfl⟩

/-- The entry a dynamic absolute index names. -/
theorem getAbs_ring (t : Qpack.DynTable) (a : Nat) (ha : a < t.insertCount) :
    (t.getAbs a).map entryField = (ringOf t)[t.insertCount - 1 - a]? := by
  rw [Qpack.DynTable.getAbs_eq_entry, ite_eq_left ha]
  simp [ringOf]


/-- `Decoder::new`: a decoder that advertised `max` and `blocked`, with valid
limits and room for `held` sections, is the spec's initial decoder state; with
invalid limits it is refused. -/
theorem new_spec (max blocked held : Usize) (L : decoder.Limits) (x : decoder.Excess)
    (hmax : max.val / 32 + 1 ≤ Usize.max) (hheld : held.val < Usize.max) :
    ∃ r, decoder.Decoder.new max blocked held L x = ok r ∧
      match r with
      | none => ¬ Valid L
      | some d => d.limits = L ∧ d.excess = x ∧ d.held.length = held.val ∧
          DecoderHolds d (Qpack.DecoderState.initial max.val blocked.val) := by
  unfold decoder.Decoder.new
  by_cases h9 : L.octets_max < 9#usize
  · simp only [h9, ↓reduceIte]
    refine ⟨_, rfl, fun hv => ?_⟩
    have := (UScalar.lt_equiv _ _).mp h9
    have := hv.1
    simp at *; omega
  · simp only [h9, ↓reduceIte]
    have h9' : 9 ≤ L.octets_max.val := by
      have : ¬ L.octets_max.val < 9 := fun z => h9 ((UScalar.lt_equiv _ _).mpr (by simpa using z))
      omega
    obtain ⟨m2, hm2, hm2v⟩ := ok_of_spec (Usize.sub_spec (x := core.num.Usize.MAX) (y := 2#usize)
      (by simp [core.num.Usize.MAX]; scalar_tac))
    simp only [hm2, bind_ok]
    by_cases hbig : L.octets_max > m2
    · simp only [hbig, ↓reduceIte]
      refine ⟨_, rfl, fun hv => ?_⟩
      have := (UScalar.lt_equiv _ _).mp hbig
      have := hv.2
      simp [core.num.Usize.MAX] at hm2v
      omega
    · simp only [hbig, ↓reduceIte]
      have hvalid : Valid L := by
        refine ⟨h9', ?_⟩
        have : ¬ m2.val < L.octets_max.val := fun z => hbig ((UScalar.lt_equiv _ _).mpr z)
        simp [core.num.Usize.MAX] at hm2v
        omega
      obtain ⟨t, ht, htv, htl⟩ := ok_of_spec (HpackRefines.table_new_spec max hmax)
      simp only [ht, bind_ok]
      obtain ⟨v, hv, -, hvl⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 max rfl)
      simp only [hv, bind_ok]
      obtain ⟨w, hw, -, hwl⟩ := ok_of_spec (alloc.vec.from_elem_spec
        decoder.Held.Insts.CoreCloneClone ⟨0#u64, 0#u64, 0#u64⟩ held rfl)
      simp only [hw, bind_ok]
      refine ⟨_, rfl, rfl, rfl, hwl, ?_⟩
      exact {
        table := htv
        room := htl
        scratch := hvl
        max := rfl
        capacity := rfl
        capacity_le := Nat.zero_le _
        size_le := by simp [Qpack.DynTable.size_eq_sum, Qpack.DecoderState.initial]
        inserted := rfl
        inserted_lt := by simp [insertedMax, Qpack.DecoderState.initial]
        live := Nat.le_refl _
        blocked := rfl
        held := by simp [HeldOk]
        rows := by simp [rows]; rfl
        limits := hvalid
        held_room := by rw [hwl]; exact hheld
        held_bounds := by simp [rows] }

end QpackRefines
