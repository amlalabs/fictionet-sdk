module

public import HpackProofs.Lemmas.Context
public import HpackProofs.Lemmas.Progress

@[expose] public section

set_option autoImplicit false

/-! # One representation

`Decoder::representation` reads one representation (RFC 7541 section 6)
from the cursor and applies it: `representation_spec` says what it gives
against `Hpack.Reference.readRep` and `Hpack.step`. On success the arena
holds one field more (or the same for a size update) and the decoder is the
context `step` gives. A decoding error means the representation does not
read or does not apply. A full arena means that, or that its field does not
fit what is left of the budget. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

theorem tableSize_evictTo_le (m : Nat) (es : List Hpack.Field) :
    Hpack.tableSize (Hpack.evictTo m es) ≤ m :=
  Hpack.evictTo_fits m es

theorem tableSize_insertEntry_le (m : Nat) (e : Hpack.Field) (es : List Hpack.Field) :
    Hpack.tableSize (Hpack.insertEntry m e es) ≤ m := by
  unfold Hpack.insertEntry
  split
  · have := tableSize_evictTo_le (m - Hpack.entrySize e) es
    have e1 : Hpack.tableSize (e :: Hpack.evictTo (m - Hpack.entrySize e) es) =
        Hpack.entrySize e + Hpack.tableSize (Hpack.evictTo (m - Hpack.entrySize e) es) := by
      simp [Hpack.tableSize]
    omega
  · simp [Hpack.tableSize]

/-- What one representation may end with (see the module comment). -/
def RepResult (L : Hpack.Limits) (first started met : Bool) (c : Hpack.Ctx) (here : Hpack.Bytes)
    (budget : Nat) (done : List Hpack.Decoded) (c' : Hpack.Ctx) (after : Hpack.Bytes)
    (started' met' : Bool) (out' : decoder.Fields) :
    core.result.Result Unit decoder.DecodeError → Prop
  | .Ok () => ∃ r o, Hpack.Reference.readRep L started here = some (r, after) ∧
      Hpack.step c r = some (o, c') ∧ Arena out' (done ++ o.toList) [] ∧
      started' = (started || !r.isSizeUpdate) ∧ met' = metAfter first r c.pendingMin met
  | .Err .Compression => Hpack.Reference.readRep L started here = none ∨
      ∃ r rest, Hpack.Reference.readRep L started here = some (r, rest) ∧ Hpack.step c r = none
  | .Err .TooLarge => (Hpack.Reference.readRep L started here = none ∨
      ∃ r rest, Hpack.Reference.readRep L started here = some (r, rest) ∧ Hpack.step c r = none) ∨
      ∃ r rest o c'', Hpack.Reference.readRep L started here = some (r, rest) ∧
        Hpack.step c r = some (some o, c'') ∧ budget - charge done < Hpack.entrySize o.field

/-! ## `readRep` by the first octet -/

theorem readRep_indexed (L : Hpack.Limits) (started : Bool) (b : U8) (tl : Hpack.Bytes)
    (h : 128 ≤ b.val) :
    Hpack.Reference.readRep L started (oct b :: tl) =
      match Hpack.Reference.readInt L .fieldIndex 7 (oct b :: tl) with
      | none => none
      | some (i, rest) => if i = 0 then none else some (.indexed i, rest) := by
  rw [Hpack.Reference.readRep_cons, PrefixIntRefines.oct_toNat, ite_eq_left h]
  rfl

theorem readRep_update (L : Hpack.Limits) (started : Bool) (b : U8) (tl : Hpack.Bytes)
    (h1 : 32 ≤ b.val) (h2 : b.val < 64) :
    Hpack.Reference.readRep L started (oct b :: tl) =
      if started then none else
        match Hpack.Reference.readInt L .maxSize 5 (oct b :: tl) with
        | none => none
        | some (m, rest) => some (.sizeUpdate m, rest) := by
  rw [Hpack.Reference.readRep_cons, PrefixIntRefines.oct_toNat, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h1]
  rfl

/-- The literal kind a first octet below 128 and outside the size updates
starts, and its prefix. -/
def kindOf (v : Nat) : Hpack.LitKind :=
  if 64 ≤ v then .incremental else if 16 ≤ v then .neverIndexed else .withoutIndexing

theorem readRep_literal (L : Hpack.Limits) (started : Bool) (b : U8) (tl : Hpack.Bytes)
    (h1 : b.val < 128) (h2 : 64 ≤ b.val ∨ b.val < 32) :
    Hpack.Reference.readRep L started (oct b :: tl) =
      Hpack.Reference.readLiteral L (kindOf b.val) (oct b :: tl) := by
  rw [Hpack.Reference.readRep_cons, PrefixIntRefines.oct_toNat, ite_eq_right (by omega)]
  unfold kindOf
  by_cases h64 : 64 ≤ b.val
  · rw [ite_eq_left h64, ite_eq_left h64]
  · rw [ite_eq_right h64, ite_eq_right h64, ite_eq_right (by omega)]
    by_cases h16 : 16 ≤ b.val
    · rw [ite_eq_left h16, ite_eq_left h16]
    · rw [ite_eq_right h16, ite_eq_right h16]

/-- The octets from a position inside the block. -/
theorem here_cons (block : Slice U8) (pos : Usize) (h : pos.val < block.length) :
    octs (block.val.drop pos.val) = oct block.val[pos.val] :: octs (block.val.drop (pos.val + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

/-! ## Size updates -/

theorem cast_usize_le (x : U64) (y : Usize) (h : x.val ≤ y.val) : (UScalar.cast .Usize x).val = x.val :=
  cast_usize_u64 x (by have : y.val ≤ Usize.max := by scalar_tac
                       omega)

theorem size_update_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8)
    (cursor : decoder.Cursor) (out : decoder.Fields) {done : List Hpack.Decoded}
    (ha : Arena out done []) (hat : cursor.at.val < block.length)
    (hb1 : 32 ≤ block.val[cursor.at.val].val) (hb2 : block.val[cursor.at.val].val < 64) :
    ∃ r d' cursor', decoder.Decoder.size_update so.r so.m sr.r sr.m d block cursor = ok (r, d', cursor') ∧
      RepResult (limitsOf d.limits) (decide (cursor.at.val = 0)) cursor.started cursor.met (ctxOf d)
        (octs (block.val.drop cursor.at.val)) out.budget.val done (ctxOf d')
        (octs (block.val.drop cursor'.at.val)) cursor'.started cursor'.met out r ∧
      (r = .Ok () → BlockHolds d' ∧ d'.limit = d.limit ∧ d'.pending_min = d.pending_min ∧
        d'.limits = d.limits ∧ (cursor'.met = true → d'.max_size.val ≤ d'.limit.val) ∧
        cursor.at.val < cursor'.at.val ∧ cursor'.at.val ≤ block.length) := by
  have hcons := here_cons block cursor.at hat
  have hrep := readRep_update (limitsOf d.limits) cursor.started block.val[cursor.at.val]
    (octs (block.val.drop (cursor.at.val + 1))) hb1 hb2
  rw [← hcons] at hrep
  unfold decoder.Decoder.size_update
  cases hs : cursor.started with
  | true =>
    simp only [↓reduceIte]
    refine ⟨_, _, _, rfl, ?_⟩; refine ⟨Or.inl ?_, fun h => by cases h⟩
    rw [hs] at hrep; rw [hrep]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs] at hrep
    simp only [Bool.false_eq_true, ↓reduceIte] at hrep
    obtain ⟨ri, hri, hres⟩ := read_integer_spec (limitsOf d.limits) .maxSize block cursor.at 5#u8
      Hpack.Reference.N5 rfl d.limits.max_size rfl rfl (by simp only [Slice.length] at hat; omega)
    simp only [hri, bind_ok]
    cases ri with
    | Err e =>
      obtain ⟨rfl, hnone⟩ := hres
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
      refine ⟨_, _, _, rfl, ?_⟩; refine ⟨Or.inl ?_, fun h => by cases h⟩
      rw [hrep]
      show (match Hpack.Reference.readInt (limitsOf d.limits) .maxSize Hpack.Reference.N5.n _ with
        | none => none | some (m, rest) => some (Hpack.Rep.sizeUpdate m, rest)) = none
      rw [hnone]
    | Ok p =>
      obtain ⟨v, p1⟩ := p
      obtain ⟨hint, hlt1, hle1⟩ := hres
      simp only [Library.result_branch_ok, bind_ok, uncurry_apply_pair, lift]
      have hrd : Hpack.Reference.readRep (limitsOf d.limits) false
          (octs (block.val.drop cursor.at.val)) =
          some (.sizeUpdate v.val, octs (block.val.drop p1.val)) := by
        rw [hrep]
        show (match Hpack.Reference.readInt (limitsOf d.limits) .maxSize Hpack.Reference.N5.n _ with
          | none => none | some (m, rest) => some (Hpack.Rep.sizeUpdate m, rest)) = _
        rw [hint]
      have hlim : (UScalar.cast .U64 d.limit).val = d.limit.val := cast_u64_usize d.limit
      by_cases big : v.val > d.limit.val
      · have c : v > UScalar.cast .U64 d.limit := (UScalar.lt_equiv _ _).mpr (by omega)
        simp only [c, ↓reduceIte]
        refine ⟨_, _, _, rfl, ?_⟩; refine ⟨Or.inr ⟨_, _, hrd, ?_⟩, fun h => by cases h⟩
        simp only [Hpack.step]
        rw [ite_eq_right_iff]
        intro h
        simp only [ctxOf] at h
        omega
      have c : ¬ v > UScalar.cast .U64 d.limit := fun c => big (by
        have := (UScalar.lt_equiv _ _).mp c; omega)
      simp only [c, ↓reduceIte]
      have hsz := cast_usize_le v d.limit (by omega)
      obtain ⟨t', het, hht, hlen⟩ := ok_of_spec (table_evict_to_spec hd.table (UScalar.cast .Usize v))
      have hmeets : ∀ m : Option Usize, decoder.meets m (UScalar.cast .Usize v) =
          ok (meetsSpec (m.map (·.val)) v.val) := by
        intro m
        cases m with
        | none => rfl
        | some least =>
          simp only [decoder.meets, Option.map_some, meetsSpec, ok.injEq]
          rw [decide_eq_decide]; rw [UScalar.le_equiv, hsz]
      have hte := hht.tableOf_eq
      have hstep : Hpack.step (ctxOf d) (.sizeUpdate v.val) = some (none,
          ctxOf { d with table := t', max_size := UScalar.cast .Usize v }) := by
        simp only [Hpack.step, ctxOf, hte, hsz]
        simp only [show v.val ≤ d.limit.val by omega, ↓reduceIte]
      have hholds : BlockHolds { d with table := t', max_size := UScalar.cast .Usize v } := by
        refine ⟨hht.self, ?_, ?_, ?_, hd.pending_le, hd.one⟩
        · show Hpack.tableSize (tableOf t') ≤ (UScalar.cast .Usize v).val
          rw [hte, hsz]; exact tableSize_evictTo_le _ _
        · show (UScalar.cast .Usize v).val ≤ (so.view t'.octets).val.length
          have := hd.limit_room; simp only [Slice.length] at hlen; omega
        · show d.limit.val ≤ (so.view t'.octets).val.length
          have := hd.limit_room; simp only [Slice.length] at hlen; omega
      by_cases h0 : cursor.at.val = 0
      · have c0 : cursor.at = 0#usize := UScalar.val_eq_imp _ _ (by rw [h0]; rfl)
        simp only [c0, ↓reduceIte, hmeets, het, bind_ok]
        rw [c0] at hrd hlt1
        refine ⟨_, _, _, rfl, ?_⟩; refine ⟨⟨.sizeUpdate v.val, none, hrd, hstep, by simpa using ha, ?_, ?_⟩,
          fun _ => ⟨hholds, rfl, rfl, rfl, fun _ => by show (UScalar.cast .Usize v).val ≤ d.limit.val; omega, hlt1, hle1⟩⟩
        · simp [Hpack.Rep.isSizeUpdate]
        · simp [metAfter, ctxOf]
      · have c0 : ¬ cursor.at = 0#usize := fun e => h0 (by rw [e]; rfl)
        simp only [c0, ↓reduceIte, het, bind_ok]
        refine ⟨_, _, _, rfl, ?_⟩; refine ⟨⟨.sizeUpdate v.val, none, hrd, hstep, by simpa using ha, ?_, ?_⟩,
          fun _ => ⟨hholds, rfl, rfl, rfl, fun _ => by show (UScalar.cast .Usize v).val ≤ d.limit.val; omega, hlt1, hle1⟩⟩
        · simp [Hpack.Rep.isSizeUpdate]
        · simp [h0, metAfter]

/-! ## Indexed fields -/

theorem pending_split (a b : List UInt8) (nv : Bool) : pending (a ++ b) a.length nv = ⟨⟨a, b⟩, nv⟩ := by
  simp [pending]

theorem lookup_zero (dyn : List Hpack.Field) : Hpack.lookup dyn 0 = none := by
  simp [Hpack.lookup]

theorem flat_le_charge (done : List Hpack.Decoded) : (flat done).length ≤ charge done := by
  have := flat_length_add done; omega

theorem indexed_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8)
    (cursor : decoder.Cursor) (out : decoder.Fields) {done : List Hpack.Decoded}
    (ha : Arena out done []) (hat : cursor.at.val < block.length)
    (hb : 128 ≤ block.val[cursor.at.val].val) (s0 : Bool) (hst : cursor.started = true) :
    ∃ r cursor' out', decoder.Decoder.indexed so.r so.m sr.r sr.m d block cursor out = ok (r, cursor', out') ∧
      out'.budget = out.budget ∧ FieldsHolds out' ∧
      RepResult (limitsOf d.limits) (decide (cursor.at.val = 0)) s0 cursor.met (ctxOf d)
        (octs (block.val.drop cursor.at.val)) out.budget.val done (ctxOf d)
        (octs (block.val.drop cursor'.at.val)) cursor'.started cursor'.met out' r ∧
      (r = .Ok () → cursor.at.val < cursor'.at.val ∧ cursor'.at.val ≤ block.length ∧ cursor'.met = cursor.met) := by
  have hcons := here_cons block cursor.at hat
  have hrep := readRep_indexed (limitsOf d.limits) s0 block.val[cursor.at.val]
    (octs (block.val.drop (cursor.at.val + 1))) hb
  rw [← hcons] at hrep
  have hu := ha.used
  unfold decoder.Decoder.indexed
  obtain ⟨ri, hri, hres⟩ := read_integer_spec (limitsOf d.limits) .fieldIndex block cursor.at 7#u8
    Hpack.Reference.N7 rfl d.limits.field_index rfl rfl (by simp only [Slice.length] at hat; omega)
  simp only [hri, bind_ok]
  cases ri with
  | Err e =>
    obtain ⟨rfl, hnone⟩ := hres
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    refine ⟨_, _, _, rfl, ?_⟩; refine ⟨rfl, ha.holds, Or.inl ?_, fun h => by cases h⟩
    rw [hrep]
    show (match Hpack.Reference.readInt (limitsOf d.limits) .fieldIndex Hpack.Reference.N7.n _ with
      | none => none | some (i, rest) => if i = 0 then none else some (Hpack.Rep.indexed i, rest)) = none
    rw [hnone]
  | Ok p =>
    obtain ⟨i, p1⟩ := p
    obtain ⟨hint, hlt1, hle1⟩ := hres
    simp only [Library.result_branch_ok, bind_ok, uncurry_apply_pair]
    have hrd : i.val ≠ 0 → Hpack.Reference.readRep (limitsOf d.limits) s0
        (octs (block.val.drop cursor.at.val)) =
        some (.indexed i.val, octs (block.val.drop p1.val)) := by
      intro h0
      rw [hrep]
      show (match Hpack.Reference.readInt (limitsOf d.limits) .fieldIndex Hpack.Reference.N7.n _ with
        | none => none | some (i, rest) => if i = 0 then none else some (Hpack.Rep.indexed i, rest)) = _
      rw [hint]; simp only [h0, ↓reduceIte]
    have hr0 : i.val = 0 → Hpack.Reference.readRep (limitsOf d.limits) s0
        (octs (block.val.drop cursor.at.val)) = none := by
      intro h0
      rw [hrep]
      show (match Hpack.Reference.readInt (limitsOf d.limits) .fieldIndex Hpack.Reference.N7.n _ with
        | none => none | some (i, rest) => if i = 0 then none else some (Hpack.Rep.indexed i, rest)) = _
      rw [hint]; simp only [h0, ↓reduceIte]
    obtain ⟨r1, out1, hpi, hb1, ha1, hres1⟩ := put_indexed_spec d hd.table i true out ha
    simp only [hpi, bind_ok, uncurry_apply_pair]
    rcases r1 with n | e1
    · obtain ⟨e, hl, hn, ha1'⟩ := hres1
      have hi0 : i.val ≠ 0 := fun h0 => by rw [h0, lookup_zero] at hl; cases hl
      simp only [List.nil_append, ↓reduceIte] at ha1'
      obtain ⟨r2, out2, hcl, hb2, hcase⟩ := close_spec out1 out.used n false ha1'
        (by rw [hu]; simp) (by rw [hn]; simp)
      simp only [hcl, bind_ok, uncurry_apply_pair]
      have hstep : Hpack.step (ctxOf d) (.indexed i.val) = some (some ⟨e, false⟩, ctxOf d) := by
        simp only [Hpack.step]; show (Hpack.lookup (tableOf d.table) i.val).map _ = _; rw [hl]; rfl
      rcases hcase with ⟨hfit, rfl, ha2⟩ | ⟨hov, rfl, rfl⟩
      · refine ⟨_, _, _, rfl, ?_⟩; refine ⟨hb2.trans hb1, ha2.holds, ⟨_, some ⟨e, false⟩, hrd hi0, hstep, ?_,
          by simp [hst, Hpack.Rep.isSizeUpdate], by simp [metAfter]⟩, fun _ => ⟨hlt1, hle1, rfl⟩⟩
        rw [hn, pending_split] at ha2
        simpa using ha2
      · refine ⟨_, _, _, rfl, ?_⟩; refine ⟨hb1, ha1'.holds,
          Or.inr ⟨_, _, ⟨e, false⟩, ctxOf d, hrd hi0, hstep, ?_⟩, fun h => by cases h⟩
        rw [hb1] at hov
        simp only [List.length_append, Hpack.entrySize] at hov ⊢
        omega
    · obtain ⟨c1, ha1c⟩ := ha1
      cases e1 with
      | Compression =>
        simp only
        refine ⟨_, _, _, rfl, ?_⟩; refine ⟨hb1, ha1c.holds, ?_, fun h => by cases h⟩
        have hl : Hpack.lookup (tableOf d.table) i.val = none := hres1
        by_cases hi0 : i.val = 0
        · exact Or.inl (hr0 hi0)
        · refine Or.inr ⟨_, _, hrd hi0, ?_⟩
          simp only [Hpack.step]; show (Hpack.lookup (tableOf d.table) i.val).map _ = _; rw [hl]; rfl
      | TooLarge =>
        simp only
        refine ⟨_, _, _, rfl, ?_⟩; refine ⟨hb1, ha1c.holds, ?_, fun h => by cases h⟩
        obtain ⟨e, hl, hov⟩ := hres1
        have hi0 : i.val ≠ 0 := fun h0 => by rw [h0, lookup_zero] at hl; cases hl
        refine Or.inr ⟨_, _, ⟨e, false⟩, ctxOf d, hrd hi0, ?_, ?_⟩
        · simp only [Hpack.step]; show (Hpack.lookup (tableOf d.table) i.val).map _ = _; rw [hl]; rfl
        · have := flat_le_charge done
          simp only [↓reduceIte, List.length_nil, Hpack.entrySize] at hov ⊢
          omega

/-! ## Literal fields, at the level of the spec -/

/-- A literal's name and the octets after it: the string after a zero
index, else the name of the entry the index names. -/
def nameRead (L : Hpack.Limits) (dyn : List Hpack.Field) (i : Nat) (rest : Hpack.Bytes) :
    Option (Hpack.Bytes × Hpack.Bytes) :=
  if i = 0 then Hpack.Reference.readStr L rest else (Hpack.lookup dyn i).map fun e => (e.name, rest)

/-- What `step` gives for a literal of kind `k` with name `nm` and value `v`. -/
def litStep (k : Hpack.LitKind) (c : Hpack.Ctx) (nm v : Hpack.Bytes) : Option Hpack.Decoded × Hpack.Ctx :=
  (some ⟨⟨nm, v⟩, k = .neverIndexed⟩,
    if k = .incremental then { c with table := Hpack.insertEntry c.maxSize ⟨nm, v⟩ c.table } else c)

theorem lit_read (L : Hpack.Limits) (k : Hpack.LitKind) (c : Hpack.Ctx) (here : Hpack.Bytes) (i : Nat)
    (R1 : Hpack.Bytes) (hi : Hpack.Reference.readInt L .nameIndex k.prefixBits here = some (i, R1))
    (nm A v last : Hpack.Bytes) (hn : nameRead L c.table i R1 = some (nm, A))
    (hv : Hpack.Reference.readStr L A = some (v, last)) :
    ∃ rep, Hpack.Reference.readLiteral L k here = some (rep, last) ∧
      Hpack.step c rep = some (litStep k c nm v) ∧ rep.isSizeUpdate = false := by
  rw [Hpack.Reference.readLiteral_eq, hi]
  simp only
  unfold nameRead at hn
  by_cases h0 : i = 0
  · simp only [h0, ↓reduceIte] at hn ⊢
    rw [hn]; simp only; rw [hv]
    refine ⟨_, rfl, ?_, rfl⟩
    simp [Hpack.step, litStep]
  · simp only [h0, ↓reduceIte] at hn ⊢
    cases hl : Hpack.lookup c.table i with
    | none => rw [hl] at hn; cases hn
    | some e =>
      rw [hl] at hn
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      rw [hv]
      refine ⟨_, rfl, ?_, rfl⟩
      simp [Hpack.step, litStep, hl]

theorem lit_value_none (L : Hpack.Limits) (k : Hpack.LitKind) (c : Hpack.Ctx) (here : Hpack.Bytes)
    (i : Nat) (R1 : Hpack.Bytes)
    (hi : Hpack.Reference.readInt L .nameIndex k.prefixBits here = some (i, R1))
    (nm A : Hpack.Bytes) (hn : nameRead L c.table i R1 = some (nm, A))
    (hv : Hpack.Reference.readStr L A = none) :
    Hpack.Reference.readLiteral L k here = none := by
  rw [Hpack.Reference.readLiteral_eq, hi]
  simp only
  unfold nameRead at hn
  by_cases h0 : i = 0
  · simp only [h0, ↓reduceIte] at hn ⊢; rw [hn]; simp only; rw [hv]
  · simp only [h0, ↓reduceIte] at hn ⊢
    cases hl : Hpack.lookup c.table i with
    | none => rw [hl] at hn; cases hn
    | some e =>
      rw [hl] at hn
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      rw [hv]

theorem lit_name_none (L : Hpack.Limits) (k : Hpack.LitKind) (c : Hpack.Ctx) (here : Hpack.Bytes)
    (i : Nat) (R1 : Hpack.Bytes)
    (hi : Hpack.Reference.readInt L .nameIndex k.prefixBits here = some (i, R1))
    (hn : nameRead L c.table i R1 = none) :
    Hpack.Reference.readLiteral L k here = none ∨ ∃ rep rest,
      Hpack.Reference.readLiteral L k here = some (rep, rest) ∧ Hpack.step c rep = none := by
  rw [Hpack.Reference.readLiteral_eq, hi]
  simp only
  unfold nameRead at hn
  by_cases h0 : i = 0
  · simp only [h0, ↓reduceIte] at hn ⊢; rw [hn]; exact Or.inl rfl
  · simp only [h0, ↓reduceIte] at hn ⊢
    cases hv : Hpack.Reference.readStr L R1 with
    | none => exact Or.inl rfl
    | some q =>
      obtain ⟨v, last⟩ := q
      refine Or.inr ⟨_, _, rfl, ?_⟩
      simp only [Hpack.step]
      rw [show Hpack.lookup c.table i = none by
        cases hl : Hpack.lookup c.table i with
        | none => rfl
        | some e => rw [hl] at hn; cases hn]
      rfl

/-! ## A literal's name -/

/-- What reading a literal's name into the arena may end with. -/
def NameResult (L : Hpack.Limits) (dyn : List Hpack.Field) (i : Nat) (block : Slice U8) (p1 : Nat)
    (budget used : Nat) (done : List Hpack.Decoded) (out' : decoder.Fields) :
    core.result.Result (Usize × Usize) decoder.DecodeError → Prop
  | .Ok (n, p2) => ∃ nm, nameRead L dyn i (octs (block.val.drop p1)) =
      some (nm, octs (block.val.drop p2.val)) ∧ n.val = nm.length ∧ Arena out' done nm ∧
      p1 ≤ p2.val ∧ p2.val ≤ block.length
  | .Err .Compression => nameRead L dyn i (octs (block.val.drop p1)) = none
  | .Err .TooLarge => nameRead L dyn i (octs (block.val.drop p1)) = none ∨
      ∃ nm A, nameRead L dyn i (octs (block.val.drop p1)) = some (nm, A) ∧ budget < used + nm.length

theorem name_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8) (i : U64) (p1 : Usize)
    (out : decoder.Fields) {done : List Hpack.Decoded} (ha : Arena out done [])
    (hp1 : p1.val ≤ block.length) :
    ∃ r out', decoder.Decoder.name so.r so.m sr.r sr.m d block i p1 out = ok (r, out') ∧ out'.budget = out.budget ∧
      FieldsHolds out' ∧
      NameResult (limitsOf d.limits) (tableOf d.table) i.val block p1.val out.budget.val
        (flat done).length done out' r := by
  unfold decoder.Decoder.name
  have hu := ha.used
  by_cases h0 : i.val = 0
  · have c : i = 0#u64 := UScalar.val_eq_imp _ _ (by rw [h0]; rfl)
    simp only [c, ↓reduceIte]
    obtain ⟨r1, out1, hrs, hb1, ⟨c1, ha1⟩, hres⟩ := read_string_spec (limitsOf d.limits) block p1
      d.limits.string_length rfl rfl out hp1 ha
    simp only [hrs, bind_ok, uncurry_apply_pair]
    have hn : nameRead (limitsOf d.limits) (tableOf d.table) i.val (octs (block.val.drop p1.val)) =
        Hpack.Reference.readStr (limitsOf d.limits) (octs (block.val.drop p1.val)) := by
      simp [nameRead, h0]
    rw [c] at hn
    rcases r1 with e | e1
    · obtain ⟨s, hs, has, hlt, hle⟩ := hres
      have hu1 := has.used
      obtain ⟨n, hn1, hnv, -⟩ := ok_of_spec (Usize.sub_spec (x := out1.used) (y := out.used)
        (by simp only [List.nil_append, List.length_nil, Nat.add_zero] at hu hu1; omega))
      simp only [hn1, bind_ok]
      refine ⟨_, _, rfl, hb1, has.holds, s, by rw [hn, hs], by simp only [List.nil_append, List.length_nil, Nat.add_zero] at hu hu1; omega,
        by simpa using has, by omega, hle⟩
    · cases e1 with
      | Compression =>
        refine ⟨_, _, rfl, hb1, ha1.holds, ?_⟩
        show nameRead _ _ _ _ = none
        rw [hn]; exact hres
      | TooLarge =>
        refine ⟨_, _, rfl, hb1, ha1.holds, ?_⟩
        rcases hres with h | ⟨s, r', hs, hov⟩
        · exact Or.inl (by rw [hn]; exact h)
        · exact Or.inr ⟨s, r', by rw [hn, hs], by simpa using hov⟩
  · have c : ¬ i = 0#u64 := fun e => h0 (by rw [e]; rfl)
    simp only [c, ↓reduceIte]
    obtain ⟨r1, out1, hpi, hb1, ⟨c1, ha1⟩, hres⟩ := put_indexed_spec d hd.table i false out ha
    simp only [hpi, bind_ok, uncurry_apply_pair]
    have hn : nameRead (limitsOf d.limits) (tableOf d.table) i.val (octs (block.val.drop p1.val)) =
        (Hpack.lookup (tableOf d.table) i.val).map fun e => (e.name, octs (block.val.drop p1.val)) := by
      simp [nameRead, h0]
    rcases r1 with n | e1
    · obtain ⟨e, hl, hnv, has⟩ := hres
      refine ⟨_, _, rfl, hb1, has.holds, e.name, by rw [hn, hl]; rfl, hnv,
        by simpa using has, Nat.le_refl _, hp1⟩
    · cases e1 with
      | Compression =>
        refine ⟨_, _, rfl, hb1, ha1.holds, ?_⟩
        show nameRead _ _ _ _ = none
        rw [hn, show Hpack.lookup (tableOf d.table) i.val = none from hres]; rfl
      | TooLarge =>
        refine ⟨_, _, rfl, hb1, ha1.holds, Or.inr ?_⟩
        obtain ⟨e, hl, hov⟩ := hres
        refine ⟨e.name, _, by rw [hn, hl]; rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil] at hov
        omega

/-! ## Literal fields -/

/-- The Rust indexing of a literal kind. -/
def ixOf : Hpack.LitKind → hpack.Indexing
  | .incremental => .Incremental
  | .withoutIndexing => .Without
  | .neverIndexed => .Never

/-- The field the arena holds last, read back from its octets as the table
insertion reads it. -/
theorem last_field (f : decoder.Fields) (done : List Hpack.Decoded) (nm v : List UInt8) (nv : Bool)
    (h : Arena f (done ++ [⟨⟨nm, v⟩, nv⟩]) []) :
    octs ((f.octets.val.drop (flat done).length).take nm.length) = nm ∧
      octs ((f.octets.val.drop ((flat done).length + nm.length)).take v.length) = v := by
  have hc := h.content
  have hu := h.used
  unfold written at hc
  rw [flat_append, flat_singleton, List.append_nil] at hc
  simp only [flat_append, flat_singleton, List.length_append, List.length_nil, Nat.add_zero] at hu
  constructor
  · rw [octs_window _ f.used.val _ _ (by omega), hc]
    simp
  · rw [octs_window _ f.used.val _ _ (by omega), hc]
    simp

/-- The step of a literal of kind `k` with name `nm` and value `v`, as a
representation result, when its field is too large for what is left. -/
theorem lit_too_large (L : Hpack.Limits) (k : Hpack.LitKind) (c : Hpack.Ctx) (here : Hpack.Bytes)
    (started : Bool) (i : Nat) (R1 : Hpack.Bytes) (budget : Nat) (done : List Hpack.Decoded)
    (hrep : Hpack.Reference.readRep L started here = Hpack.Reference.readLiteral L k here)
    (hi : Hpack.Reference.readInt L .nameIndex k.prefixBits here = some (i, R1))
    (nm A v last : Hpack.Bytes) (hn : nameRead L c.table i R1 = some (nm, A))
    (hv : Hpack.Reference.readStr L A = some (v, last))
    (big : budget - charge done < nm.length + v.length + 32) :
    ∃ r rest o c'', Hpack.Reference.readRep L started here = some (r, rest) ∧
      Hpack.step c r = some (some o, c'') ∧ budget - charge done < Hpack.entrySize o.field := by
  obtain ⟨rep, hr, hs, -⟩ := lit_read L k c here i R1 hi nm A v last hn hv
  exact ⟨rep, last, _, _, by rw [hrep, hr], hs, big⟩

theorem literal_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8)
    (cursor : decoder.Cursor) (p : U8) (k : Hpack.LitKind) (hp : p.val = k.prefixBits)
    (out : decoder.Fields) {done : List Hpack.Decoded} (ha : Arena out done [])
    (hat : cursor.at.val < block.length) (s0 : Bool) (hst : cursor.started = true)
    (hrep : Hpack.Reference.readRep (limitsOf d.limits) s0 (octs (block.val.drop cursor.at.val)) =
      Hpack.Reference.readLiteral (limitsOf d.limits) k (octs (block.val.drop cursor.at.val))) :
    ∃ r d' cursor' out', decoder.Decoder.literal so.r so.m sr.r sr.m d block cursor p (ixOf k) out =
        ok (r, d', cursor', out') ∧
      out'.budget = out.budget ∧ FieldsHolds out' ∧
      RepResult (limitsOf d.limits) (decide (cursor.at.val = 0)) s0 cursor.met (ctxOf d)
        (octs (block.val.drop cursor.at.val)) out.budget.val done (ctxOf d')
        (octs (block.val.drop cursor'.at.val)) cursor'.started cursor'.met out' r ∧
      (r = .Ok () → BlockHolds d' ∧ d'.limit = d.limit ∧ d'.pending_min = d.pending_min ∧
        d'.limits = d.limits ∧ d'.max_size = d.max_size ∧
        cursor.at.val < cursor'.at.val ∧ cursor'.at.val ≤ block.length ∧ cursor'.met = cursor.met) := by
  set L := limitsOf d.limits with hL
  set here := octs (block.val.drop cursor.at.val) with hhere
  have hu := ha.used
  have hfc := flat_le_charge done
  unfold decoder.Decoder.literal
  obtain ⟨ri, hri, hres⟩ := read_integer_spec L .nameIndex block cursor.at p
    (Hpack.Reference.litSize k) (by rw [hp, Hpack.Reference.litSize_n]) d.limits.name_index rfl rfl
    (by simp only [Slice.length] at hat; omega)
  rw [Hpack.Reference.litSize_n] at hres
  simp only [hri, bind_ok]
  cases ri with
  | Err e =>
    obtain ⟨rfl, hnone⟩ := hres
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    refine ⟨_, _, _, _, rfl, rfl, ha.holds, Or.inl ?_, fun h => by cases h⟩
    rw [hrep, Hpack.Reference.readLiteral_eq, hnone]
  | Ok q =>
    obtain ⟨i, p1⟩ := q
    obtain ⟨hint, hlt1, hle1⟩ := hres
    simp only [Library.result_branch_ok, bind_ok, uncurry_apply_pair]
    obtain ⟨r1, out1, hnm, hb1, hh1, hres1⟩ := name_spec d hd block i p1 out ha
      (by simp only [Slice.length]; omega)
    simp only [hnm, bind_ok, uncurry_apply_pair]
    rcases r1 with ⟨n, p2⟩ | e1
    · obtain ⟨nm, hnr, hnv, ha1, hp12, hp2⟩ := hres1
      simp only [Library.result_branch_ok, bind_ok, uncurry_apply_pair]
      obtain ⟨r2, out2, hrs, hb2, ⟨c2, ha2c⟩, hres2⟩ := read_string_spec L block p2
        d.limits.string_length rfl rfl out1 hp2 ha1
      simp only [hrs, bind_ok, uncurry_apply_pair]
      rcases r2 with e | e2
      · obtain ⟨v, hv, ha2, hp2e, hel⟩ := hres2
        simp only [Library.result_branch_ok, bind_ok]
        obtain ⟨rep, hrl, hstep, hsz⟩ := lit_read L k (ctxOf d) here i.val _ hint nm _ v _ hnr hv
        have hrd : Hpack.Reference.readRep L s0 here = some (rep, octs (block.val.drop e.val)) := by
          rw [hrep, hrl]
        have hnl : n.val ≤ (nm ++ v).length := by simp [hnv]
        have hst0 : out.used.val = (flat done).length := by simp at hu; omega
        have hpend : ∀ nv, pending (nm ++ v) n.val nv = ⟨⟨nm, v⟩, nv⟩ := by
          intro nv; rw [hnv]; exact pending_split nm v nv
        have hbig : out.budget.val < charge done + (nm ++ v).length + 32 →
            ∃ r rest o c'', Hpack.Reference.readRep L s0 here = some (r, rest) ∧
              Hpack.step (ctxOf d) r = some (some o, c'') ∧
              out.budget.val - charge done < Hpack.entrySize o.field := by
          intro hov
          exact lit_too_large L k (ctxOf d) here s0 i.val _ out.budget.val done hrep hint nm _ v _ hnr hv
            (by simp only [List.length_append] at hov; omega)
        have hbt : out2.budget = out.budget := hb2.trans hb1
        cases k with
        | incremental =>
          simp only [ixOf]
          obtain ⟨r3, out3, hcl, hb3, hcase⟩ := close_spec out2 out.used n false ha2 hst0 hnl
          simp only [hcl, bind_ok, uncurry_apply_pair]
          rcases hcase with ⟨hfit, rfl, ha3⟩ | ⟨hov, rfl, rfl⟩
          · rw [hpend] at ha3
            have hu3 := ha3.used
            have ho3 := ha3.octets
            simp only [flat_append, flat_singleton, List.length_append, List.length_nil,
              Nat.add_zero] at hu3
            obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (Usize.sub_spec (x := out3.used)
              (y := out.used) (by omega))
            obtain ⟨vl, hvl, hvlv, -⟩ := ok_of_spec (Usize.sub_spec (x := i3) (y := n)
              (by rw [hi3v, hnv]; omega))
            simp only [hi3, hvl, bind_ok]
            have hvl' : vl.val = v.length := by rw [hvlv, hi3v, hnv]; omega
            obtain ⟨h1, h2⟩ := last_field out3 done nm v false ha3
            obtain ⟨t, hins, hth, htl⟩ := ok_of_spec (table_insert_spec hd.table d.max_size
              (by simpa using hd.max_room) (alloc.vec.Vec.deref out3.octets) out.used n vl
              (by have hder : (alloc.vec.Vec.deref out3.octets).length = out3.octets.val.length := by
                    simp [alloc.vec.Vec.deref, Slice.length, Slice.from_val]
                  rw [hder, hvl', hnv, hst0]; have := ha3.room; omega))
            simp only [hins, bind_ok]
            have hfield : (⟨octs (((alloc.vec.Vec.deref out3.octets).val.drop out.used.val).take n.val),
                octs (((alloc.vec.Vec.deref out3.octets).val.drop (out.used.val + n.val)).take
                  vl.val)⟩ : Hpack.Field) = ⟨nm, v⟩ := by
              have hder : (alloc.vec.Vec.deref out3.octets).val = out3.octets.val := by
                simp [alloc.vec.Vec.deref, Slice.from_val]
              rw [hder, hst0, hnv, hvl', h1, h2]
            rw [hfield] at hth
            have hte := hth.tableOf_eq
            refine ⟨_, _, _, _, rfl, ?_⟩
            refine ⟨hb3.trans hbt, ha3.holds, ⟨rep, some ⟨⟨nm, v⟩, false⟩, hrd, ?_, by simpa using ha3, ?_, ?_⟩,
              fun _ => ⟨⟨hth.self, ?_, ?_, ?_, hd.pending_le, hd.one⟩, rfl, rfl, rfl, rfl, ?_, hel, rfl⟩⟩
            · rw [hstep]
              simp [litStep, ctxOf, hte]
            · simp [hst, hsz]
            · simp [metAfter]
              cases rep <;> simp_all [Hpack.Rep.isSizeUpdate]
            · show Hpack.tableSize (tableOf t) ≤ d.max_size.val
              rw [hte]; exact tableSize_insertEntry_le _ _ _
            · show d.max_size.val ≤ (so.view t.octets).val.length
              have := hd.max_room; simp only [Slice.length] at htl; omega
            · show d.limit.val ≤ (so.view t.octets).val.length
              have := hd.limit_room; simp only [Slice.length] at htl; omega
            · show cursor.at.val < e.val; omega
          · refine ⟨_, _, _, _, rfl, ?_⟩
            exact ⟨hbt, ha2.holds, Or.inr (hbig (by rw [hbt] at hov; exact hov)),
              fun h => by cases h⟩
        | withoutIndexing =>
          simp only [ixOf]
          obtain ⟨r3, out3, hcl, hb3, hcase⟩ := close_spec out2 out.used n false ha2 hst0 hnl
          simp only [hcl, bind_ok, uncurry_apply_pair]
          rcases hcase with ⟨hfit, rfl, ha3⟩ | ⟨hov, rfl, rfl⟩
          · rw [hpend] at ha3
            refine ⟨_, _, _, _, rfl, ?_⟩
            refine ⟨hb3.trans hbt, ha3.holds, ⟨rep, some ⟨⟨nm, v⟩, false⟩, hrd, ?_, by simpa using ha3, ?_, ?_⟩,
              fun _ => ⟨hd, rfl, rfl, rfl, rfl, by show cursor.at.val < e.val; omega, hel, rfl⟩⟩
            · rw [hstep]; simp [litStep]
            · simp [hst, hsz]
            · simp [metAfter]
              cases rep <;> simp_all [Hpack.Rep.isSizeUpdate]
          · refine ⟨_, _, _, _, rfl, ?_⟩
            exact ⟨hbt, ha2.holds, Or.inr (hbig (by rw [hbt] at hov; exact hov)),
              fun h => by cases h⟩
        | neverIndexed =>
          simp only [ixOf]
          obtain ⟨r3, out3, hcl, hb3, hcase⟩ := close_spec out2 out.used n true ha2 hst0 hnl
          simp only [hcl, bind_ok, uncurry_apply_pair]
          rcases hcase with ⟨hfit, rfl, ha3⟩ | ⟨hov, rfl, rfl⟩
          · rw [hpend] at ha3
            refine ⟨_, _, _, _, rfl, ?_⟩
            refine ⟨hb3.trans hbt, ha3.holds, ⟨rep, some ⟨⟨nm, v⟩, true⟩, hrd, ?_, by simpa using ha3, ?_, ?_⟩,
              fun _ => ⟨hd, rfl, rfl, rfl, rfl, by show cursor.at.val < e.val; omega, hel, rfl⟩⟩
            · rw [hstep]; simp [litStep]
            · simp [hst, hsz]
            · simp [metAfter]
              cases rep <;> simp_all [Hpack.Rep.isSizeUpdate]
          · refine ⟨_, _, _, _, rfl, ?_⟩
            exact ⟨hbt, ha2.holds, Or.inr (hbig (by rw [hbt] at hov; exact hov)),
              fun h => by cases h⟩
      · -- the value does not read, or does not fit
        have hbt : out2.budget = out.budget := hb2.trans hb1
        cases e2 with
        | Compression =>
          simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
          refine ⟨_, _, _, _, rfl, ?_⟩
          refine ⟨hbt, ha2c.holds, Or.inl ?_, fun h => by cases h⟩
          rw [hrep]; exact lit_value_none L k (ctxOf d) here i.val _ hint nm _ hnr hres2
        | TooLarge =>
          simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
          refine ⟨_, _, _, _, rfl, ?_⟩
          refine ⟨hbt, ha2c.holds, ?_, fun h => by cases h⟩
          rcases hres2 with hn | ⟨v, last, hv, hov⟩
          · have hnone := lit_value_none L k (ctxOf d) here i.val _ hint nm _ hnr hn
            exact Or.inl (Or.inl (by rw [hrep]; exact hnone))
          · refine Or.inr (lit_too_large L k (ctxOf d) here s0 i.val _ out.budget.val done hrep hint
              nm _ v last hnr hv ?_)
            rw [hb1] at hov
            have := flat_le_charge done
            omega
    · -- the name does not read, or does not fit
      cases e1 with
      | Compression =>
        simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
        refine ⟨_, _, _, _, rfl, ?_⟩
        refine ⟨hb1, hh1, ?_, fun h => by cases h⟩
        show Hpack.Reference.readRep L s0 here = none ∨ _
        rw [hrep]; exact lit_name_none L k (ctxOf d) here i.val _ hint hres1
      | TooLarge =>
        simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
        refine ⟨_, _, _, _, rfl, ?_⟩
        refine ⟨hb1, hh1, ?_, fun h => by cases h⟩
        rcases hres1 with hn | ⟨nm, A, hn, hov⟩
        · exact Or.inl (by rw [hrep]; exact lit_name_none L k (ctxOf d) here i.val _ hint hn)
        · cases hv : Hpack.Reference.readStr L A with
          | none =>
            have hnone := lit_value_none L k (ctxOf d) here i.val _ hint nm _ hn hv
            exact Or.inl (Or.inl (by rw [hrep]; exact hnone))
          | some q =>
            obtain ⟨v, last⟩ := q
            refine Or.inr (lit_too_large L k (ctxOf d) here s0 i.val _ out.budget.val done hrep hint
              nm _ v last hn hv ?_)
            have := flat_le_charge done
            omega

/-! ## One representation -/

theorem representation_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8)
    (cursor : decoder.Cursor) (out : decoder.Fields) {done : List Hpack.Decoded}
    (ha : Arena out done []) (hat : cursor.at.val < block.length)
    (hmet : cursor.met = true → d.max_size.val ≤ d.limit.val) :
    ∃ r d' cursor' out', decoder.Decoder.representation so.r so.m sr.r sr.m d block cursor out =
        ok (r, d', cursor', out') ∧
      out'.budget = out.budget ∧ FieldsHolds out' ∧
      RepResult (limitsOf d.limits) (decide (cursor.at.val = 0)) cursor.started cursor.met (ctxOf d)
        (octs (block.val.drop cursor.at.val)) out.budget.val done (ctxOf d')
        (octs (block.val.drop cursor'.at.val)) cursor'.started cursor'.met out' r ∧
      (r = .Ok () → BlockHolds d' ∧ d'.limit = d.limit ∧ d'.pending_min = d.pending_min ∧
        d'.limits = d.limits ∧ cursor.at.val < cursor'.at.val ∧ cursor'.at.val ≤ block.length ∧
        (cursor'.met = true → d'.max_size.val ≤ d'.limit.val)) := by
  have hlb : cursor.at.val < block.val.length := by simpa using hat
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec block cursor.at hlb)
  have hbl := u8_lt b
  have hbits := bits_high b.val hbl
  unfold decoder.Decoder.representation
  simp only [hb, bind_ok, lift]
  have hb' : block.val[cursor.at.val] = b := hbv.symm
  have hlit : ∀ (k : Hpack.LitKind) (p : U8), p.val = k.prefixBits → b.val < 128 →
      (64 ≤ b.val ∨ b.val < 32) → kindOf b.val = k →
      ∃ r d' cursor' out', decoder.Decoder.literal so.r so.m sr.r sr.m d block { cursor with started := true } p
          (ixOf k) out = ok (r, d', cursor', out') ∧
        out'.budget = out.budget ∧ FieldsHolds out' ∧
        RepResult (limitsOf d.limits) (decide (cursor.at.val = 0)) cursor.started cursor.met
          (ctxOf d) (octs (block.val.drop cursor.at.val)) out.budget.val done (ctxOf d')
          (octs (block.val.drop cursor'.at.val)) cursor'.started cursor'.met out' r ∧
        (r = .Ok () → BlockHolds d' ∧ d'.limit = d.limit ∧ d'.pending_min = d.pending_min ∧
          d'.limits = d.limits ∧ cursor.at.val < cursor'.at.val ∧
          cursor'.at.val ≤ block.length ∧ (cursor'.met = true → d'.max_size.val ≤ d'.limit.val)) := by
    intro k p hp h1 h2 hk
    have hrep : Hpack.Reference.readRep (limitsOf d.limits) cursor.started
        (octs (block.val.drop cursor.at.val)) =
        Hpack.Reference.readLiteral (limitsOf d.limits) k (octs (block.val.drop cursor.at.val)) := by
      rw [here_cons block cursor.at hat, hb', readRep_literal _ _ b _ h1 h2, hk]
    obtain ⟨r, d', c', o', hl, hb1, hh, hres, hok⟩ := literal_spec d hd block
      { cursor with started := true } p k hp out ha hat cursor.started rfl hrep
    exact ⟨r, d', c', o', hl, hb1, hh, hres, fun h => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hok h
      exact ⟨h1, h2, h3, h4, h6, h7, fun hm => by rw [h5, h2]; rw [h8] at hm; exact hmet hm⟩⟩
  rw [and_flag]
  by_cases c7 : 128 ≤ b.val
  · simp only [show (b.val &&& (128#u8).val ≠ 0) = True from eq_true (hbits.1.mpr c7),
      decide_true, ↓reduceIte]
    obtain ⟨r, c', o', hi, hb1, hh, hres, hok⟩ := indexed_spec d hd block
      { cursor with started := true } out ha hat (by rw [hb']; exact c7) cursor.started rfl
    simp only [hi, bind_ok]
    exact ⟨_, _, _, _, rfl, hb1, hh, hres, fun h => by
      obtain ⟨h1, h2, h3⟩ := hok h
      exact ⟨hd, rfl, rfl, rfl, h1, h2, fun hm => by rw [h3] at hm; exact hmet hm⟩⟩
  have n7 : ¬ (b.val &&& (128#u8).val ≠ 0) := fun h => c7 (hbits.1.mp h)
  simp only [n7, decide_false, Bool.false_eq_true, ↓reduceIte, and_flag]
  by_cases c6 : 64 ≤ b.val
  · simp only [show (b.val &&& (64#u8).val ≠ 0) = True from
      eq_true ((hbits.2.1 (by omega)).mpr c6), decide_true, ↓reduceIte]
    exact hlit .incremental 6#u8 rfl (by omega) (Or.inl c6) (by simp [kindOf, c6])
  have n6 : ¬ (b.val &&& (64#u8).val ≠ 0) := fun h => c6 ((hbits.2.1 (by omega)).mp h)
  simp only [n6, decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : 32 ≤ b.val
  · simp only [show (b.val &&& (32#u8).val ≠ 0) = True from
      eq_true ((hbits.2.2.1 (by omega)).mpr c5), decide_true, ↓reduceIte]
    obtain ⟨r, d', c', hs, hres, hok⟩ := size_update_spec d hd block cursor out ha hat
      (by rw [hb']; exact c5) (by rw [hb']; omega)
    simp only [hs, bind_ok]
    exact ⟨_, _, _, _, rfl, rfl, ha.holds, hres, fun h => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok h; exact ⟨h1, h2, h3, h4, h6, h7, h5⟩⟩
  have n5 : ¬ (b.val &&& (32#u8).val ≠ 0) := fun h => c5 ((hbits.2.2.1 (by omega)).mp h)
  simp only [n5, decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : 16 ≤ b.val
  · simp only [show (b.val &&& (16#u8).val ≠ 0) = True from
      eq_true ((hbits.2.2.2 (by omega)).mpr c4), decide_true, ↓reduceIte]
    exact hlit .neverIndexed 4#u8 rfl (by omega) (Or.inr (by omega))
      (by simp [kindOf, c4, show ¬ 64 ≤ b.val by omega])
  have n4 : ¬ (b.val &&& (16#u8).val ≠ 0) := fun h => c4 ((hbits.2.2.2 (by omega)).mp h)
  simp only [n4, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact hlit .withoutIndexing 4#u8 rfl (by omega) (Or.inr (by omega))
    (by simp [kindOf, c4, show ¬ 64 ≤ b.val by omega])

end HpackRefines
