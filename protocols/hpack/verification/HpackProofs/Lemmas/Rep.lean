module

public import HpackProofs.Effect.Context
public import HpackProofs.Lemmas.Progress

@[expose] public section

set_option autoImplicit false

/-! # One representation: pure definitions and spec lemmas

Pure definitions (`RepOk`, `RepTooLarge`, `RepResult`, `NameOk`, `NameResult`,
`RepOkStep`, `kindOf`, `nameRead`, `litStep`, `ixOf`) and spec-level lemmas
for HPACK representations (RFC 7541 section 6). Effect lemmas live in
`HpackProofs.Effect.Rep`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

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

/-- Named success witness for `RepResult`. -/
structure RepOk (L : Hpack.Limits) (first started met : Bool) (c : Hpack.Ctx) (here : Hpack.Bytes)
    (done : List Hpack.Decoded) (c' : Hpack.Ctx) (after : Hpack.Bytes)
    (started' met' : Bool) (out' : decoder.Fields) where
  rep : Hpack.Rep
  out_opt : Option Hpack.Decoded
  read_eq : Hpack.Reference.readRep L started here = some (rep, after)
  step_eq : Hpack.step c rep = some (out_opt, c')
  arena : Arena out' (done ++ out_opt.toList) []
  started_eq : started' = (started || !rep.isSizeUpdate)
  met_eq : met' = metAfter first rep c.pendingMin met

/-- Named budget-overflow witness for `RepResult`. -/
structure RepTooLarge (L : Hpack.Limits) (started : Bool) (c : Hpack.Ctx) (here : Hpack.Bytes)
    (budget : Nat) (done : List Hpack.Decoded) where
  rep : Hpack.Rep
  rest : Hpack.Bytes
  field : Hpack.Decoded
  ctx'' : Hpack.Ctx
  read_eq : Hpack.Reference.readRep L started here = some (rep, rest)
  step_eq : Hpack.step c rep = some (some field, ctx'')
  over : budget - charge done < Hpack.entrySize field.field

/-- What one representation may end with. -/
def RepResult (L : Hpack.Limits) (first started met : Bool) (c : Hpack.Ctx) (here : Hpack.Bytes)
    (budget : Nat) (done : List Hpack.Decoded) (c' : Hpack.Ctx) (after : Hpack.Bytes)
    (started' met' : Bool) (out' : decoder.Fields) :
    core.result.Result Unit decoder.DecodeError → Prop
  | .Ok () => Nonempty (RepOk L first started met c here done c' after started' met' out')
  | .Err .Compression => Hpack.Reference.readRep L started here = none ∨
      ∃ r rest, Hpack.Reference.readRep L started here = some (r, rest) ∧ Hpack.step c r = none
  | .Err .TooLarge => (Hpack.Reference.readRep L started here = none ∨
      ∃ r rest, Hpack.Reference.readRep L started here = some (r, rest) ∧ Hpack.step c r = none) ∨
      Nonempty (RepTooLarge L started c here budget done)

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

theorem cast_usize_le (x : U64) (y : Usize) (h : x.val ≤ y.val) : (UScalar.cast .Usize x).val = x.val := by
  have hy : y.val ≤ Usize.max := by scalar_tac
  exact cast_usize_u64 x (by omega)

theorem pending_split (a b : List UInt8) (nv : Bool) : pending (a ++ b) a.length nv = ⟨⟨a, b⟩, nv⟩ := by
  simp [pending]

theorem lookup_zero (dyn : List Hpack.Field) : Hpack.lookup dyn 0 = none := by
  simp [Hpack.lookup]

theorem flat_le_charge (done : List Hpack.Decoded) : (flat done).length ≤ charge done := by
  have := flat_length_add done; omega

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

/-- Named success witness for `NameResult`. -/
structure NameOk (L : Hpack.Limits) (dyn : List Hpack.Field) (i : Nat) (block : Slice U8) (p1 : Nat)
    (done : List Hpack.Decoded) (out' : decoder.Fields) (n p2 : Usize) where
  nm : Hpack.Bytes
  read_eq : nameRead L dyn i (octs (block.val.drop p1)) = some (nm, octs (block.val.drop p2.val))
  len_eq : n.val = nm.length
  arena : Arena out' done nm
  p1_le : p1 ≤ p2.val
  p2_le : p2.val ≤ block.length

/-- What reading a literal's name into the arena may end with. -/
def NameResult (L : Hpack.Limits) (dyn : List Hpack.Field) (i : Nat) (block : Slice U8) (p1 : Nat)
    (budget used : Nat) (done : List Hpack.Decoded) (out' : decoder.Fields) :
    core.result.Result (Usize × Usize) decoder.DecodeError → Prop
  | .Ok (n, p2) => Nonempty (NameOk L dyn i block p1 done out' n p2)
  | .Err .Compression => nameRead L dyn i (octs (block.val.drop p1)) = none
  | .Err .TooLarge => nameRead L dyn i (octs (block.val.drop p1)) = none ∨
      ∃ nm A, nameRead L dyn i (octs (block.val.drop p1)) = some (nm, A) ∧ budget < used + nm.length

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
    Nonempty (RepTooLarge L started c here budget done) := by
  obtain ⟨rep, hr, hs, -⟩ := lit_read L k c here i R1 hi nm A v last hn hv
  exact ⟨{
    rep := rep
    rest := last
    field := ⟨⟨nm, v⟩, k = .neverIndexed⟩
    ctx'' := (litStep k c nm v).2
    read_eq := by rw [hrep, hr]
    step_eq := hs
    over := big
  }⟩

section
variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-- Named decoder/cursor preservation postcondition when a representation succeeds. -/
structure RepOkStep (d d' : decoder.Decoder O R) (block : Slice U8)
    (cursor cursor' : decoder.Cursor) : Prop where
  holds : BlockHolds d'
  limit_eq : d'.limit = d.limit
  pending_eq : d'.pending_min = d.pending_min
  limits_eq : d'.limits = d.limits
  at_lt : cursor.at.val < cursor'.at.val
  at_le : cursor'.at.val ≤ block.length
  met_ok : cursor'.met = true → d'.max_size.val ≤ d'.limit.val

end

end HpackRefines
