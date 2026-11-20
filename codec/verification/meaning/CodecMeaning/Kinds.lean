module

public import CodecMeaning.Parts
public import CodecMeaning.Emit
public import CodecMeaning.Read
public import CodecMeaning.RecordRead

@[expose] public section

/-! # The rest of `layout!`'s field kinds

`Parts.lean` has `u8`, `u16 be`, `u32 be`, `[u8; N]` of a struct whose error
is `Flaw`, and `bytes`. Here are the others, each once, with its laws:

- a number of any width in either byte order (`intField`), from its part's
  theorem; `u64 be` and the little-endian numbers are its instances;
- `[u8; N]` of a struct with an error of its own (`arrayFieldOf`);
- `bytes(u8)` and `bytes(u16 be)`, the bytes after their length, as a span
  (`prefixedField`), from `counted_reads`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning.Parts

variable {E S PT : Type}

/-! ## Numbers -/

/-- A `Uint<N, En, T>` at its start, in either byte order. -/
def intStart (En T : Type) (N : Usize) : parse.Uint En T N :=
  { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () }

/-- A number field `N` bytes wide whose wire type is `L`, its bytes read as
`wire` says and its numbers up to `max`. A length counts its value. -/
def intField {W Em En : Type} {ty : UScalarTy} (N : Usize)
    (L : layout.Layout W (UScalar ty) error.Flaw (parse.Uint En (UScalar ty) N) Em parse.UintError)
    (wire : Bytes → Nat) (max : Nat) (FF : core.convert.From E error.Flaw) (conv : error.Flaw → E)
    (set : S → UScalar ty → S) (rule : S → Option E) (get : PT → parse.Uint En (UScalar ty) N)
    (put : PT → parse.Uint En (UScalar ty) N → PT) (role : Role := .plain) : Field E S PT where
  L := L
  fromPart := FF
  fromFlaw := FF
  start := intStart En (UScalar ty) N
  reads := uintReads N wire max (uintOf ty)
  into := fun e => conv (uintFlaw e)
  set := set
  rule := rule
  role := role
  length := fun v => v.val
  shift := fun v _ => some v
  get := get
  put := put

/-- A number field's laws, from its part's theorem and what its wire type
does with spans and refusals. -/
theorem int_laws {W Em En : Type} {ty : UScalarTy} (N : Usize)
    (L : layout.Layout W (UScalar ty) error.Flaw (parse.Uint En (UScalar ty) N) Em parse.UintError)
    (wire : Bytes → Nat) (max : Nat) (FF : core.convert.From E error.Flaw) (conv : error.Flaw → E)
    (hc : FromIs FF conv) (set : S → UScalar ty → S) (rule : S → Option E)
    (get : PT → parse.Uint En (UScalar ty) N) (put : PT → parse.Uint En (UScalar ty) N → PT)
    (role : Role) (hl : Lens get put) (hN : 0 < N.val ∧ N.val ≤ 8)
    (hreads : (layoutParser L).ReadsFrom (intStart En (UScalar ty) N)
      (uintReads N wire max (uintOf ty)))
    (hends : (layoutParser L).EndsFull (intStart En (UScalar ty) N))
    (hshift : ∀ v b, L.shifted v b = ok (.Ok v))
    (hinto : ∀ e, L.coreconvertIntoInst.into e = ok (uintFlaw e)) :
    (intField N L wire max FF conv set rule get put role).Laws (Refusals.of conv) where
  reads := hreads
  single := fun l v n rest => by
    simp only [intField]; unfold uintReads; repeat' split
    all_goals simp
  opens := Or.inl ⟨.nothing, by
    simp only [intField]; unfold uintReads
    have h2 : N.val ≠ 0 := by omega
    simp [h2]
    omega⟩
  shifted := fun v b => hshift v b
  into := fun e => by
    simp only [intField]
    rw [hinto e, bind_ok]
    exact hc _
  cut := hc _
  long := hc _
  short := fun _ => hc _
  ends_full := fun _ => hends
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

variable (FF : core.convert.From E error.Flaw) (conv : error.Flaw → E)

local notation "U16Le" => layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
  parse.Le.Insts.Fictionet_codecParseEndian
local notation "U32Le" => layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
  parse.Le.Insts.Fictionet_codecParseEndian
local notation "U64Be" => layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
  parse.Be.Insts.Fictionet_codecParseEndian
local notation "U64Le" => layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
  parse.Le.Insts.Fictionet_codecParseEndian

/-- A `u64 be` field. -/
def u64Field (set : S → U64 → S) (rule : S → Option E) (get : PT → parse.Uint parse.Be U64 8#usize)
    (put : PT → parse.Uint parse.Be U64 8#usize → PT) (role : Role := .plain) : Field E S PT :=
  intField 8#usize U64Be beNat 18446744073709551615 FF conv set rule get put role

/-- A `u16 le` field. -/
def u16LeField (set : S → U16 → S) (rule : S → Option E) (get : PT → parse.Uint parse.Le U16 2#usize)
    (put : PT → parse.Uint parse.Le U16 2#usize → PT) (role : Role := .plain) : Field E S PT :=
  intField 2#usize U16Le leNat 65535 FF conv set rule get put role

/-- A `u32 le` field. -/
def u32LeField (set : S → U32 → S) (rule : S → Option E) (get : PT → parse.Uint parse.Le U32 4#usize)
    (put : PT → parse.Uint parse.Le U32 4#usize → PT) (role : Role := .plain) : Field E S PT :=
  intField 4#usize U32Le leNat 4294967295 FF conv set rule get put role

/-- A `u64 le` field. -/
def u64LeField (set : S → U64 → S) (rule : S → Option E) (get : PT → parse.Uint parse.Le U64 8#usize)
    (put : PT → parse.Uint parse.Le U64 8#usize → PT) (role : Role := .plain) : Field E S PT :=
  intField 8#usize U64Le leNat 18446744073709551615 FF conv set rule get put role

theorem u64_laws (hc : FromIs FF conv) (set : S → U64 → S) (rule : S → Option E)
    (get : PT → parse.Uint parse.Be U64 8#usize) (put : PT → parse.Uint parse.Be U64 8#usize → PT)
    (role : Role) (hl : Lens get put) : (u64Field FF conv set rule get put role).Laws (Refusals.of conv) :=
  int_laws 8#usize _ _ _ FF conv hc set rule get put role hl (by decide) (u64_be_reads _ rfl)
    (uint_ends_full 8#usize _ _ _ rfl) (fun _ _ => rfl) (fun e => by cases e <;> rfl)

theorem u16_le_laws (hc : FromIs FF conv) (set : S → U16 → S) (rule : S → Option E)
    (get : PT → parse.Uint parse.Le U16 2#usize) (put : PT → parse.Uint parse.Le U16 2#usize → PT)
    (role : Role) (hl : Lens get put) : (u16LeField FF conv set rule get put role).Laws (Refusals.of conv) :=
  int_laws 2#usize _ _ _ FF conv hc set rule get put role hl (by decide) (u16_le_reads _ rfl)
    (uint_ends_full 2#usize _ _ _ rfl) (fun _ _ => rfl) (fun e => by cases e <;> rfl)

theorem u32_le_laws (hc : FromIs FF conv) (set : S → U32 → S) (rule : S → Option E)
    (get : PT → parse.Uint parse.Le U32 4#usize) (put : PT → parse.Uint parse.Le U32 4#usize → PT)
    (role : Role) (hl : Lens get put) : (u32LeField FF conv set rule get put role).Laws (Refusals.of conv) :=
  int_laws 4#usize _ _ _ FF conv hc set rule get put role hl (by decide) (u32_le_reads _ rfl)
    (uint_ends_full 4#usize _ _ _ rfl) (fun _ _ => rfl) (fun e => by cases e <;> rfl)

theorem u64_le_laws (hc : FromIs FF conv) (set : S → U64 → S) (rule : S → Option E)
    (get : PT → parse.Uint parse.Le U64 8#usize) (put : PT → parse.Uint parse.Le U64 8#usize → PT)
    (role : Role) (hl : Lens get put) : (u64LeField FF conv set rule get put role).Laws (Refusals.of conv) :=
  int_laws 8#usize _ _ _ FF conv hc set rule get put role hl (by decide) (u64_le_reads _ rfl)
    (uint_ends_full 8#usize _ _ _ rfl) (fun _ _ => rfl) (fun e => by cases e <;> rfl)

/-! ## Arrays of a struct with an error of its own -/

/-- A `[u8; N]` field; the struct's `From<Flaw>` turns a flaw `f` into `conv f`. -/
def arrayFieldOf (N : Usize) (set : S → Array U8 N → S) (rule : S → Option E)
    (get : PT → parse.ReadArray N) (put : PT → parse.ReadArray N → PT) (role : Role := .plain) :
    Field E S PT where
  L := ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut N
  fromPart := FF
  fromFlaw := FF
  start := arrayStart N
  reads := arrayReads N
  into := fun _ => conv .Cut
  set := set
  rule := rule
  role := role
  length := fun _ => 0
  shift := fun v _ => some v
  get := get
  put := put

theorem array_laws_of (hc : FromIs FF conv) (N : Usize) (set : S → Array U8 N → S)
    (rule : S → Option E) (get : PT → parse.ReadArray N)
    (put : PT → parse.ReadArray N → PT) (role : Role) (hl : Lens get put) :
    (arrayFieldOf FF conv N set rule get put role).Laws (Refusals.of conv) where
  reads := (array_reads N (arrayStart N) rfl)
  single := fun l v n rest => by simp only [arrayFieldOf]; unfold arrayReads; split <;> simp
  opens := by
    by_cases hN : N.val = 0
    · right
      have hfull : (arrayParser N).full (arrayStart N) = true := by
        rw [array_full]; simp [arrayStart, hN]
      have hm := (array_reads N (arrayStart N) rfl).meets []
      simp only [arrayReads, hN, Nat.zero_le, ↓reduceDIte, Parser.MeetsAt] at hm
      obtain ⟨_, p, q, hp, _, hn⟩ := hm
      have hpeq : p = arrayStart N := by
        simpa [Parser.feed, CodecInputProofs.feed] using (congrArg Prod.fst hp).symm
      subst hpeq
      refine ⟨_, ?_, _, q, array_ends_full N (arrayStart N) rfl _ .start hfull, hn⟩
      intro l
      simp only [arrayFieldOf, arrayReads, hN, Nat.zero_le, ↓reduceDIte]
      congr 1
    · left
      exact ⟨.nothing, by simp [arrayFieldOf, arrayReads]; omega⟩
  shifted := fun _ _ => rfl
  into := fun _ => by
    simp only [arrayFieldOf]
    exact (bind_ok error.Flaw.Cut FF.from).trans (hc _)
  cut := hc _
  long := hc _
  short := fun _ => hc _
  ends_full := fun _ => array_ends_full N (arrayStart N) rfl
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

/-! ## Bytes after their length -/

/-- `Counted` at its start: no length read, nothing counted. -/
def countedStart {P : Type} (length : P) (head : Usize) : layout.Counted P :=
  { length := length, head := head, count := 0#usize, left := none, given := false, out := none }

/-- A `bytes(P)` field, its length's wire type `LP` with numbers `NI`, read as
`D` from the length's start `s0`, `head` bytes wide, the number of a length
`v` being `v.val`. The value is the span of the bytes after the length. -/
def prefixedField {P Em C : Type} {ty : UScalarTy} (head : Usize) (LP : layout.Layout P (UScalar ty) error.Flaw
      (parse.Uint parse.Be (UScalar ty) head) Em C)
    (NI : parse.Number (UScalar ty)) (D : Bytes → Verdict (UScalar ty) C) (flaw : C → error.Flaw)
    (set : S → parse.Span → S) (rule : S → Option E)
    (get : PT → layout.Counted (parse.Uint parse.Be (UScalar ty) head))
    (put : PT → layout.Counted (parse.Uint parse.Be (UScalar ty) head) → PT) (role : Role := .plain) :
    Field E S PT where
  L := layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw LP NI
  fromPart := FF
  fromFlaw := FF
  start := countedStart (intStart parse.Be (UScalar ty) head) head
  reads := countedReads D head.val (fun v => v.val) flaw
  into := conv
  set := set
  rule := rule
  role := role
  length := fun _ => 0
  shift := spanShift
  get := get
  put := put

local notation "PU8" =>
  layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError U8.Insts.Fictionet_codecParseNumber
local notation "PU16" =>
  layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
    (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
      parse.Be.Insts.Fictionet_codecParseEndian) U16.Insts.Fictionet_codecParseNumber

/-- A `bytes(u8)` field. -/
def bytesU8Field (set : S → parse.Span → S) (rule : S → Option E)
    (get : PT → layout.Counted (parse.Uint parse.Be U8 1#usize))
    (put : PT → layout.Counted (parse.Uint parse.Be U8 1#usize) → PT) (role : Role := .plain) :
    Field E S PT :=
  prefixedField FF conv 1#usize U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
    U8.Insts.Fictionet_codecParseNumber (uintReads 1#usize beNat 255 (uintOf .U8)) uintFlaw
    set rule get put role

/-- A `bytes(u16 be)` field. -/
def bytesU16Field (set : S → parse.Span → S) (rule : S → Option E)
    (get : PT → layout.Counted (parse.Uint parse.Be U16 2#usize))
    (put : PT → layout.Counted (parse.Uint parse.Be U16 2#usize) → PT) (role : Role := .plain) :
    Field E S PT :=
  prefixedField FF conv 2#usize (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
      parse.Be.Insts.Fictionet_codecParseEndian)
    U16.Insts.Fictionet_codecParseNumber (uintReads 2#usize beNat 65535 (uintOf .U16)) uintFlaw
    set rule get put role

/-- What `countedReads` gives is never `more`, and with no bytes it wants one. -/
theorem counted_single {V C : Type} (D : Bytes → Verdict V C) (head : Nat) (len : V → Nat)
    (flaw : C → error.Flaw) (l : Bytes) (v : parse.Span) (n : Nat) (rest : Verdict parse.Span error.Flaw) :
    countedReads D head len flaw l ≠ .more v n rest := by
  unfold countedReads
  repeat' split
  all_goals simp

/-- A span field's values move with where the field starts, as `shifted_span` moves them. -/
theorem prefixed_shifted {P V R Em C : Type} (LP : layout.Layout P V error.Flaw R Em C)
    (NI : parse.Number V) (v : parse.Span) (b : Usize) :
    (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
      LP NI).shifted v b = ok (match spanShift v b.val with | some w => .Ok w | none => .Err .Long) := by
  simp only [layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.shifted]
  exact shifted_span_eq v b

/-- `bytes(u8)`'s parser at its start. -/
theorem bytes_u8_parser :
    layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.parser
      U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError U8.Insts.Fictionet_codecParseNumber = ok (countedStart (intStart parse.Be U8 1#usize) 1#usize) := by
  have hs : ∀ x, U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.size x = ok 1#usize :=
    fun x => (u8_size x).1
  simp only [layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.parser,
    u8_parser, bind_ok, hs]
  rfl

/-- `bytes(u16 be)`'s parser at its start. -/
theorem bytes_u16_parser :
    layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.parser
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Be.Insts.Fictionet_codecParseEndian) U16.Insts.Fictionet_codecParseNumber = ok (countedStart (intStart parse.Be U16 2#usize) 2#usize) := by
  have hs : ∀ x, layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.size
      parse.Be.Insts.Fictionet_codecParseEndian x = ok 2#usize := fun x => int16_size parse.Be.Insts.Fictionet_codecParseEndian x
  simp only [layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.parser,
    int16_be_parser, bind_ok, hs]
  rfl

theorem bytes_u8_laws (hc : FromIs FF conv) (set : S → parse.Span → S) (rule : S → Option E)
    (get : PT → layout.Counted (parse.Uint parse.Be U8 1#usize))
    (put : PT → layout.Counted (parse.Uint parse.Be U8 1#usize) → PT) (role : Role) (hl : Lens get put) :
    (bytesU8Field FF conv set rule get put role).Laws (Refusals.of conv) where
  reads := prefixed_u8_reads _ bytes_u8_parser
  single := counted_single _ _ _ _
  opens := Or.inl ⟨.nothing, by simp [bytesU8Field, prefixedField, countedReads, uintReads]⟩
  shifted := fun v b => by
    simp only [bytesU8Field, prefixedField,
      layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.shifted]
    erw [shifted_span_eq]
    cases spanShift v b.val <;> rfl
  into := fun e => (bind_ok e FF.from).trans (hc e)
  cut := hc _
  long := hc _
  short := fun _ => hc _
  ends_full := fun _ =>
    counted_ends_full _ _ _ u8_parser (u8_reads _ u8_parser) (uint_single _ _ _ _)
      ⟨.nothing, by simp [uintReads]⟩ (len := fun v => v.val) (flaw := uintFlaw)
      (fun v => ⟨_, rfl, by simp⟩) (fun e => by cases e <;> rfl) _ bytes_u8_parser
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

theorem bytes_u16_laws (hc : FromIs FF conv) (set : S → parse.Span → S) (rule : S → Option E)
    (get : PT → layout.Counted (parse.Uint parse.Be U16 2#usize))
    (put : PT → layout.Counted (parse.Uint parse.Be U16 2#usize) → PT) (role : Role) (hl : Lens get put) :
    (bytesU16Field FF conv set rule get put role).Laws (Refusals.of conv) where
  reads := prefixed_u16_be_reads _ bytes_u16_parser
  single := counted_single _ _ _ _
  opens := Or.inl ⟨.nothing, by simp [bytesU16Field, prefixedField, countedReads, uintReads]⟩
  shifted := fun v b => by
    simp only [bytesU16Field, prefixedField,
      layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.shifted]
    erw [shifted_span_eq]
    cases spanShift v b.val <;> rfl
  into := fun e => (bind_ok e FF.from).trans (hc e)
  cut := hc _
  long := hc _
  short := fun _ => hc _
  ends_full := fun _ =>
    counted_ends_full _ _ _ int16_be_parser (u16_be_reads _ int16_be_parser) (uint_single _ _ _ _)
      ⟨.nothing, by simp [uintReads]⟩ (len := fun v => v.val) (flaw := uintFlaw)
      (fun v => ⟨_, rfl, by simp⟩) (fun e => by cases e <;> rfl) _ bytes_u16_parser
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

/-! ## Rules

A rule the code checks and the rule a struct's field states can say the same
thing in other words (`end ≤ start` against `start < end`, a number against
its value). The record command rewrites each `if` whose condition, or its
negation, follows from the facts at hand by arithmetic. -/

theorem ite_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_of_not {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

/-! ## What the slice read and the emitter do with spans -/

local notation "ToEndL" => layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw

/-- What `bytes`' emitter does with `span` of `bytes`: the bytes of the span,
or `Span` when it is not inside `bytes`. -/
def spanWrites (span : parse.Span) (bytes : Bytes) : core.result.Result Bytes error.Flaw :=
  if (wireSpan span).start ≤ (wireSpan span).stop ∧ (wireSpan span).stop ≤ bytes.length then
    .Ok ((wireSpan span).of bytes)
  else .Err .Span

/-- `bytes`' emitter writes `spanWrites`. -/
theorem to_end_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs (ToEndL).emitEmitInst ((ToEndL).emitter span bytes) (spanWrites span bytes.val) := by
  simp only [spanWrites, wireSpan, Wire.Span.of, Wire.Span.len,
    layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw.emitter,
    parse.Span.of, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases hs : span.start.val ≤ span.end.val ∧ span.end.val ≤ bytes.val.length
  · have hs' : span.start ≤ span.end ∧ span.end.val ≤ bytes.length := ⟨hs.1, hs.2⟩
    simp only [hs', hs, and_self, ↓reduceIte, bind_ok]
    obtain ⟨payload, hpe, hpv⟩ : ∃ p : Slice U8,
        Slice.from (List.slice span.start.val span.end.val bytes.val) (by scalar_tac) = p ∧
        p.val = (bytes.val.drop span.start.val).take (span.end.val - span.start.val) :=
      ⟨_, rfl, Slice.from_val _ _⟩
    simp only [hpe, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      emit.PutBytes.new]
    refine ⟨_, rfl, ?_⟩
    rw [← hpv]
    exact putBytes_writes payload _ rfl
  · have hs' : ¬ (span.start ≤ span.end ∧ span.end.val ≤ bytes.length) := fun h => hs ⟨h.1, h.2⟩
    simp only [hs', hs, ↓reduceIte, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, EmitsAs,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp [core.convert.FromSame.from]

/-- `bytes` is as many bytes as its span. -/
theorem tail_size (v : parse.Span) :
    (ToEndL).size v = ok (core.num.Usize.saturating_sub v.end v.start) := by
  simp only [layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw.size, parse.Span.len]

/-- `bytes(u8)` is its one-byte length and the bytes of its span. -/
theorem bytes_u8_size (v : parse.Span) :
    (PU8).size v = ok (core.num.Usize.saturating_add 1#usize (core.num.Usize.saturating_sub v.end v.start)) := by
  have hs : ∀ x, U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.size x = ok 1#usize :=
    fun x => (u8_size x).1
  simp only [layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.size,
    hs, parse.Span.len, bind_ok]

/-- `bytes(u16 be)` is its two-byte length and the bytes of its span. -/
theorem bytes_u16_size (v : parse.Span) :
    (PU16).size v = ok (core.num.Usize.saturating_add 2#usize (core.num.Usize.saturating_sub v.end v.start)) := by
  have hs : ∀ x, layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.size
      parse.Be.Insts.Fictionet_codecParseEndian x = ok 2#usize :=
    fun x => int16_size parse.Be.Insts.Fictionet_codecParseEndian x
  simp only [layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.size,
    hs, parse.Span.len, bind_ok]

/-- A field whose wire type has no slice read (`Layout::read` gives `None`):
the struct's slice read gives nothing from there on, so whatever it gives
meets every property. -/
theorem pair_read_none {W R V Vs E P Em C : Type} (LW : layout.Layout W V E P Em C)
    (WR : layout.Wires R Vs) (hread : ∀ s, LW.read s = ok none) (bytes : Slice U8) (at_ : Usize)
    (Q : (V × Vs) × Usize → Prop) :
    Gives (Pair.Insts.Fictionet_codecLayoutWiresPair.read LW WR bytes at_) Q := by
  unfold Pair.Insts.Fictionet_codecLayoutWiresPair.read
  obtain ⟨s, hs, -⟩ := rest_spec bytes at_
  rw [hs, bind_ok, hread, bind_ok]
  exact gives_none _

#print axioms to_end_emitter
#print axioms pair_read_none
#print axioms u64_laws
#print axioms u16_le_laws
#print axioms array_laws_of
#print axioms bytes_u8_laws
#print axioms bytes_u16_laws

end CodecMeaning.Parts
