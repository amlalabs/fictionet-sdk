module

public import CodecMeaning.Record
public import CodecMeaning.Array
public import CodecMeaning.Uint
public import CodecMeaning.Counted
public import CodecMeaning.EndsFull
public import CodecMeaning.Fields

@[expose] public section

/-! # Fields of the common wire types

A `layout!` field of type `[u8; N]`, `u8`, `u16 be`, `u32 be` or `bytes`, as a
`Field` of the record theorem, with its laws: its part's theorem from
`Array.lean`, `Uint.lean` or `Tail.lean`, the conversions `layout!` applies
(the struct's `From<Flaw>`, which turns a flaw `f` into `conv f`), how its
value's spans move with where the field starts, and, for a field a length
covers, `end` on its full part from `EndsFull.lean`. A struct gives each
field what it sets, its rule, its role among the lengths, and where its part
sits; the place facts are `rfl` for nested pairs. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning.Parts

variable {E S PT : Type}

/-- A `ReadArray<N>` at its start. -/
def arrayStart (N : Usize) : parse.ReadArray N :=
  { held := Array.repeat N 0#u8, «have» := 0#usize, given := false, out := none }

/-- A `Uint<N, Be, T>` at its start. -/
def uintStart (T : Type) (N : Usize) : parse.Uint parse.Be T N :=
  { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () }

/-- A `Tail` at its start. -/
def tailStart : layout.Tail := { len := 0#usize, given := false, out := none }

/-- A `[u8; N]` field of a struct whose error is `Flaw`. -/
def arrayField (N : Usize) (set : S → Array U8 N → S) (rule : S → Option error.Flaw)
    (get : PT → parse.ReadArray N) (put : PT → parse.ReadArray N → PT) (role : Role := .plain) :
    Field error.Flaw S PT where
  L := ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut N
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := arrayStart N
  reads := arrayReads N
  into := fun _ => .Cut
  set := set
  rule := rule
  role := role
  length := fun _ => 0
  shift := fun v _ => some v
  get := get
  put := put

/-- A `u8` field. A length counts its value. -/
def u8Field (FF : core.convert.From E error.Flaw) (conv : error.Flaw → E) (set : S → U8 → S)
    (rule : S → Option E) (get : PT → parse.Uint parse.Be U8 1#usize)
    (put : PT → parse.Uint parse.Be U8 1#usize → PT) (role : Role := .plain) :
    Field E S PT where
  L := U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
  fromPart := FF
  fromFlaw := FF
  start := uintStart U8 1#usize
  reads := uintReads 1#usize beNat 255 (uintOf .U8)
  into := fun e => conv (uintFlaw e)
  set := set
  rule := rule
  role := role
  length := fun v => v.val
  shift := fun v _ => some v
  get := get
  put := put

/-- A `u16 be` field. A length counts its value. -/
def u16Field (FF : core.convert.From E error.Flaw) (conv : error.Flaw → E) (set : S → U16 → S)
    (rule : S → Option E) (get : PT → parse.Uint parse.Be U16 2#usize)
    (put : PT → parse.Uint parse.Be U16 2#usize → PT) (role : Role := .plain) :
    Field E S PT where
  L := layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian
  fromPart := FF
  fromFlaw := FF
  start := uintStart U16 2#usize
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := fun e => conv (uintFlaw e)
  set := set
  rule := rule
  role := role
  length := fun v => v.val
  shift := fun v _ => some v
  get := get
  put := put

/-- A `u32 be` field. A length counts its value. -/
def u32Field (FF : core.convert.From E error.Flaw) (conv : error.Flaw → E) (set : S → U32 → S)
    (rule : S → Option E) (get : PT → parse.Uint parse.Be U32 4#usize)
    (put : PT → parse.Uint parse.Be U32 4#usize → PT) (role : Role := .plain) :
    Field E S PT where
  L := layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
    parse.Be.Insts.Fictionet_codecParseEndian
  fromPart := FF
  fromFlaw := FF
  start := uintStart U32 4#usize
  reads := uintReads 4#usize beNat 4294967295 (uintOf .U32)
  into := fun e => conv (uintFlaw e)
  set := set
  rule := rule
  role := role
  length := fun v => v.val
  shift := fun v _ => some v
  get := get
  put := put

/-- A `bytes` field: every byte to the end, or to where its length's bytes
run out, as a span of the message. -/
def tailField (FF : core.convert.From E error.Flaw) (conv : error.Flaw → E)
    (set : S → parse.Span → S) (rule : S → Option E) (get : PT → layout.Tail)
    (put : PT → layout.Tail → PT) (role : Role := .plain) : Field E S PT where
  L := layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw
  fromPart := FF
  fromFlaw := FF
  start := tailStart
  reads := tailReads
  into := conv
  set := set
  rule := rule
  role := role
  length := fun _ => 0
  shift := spanShift
  get := get
  put := put

/-- Where a part sits among the parts: putting then getting gives it back,
and the rest is untouched. -/
structure Lens {P : Type} (get : PT → P) (put : PT → P → PT) : Prop where
  get_put : ∀ pt p, get (put pt p) = p
  put_get : ∀ pt, put pt (get pt) = pt
  put_put : ∀ pt p q, put (put pt p) q = put pt q

theorem array_laws (N : Usize) (set : S → Array U8 N → S)
    (rule : S → Option error.Flaw) (get : PT → parse.ReadArray N)
    (put : PT → parse.ReadArray N → PT) (role : Role) (hl : Lens get put) :
    (arrayField N set rule get put role).Laws Refusals.flaw where
  reads := (array_reads N (arrayStart N) rfl)
  single := fun l v n rest => by simp only [arrayField]; unfold arrayReads; split <;> simp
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
      simp only [arrayField, arrayReads, hN, Nat.zero_le, ↓reduceDIte]
      congr 1
    · left
      exact ⟨.nothing, by simp [arrayField, arrayReads]; omega⟩
  shifted := fun _ _ => rfl
  into := fun _ => by
    simp [arrayField, core.convert.IntoFrom.into, error.Flaw.Insts.CoreConvertFromCut.from,
      core.convert.FromSame.from]
  cut := rfl
  long := rfl
  short := fun _ => rfl
  ends_full := fun _ => array_ends_full N (arrayStart N) rfl
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

variable (FF : core.convert.From E error.Flaw) (conv : error.Flaw → E)

theorem u8_laws (hc : FromIs FF conv) (set : S → U8 → S) (rule : S → Option E)
    (get : PT → parse.Uint parse.Be U8 1#usize) (put : PT → parse.Uint parse.Be U8 1#usize → PT)
    (role : Role) (hl : Lens get put) : (u8Field FF conv set rule get put role).Laws (Refusals.of conv) where
  reads := (u8_reads (uintStart U8 1#usize) rfl)
  single := fun l v n rest => by
    simp only [u8Field]; unfold uintReads; repeat' split
    all_goals simp
  opens := Or.inl ⟨.nothing, by simp [u8Field, uintReads]⟩
  shifted := fun _ _ => rfl
  into := fun e => by
    cases e <;> simp [u8Field, uintFlaw, core.convert.IntoFrom.into,
      error.Flaw.Insts.CoreConvertFromUintError.from, hc _]
  cut := hc _
  long := hc _
  short := fun _ => hc _
  ends_full := fun _ => uint_ends_full 1#usize _ _ (uintStart U8 1#usize) rfl
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

theorem u16_laws (hc : FromIs FF conv) (set : S → U16 → S) (rule : S → Option E)
    (get : PT → parse.Uint parse.Be U16 2#usize) (put : PT → parse.Uint parse.Be U16 2#usize → PT)
    (role : Role) (hl : Lens get put) : (u16Field FF conv set rule get put role).Laws (Refusals.of conv) where
  reads := (u16_be_reads (uintStart U16 2#usize) rfl)
  single := fun l v n rest => by
    simp only [u16Field]; unfold uintReads; repeat' split
    all_goals simp
  opens := Or.inl ⟨.nothing, by simp [u16Field, uintReads]⟩
  shifted := fun _ _ => rfl
  into := fun e => by
    cases e <;> simp [u16Field, uintFlaw, core.convert.IntoFrom.into,
      error.Flaw.Insts.CoreConvertFromUintError.from, hc _]
  cut := hc _
  long := hc _
  short := fun _ => hc _
  ends_full := fun _ => uint_ends_full 2#usize _ _ (uintStart U16 2#usize) rfl
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

theorem u32_laws (hc : FromIs FF conv) (set : S → U32 → S) (rule : S → Option E)
    (get : PT → parse.Uint parse.Be U32 4#usize) (put : PT → parse.Uint parse.Be U32 4#usize → PT)
    (role : Role) (hl : Lens get put) : (u32Field FF conv set rule get put role).Laws (Refusals.of conv) where
  reads := (u32_be_reads (uintStart U32 4#usize) rfl)
  single := fun l v n rest => by
    simp only [u32Field]; unfold uintReads; repeat' split
    all_goals simp
  opens := by simp [u32Field, uintReads]
  shifted := fun _ _ => rfl
  into := fun e => by
    cases e <;> simp [u32Field, uintFlaw, core.convert.IntoFrom.into,
      error.Flaw.Insts.CoreConvertFromUintError.from, hc _]
  cut := hc _
  long := hc _
  short := fun _ => hc _
  ends_full := fun _ => uint_ends_full 4#usize _ _ (uintStart U32 4#usize) rfl
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

#print axioms u32_laws

theorem tail_laws (hc : FromIs FF conv) (set : S → parse.Span → S) (rule : S → Option E)
    (get : PT → layout.Tail) (put : PT → layout.Tail → PT) (role : Role) (hl : Lens get put) :
    (tailField FF conv set rule get put role).Laws (Refusals.of conv) where
  reads := (tail_reads tailStart rfl)
  single := fun l v n rest => by simp only [tailField]; unfold tailReads; split <;> simp
  opens := Or.inl ⟨_, by
    simp only [tailField]; unfold tailReads; rw [dite_eq_left (by simp : ([] : Bytes).length ≤ Usize.max)]; rfl⟩
  shifted := fun v b => by
    simp only [tailField, layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw,
      layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw.shifted]
    erw [shifted_span_eq]; cases spanShift v b.val <;> rfl
  into := fun e => by
    simp [tailField, core.convert.IntoFrom.into, core.convert.FromSame.from]
    exact (bind_ok e FF.from).trans (hc e)
  cut := hc _
  long := hc _
  short := fun _ => hc _
  ends_full := fun _ => tail_ends_full tailStart
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

#print axioms array_laws

end CodecMeaning.Parts
