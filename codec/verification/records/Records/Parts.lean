import CodecMeaning.Record
import CodecMeaning.Array
import CodecMeaning.Uint
import CodecMeaning.Counted
import CodecMeaning.EndsFull

/-! # Fields of the common wire types

A `layout!` field of type `[u8; N]`, `u8` or `u16 be`, as a `Field` of the
record theorem, with its laws: its part's theorem from `Array.lean` or
`Uint.lean`, the conversions `layout!` applies (`From<Flaw>` for the
struct's `Flaw`), and, for a field a length covers, `end` on its full part
from `EndsFull.lean`. A struct gives each field what it sets, its rule, its
role among the lengths, and where its part sits; the place facts are `rfl`
for nested pairs. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning.Parts

variable {S PT : Type}


/-- A `ReadArray<N>` at its start. -/
def arrayStart (N : Usize) : parse.ReadArray N :=
  { held := Array.repeat N 0#u8, «have» := 0#usize, given := false, out := none }

/-- A `Uint<N, Be, T>` at its start. -/
def uintStart (T : Type) (N : Usize) : parse.Uint parse.Be T N :=
  { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () }

/-- A `[u8; N]` field. -/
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
  get := get
  put := put

/-- A `u8` field. A length counts its value. -/
def u8Field (set : S → U8 → S) (rule : S → Option error.Flaw)
    (get : PT → parse.Uint parse.Be U8 1#usize) (put : PT → parse.Uint parse.Be U8 1#usize → PT)
    (role : Role := .plain) :
    Field error.Flaw S PT where
  L := U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := uintStart U8 1#usize
  reads := uintReads 1#usize beNat 255 (uintOf .U8)
  into := uintFlaw
  set := set
  rule := rule
  role := role
  length := fun v => v.val
  get := get
  put := put

/-- A `u16 be` field. A length counts its value. -/
def u16Field (set : S → U16 → S) (rule : S → Option error.Flaw)
    (get : PT → parse.Uint parse.Be U16 2#usize) (put : PT → parse.Uint parse.Be U16 2#usize → PT)
    (role : Role := .plain) :
    Field error.Flaw S PT where
  L := layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := uintStart U16 2#usize
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := uintFlaw
  set := set
  rule := rule
  role := role
  length := fun v => v.val
  get := get
  put := put

/-- Where a part sits among the parts: putting then getting gives it back,
and the rest is untouched. -/
structure Lens {P : Type} (get : PT → P) (put : PT → P → PT) : Prop where
  get_put : ∀ pt p, get (put pt p) = p
  put_get : ∀ pt, put pt (get pt) = pt
  put_put : ∀ pt p q, put (put pt p) q = put pt q

theorem array_laws (N : Usize) (hN : 0 < N.val) (set : S → Array U8 N → S)
    (rule : S → Option error.Flaw) (get : PT → parse.ReadArray N)
    (put : PT → parse.ReadArray N → PT) (role : Role) (hl : Lens get put) :
    (arrayField N set rule get put role).Laws Refusals.flaw where
  reads := (array_reads N (arrayStart N) rfl).reads_from
  single := fun l v n rest => by simp only [arrayField]; unfold arrayReads; split <;> simp
  opens := ⟨.nothing, by simp [arrayField, arrayReads]; omega⟩
  shifted := fun _ _ => rfl
  into := fun _ => by
    simp [arrayField, core.convert.IntoFrom.into, error.Flaw.Insts.CoreConvertFromCut.from,
      core.convert.FromSame.from]
  cut := rfl
  short := fun _ => rfl
  ends_full := fun _ => array_ends_full N (arrayStart N) rfl
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

theorem u8_laws (set : S → U8 → S) (rule : S → Option error.Flaw)
    (get : PT → parse.Uint parse.Be U8 1#usize) (put : PT → parse.Uint parse.Be U8 1#usize → PT)
    (role : Role) (hl : Lens get put) : (u8Field set rule get put role).Laws Refusals.flaw where
  reads := (u8_reads (uintStart U8 1#usize) rfl).reads_from
  single := fun l v n rest => by
    simp only [u8Field]; unfold uintReads; repeat' split
    all_goals simp
  opens := ⟨.nothing, by simp [u8Field, uintReads]⟩
  shifted := fun _ _ => rfl
  into := fun e => by
    cases e <;> simp [u8Field, uintFlaw, core.convert.IntoFrom.into,
      error.Flaw.Insts.CoreConvertFromUintError.from, core.convert.FromSame.from]
  cut := rfl
  short := fun _ => rfl
  ends_full := fun _ => uint_ends_full 1#usize _ _ (uintStart U8 1#usize) rfl
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

theorem u16_laws (set : S → U16 → S) (rule : S → Option error.Flaw)
    (get : PT → parse.Uint parse.Be U16 2#usize) (put : PT → parse.Uint parse.Be U16 2#usize → PT)
    (role : Role) (hl : Lens get put) : (u16Field set rule get put role).Laws Refusals.flaw where
  reads := (u16_be_reads (uintStart U16 2#usize) rfl).reads_from
  single := fun l v n rest => by
    simp only [u16Field]; unfold uintReads; repeat' split
    all_goals simp
  opens := ⟨.nothing, by simp [u16Field, uintReads]⟩
  shifted := fun _ _ => rfl
  into := fun e => by
    cases e <;> simp [u16Field, uintFlaw, core.convert.IntoFrom.into,
      error.Flaw.Insts.CoreConvertFromUintError.from, core.convert.FromSame.from]
  cut := rfl
  short := fun _ => rfl
  ends_full := fun _ => uint_ends_full 2#usize _ _ (uintStart U16 2#usize) rfl
  get_put := hl.get_put
  put_get := hl.put_get
  put_put := hl.put_put

end CodecMeaning.Parts
