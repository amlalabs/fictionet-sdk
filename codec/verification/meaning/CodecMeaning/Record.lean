module

public import CodecMeaning.Counted
public import CodecMeaning.Fields
public import Proofs
public import CodecMeaning.Pull

@[expose] public section

/-! # `Record<F>`: one field after another

`Record<F>` is the parser of every `layout!` struct. What it reads is
stated from the struct's field list: each field's part reads what its own
theorem says, the fields are read one after another, each field's rule is
checked on the fields read so far, and the value is the struct of the
values. The record refuses with the first part's refusal (through the
conversions the code applies) or the first rule that fails.

A length (`covers`) says how many bytes the fields it covers take. A field
that is a length *opens*: its value sets the bytes left. A covered field
reads only the bytes left: its part is given no more of them, and when they
run out the part is ended there, as if the input ended. A part with nothing
to give then refuses with `Short`. The last covered field *closes*: bytes
still left are refused with `Spare`.

When the input stops inside a field, ending follows `take`: the part's own
ending, then the next fields' endings on no bytes; a part that has nothing
to give refuses with `Cut`, unless the message has had no byte at all,
which gives nothing.

A part gives spans counted from its own start; the record moves them by
where the field starts (`shifted`), refusing `Long` when they do not fit a
`usize`. This file covers every field but counted lists. The facts a
struct must give are one structure, `Shape`, which the struct's proof discharges field by field from the code
`layout!` writes. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-! ## Record output contracts -/

/-- A record's size is the size of the values selected by its writer. -/
theorem record_size_of {F Wi E S PT V : Type}
    (W : layout.Writes F Wi E S PT V) (value : F) (values : V) (size : Usize)
    (hv : W.values value = ok values)
    (hs : W.WiresInst.size values = ok size) :
    layout.record_size W value = ok size := by
  simp [layout.record_size, hv, hs]

/-- Shifting scalar fields rebuilds the same record when its conversion is a round trip. -/
theorem record_shifted_of {F Wi E S PT V : Type}
    (W : layout.Writes F Wi E S PT V) (value : F) (values : V)
    (offset : Usize)
    (hv : W.values value = ok values)
    (hs : W.WiresInst.shifted values offset = ok (.Ok values))
    (hr : W.from_values values = ok value) :
    layout.record_shifted W value offset = ok (.Ok value) := by
  simp [layout.record_shifted, hv, hs, hr,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- The record wrapper composes its size, names, writer, and viewer callbacks. -/
theorem record_show_of {F V Wi E S PT Values : Type}
    (W : layout.Writes F Wi E S PT Values) (VI : view.View V)
    (value : F) (nm : view.Name) (pos : Usize) (bytes : Slice U8)
    (output : V) (values : Values) (size : Usize) (span : parse.Span)
    (opened shown closed : V) (names : Slice Str) (opens covered : U64)
    (hv : W.values value = ok values)
    (hs : W.WiresInst.size values = ok size)
    (hspan : layout.span_at pos size = ok span)
    (hopen : VI.«open» output nm span = ok opened)
    (hnames : W.NAMES = ok names) (hopens : W.OPENS = ok opens)
    (hcovered : W.FieldsInst.COVERED = ok covered)
    (hshow : W.WiresInst.«show» VI values
      { names := names, nth := 0#usize, opens := opens, covered := covered } pos bytes opened =
        ok shown)
    (hclose : VI.close shown = ok closed) :
    layout.record_show W VI value nm pos bytes output = ok closed := by
  simp [layout.record_show, hv, hs, hspan, hopen, hnames, hopens,
    hcovered, hshow, hclose]

/-- A lawful writer is total when its viewer callbacks and field writer return. -/
theorem record_show_total {F V Wi E S PT Values : Type}
    (W : layout.Writes F Wi E S PT Values) (VI : view.View V)
    (htotal : ViewTotal VI) (value : F) (nm : view.Name)
    (pos : Usize) (bytes : Slice U8) (output : V)
    (values : Values) (size : Usize) (names : Slice Str) (opens covered : U64)
    (hv : W.values value = ok values)
    (hs : W.WiresInst.size values = ok size)
    (hnames : W.NAMES = ok names) (hopens : W.OPENS = ok opens)
    (hcovered : W.FieldsInst.COVERED = ok covered)
    (hshow : ∀ opened, ∃ shown,
      W.WiresInst.«show» VI values
        { names := names, nth := 0#usize, opens := opens, covered := covered } pos bytes opened =
          ok shown) :
    ∃ closed, layout.record_show W VI value nm pos bytes output = ok closed := by
  let span : parse.Span :=
    { start := pos, «end» := core.num.Usize.saturating_add pos size }
  have hspan : layout.span_at pos size = ok span := by
    simp [layout.span_at, span, lift]
  obtain ⟨opened, hopen⟩ := htotal.open output nm span
  obtain ⟨shown, hshown⟩ := hshow opened
  obtain ⟨closed, hclose⟩ := htotal.close shown
  exact ⟨closed, record_show_of W VI value nm pos bytes output values size span
    opened shown closed names opens covered hv hs hspan hopen hnames hopens hcovered
    hshown hclose⟩

#print axioms record_size_of
#print axioms record_shifted_of
#print axioms record_show_of
#print axioms record_show_total

/-- Resetting the empty tail of a field list keeps it empty. -/
theorem tuple_parts_reset (u : Unit) :
    Tuple.Insts.Fictionet_codecLayoutParts.reset u = ok () := by
  unfold Tuple.Insts.Fictionet_codecLayoutParts.reset
  rfl

/-- Resetting a pair resets each part in order. -/
theorem pair_parts_reset {A B O E : Type} (pa : parse.Parse A O E)
    (ba : parse.Bytewise A) (pb : layout.Parts B) (a : A) (b : B)
    (a' : A) (b' : B) (ha : pa.reset a = ok a') (hb : pb.reset b = ok b') :
    Pair.Insts.Fictionet_codecLayoutParts.reset pa ba pb (a, b) =
      ok (a', b') := by
  unfold Pair.Insts.Fictionet_codecLayoutParts.reset
  change (do let x ← pa.reset a; let y ← pb.reset b; ok (x, y)) = _
  simp [ha, hb]

/-- A record settles its fields' parts from empty accumulated state. -/
theorem record_new {F E S PT : Type} (fields : layout.Fields F E S PT)
    (parts : PT) (seen : S) (hp : fields.parts = ok parts)
    (hs : fields.NOTHING = ok seen) :
    layout.Record.new fields = layout.Record.settle_pending fields
      (⟨0#usize, 0#usize, 0#usize, 0#usize, seen, parts, none⟩ :
        layout.Record F E S PT) := by
  unfold layout.Record.new
  rw [hp, hs]
  simp only [bind_ok]

/-- Resetting parts to their constructors gives the same settled record as construction. -/
theorem record_reset {F Wi E S PT V : Type} (W : layout.Writes F Wi E S PT V)
    (R : layout.Record F E S PT) (parts : PT) (seen : S)
    (hr : W.FieldsInst.PartsInst.reset R.parts = ok parts)
    (hp : W.FieldsInst.parts = ok parts) (hs : W.FieldsInst.NOTHING = ok seen) :
    layout.Record.Insts.Fictionet_codecParseParse.reset W R = layout.Record.new W.FieldsInst := by
  rw [record_new W.FieldsInst parts seen hp hs]
  simp only [layout.Record.Insts.Fictionet_codecParseParse.reset, hr, hs, bind_ok]

/-- Ending the input on a full state the parser reaches from `s` is fine
and changes nothing: what the state holds is still to give. A covered
field's part is ended when its bytes run out, which can be on the byte that
fills it. -/
def Parser.EndsFull {P α ε : Type} (m : Parser P α ε) (s : P) : Prop :=
  ∀ t, m.Reach s t → m.full t = true → m.stop t = ok (.Ok (), t)

/-- What a field is to the struct's lengths: on its own, a length, covered
by a length, or the last field a length covers. -/
inductive Role where
  | plain
  | opens
  | inside
  | closes

/-- Whether a length covers the field. -/
def Role.covered : Role → Bool
  | .inside => true
  | .closes => true
  | _ => false

/-- The `boundary` `layout!` gives a field's `take`: for a covered field,
whether no bytes are left. -/
def Role.boundary : Role → Usize → Bool
  | .inside, left => left = 0#usize
  | .closes, left => left = 0#usize
  | _, _ => false

/-- The refusals a struct gives of its own, converted to its error type:
`cut` for a part the input stops in with nothing to give, `short` for a
part whose length runs out with nothing to give, `long` for a count past
`usize::MAX`, and `spare` for bytes left after a length's last field. -/
structure Refusals (E : Type) where
  cut : E
  short : E
  long : E
  spare : E

/-- The refusals of a struct whose `From<Flaw>` turns a flaw `f` into `conv f`. -/
def Refusals.of {E : Type} (conv : error.Flaw → E) : Refusals E :=
  ⟨conv .Cut, conv .Short, conv .Long, conv .Spare⟩

@[simp] theorem Refusals.of_cut {E : Type} (conv : error.Flaw → E) : (Refusals.of conv).cut = conv .Cut := rfl
@[simp] theorem Refusals.of_short {E : Type} (conv : error.Flaw → E) :
    (Refusals.of conv).short = conv .Short := rfl
@[simp] theorem Refusals.of_long {E : Type} (conv : error.Flaw → E) : (Refusals.of conv).long = conv .Long := rfl
@[simp] theorem Refusals.of_spare {E : Type} (conv : error.Flaw → E) :
    (Refusals.of conv).spare = conv .Spare := rfl

/-- The refusals of a struct whose error is `Flaw` itself. -/
def Refusals.flaw : Refusals error.Flaw := Refusals.of id

@[simp] theorem Refusals.flaw_cut : Refusals.flaw.cut = .Cut := rfl
@[simp] theorem Refusals.flaw_short : Refusals.flaw.short = .Short := rfl
@[simp] theorem Refusals.flaw_long : Refusals.flaw.long = .Long := rfl
@[simp] theorem Refusals.flaw_spare : Refusals.flaw.spare = .Spare := rfl

/-- One field of a struct: its wire type's layout, what its part reads,
how the part's refusal becomes the struct's, what the field sets among the
fields read so far, its rule (the refusal of the first rule that fails, or
none), its role among the lengths and, for a length, the count of bytes its
value says, and where its part sits among the struct's parts. -/
structure Field (E S PT : Type) : Type 1 where
  {T α ε P W LE : Type}
  L : layout.Layout T α ε P W LE
  fromPart : core.convert.From E ε
  fromFlaw : core.convert.From E error.Flaw
  start : P
  reads : Bytes → Verdict α LE
  into : LE → E
  set : S → α → S
  rule : S → Option E
  role : Role
  length : α → Nat
  shift : α → Nat → Option α
  get : PT → P
  put : PT → P → PT

variable {F E S PT : Type}

namespace Field

variable (f : Field E S PT)

/-- The field's part. -/
abbrev parser : Parser f.P f.α f.LE := layoutParser f.L

/-- What a field needs for the record theorem: its part's theorem, a part
that gives one value and either waits for bytes or already holds an empty value, how its value's spans
move with where the field starts, the conversions it is read through, and
its place among the parts. A covered field's part is ended when its bytes
run out: ending it on a full state keeps what it holds. -/
structure Laws (r : Refusals E) : Prop where
  reads : f.parser.ReadsFrom f.start f.reads
  single : ∀ l v n rest, f.reads l ≠ .more v n rest
  opens : (∃ e, f.reads [] = .short e) ∨
    ∃ v, (∀ l, f.reads l = .last v 0) ∧ f.parser.Ends f.start (.value v)
  shifted : ∀ v (b : Usize), f.L.shifted v b =
    ok (match f.shift v b.val with | some w => .Ok w | none => .Err .Long)
  into : ∀ e, Std.bind (f.L.coreconvertIntoInst.into e) f.fromPart.from = ok (f.into e)
  cut : f.fromFlaw.from .Cut = ok r.cut
  long : f.fromFlaw.from .Long = ok r.long
  short : f.role.covered = true → f.fromFlaw.from .Short = ok r.short
  ends_full : f.role.covered = true → f.parser.EndsFull f.start
  get_put : ∀ pt p, f.get (f.put pt p) = p
  put_get : ∀ pt, f.put pt (f.get pt) = pt
  put_put : ∀ pt p q, f.put (f.put pt p) q = f.put pt q

/-- What settling the field's value `v` does, `left` bytes left: its rule
is checked on the fields read so far with `v` set; a length then sets the
bytes left to its count, refused with `long` past `usize::MAX`; the last
covered field refuses bytes still left with `spare`. The fields read so far
and the bytes left after it, or the refusal. -/
def settle (r : Refusals E) (seen : S) (left : Nat) (v : f.α) : Except E (S × Nat) :=
  match f.rule (f.set seen v) with
  | some e => .error e
  | none => match f.role with
    | .opens => if f.length v ≤ Usize.max then .ok (f.set seen v, f.length v) else .error r.long
    | .closes => if left = 0 then .ok (f.set seen v, 0) else .error r.spare
    | _ => .ok (f.set seen v, left)

/-- What the field gives the record for its part's value `v`, the field
starting `pos` bytes into the message: the value's spans moved by `pos`
(refused with `long` when they do not fit a `usize`), then settled. -/
def got (r : Refusals E) (seen : S) (left pos : Nat) (v : f.α) : Except E (S × Nat) :=
  match f.shift v pos with
  | none => .error r.long
  | some w => f.settle r seen left w

end Field

/-! ## What a record reads -/

/-- A verdict `n` bytes later. -/
def after (n : Nat) : Verdict F E → Verdict F E
  | .last v k => .last v (n + k)
  | .more v k rest => .more v (n + k) rest
  | .refuse e k => .refuse e (n + k)
  | .short e => .short e

/-- What ending the input inside field `f`, which starts `pos` bytes in,
gives the record, when the part ends with `e`: a value is placed and
settled, then the fields after it end with no bytes (`rest`); a part with
nothing refuses with `short` when its length has run out (`boundary`), else
with `cut`, unless the message is untouched, which gives nothing. -/
def endWith (f : Field E S PT) (r : Refusals E) (rest : S → Nat → Ending F E) (seen : S)
    (left pos : Nat) (untouched boundary : Bool) : Ending f.α f.LE → Ending F E
  | .value v => match f.got r seen left pos v with
    | .error e => .refuse e
    | .ok (s, k) => rest s k
  | .refuse e => .refuse (f.into e)
  | .refuseAfter e => .refuse (f.into e)
  | .nothing => if untouched && !boundary then .nothing
    else if boundary then .refuse r.short else .refuse r.cut

/-- What ending the input gives once the fields `fs` are left, none of them
started, `left` bytes left of a length, the next field `pos` bytes in. -/
def endRest (value : S → F) (r : Refusals E) : List (Field E S PT) → S → Nat → Nat → Ending F E
  | [], seen, _, _ => .value (value seen)
  | f :: fs, seen, left, pos => match f.reads [] with
    | .short e => endWith f r (fun s k => endRest value r fs s k pos) seen left pos false
        (f.role.covered && decide (left = 0)) e
    | .last v _ => endWith f r (fun s k => endRest value r fs s k pos) seen left pos false
        (f.role.covered && decide (left = 0)) (.value v)
    | .refuse e _ => .refuse (f.into e)
    | .more _ _ _ => .refuse r.cut

/-- Field `f`'s value `v`, the field starting `pos` bytes into the message
and its part taking `n` bytes, `left` bytes left of a length: placed and
settled, then the fields after it (`rest`) on the bytes after it. -/
def thenRest (f : Field E S PT) (r : Refusals E) (rest : S → Nat → Bytes → Verdict F E)
    (seen : S) (left pos : Nat) (v : f.α) (n : Nat) (l : Bytes) : Verdict F E :=
  match f.got r seen left pos v with
  | .error e => .refuse e n
  | .ok (s, k) => after n (rest s k (l.drop n))

/-- What the fields `fs` read from `l`, given the fields read so far,
`left` bytes left of a length, and the first of them starting `pos` bytes
into the message: each field's part on the bytes the fields before it left.
A covered field's part is given only the bytes left, and is ended where they
end. `first` says the first field of the struct is among them. -/
def readFields (value : S → F) (r : Refusals E) :
    List (Field E S PT) → S → Bool → Nat → Nat → Bytes → Verdict F E
  | [], seen, _, _, _, _ => .last (value seen) 0
  | f :: fs, seen, first, left, pos, l =>
    if f.role.covered then
      match f.reads (l.take left) with
      | .last v n =>
        thenRest f r (fun s k => readFields value r fs s false k (pos + n)) seen (left - n) pos v n l
      | .refuse e n => .refuse (f.into e) n
      | .short e =>
        if left ≤ l.length then
          match e with
          | .value v =>
            thenRest f r (fun s k => readFields value r fs s false k (pos + left)) seen 0 pos v left l
          | .refuse x => .refuse (f.into x) left
          | .refuseAfter x => .refuse (f.into x) left
          | .nothing => .refuse r.short left
        else
          .short (endWith f r (fun s k => endRest value r fs s k (pos + l.length)) seen
            (left - l.length) pos (first && l.isEmpty) false e)
      | .more _ _ _ => .refuse r.cut 0
    else
      match f.reads l with
      | .last v n =>
        thenRest f r (fun s k => readFields value r fs s false k (pos + n)) seen left pos v n l
      | .refuse e n => .refuse (f.into e) n
      | .short e =>
        .short (endWith f r (fun s k => endRest value r fs s k (pos + l.length)) seen left pos
          (first && l.isEmpty) false e)
      | .more _ _ _ => .refuse r.cut 0

/-- A record counts the bytes it has taken in a `usize`: the byte past
`lim` is refused with `long`. -/
def capped (lim : Nat) (long : E) (l : Bytes) : Verdict F E → Verdict F E
  | .last v n => if n ≤ lim then .last v n else .refuse long (lim + 1)
  | .refuse e n => if n ≤ lim then .refuse e n else .refuse long (lim + 1)
  | .short e => if l.length ≤ lim then .short e else .refuse long (lim + 1)
  | .more v n rest => .more v n rest

/-- What a record with fields `fs` reads: the fields one after another,
from no field read (`seen0`) and no length, the first field at the start,
refusing with `long` past `usize::MAX` bytes. -/
def recordReads (value : S → F) (r : Refusals E) (fs : List (Field E S PT)) (seen0 : S)
    (l : Bytes) : Verdict F E :=
  capped Usize.max r.long l (readFields value r fs seen0 true 0 0 l)

/-! ### Fields no length touches

A struct whose fields are all `plain`, with values that no place moves,
reads as the record theorem first said it: each field's rule, then the next
field on the bytes after it. -/

theorem Field.settle_plain (f : Field E S PT) (r : Refusals E) (seen : S) (left : Nat) (v : f.α)
    (h : f.role = .plain) :
    f.settle r seen left v = match f.rule (f.set seen v) with
      | some e => .error e
      | none => .ok (f.set seen v, left) := by
  unfold Field.settle
  rw [h]

theorem readFields_nil (value : S → F) (r : Refusals E) (seen : S) (first : Bool)
    (left pos : Nat) (l : Bytes) : readFields value r ([] : List (Field E S PT)) seen first left pos l =
      .last (value seen) 0 := rfl

theorem readFields_plain (value : S → F) (r : Refusals E) (f : Field E S PT)
    (fs : List (Field E S PT)) (seen : S) (first : Bool) (left pos : Nat) (l : Bytes)
    (h : f.role = .plain) (hs : ∀ v p, f.shift v p = some v) :
    readFields value r (f :: fs) seen first left pos l = match f.reads l with
      | .last v n => match f.rule (f.set seen v) with
        | some e => .refuse e n
        | none => after n (readFields value r fs (f.set seen v) false left (pos + n) (l.drop n))
      | .refuse e n => .refuse (f.into e) n
      | .short e => .short (endWith f r (fun s k => endRest value r fs s k (pos + l.length)) seen
          left pos (first && l.isEmpty) false e)
      | .more _ _ _ => .refuse r.cut 0 := by
  have hc : f.role.covered = false := by rw [h]; rfl
  simp only [readFields, hc, Bool.false_eq_true, ↓reduceIte]
  cases f.reads l with
  | last v n =>
    simp only [thenRest, Field.got, hs, Field.settle_plain f r seen left v h]
    cases f.rule (f.set seen v) <;> rfl
  | _ => rfl

theorem Field.got_plain (f : Field E S PT) (r : Refusals E) (seen : S) (left pos : Nat) (v : f.α)
    (h : f.role = .plain) (hs : ∀ v p, f.shift v p = some v) :
    f.got r seen left pos v = match f.rule (f.set seen v) with
      | some e => .error e
      | none => .ok (f.set seen v, left) := by
  simp only [Field.got, hs]
  exact Field.settle_plain f r seen left v h

/-! ## The translated record -/

variable {Wi V : Type}

/-- The translated `Record<F>`. -/
def recordParser (W : layout.Writes F Wi E S PT V) :
    Parser (layout.Record F E S PT) F E where
  bytes := layout.Record.Insts.Fictionet_codecParseBytewise W.FieldsInst
  next := layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next W.FieldsInst
  stop := layout.Record.Insts.Fictionet_codecParseParse.end W

/-- The record after field `f` gives a value and settles: the next field,
from the bytes read so far, with the fields read so far `s` and `k` bytes
left. -/
abbrev moved (f : Field E S PT) (R : layout.Record F E S PT) (p : f.P) (s : S) (k : Nat) :
    layout.Record F E S PT :=
  { R with
    «at» := core.num.Usize.saturating_add R.at 1#usize
    base := R.used
    left := uintOf .Usize k
    seen := s
    parts := f.put R.parts p }

/-- What `settle_field` does at a field's place, as `layout!` writes it:
the part's value, if it has one, is set and its rule checked; a length sets
the bytes left, the last covered field checks none are left; then the
record moves to the next field. -/
def settleAt (f : Field E S PT) (r : Refusals E) (R : layout.Record F E S PT) (ending : Bool) :
    Result (core.result.Result Bool E × layout.Record F E S PT) := do
  let (res, p) ← layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) ending
    (f.role.boundary R.left) ((R.used = 0#usize) && (R.at = 0#usize)) R.base
  match res with
  | .Ok none => ok (.Ok false, { R with parts := f.put R.parts p })
  | .Ok (some v) => match f.rule (f.set R.seen v) with
    | some e => ok (.Err e, { R with seen := f.set R.seen v, parts := f.put R.parts p })
    | none => match f.role with
      | .opens =>
        if f.length v ≤ Usize.max then
          ok (.Ok true, moved f R p (f.set R.seen v) (f.length v))
        else ok (.Err r.long, { R with seen := f.set R.seen v, parts := f.put R.parts p })
      | .closes =>
        if R.left = 0#usize then ok (.Ok true, moved f R p (f.set R.seen v) R.left.val)
        else ok (.Err r.spare, { R with seen := f.set R.seen v, parts := f.put R.parts p })
      | _ => ok (.Ok true, moved f R p (f.set R.seen v) R.left.val)
  | .Err e => ok (.Err e, { R with parts := f.put R.parts p })

/-- What a struct's code gives the record theorem: each field's laws, its
place among the parts, which fields a length covers, and the code `layout!`
writes for each field. A struct's proof discharges it field by field. -/
structure Shape (W : layout.Writes F Wi E S PT V) (fs : List (Field E S PT))
    (value : S → F) (r : Refusals E) (seen0 : S) : Prop where
  fields : ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → f.Laws r
  nonempty : fs ≠ []
  first_plain : ∀ f : Field E S PT, fs[0]? = some f → f.role.covered = false
  first_nothing : ∀ f : Field E S PT, fs[0]? = some f → ∀ p2 p3,
    f.parser.stop f.start = ok (.Ok (), p2) → f.parser.next p2 = ok (none, p3) →
    ∃ p4, f.parser.next p3 = ok (none, p4)
  done : ∃ d, W.FieldsInst.DONE = ok d ∧ d.val = fs.length
  covered : ∃ c : U64, W.FieldsInst.COVERED = ok c ∧
    ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → c.val.testBit i = f.role.covered
  nothing : W.FieldsInst.NOTHING = ok seen0
  parts : ∃ pt, W.FieldsInst.parts = ok pt ∧ ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → f.get pt = f.start
  later : ∀ (i : Nat) (f : Field E S PT) (j : Nat) (g : Field E S PT), fs[i]? = some f → fs[j]? = some g → i < j →
    ∀ pt p, g.get (f.put pt p) = g.get pt
  full_at : ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → ∀ pt (a : Usize), a.val = i →
    W.FieldsInst.PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt)
  byte_at : ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → ∀ pt (a : Usize) b, a.val = i →
    W.FieldsInst.PartsInst.byte_at pt a b =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) b) (fun p => ok (f.put pt p))
  run_at : ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → ∀ pt (a : Usize) bytes used limit, a.val = i →
    W.FieldsInst.PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2))
  settle : ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → ∀ R ending, R.at.val = i →
    W.FieldsInst.settle_field R ending = settleAt f r R ending
  value : ∀ seen, W.FieldsInst.value seen = ok (value seen)
  long : core.convert.IntoFrom.into W.FieldsInst.coreconvertFromSelf_ErrorFlawInst .Long = ok r.long

/-! ## Numbers -/

theorem uintOf_self (x : Usize) : uintOf .Usize x.val = x := by
  apply UScalar.eq_of_val_eq
  rw [usize_of_val _ (by scalar_tac)]

theorem Role.boundary_of (role : Role) (k : Nat) (hk : k ≤ Usize.max) :
    role.boundary (uintOf .Usize k) = (role.covered && decide (k = 0)) := by
  have hv := usize_of_val k hk
  have : (uintOf .Usize k = 0#usize) ↔ k = 0 := by
    constructor
    · intro h0; rw [h0] at hv; simp at hv; omega
    · intro h0; apply UScalar.eq_of_val_eq; rw [hv, h0]; simp
  cases role <;> simp [Role.boundary, Role.covered, this]

theorem Role.boundary_false (role : Role) (left : Usize) (h : role.covered = true → left ≠ 0#usize) :
    role.boundary left = false := by
  cases role <;> simp_all [Role.boundary, Role.covered]

theorem Role.covered_of_boundary (role : Role) (left : Usize) (h : role.boundary left = true) :
    role.covered = true ∧ left = 0#usize := by
  cases role <;> simp_all [Role.boundary, Role.covered]

theorem Role.boundary_not_covered (role : Role) (left : Usize) (h : role.covered = false) :
    role.boundary left = false := by
  cases role <;> simp_all [Role.boundary, Role.covered]

theorem Role.boundary_covered (role : Role) (left : Usize) (h : role.covered = true) :
    role.boundary left = decide (left = 0#usize) := by
  cases role <;> simp_all [Role.boundary, Role.covered]

/-- The bytes a covered field leaves after taking `n` of them. -/
def spend (f : Field E S PT) (left : Usize) (n : Nat) : Usize :=
  if f.role.covered then uintOf .Usize (left.val - n) else left

theorem spend_zero (f : Field E S PT) (left : Usize) : spend f left 0 = left := by
  unfold spend; split <;> simp [uintOf_self]

theorem spend_val (f : Field E S PT) (left : Usize) (n : Nat) :
    (spend f left n).val = if f.role.covered then left.val - n else left.val := by
  unfold spend; split
  · exact usize_of_val _ (by scalar_tac)
  · rfl

theorem spend_spend (f : Field E S PT) (left : Usize) (a b : Nat) :
    spend f (spend f left a) b = spend f left (a + b) := by
  unfold spend; split
  · rw [usize_of_val _ (by scalar_tac)]; congr 1; omega
  · rfl

theorem sat_sub_spend (f : Field E S PT) (left : Usize) (n : Usize) :
    core.num.Usize.saturating_sub left (if f.role.covered then n else 0#usize) =
      spend f left n.val := by
  apply UScalar.eq_of_val_eq
  rw [usize_sat_sub_val, spend_val]
  split <;> simp

/-! ## A field's part through `take` and `field` -/

/-- What `field` gives for the part's value `v`, the field starting `base`
bytes in: the value with its spans moved, or `long` when they do not fit. -/
def fieldOut (f : Field E S PT) (r : Refusals E) (v : f.α) (base : Usize) (p : f.P) :
    Result (core.result.Result (Option f.α) E × f.P) :=
  match f.shift v base.val with
  | some w => ok (.Ok (some w), p)
  | none => ok (.Err r.long, p)

section Take

variable (f : Field E S PT) {r : Refusals E} (hf : f.Laws r)

include hf in
theorem Field.Laws.into_ok (e : f.LE) :
    ∃ t, f.L.coreconvertIntoInst.into e = ok t ∧ f.fromPart.from t = ok (f.into e) := by
  have h := hf.into e
  cases hi : f.L.coreconvertIntoInst.into e with
  | ret t => rw [hi] at h; exact ⟨t, rfl, by simpa using h⟩
  | vis i k => rw [hi] at h; simp at h
  | div => rw [hi] at h; simp at h

theorem field_next_none (p p' : f.P) (untouched : Bool) (base : Usize)
    (h : f.parser.next p = ok (none, p')) :
    layout.field f.L f.fromPart f.fromFlaw p false false untouched base = ok (.Ok none, p') := by
  simp only [Field.parser, layoutParser] at h
  simp [layout.field, layout.take, h]

include hf in
theorem field_next_last (p p' : f.P) (v : f.α) (untouched : Bool) (base : Usize)
    (h : f.parser.next p = ok (some (.Ok (.Last v)), p')) :
    layout.field f.L f.fromPart f.fromFlaw p false false untouched base =
      fieldOut f r v base p' := by
  simp only [Field.parser, layoutParser] at h
  simp only [layout.field, layout.take, h, hf.shifted, fieldOut]
  rcases hsh : f.shift v base.val with _ | w <;> simp [hsh, hf.long]

include hf in
theorem field_next_err (p p' : f.P) (x : f.LE) (untouched : Bool) (base : Usize)
    (h : f.parser.next p = ok (some (.Err x), p')) :
    layout.field f.L f.fromPart f.fromFlaw p false false untouched base =
      ok (.Err (f.into x), p') := by
  obtain ⟨t, ht, hft⟩ := Field.Laws.into_ok f hf x
  simp only [Field.parser, layoutParser] at h
  simp [layout.field, layout.take, h, ht, hft]

include hf in
theorem field_stop_err (p p1 : f.P) (x : f.LE) (ending boundary untouched : Bool) (base : Usize)
    (hc : (ending || boundary) = true) (h : f.parser.stop p = ok (.Err x, p1)) :
    layout.field f.L f.fromPart f.fromFlaw p ending boundary untouched base =
      ok (.Err (f.into x), p1) := by
  obtain ⟨t, ht, hft⟩ := Field.Laws.into_ok f hf x
  simp only [Field.parser, layoutParser] at h
  simp [layout.field, layout.take, hc, h, ht, hft]

include hf in
theorem field_stop_last (p p1 p2 : f.P) (v : f.α) (ending boundary untouched : Bool) (base : Usize)
    (hc : (ending || boundary) = true) (hs : f.parser.stop p = ok (.Ok (), p1))
    (h : f.parser.next p1 = ok (some (.Ok (.Last v)), p2)) :
    layout.field f.L f.fromPart f.fromFlaw p ending boundary untouched base =
      fieldOut f r v base p2 := by
  simp only [Field.parser, layoutParser] at hs h
  unfold fieldOut
  rcases hsh : f.shift v base.val with _ | w <;>
    simp [layout.field, layout.take, hc, hs, h, hf.shifted, hsh, hf.long]

include hf in
theorem field_stop_next_err (p p1 p2 : f.P) (x : f.LE) (ending boundary untouched : Bool)
    (base : Usize) (hc : (ending || boundary) = true) (hs : f.parser.stop p = ok (.Ok (), p1))
    (h : f.parser.next p1 = ok (some (.Err x), p2)) :
    layout.field f.L f.fromPart f.fromFlaw p ending boundary untouched base =
      ok (.Err (f.into x), p2) := by
  obtain ⟨t, ht, hft⟩ := Field.Laws.into_ok f hf x
  simp only [Field.parser, layoutParser] at hs h
  simp [layout.field, layout.take, hc, hs, h, ht, hft]

include hf in
theorem field_stop_none (p p1 p2 : f.P) (ending boundary untouched : Bool) (base : Usize)
    (hc : (ending || boundary) = true) (hb : boundary = true → f.role.covered = true)
    (hs : f.parser.stop p = ok (.Ok (), p1)) (h : f.parser.next p1 = ok (none, p2)) :
    layout.field f.L f.fromPart f.fromFlaw p ending boundary untouched base =
      if untouched && !boundary then ok (.Ok none, p2)
      else if boundary then ok (.Err r.short, p2) else ok (.Err r.cut, p2) := by
  simp only [Field.parser, layoutParser] at hs h
  cases boundary with
  | false =>
    have he : ending = true := by simpa using hc
    subst he
    cases untouched <;> simp [layout.field, layout.take, hs, h, hf.cut]
  | true =>
    have hsh := hf.short (hb rfl)
    cases ending <;> cases untouched <;> simp [layout.field, layout.take, hs, h, hsh]

end Take

/-! ## The record's loop -/

section Loop

variable (FI : layout.Fields F E S PT)

/-- The parts of a record, as the loop returns them. -/
abbrev tup (R : layout.Record F E S PT) (res : core.result.Result Unit E) :
    Usize × Usize × Usize × Usize × S × PT ×
      Option (core.result.Result (parse.Fed F) E) × core.result.Result Unit E :=
  (R.at, R.used, R.base, R.left, R.seen, R.parts, R.out, res)

theorem loop_stop (d : Usize) (R : layout.Record F E S PT) (ending : Bool)
    (res : core.result.Result Unit E) :
    layout.Record.settle_loop FI d R ending false res = ok (tup R res) := by
  rw [layout.Record.settle_loop]
  split <;> simp

theorem loop_err (d : Usize) (R : layout.Record F E S PT) (ending : Bool) (e : E) :
    layout.Record.settle_loop FI d R ending true (.Err e) = ok (tup R (.Err e)) := by
  rw [layout.Record.settle_loop]
  split <;> simp [core.result.Result.is_ok]

theorem loop_done (d : Usize) (R : layout.Record F E S PT) (ending advancing : Bool)
    (res : core.result.Result Unit E) (hd : d.val ≤ R.at.val) :
    layout.Record.settle_loop FI d R ending advancing res = ok (tup R res) := by
  rw [layout.Record.settle_loop]
  have : ¬ R.at < d := by scalar_tac
  simp [this]

theorem loop_moved (d : Usize) (R R1 : layout.Record F E S PT) (ending moved : Bool)
    (hd : R.at.val < d.val) (h : FI.settle_field R ending = ok (.Ok moved, R1)) :
    layout.Record.settle_loop FI d R ending true (.Ok ()) =
      layout.Record.settle_loop FI d R1 ending moved (.Ok ()) := by
  conv_lhs => rw [layout.Record.settle_loop]
  have : R.at < d := by scalar_tac
  simp [this, core.result.Result.is_ok, h]

theorem loop_refused (d : Usize) (R R1 : layout.Record F E S PT) (ending : Bool) (e : E)
    (hd : R.at.val < d.val) (h : FI.settle_field R ending = ok (.Err e, R1)) :
    layout.Record.settle_loop FI d R ending true (.Ok ()) = ok (tup R1 (.Err e)) := by
  rw [layout.Record.settle_loop]
  have : R.at < d := by scalar_tac
  simp [this, core.result.Result.is_ok, h, loop_err]

theorem settle_done (R : layout.Record F E S PT) (ending : Bool) (d : Usize)
    (hd : FI.DONE = ok d) (h : d.val ≤ R.at.val) :
    layout.Record.settle FI R ending = ok (.Ok (), R) := by
  simp [layout.Record.settle, hd, Nat.not_lt.mpr h]

theorem settle_refused (R R1 : layout.Record F E S PT) (ending : Bool) (d : Usize) (e : E)
    (hd : FI.DONE = ok d) (h : R.at.val < d.val)
    (hl : layout.Record.settle_loop FI d R ending true (.Ok ()) = ok (tup R1 (.Err e))) :
    layout.Record.settle FI R ending = ok (.Err e, R1) := by
  simp [layout.Record.settle, hd, Nat.not_le.mpr h, hl, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem settle_open (R R1 : layout.Record F E S PT) (ending : Bool) (d : Usize)
    (hd : FI.DONE = ok d) (h : R.at.val < d.val)
    (hl : layout.Record.settle_loop FI d R ending true (.Ok ()) = ok (tup R1 (.Ok ())))
    (hn : R1.at.val ≠ d.val) :
    layout.Record.settle FI R ending = ok (.Ok (), R1) := by
  have hne : R1.at ≠ d := by intro he; apply hn; rw [he]
  simp [layout.Record.settle, hd, Nat.not_le.mpr h, hl, core.result.Result.Insts.CoreOpsTry.branch, hne]

theorem settle_given (R R1 : layout.Record F E S PT) (ending : Bool) (d : Usize) (v : F)
    (hd : FI.DONE = ok d) (h : R.at.val < d.val)
    (hl : layout.Record.settle_loop FI d R ending true (.Ok ()) = ok (tup R1 (.Ok ())))
    (hn : R1.at.val = d.val) (hv : FI.value R1.seen = ok v) :
    layout.Record.settle FI R ending = ok (.Ok (), { R1 with out := some (.Ok (.Last v)) }) := by
  have he : R1.at = d := by scalar_tac
  simp [layout.Record.settle, hd, Nat.not_le.mpr h, hl, core.result.Result.Insts.CoreOpsTry.branch, he, hv]

/-- A field that moves on, to a field before the last: settling goes on
from there. -/
theorem settle_moved (R R1 : layout.Record F E S PT) (ending : Bool) (d : Usize)
    (hd : FI.DONE = ok d) (h : R.at.val < d.val) (h1 : R1.at.val < d.val)
    (hs : FI.settle_field R ending = ok (.Ok true, R1)) :
    layout.Record.settle FI R ending = layout.Record.settle FI R1 ending := by
  simp only [layout.Record.settle, hd, bind_ok,
    show ¬ d ≤ R.at by scalar_tac, show ¬ d ≤ R1.at by scalar_tac, ↓reduceIte,
    loop_moved FI d R R1 ending true h hs]

end Loop

/-! ## One field settled -/

section SettleAt

variable (f : Field E S PT) {r : Refusals E} (R : layout.Record F E S PT)

/-- `settleAt`, once the part has a value: the value settles as
`Field.settle` says. A refusal keeps the value among the fields read. -/
theorem settleAt_some (ending : Bool) (p : f.P) (v : f.α)
    (h : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) ending (f.role.boundary R.left)
      ((R.used = 0#usize) && (R.at = 0#usize)) R.base = ok (.Ok (some v), p)) :
    settleAt f r R ending = match f.settle r R.seen R.left.val v with
      | .error e => ok (.Err e, { R with seen := f.set R.seen v, parts := f.put R.parts p })
      | .ok (s, k) => ok (.Ok true, moved f R p s k) := by
  unfold settleAt Field.settle
  rw [h]
  cases hr : f.rule (f.set R.seen v) with
  | some e => simp [hr]
  | none =>
    cases hrole : f.role with
    | plain => simp [hr]
    | inside => simp [hr]
    | opens => by_cases hl : f.length v ≤ Usize.max <;> simp [hr, hl]
    | closes =>
      by_cases h0 : R.left = 0#usize
      · have : R.left.val = 0 := by rw [h0]; rfl
        simp [hr, h0]
      · have : R.left.val ≠ 0 := by intro hv; apply h0; scalar_tac
        simp [hr, h0, this]

theorem settleAt_none (ending : Bool) (p : f.P)
    (h : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) ending (f.role.boundary R.left)
      ((R.used = 0#usize) && (R.at = 0#usize)) R.base = ok (.Ok none, p)) :
    settleAt f r R ending = ok (.Ok false, { R with parts := f.put R.parts p }) := by
  simp [settleAt, h]

theorem settleAt_err (ending : Bool) (p : f.P) (e : E)
    (h : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) ending (f.role.boundary R.left)
      ((R.used = 0#usize) && (R.at = 0#usize)) R.base = ok (.Err e, p)) :
    settleAt f r R ending = ok (.Err e, { R with parts := f.put R.parts p }) := by
  simp [settleAt, h]

/-- `settleAt`, once `field` gives the part's value `v` placed `R.base`
bytes in: the value is placed and settled as `Field.got` says. -/
theorem settleAt_out (ending : Bool) (p : f.P) (v : f.α)
    (h : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) ending (f.role.boundary R.left)
      ((R.used = 0#usize) && (R.at = 0#usize)) R.base = fieldOut f r v R.base p) :
    (∀ e, f.got r R.seen R.left.val R.base.val v = .error e →
      ∃ R1, settleAt f r R ending = ok (.Err e, R1)) ∧
    (∀ s k, f.got r R.seen R.left.val R.base.val v = .ok (s, k) →
      settleAt f r R ending = ok (.Ok true, moved f R p s k)) := by
  unfold fieldOut at h
  unfold Field.got
  cases hsh : f.shift v R.base.val with
  | none =>
    simp only [hsh] at h
    refine ⟨fun e he => ?_, fun s k he => by cases he⟩
    cases he
    exact ⟨_, settleAt_err f R ending p _ h⟩
  | some w =>
    simp only [hsh] at h
    have hs := settleAt_some (r := r) f R ending p w h
    exact ⟨fun e he => ⟨_, by simp only at he; rw [hs, he]⟩, fun s k he => by simp only at he; rw [hs, he]⟩

variable (hf : f.Laws r)
include hf

theorem settleAt_waits (hb : f.role.boundary R.left = false)
    (h : f.parser.next (f.get R.parts) = ok (none, f.get R.parts)) :
    settleAt f r R false = ok (.Ok false, R) := by
  rw [settleAt_none f R false (f.get R.parts) (by rw [hb]; exact field_next_none f _ _ _ _ h),
    hf.put_get]

omit R in
/-- A field's part at its start waits for a byte, and its ending there is
what it reads from no bytes. -/
theorem Field.Laws.at_start (hshort : ∃ e, f.reads [] = .short e) :
    f.parser.full f.start = false ∧ f.parser.next f.start = ok (none, f.start) ∧
      ∃ e, f.reads [] = .short e ∧ f.parser.Ends f.start e := by
  obtain ⟨e, he⟩ := hshort
  have hm := hf.reads.meets []
  rw [he] at hm
  obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := hm
  have hs : s1 = f.start := by
    simp [Parser.feed, CodecInputProofs.feed] at hfeed
    exact hfeed.symm
  subst hs
  exact ⟨hfull, hnext, e, he, hends⟩

/-- A field may already hold an empty value before any byte arrives. -/
theorem Field.Laws.start_ending :
    ∃ e, f.parser.Ends f.start e ∧
      ∀ (value : S → F) (fs : List (Field E S PT)) (seen : S) (left pos : Nat),
        endRest value r (f :: fs) seen left pos =
          endWith f r (fun s k => endRest value r fs s k pos) seen left pos false
            (f.role.covered && decide (left = 0)) e := by
  rcases hf.opens with hshort | ⟨v, hv, he⟩
  · obtain ⟨_, _, e, hread, he⟩ := Field.Laws.at_start f hf hshort
    exact ⟨e, he, fun _ _ _ _ _ => by simp only [endRest, hread]⟩
  · exact ⟨.value v, he, fun _ _ _ _ _ => by simp only [endRest, hv]⟩

end SettleAt

/-- A part's value is settled: the next field's place, the bytes read so
far, the bytes left and the fields read so far, as `Field.settle` says. -/
theorem moved_at (f : Field E S PT) (R : layout.Record F E S PT) (p : f.P) (s : S) (k : Nat)
    (hb : R.at.val < Usize.max) : (moved f R p s k).at.val = R.at.val + 1 := by
  have := usize_sat_add_val R.at 1#usize
  scalar_tac

theorem Field.settle_le (f : Field E S PT) (r : Refusals E) (seen : S) (left : Nat) (v : f.α)
    (s : S) (k : Nat) (hl : left ≤ Usize.max) (h : f.settle r seen left v = .ok (s, k)) :
    k ≤ Usize.max := by
  unfold Field.settle at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · split at h
      · cases h; omega
      · cases h
    · cases h; exact hl

theorem Field.got_le (f : Field E S PT) (r : Refusals E) (seen : S) (left pos : Nat) (v : f.α)
    (s : S) (k : Nat) (hl : left ≤ Usize.max) (h : f.got r seen left pos v = .ok (s, k)) :
    k ≤ Usize.max := by
  unfold Field.got at h
  split at h
  · cases h
  · exact Field.settle_le f r seen left _ s k hl h

/-! ## The record under a struct's shape -/

section Machine

variable {W : layout.Writes F Wi E S PT V} {fs : List (Field E S PT)} {value : S → F}
  {r : Refusals E} {seen0 : S}

/-- A record reading field `i`, `f`, whose part has taken `pre`, with the
parts after it at their start. -/
structure Open (fs : List (Field E S PT)) (R : layout.Record F E S PT) (i : Nat)
    (f : Field E S PT) (pre : Bytes) : Prop where
  get : fs[i]? = some f
  at_eq : R.at.val = i
  out : R.out = none
  fresh : ∀ (j : Nat) (g : Field E S PT), fs[j]? = some g → i < j → g.get R.parts = g.start
  part : f.parser.feed f.start pre = (f.get R.parts, [])
  base : R.base.val + pre.length = R.used.val

theorem lt_of_get {fs : List (Field E S PT)} {i : Nat} {f : Field E S PT} (h : fs[i]? = some f) :
    i < fs.length := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hi, _⟩
  exact hi

theorem Open.reach {R : layout.Record F E S PT} {i : Nat} {f : Field E S PT} {pre : Bytes}
    (ho : Open fs R i f pre) : f.parser.Reach f.start (f.get R.parts) := by
  have := f.parser.feed_reach (s := f.start) Parser.Reach.start pre
  rw [ho.part] at this
  exact this

/-- What settling leaves of `R0`: the record settled, or, on a refusal, the
record done with the refusal to give. -/
def Settles (FI : layout.Fields F E S PT) (d : Usize) (R0 R' : layout.Record F E S PT) : Prop :=
  layout.Record.settle FI R0 false = ok (.Ok (), R') ∨
    ∃ e R1, layout.Record.settle FI R0 false = ok (.Err e, R1) ∧
      R' = { R1 with «at» := d, out := some (.Err e) }

/-- Settling pending fields stores a refusal in the record for its source. -/
theorem settle_pending_of (FI : layout.Fields F E S PT) (d : Usize)
    (R R' : layout.Record F E S PT) (hd : FI.DONE = ok d) (hs : Settles FI d R R') :
    layout.Record.settle_pending FI R = ok R' := by
  unfold layout.Record.settle_pending
  rcases hs with hs | ⟨e, R1, hs, rfl⟩ <;> simp [hs, hd]

theorem settles_ok (FI : layout.Fields F E S PT) (d : Usize) (R0 R1 R' : layout.Record F E S PT)
    (hs : layout.Record.settle FI R0 false = ok (.Ok (), R1)) (h : Settles FI d R0 R') : R' = R1 := by
  rcases h with h | ⟨e, R2, h, _⟩
  · rw [hs, Result.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
  · rw [hs, Result.ok.injEq, Prod.mk.injEq] at h; cases h.1

theorem settles_err (FI : layout.Fields F E S PT) (d : Usize) (R0 R1 R' : layout.Record F E S PT)
    (e : E) (hs : layout.Record.settle FI R0 false = ok (.Err e, R1)) (h : Settles FI d R0 R') :
    R' = { R1 with «at» := d, out := some (.Err e) } := by
  rcases h with h | ⟨e', R2, h, hR⟩
  · rw [hs, Result.ok.injEq, Prod.mk.injEq] at h; cases h.1
  · rw [hs, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨he, hR2⟩ := h
    cases he; subst hR2; exact hR

/-- What a record reaches: reading a field whose part waits for a byte,
with bytes left when a length covers it, or done, holding a value or a
refusal. -/
def Inv (fs : List (Field E S PT)) (R : layout.Record F E S PT) : Prop :=
  (∃ i f pre, Open fs R i f pre ∧ f.parser.full (f.get R.parts) = false ∧
    f.role.boundary R.left = false) ∨
    (R.at.val = fs.length ∧ ∀ v, R.out ≠ some (.Ok (.More v)))

variable (h : Shape W fs value r seen0)
include h

/-- Whether a length covers the field being read: the field's role. -/
theorem Shape.covered_at (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT)
    (hg : fs[i]? = some f) (ha : R.at.val = i) :
    layout.Record.covered W.FieldsInst R = ok f.role.covered := by
  obtain ⟨c, hc, hbits⟩ := h.covered
  rw [← hbits i f hg]
  unfold layout.Record.covered
  split
  · rename_i hlt
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.ShiftRight_spec c R.at (by scalar_tac))
    simp only [hc, bind_ok, hz, lift]
    have hv : (z &&& 1#u64).val = (c.val >>> i) % 2 := by
      rw [UScalar.val_and, hzv.1, ha]
      simp [Nat.and_one_is_mod]
    show _ = ok (1 &&& (c.val >>> i) != 0)
    rw [Nat.one_and_eq_mod_two]
    by_cases hm : (c.val >>> i) % 2 = 0
    · have : z &&& 1#u64 = 0#u64 := UScalar.eq_of_val_eq (by rw [hv, hm]; rfl)
      simp [this, hm]
    · have : z &&& 1#u64 ≠ 0#u64 := fun h0 => hm (by rw [← hv, h0]; rfl)
      have h1 : c.val >>> i % 2 = 1 := by omega
      simp [bne_iff_ne, this, h1]
  · rename_i hge
    have hc64 : c.val < 2 ^ 64 := by scalar_tac
    have hp : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by scalar_tac)
    rw [Nat.testBit_lt_two_pow (by omega)]

theorem Shape.covered_open (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) : layout.Record.covered W.FieldsInst R = ok f.role.covered :=
  h.covered_at R i f ho.get ho.at_eq

theorem Shape.len_le : fs.length ≤ Usize.max := by
  obtain ⟨d, _, hdv⟩ := h.done
  have := d.hmax
  scalar_tac

/-- The parts after field `i` stay at their start when field `i`'s part
changes. -/
theorem Shape.fresh_put (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (p : f.P) :
    ∀ (j : Nat) (g : Field E S PT), fs[j]? = some g → i < j →
      g.get (f.put R.parts p) = g.start := by
  intro j g hg hij
  rw [h.later i f j g ho.get hg hij]
  exact ho.fresh j g hg hij

/-- Settling field `i` whose part has nothing to give, with bytes left when
a length covers it: the record stays as it is. -/
theorem Shape.settle_waits (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hb : f.role.boundary R.left = false)
    (hn : f.parser.next (f.get R.parts) = ok (none, f.get R.parts)) :
    layout.Record.settle W.FieldsInst R false = ok (.Ok (), R) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  have hs : W.FieldsInst.settle_field R false = ok (.Ok false, R) := by
    rw [h.settle i f ho.get R false ho.at_eq]
    exact settleAt_waits f R (h.fields i f ho.get) hb hn
  apply settle_open _ R R false d hd (by omega)
  · rw [loop_moved _ d R R false false (by omega) hs, loop_stop]
  · omega

/-! ### A field's value settled -/

/-- Field `i`'s part gives `v`, and placing or settling it refuses. -/
theorem Shape.settle_some_err (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT)
    (pre : Bytes) (ho : Open fs R i f pre) (ending : Bool) (p : f.P) (v : f.α) (e : E)
    (hfield : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) ending
      (f.role.boundary R.left) ((R.used = 0#usize) && (R.at = 0#usize)) R.base =
      fieldOut f r v R.base p)
    (hs : f.got r R.seen R.left.val R.base.val v = .error e) :
    ∃ R1, layout.Record.settle W.FieldsInst R ending = ok (.Err e, R1) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  obtain ⟨R1, hR1⟩ := (settleAt_out f R ending p v hfield).1 e hs
  have hsf : W.FieldsInst.settle_field R ending = ok (.Err e, R1) := by
    rw [h.settle i f ho.get R ending ho.at_eq, hR1]
  exact ⟨R1, settle_refused _ R _ ending d e hd (by omega) (loop_refused _ d R _ ending e (by omega) hsf)⟩

/-- The last field's part gives `v`, and it settles: the record gives the
struct. -/
theorem Shape.settle_some_last (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT)
    (pre : Bytes) (ho : Open fs R i f pre) (ending : Bool) (p : f.P) (v : f.α) (s : S) (k : Nat)
    (hfield : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) ending
      (f.role.boundary R.left) ((R.used = 0#usize) && (R.at = 0#usize)) R.base =
      fieldOut f r v R.base p)
    (hs : f.got r R.seen R.left.val R.base.val v = .ok (s, k)) (hl : i + 1 = fs.length) :
    layout.Record.settle W.FieldsInst R ending =
      ok (.Ok (), { moved f R p s k with out := some (.Ok (.Last (value s))) }) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  have hmax := h.len_le
  have hsf : W.FieldsInst.settle_field R ending = ok (.Ok true, moved f R p s k) := by
    rw [h.settle i f ho.get R ending ho.at_eq, (settleAt_out f R ending p v hfield).2 s k hs]
  have hm := moved_at f R p s k (by omega)
  apply settle_given _ R (moved f R p s k) ending d _ hd (by omega)
  · rw [loop_moved _ d R _ ending true (by omega) hsf, loop_done _ d _ ending true _ (by omega)]
  · omega
  · exact h.value _

/-- A field before the last gives `v`, and it settles: settling goes on
from the next field, which starts afresh where the bytes read so far end,
with the fields read so far and the bytes left that `Field.got` gives. -/
theorem Shape.settle_some_next (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT)
    (pre : Bytes) (ho : Open fs R i f pre) (ending : Bool) (p : f.P) (v : f.α) (s : S) (k : Nat)
    (hfield : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) ending
      (f.role.boundary R.left) ((R.used = 0#usize) && (R.at = 0#usize)) R.base =
      fieldOut f r v R.base p)
    (hs : f.got r R.seen R.left.val R.base.val v = .ok (s, k)) (g : Field E S PT)
    (hg : fs[i + 1]? = some g) :
    layout.Record.settle W.FieldsInst R ending = layout.Record.settle W.FieldsInst (moved f R p s k) ending ∧
      Open fs (moved f R p s k) (i + 1) g [] ∧ (moved f R p s k).left.val = k := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get hg
  have ha := ho.at_eq
  have hmax := h.len_le
  have hsf : W.FieldsInst.settle_field R ending = ok (.Ok true, moved f R p s k) := by
    rw [h.settle i f ho.get R ending ho.at_eq, (settleAt_out f R ending p v hfield).2 s k hs]
  have hm := moved_at f R p s k (by omega)
  have hk := Field.got_le f r R.seen R.left.val R.base.val v s k (by scalar_tac) hs
  have hstart : g.get (moved f R p s k).parts = g.start :=
    h.fresh_put R i f pre ho p (i + 1) g hg (by omega)
  refine ⟨settle_moved _ R _ ending d hd (by omega) (by omega) hsf, ⟨hg, hm.trans (by rw [ha]),
    ho.out, fun j g' hg' hij => h.fresh_put R i f pre ho p j g' hg' (by omega), ?_, by simp⟩,
    usize_of_val k hk⟩
  rw [hstart]; simp [Parser.feed, CodecInputProofs.feed]

/-! ### The part of the field being read -/

/-- The part being read, when not full, reads what it took as wanting more,
and has nothing to give. -/
theorem Shape.part_short (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) :
    ∃ e, f.reads pre = .short e ∧ f.parser.next (f.get R.parts) = ok (none, f.get R.parts) ∧
      f.parser.Ends (f.get R.parts) e := by
  have hf := h.fields i f ho.get
  have hm := hf.reads.meets pre
  have hp := ho.part
  cases hv : f.reads pre with
  | short e =>
    rw [hv] at hm
    obtain ⟨s1, hfeed, _, hnext, hends⟩ := hm
    rw [hp] at hfeed
    cases hfeed
    exact ⟨e, rfl, hnext, hends⟩
  | last v n =>
    rw [hv] at hm
    obtain ⟨_, s1, _, hfeed, hfull, _⟩ := hm
    rw [hp] at hfeed
    rw [← (Prod.mk.inj hfeed).1, hw] at hfull
    cases hfull
  | refuse x n =>
    rw [hv] at hm
    obtain ⟨_, s1, _, hfeed, hfull, _⟩ := hm
    rw [hp] at hfeed
    rw [← (Prod.mk.inj hfeed).1, hw] at hfull
    cases hfull
  | more v n rest => exact absurd hv (hf.single pre v n rest)

/-- The part being read, when not full, has nothing to give. -/
theorem Shape.waits_next (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) :
    f.parser.next (f.get R.parts) = ok (none, f.get R.parts) := by
  obtain ⟨_, _, hn, _⟩ := h.part_short R i f pre ho hw
  exact hn

/-- The part being read, once full, gives its value or its refusal. -/
theorem Shape.full_next (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = true) :
    (∃ v p, f.parser.next (f.get R.parts) = ok (some (.Ok (.Last v)), p)) ∨
      (∃ x p, f.parser.next (f.get R.parts) = ok (some (.Err x), p)) := by
  have hf := h.fields i f ho.get
  have hm := hf.reads.meets pre
  have hp := ho.part
  cases hv : f.reads pre with
  | short e =>
    rw [hv] at hm
    obtain ⟨s1, hfeed, hfull, _, _⟩ := hm
    rw [hp] at hfeed
    cases hfeed
    rw [hw] at hfull; cases hfull
  | last v n =>
    rw [hv] at hm
    obtain ⟨_, s1, s2, hfeed, _, hnext⟩ := hm
    rw [hp] at hfeed
    have he := (Prod.mk.inj hfeed).1
    rw [← he] at hnext
    exact Or.inl ⟨v, s2, hnext⟩
  | refuse x n =>
    rw [hv] at hm
    obtain ⟨_, s1, s2, hfeed, _, hnext⟩ := hm
    rw [hp] at hfeed
    have he := (Prod.mk.inj hfeed).1
    rw [← he] at hnext
    exact Or.inr ⟨x, s2, hnext⟩
  | more v n rest => exact absurd hv (hf.single pre v n rest)

/-- A full part gives its value through `field`, whether or not the bytes
left have run out: ending a full part keeps what it holds. -/
theorem Shape.field_full_last (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT)
    (pre : Bytes) (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = true)
    (p : f.P) (v : f.α) (hn : f.parser.next (f.get R.parts) = ok (some (.Ok (.Last v)), p)) :
    layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) false (f.role.boundary R.left)
      ((R.used = 0#usize) && (R.at = 0#usize)) R.base = fieldOut f r v R.base p := by
  have hf := h.fields i f ho.get
  cases hb : f.role.boundary R.left with
  | false => exact field_next_last f hf _ _ v _ _ hn
  | true =>
    have hc := (Role.covered_of_boundary _ _ hb).1
    exact field_stop_last f hf _ _ p v false true _ _ rfl (hf.ends_full hc _ ho.reach hw) hn

/-- A full part gives its refusal through `field`, whether or not the
bytes left have run out. -/
theorem Shape.field_full_err (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT)
    (pre : Bytes) (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = true)
    (p : f.P) (x : f.LE) (hn : f.parser.next (f.get R.parts) = ok (some (.Err x), p)) :
    layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) false (f.role.boundary R.left)
      ((R.used = 0#usize) && (R.at = 0#usize)) R.base = ok (.Err (f.into x), p) := by
  have hf := h.fields i f ho.get
  cases hb : f.role.boundary R.left with
  | false => exact field_next_err f hf _ _ x _ _ hn
  | true =>
    have hc := (Role.covered_of_boundary _ _ hb).1
    exact field_stop_next_err f hf _ _ p x false true _ _ rfl (hf.ends_full hc _ ho.reach hw) hn

/-- What `field` gives a covered part whose bytes have run out before it
filled: the part is ended there, and has nothing to give means `short`. -/
def BoundaryGives (f : Field E S PT) (r : Refusals E) (base : Usize)
    (out : Result (core.result.Result (Option f.α) E × f.P)) : Ending f.α f.LE → Prop
  | .value v => ∃ p, out = fieldOut f r v base p
  | .refuse x => ∃ p, out = ok (.Err (f.into x), p)
  | .refuseAfter x => ∃ p, out = ok (.Err (f.into x), p)
  | .nothing => ∃ p, out = ok (.Err r.short, p)

theorem Shape.field_boundary (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT)
    (pre : Bytes) (ho : Open fs R i f pre) (hb : f.role.boundary R.left = true) (e : Ending f.α f.LE)
    (he : f.parser.Ends (f.get R.parts) e) (untouched : Bool) :
    BoundaryGives f r R.base (layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) false (f.role.boundary R.left)
      untouched R.base) e := by
  have hf := h.fields i f ho.get
  have hc := (Role.covered_of_boundary _ _ hb).1
  cases e with
  | value v =>
    obtain ⟨p1, p2, hs, hn⟩ := he
    exact ⟨p2, field_stop_last f hf _ p1 p2 v false _ _ _ (by simp [hb]) hs hn⟩
  | refuse x =>
    obtain ⟨p1, hs⟩ := he
    exact ⟨p1, field_stop_err f hf _ p1 x false _ _ _ (by simp [hb]) hs⟩
  | refuseAfter x =>
    obtain ⟨p1, p2, hs, hn⟩ := he
    exact ⟨p2, field_stop_next_err f hf _ p1 p2 x false _ _ _ (by simp [hb]) hs hn⟩
  | nothing =>
    obtain ⟨p1, p2, hs, hn⟩ := he
    refine ⟨p2, ?_⟩
    rw [field_stop_none f hf _ p1 p2 false _ untouched _ (by simp [hb]) (fun _ => hc) hs hn]
    simp [hb]

/-! ### The states a record reaches -/

/-- Settling field `i` from any state it reads: the record reaches a state
of `Inv`. A field's value moves settling on; a covered field whose bytes
have run out is ended. -/
theorem Shape.settle_inv (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (R : layout.Record F E S PT) (f : Field E S PT) (pre : Bytes) (ho : Open fs R i f pre) :
    ∃ R', Settles W.FieldsInst d R R' ∧ Inv fs R' := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get ho.get
  have hmax := h.len_le
  have ha := ho.at_eq
  -- A refusal: the record is done.
  have refused : ∀ (e : E) (R1 : layout.Record F E S PT),
      layout.Record.settle W.FieldsInst R false = ok (.Err e, R1) →
      ∃ R', Settles W.FieldsInst d R R' ∧ Inv fs R' := fun e R1 hs =>
    ⟨_, Or.inr ⟨e, R1, hs, rfl⟩, Or.inr ⟨by simp only; omega, fun w => by simp⟩⟩
  -- The part refuses through `field`.
  have err : ∀ (e : E) (p : f.P),
      layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) false (f.role.boundary R.left)
        ((R.used = 0#usize) && (R.at = 0#usize)) R.base = ok (.Err e, p) →
      ∃ R', Settles W.FieldsInst d R R' ∧ Inv fs R' := by
    intro e p hfield
    have hsf : W.FieldsInst.settle_field R false = ok (.Err e, { R with parts := f.put R.parts p }) := by
      rw [h.settle i f ho.get R false ha, settleAt_err f R false p e hfield]
    exact refused e _ (settle_refused _ R _ false d e hd (by omega)
      (loop_refused _ d R _ false e (by omega) hsf))
  -- The part gives a value through `field`.
  have value : ∀ (v : f.α) (p : f.P),
      layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) false (f.role.boundary R.left)
        ((R.used = 0#usize) && (R.at = 0#usize)) R.base = fieldOut f r v R.base p →
      ∃ R', Settles W.FieldsInst d R R' ∧ Inv fs R' := by
    intro v p hfield
    cases hs : f.got r R.seen R.left.val R.base.val v with
    | error e =>
      obtain ⟨R1, hR1⟩ := h.settle_some_err R i f pre ho false p v e hfield hs
      exact refused e R1 hR1
    | ok sk =>
      obtain ⟨s, k⟩ := sk
      by_cases hl : i + 1 = fs.length
      · refine ⟨_, Or.inl (h.settle_some_last R i f pre ho false p v s k hfield hs hl),
          Or.inr ⟨?_, fun w => by simp⟩⟩
        have := moved_at f R p s k (by omega)
        simp only at this ⊢
        rw [this, ha, hl]
      · obtain ⟨g, hg⟩ : ∃ g, fs[i + 1]? = some g :=
          ⟨fs[i + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨heq, hopen, _⟩ := h.settle_some_next R i f pre ho false p v s k hfield hs g hg
        obtain ⟨R', hs', hinv⟩ := Shape.settle_inv d hd (i + 1) _ g [] hopen
        refine ⟨R', ?_, hinv⟩
        unfold Settles at hs' ⊢
        rw [heq]
        exact hs'
  cases hw : f.parser.full (f.get R.parts) with
  | true =>
    rcases h.full_next R i f pre ho hw with ⟨v, p, hn⟩ | ⟨x, p, hn⟩
    · exact value v p (h.field_full_last R i f pre ho hw p v hn)
    · exact err _ p (h.field_full_err R i f pre ho hw p x hn)
  | false =>
    obtain ⟨e, _, hn, hends⟩ := h.part_short R i f pre ho hw
    cases hb : f.role.boundary R.left with
    | false =>
      exact ⟨R, Or.inl (h.settle_waits R i f pre ho hb hn), Or.inl ⟨i, f, pre, ho, hw, hb⟩⟩
    | true =>
      have hg := h.field_boundary R i f pre ho hb e hends ((R.used = 0#usize) && (R.at = 0#usize))
      cases e with
      | value v => obtain ⟨p, hp⟩ := hg; exact value v p hp
      | refuse x => obtain ⟨p, hp⟩ := hg; exact err _ p hp
      | refuseAfter x => obtain ⟨p, hp⟩ := hg; exact err _ p hp
      | nothing => obtain ⟨p, hp⟩ := hg; exact err _ p hp
termination_by fs.length - i
decreasing_by have := lt_of_get hg; omega

/-! ### Bytes -/

theorem Shape.full_open (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) :
    layout.Record.Insts.Fictionet_codecParseBytewise.full W.FieldsInst R =
      ok (f.parser.full (f.get R.parts)) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  have hlt : ¬ d.val ≤ R.at.val := by omega
  have hpart := (h.fields i f ho.get).reads.lawful.full_eq _ ho.reach
  change f.L.parseBytewiseInst.full (f.get R.parts) = ok (f.parser.full (f.get R.parts)) at hpart
  simp [layout.Record.Insts.Fictionet_codecParseBytewise.full, hd, hlt, ho.out,
    h.full_at i f ho.get R.parts R.at ha, hpart]

omit h in
theorem full_closed (FI : layout.Fields F E S PT) (R : layout.Record F E S PT) (d : Usize)
    (hd : FI.DONE = ok d) (hR : d.val ≤ R.at.val) :
    layout.Record.Insts.Fictionet_codecParseBytewise.full FI R = ok true := by
  simp [layout.Record.Insts.Fictionet_codecParseBytewise.full, hd, hR]

omit h in
/-- `usize::from(c)` is the byte count `if c { 1 } else { 0 }`. -/
theorem usize_from_bool (c : Bool) :
    core.convert.num.FromUsizeBool.from c = if c then 1#usize else 0#usize := by
  cases c <;> rfl

omit h in
theorem usize_add_one_none (n : Usize) (hn : n.val = Usize.max) :
    Usize.checked_add n 1#usize = none := by
  have hs := Usize.checked_add_bv_spec n 1#usize
  cases he : Usize.checked_add n 1#usize with
  | none => rfl
  | some m => rw [he] at hs; scalar_tac

/-- One byte into a record whose field waits, with room left in its count:
the field's part takes it, a covered field spends a byte of its length, and
the record settles. -/
theorem Shape.byte_step (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) (b : U8)
    (d : Usize) (hd : W.FieldsInst.DONE = ok d) (hu : R.used.val < Usize.max) :
    ∃ m : Usize, m.val = R.used.val + 1 ∧ ∀ R2,
      Settles W.FieldsInst d
        { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m, left := spend f R.left 1 } R2 →
      (recordParser W).bytes.byte R b = ok R2 := by
  obtain ⟨m, hm, hmv⟩ := usize_add_one R.used (by omega)
  refine ⟨m, hmv, fun R2 hs => ?_⟩
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  have hlt : ¬ d.val ≤ R.at.val := by omega
  have hlaws := h.fields i f ho.get
  have hfull := hlaws.reads.lawful.full_eq _ ho.reach
  have hbyte := hlaws.reads.lawful.byte_eq _ ho.reach b
  change f.L.parseBytewiseInst.full (f.get R.parts) = ok (f.parser.full (f.get R.parts)) at hfull
  change f.L.parseBytewiseInst.byte (f.get R.parts) b = ok (f.parser.byte (f.get R.parts) b) at hbyte
  have hcov : layout.Record.covered W.FieldsInst
      { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b) } = ok f.role.covered :=
    h.covered_at _ i f ho.get ha
  have hsub : core.num.Usize.saturating_sub R.left (if f.role.covered then 1#usize else 0#usize) =
      spend f R.left 1 := sat_sub_spend f R.left 1#usize
  have hfed : layout.Record.fed W.FieldsInst
      { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b) }
        (if f.role.covered then 1#usize else 0#usize) =
      layout.Record.settle W.FieldsInst
        { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m, left := spend f R.left 1 } false := by
    simp only [layout.Record.fed, lift, hm, bind_ok, hsub]
  have hadv : layout.Record.advance_byte W.FieldsInst R b =
      layout.Record.settle W.FieldsInst
        { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m, left := spend f R.left 1 } false := by
    rw [layout.Record.advance_byte, ← hfed]
    simp only [hd, bind_ok, h.full_at i f ho.get R.parts R.at ha, hfull, hw,
      h.byte_at i f ho.get R.parts R.at b ha, hbyte, hcov, show ¬ d ≤ R.at by scalar_tac,
      ↓reduceIte, Bool.false_eq_true, usize_from_bool, lift]
  show layout.Record.Insts.Fictionet_codecParseBytewise.byte W.FieldsInst R b = ok R2
  rw [layout.Record.Insts.Fictionet_codecParseBytewise.byte, h.full_open R i f pre ho, hw]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hadv]
  rcases hs with hs | ⟨e, R1, hs, rfl⟩
  · simp [hs]
  · simp [hs, hd]

/-- One byte into a record whose count is full: the record refuses with
`long`. -/
theorem Shape.byte_long (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) (b : U8)
    (d : Usize) (hd : W.FieldsInst.DONE = ok d) (hu : R.used.val = Usize.max) :
    (recordParser W).bytes.byte R b =
      ok { R with
        parts := f.put R.parts (f.parser.byte (f.get R.parts) b)
        «at» := d
        out := some (.Err r.long) } := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  have hlt : ¬ d.val ≤ R.at.val := by omega
  have hlaws := h.fields i f ho.get
  have hfull := hlaws.reads.lawful.full_eq _ ho.reach
  have hbyte := hlaws.reads.lawful.byte_eq _ ho.reach b
  change f.L.parseBytewiseInst.full (f.get R.parts) = ok (f.parser.full (f.get R.parts)) at hfull
  change f.L.parseBytewiseInst.byte (f.get R.parts) b = ok (f.parser.byte (f.get R.parts) b) at hbyte
  have hcov : layout.Record.covered W.FieldsInst
      { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b) } = ok f.role.covered :=
    h.covered_at _ i f ho.get ha
  show layout.Record.Insts.Fictionet_codecParseBytewise.byte W.FieldsInst R b = _
  rw [layout.Record.Insts.Fictionet_codecParseBytewise.byte, h.full_open R i f pre ho, hw]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, layout.Record.advance_byte, hd,
    h.full_at i f ho.get R.parts R.at ha, hfull, hw, h.byte_at i f ho.get R.parts R.at b ha,
    hbyte, hcov, show ¬ d ≤ R.at by scalar_tac]
  cases f.role.covered <;>
    simp [layout.Record.fed, lift, usize_add_one_none R.used hu, h.long]

/-- A byte into the field's part keeps the record reading the field. -/
theorem Shape.open_byte (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) (b : U8) (m left : Usize)
    (hm : m.val = R.used.val + 1) :
    Open fs { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m, left := left } i f (pre ++ [b]) := by
  have hlaws := h.fields i f ho.get
  refine ⟨ho.get, ho.at_eq, ho.out, h.fresh_put R i f pre ho _, ?_, ?_⟩
  swap
  · have := ho.base; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
  simp only [hlaws.get_put]
  rw [Parser.feed_append_eq _ pre [b] ho.part]
  simp [Parser.feed, CodecInputProofs.feed, hw]

theorem Shape.record_full_false (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT)
    (pre : Bytes) (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) :
    (recordParser W).full R = false := by
  apply fullMeaning_of_eq
  rw [← hw]
  exact h.full_open R i f pre ho

/-- Bytes into the field being read, all of which its part takes, no more
than a covering length has left: the record takes them and settles once,
unless its count overflows, when it refuses with `long` at the byte past
`usize::MAX`. -/
theorem Shape.feed_field (d : Usize) (hd : W.FieldsInst.DONE = ok d) (l : Bytes) :
    ∀ (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes),
    Open fs R i f pre → f.parser.full (f.get R.parts) = false →
    f.role.boundary R.left = false → (f.role.covered = true → l.length ≤ R.left.val) →
    ∀ p' : f.P, f.parser.feed (f.get R.parts) l = (p', []) →
    (R.used.val + l.length ≤ Usize.max → ∃ U : Usize, U.val = R.used.val + l.length ∧
      ∃ R', Settles W.FieldsInst d
        { R with parts := f.put R.parts p', used := U, left := spend f R.left l.length } R' ∧
        (recordParser W).feed R l = (R', [])) ∧
    (Usize.max < R.used.val + l.length → ∃ C : layout.Record F E S PT,
      C.at = d ∧ C.out = some (.Err r.long) ∧
        (recordParser W).feed R l = (C, l.drop (Usize.max - R.used.val + 1))) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  induction l with
  | nil =>
    intro R i f pre ho hw hb _ p' hp
    have hlaws := h.fields i f ho.get
    simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hp
    rw [← hp.1]
    refine ⟨fun _ => ⟨R.used, by simp, R, Or.inl ?_, by simp [Parser.feed, CodecInputProofs.feed]⟩,
      fun hlt => by simp at hlt; scalar_tac⟩
    simp only [hlaws.put_get, List.length_nil, spend_zero]
    exact h.settle_waits R i f pre ho hb (h.waits_next R i f pre ho hw)
  | cons b l ih =>
    intro R i f pre ho hw hb hcl p' hp
    have hlaws := h.fields i f ho.get
    have hi := lt_of_get ho.get
    have hp' : f.parser.feed (f.parser.byte (f.get R.parts) b) l = (p', []) := by
      simpa [Parser.feed, CodecInputProofs.feed, hw] using hp
    have hfull := h.record_full_false R i f pre ho hw
    have hfeedR : (recordParser W).feed R (b :: l) =
        (recordParser W).feed ((recordParser W).byte R b) l := by
      simp [Parser.feed, CodecInputProofs.feed, hfull]
    by_cases hu : R.used.val = Usize.max
    · have hb' := h.byte_long R i f pre ho hw b d hd hu
      have hbm := byteMeaning_of_eq _ _ _ _ hb'
      have hC : (recordParser W).full
          { R with
            parts := f.put R.parts (f.parser.byte (f.get R.parts) b)
            «at» := d
            out := some (.Err r.long) } = true :=
        fullMeaning_of_eq _ _ _ (full_closed _ _ d hd (by simp))
      refine ⟨fun hle => by simp at hle; omega, fun _ => ⟨{ R with
          parts := f.put R.parts (f.parser.byte (f.get R.parts) b)
          «at» := d
          out := some (.Err r.long) }, rfl, rfl, ?_⟩⟩
      rw [hfeedR]
      change (recordParser W).feed (byteMeaning (recordParser W).bytes R b) l = _
      rw [hbm]
      simp only [Parser.feed] at hC ⊢
      rw [CodecInputProofs.feed_full _ _ _ _ hC, hu]
      simp
    · have hu' : R.used.val < Usize.max := by scalar_tac
      obtain ⟨m, hmv, hstep⟩ := h.byte_step R i f pre ho hw b d hd hu'
      have hob := h.open_byte R i f pre ho hw b m (spend f R.left 1) hmv
      by_cases hl : l = []
      · subst hl
        simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hp'
        obtain ⟨R', hs, _⟩ := h.settle_inv d hd i _ f _ hob
        have hb2 := byteMeaning_of_eq _ _ _ _ (hstep R' hs)
        refine ⟨fun _ => ⟨m, by simp [hmv], R', by rw [← hp'.1]; exact hs, ?_⟩,
          fun hlt => by simp at hlt; omega⟩
        rw [hfeedR]
        change (byteMeaning (recordParser W).bytes R b, []) = _
        rw [hb2]
      · have hlpos : 0 < l.length := by
          cases l with
          | nil => exact absurd rfl hl
          | cons _ _ => simp
        have hwb : f.parser.full (f.parser.byte (f.get R.parts) b) = false := by
          cases hc : f.parser.full (f.parser.byte (f.get R.parts) b) with
          | false => rfl
          | true =>
            cases l with
            | nil => exact absurd rfl hl
            | cons c l =>
              simp [Parser.feed, CodecInputProofs.feed, hc] at hp'
        have hleft1 : f.role.covered = true → (spend f R.left 1).val = R.left.val - 1 := by
          intro hc; rw [spend_val]; simp [hc]
        have hb1 : f.role.boundary (spend f R.left 1) = false := by
          apply Role.boundary_false
          intro hc h0
          have := hleft1 hc
          have := hcl hc
          rw [h0] at *
          simp at *
          omega
        have hw' : f.parser.full (f.get
            ({ R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m, left := spend f R.left 1 } : layout.Record F E S PT).parts) = false := by
          simpa [hlaws.get_put] using hwb
        have hset := h.settle_waits _ i f _ hob hb1 (h.waits_next _ i f _ hob hw')
        have hb2 := byteMeaning_of_eq _ _ _ _ (hstep _ (Or.inl hset))
        have hp'' : f.parser.feed (f.get
            ({ R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m, left := spend f R.left 1 } : layout.Record F E S PT).parts) l = (p', []) := by
          simpa [hlaws.get_put] using hp'
        have hcl' : f.role.covered = true → l.length ≤ (spend f R.left 1).val := by
          intro hc; rw [hleft1 hc]; have := hcl hc; simp at this; omega
        obtain ⟨ih1, ih2⟩ := ih _ i f _ hob hw' hb1 hcl' p' hp''
        have hfeedb : (recordParser W).feed R (b :: l) = (recordParser W).feed
            { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m, left := spend f R.left 1 } l := by
          rw [hfeedR]
          change (recordParser W).feed (byteMeaning (recordParser W).bytes R b) l = _
          rw [hb2]
        refine ⟨fun hle => ?_, fun hlt => ?_⟩
        · obtain ⟨U, hU, R', hs, hf⟩ := ih1 (by simp only at hle ⊢; simp at hle; omega)
          refine ⟨U, by simp only at hU; simp [hU, hmv]; omega, R', ?_, by rw [hfeedb, hf]⟩
          simpa [hlaws.put_put, spend_spend, Nat.add_comm] using hs
        · obtain ⟨C, hCa, hCo, hf⟩ := ih2 (by simp only at hlt ⊢; simp at hlt; omega)
          refine ⟨C, hCa, hCo, ?_⟩
          rw [hfeedb, hf]
          simp only [hmv]
          have : Usize.max - R.used.val + 1 = (Usize.max - (R.used.val + 1) + 1) + 1 := by omega
          rw [this, List.drop_succ_cons]

/-! ### `next`, `run` and the start -/

theorem Shape.next_open (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false)
    (hb : f.role.boundary R.left = false) :
    (recordParser W).next R = ok (none, R) := by
  have hs := h.settle_waits R i f pre ho hb (h.waits_next R i f pre ho hw)
  have hout := ho.out
  obtain ⟨d, hd, _⟩ := h.done
  have hp := settle_pending_of W.FieldsInst d R R hd (Or.inl hs)
  simp [recordParser, layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next, ho.out,
    hp, core.option.Option.take]
  cases R; simp_all

omit h in
theorem next_given (FI : layout.Fields F E S PT) (R : layout.Record F E S PT)
    (o : core.result.Result (parse.Fed F) E) (ho : R.out = some o) :
    layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next FI R =
      ok (some o, { R with out := none }) := by
  simp [layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next, ho,
    core.option.Option.take]

theorem Shape.next_closed (R : layout.Record F E S PT) (hR : R.at.val = fs.length)
    (ho : R.out = none) :
    (recordParser W).next R = ok (none, R) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hs := settle_done W.FieldsInst R false d hd (by omega)
  have hp := settle_pending_of W.FieldsInst d R R hd (Or.inl hs)
  simp [recordParser, layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next, ho,
    hp, core.option.Option.take]
  cases R; simp_all

omit h in
/-- `run_part` runs the part on a first piece of the bytes: no more than
the count has room for, and no more than `limit`. -/
theorem run_part_piece {P : Type} (BI : parse.Bytewise P) (p : P) (bytes : Slice U8)
    (used limit : Usize) :
    ∃ (k : Nat) (piece : Slice U8), piece.val = bytes.val.take k ∧ k ≤ Usize.max - used.val ∧
      k ≤ limit.val ∧ layout.run_part BI p bytes used limit = BI.run p piece := by
  let available := core.cmp.impls.OrdUsize.min
    (core.cmp.impls.OrdUsize.min (Slice.len bytes)
      (core.num.Usize.saturating_sub core.num.Usize.MAX used)) limit
  have hav : available.val = min (min bytes.val.length (Usize.max - used.val)) limit.val := by
    have := usize_sat_sub_val core.num.Usize.MAX used
    simp [available, Slice.len] at this ⊢
    have := bytes.property
    scalar_tac
  let piece : Slice U8 := Slice.from (bytes.val.take available.val) (by
    have := bytes.property
    simp only [List.length_take]
    scalar_tac)
  have hpv : piece.val = bytes.val.take available.val := by simp [piece]
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes { «end» := available } = ok (some piece) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      show available ≤ bytes.length by scalar_tac, piece, List.slice]
  refine ⟨available.val, piece, hpv, by rw [hav]; omega, by rw [hav]; omega, ?_⟩
  simp [layout.run_part, lift, available, hget]

/-- Construction starts settlement at the first field with no bytes read. -/
theorem Shape.start_open :
    ∃ R f, Open fs R 0 f [] ∧ R.used.val = 0 ∧ R.left.val = 0 ∧ R.seen = seen0 ∧
      layout.Record.new W.FieldsInst = layout.Record.settle_pending W.FieldsInst R := by
  obtain ⟨pt, hpt, hstart⟩ := h.parts
  let R : layout.Record F E S PT := ⟨0#usize, 0#usize, 0#usize, 0#usize, seen0, pt, none⟩
  obtain ⟨f, hf⟩ : ∃ f, fs[0]? = some f := by
    cases fs with
    | nil => exact absurd rfl h.nonempty
    | cons f _ => exact ⟨f, rfl⟩
  refine ⟨R, f, ⟨hf, by simp [R], rfl, fun j g hg _ => hstart j g hg, ?_, by simp [R]⟩,
    by simp [R], by simp [R], rfl, record_new _ pt seen0 hpt h.nothing⟩
  change f.parser.feed f.start [] = (f.get pt, [])
  rw [hstart 0 f hf]
  simp [Parser.feed, CodecInputProofs.feed]

/-- Construction settles all initially complete fields and preserves the invariant. -/
theorem Shape.start_settles (R0 : layout.Record F E S PT)
    (hR0 : layout.Record.new W.FieldsInst = ok R0) (d : Usize) (hd : W.FieldsInst.DONE = ok d) :
    ∃ R f, Open fs R 0 f [] ∧ R.used.val = 0 ∧ R.left.val = 0 ∧ R.seen = seen0 ∧
      Settles W.FieldsInst d R R0 ∧ Inv fs R0 := by
  obtain ⟨R, f, ho, hu, hl, hs, hn⟩ := h.start_open
  obtain ⟨R', hset, hinv⟩ := h.settle_inv d hd 0 R f [] ho
  rw [hn, settle_pending_of _ d R R' hd hset, Result.ok.injEq] at hR0
  subst hR0
  exact ⟨R, f, ho, hu, hl, hs, hset, hinv⟩

/-- Every record shape constructs a settled parser normally. -/
theorem Shape.new_total : ∃ R, layout.Record.new W.FieldsInst = ok R := by
  obtain ⟨R, f, ho, _, _, _, hn⟩ := h.start_open
  obtain ⟨d, hd, _⟩ := h.done
  obtain ⟨R', hs, _⟩ := h.settle_inv d hd 0 R f [] ho
  exact ⟨R', hn.trans (settle_pending_of _ d R R' hd hs)⟩

/-- `run` on a record whose field waits: the part runs on the bytes it may
take, no more than a covering length has left, and the record takes them. -/
theorem Shape.run_open (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) (bytes : Slice U8) :
    layout.Record.run_field W.FieldsInst R bytes =
      Std.bind (W.FieldsInst.PartsInst.run_at R.parts R.at bytes R.used
        (if f.role.covered then R.left else core.num.Usize.MAX))
        (fun ct => if ct.1 = 0#usize then ok (0#usize, { R with parts := ct.2 })
          else layout.Record.ran W.FieldsInst { R with parts := ct.2 } ct.1
            (if f.role.covered then ct.1 else 0#usize)) := by
  have hfullR : layout.Record.Insts.Fictionet_codecParseBytewise.full W.FieldsInst R = ok false := by
    rw [h.full_open R i f pre ho, hw]
  rw [layout.Record.run_field]
  simp only [hfullR, h.covered_open R i f pre ho, bind_ok, Bool.false_eq_true, ↓reduceIte]
  cases f.role.covered <;> (simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; congr 1)

/-- A byte into a state the record reaches leaves a state it reaches. -/
theorem Shape.byte_inv (d : Usize) (hd : W.FieldsInst.DONE = ok d) (R : layout.Record F E S PT)
    (b : U8) (hR : Inv fs R) :
    ∃ R', (recordParser W).bytes.byte R b = ok R' ∧ Inv fs R' := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  rcases hR with ⟨i, f, pre, ho, hw, _⟩ | ⟨hat, hout⟩
  · by_cases hu : R.used.val = Usize.max
    · refine ⟨_, h.byte_long R i f pre ho hw b d hd hu, Or.inr ⟨by simp [hdv], ?_⟩⟩
      intro v; simp
    · obtain ⟨m, hmv, hstep⟩ := h.byte_step R i f pre ho hw b d hd (by scalar_tac)
      obtain ⟨R', hs, hinv⟩ :=
        h.settle_inv d hd i _ f _ (h.open_byte R i f pre ho hw b m (spend f R.left 1) hmv)
      exact ⟨R', hstep R' hs, hinv⟩
  · refine ⟨R, ?_, Or.inr ⟨hat, hout⟩⟩
    show layout.Record.Insts.Fictionet_codecParseBytewise.byte W.FieldsInst R b = ok R
    rw [layout.Record.Insts.Fictionet_codecParseBytewise.byte,
      full_closed _ R d hd (by omega)]
    simp

/-- The record never gives a part with more to follow. -/
theorem Shape.no_more (R R' : layout.Record F E S PT) (v : F) (hR : Inv fs R)
    (hn : (recordParser W).next R = ok (some (.Ok (.More v)), R')) : False := by
  rcases hR with ⟨i, f, pre, ho, hw, hb⟩ | ⟨hat, hout⟩
  · rw [h.next_open R i f pre ho hw hb] at hn
    simp at hn
  · cases ho : R.out with
    | none =>
      rw [h.next_closed R hat ho] at hn
      simp at hn
    | some o =>
      have := next_given W.FieldsInst R o ho
      simp only [recordParser] at hn
      rw [this] at hn
      simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hn
      exact hout v (hn.1 ▸ ho)

/-- Every state the record reaches from its start is one of `Inv`. -/
theorem Shape.reach_inv (R0 : layout.Record F E S PT)
    (hR0 : layout.Record.new W.FieldsInst = ok R0) :
    ∀ t, (recordParser W).Reach R0 t → Inv fs t := by
  obtain ⟨d, hd, _⟩ := h.done
  obtain ⟨_, _, _, _, _, _, _, hinv⟩ := h.start_settles R0 hR0 d hd
  intro t ht
  induction ht with
  | start => exact hinv
  | byte b _ ih =>
    obtain ⟨R', hb, hinv⟩ := h.byte_inv d hd _ b ih
    change Inv fs (byteMeaning (recordParser W).bytes _ b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact hinv
  | more _ hn ih => exact (h.no_more _ _ _ ih hn).elim

/-- `full` on a state the record reaches is its meaning. -/
theorem Shape.full_reach (R0 : layout.Record F E S PT)
    (hR0 : layout.Record.new W.FieldsInst = ok R0) (t : layout.Record F E S PT)
    (ht : (recordParser W).Reach R0 t) :
    (recordParser W).bytes.full t = ok ((recordParser W).full t) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  rcases h.reach_inv R0 hR0 t ht with ⟨i, f, pre, ho, _⟩ | ⟨hat, _⟩
  · have hv := h.full_open t i f pre ho
    change _ = ok (fullMeaning (recordParser W).bytes t)
    rw [fullMeaning_of_eq _ _ _ hv]
    exact hv
  · have hv := full_closed W.FieldsInst t d hd (by omega)
    change _ = ok (fullMeaning (recordParser W).bytes t)
    rw [fullMeaning_of_eq _ _ _ hv]
    exact hv

/-- `run_field` on a state the record reaches: the field being read takes
some of the bytes, and the record is left as taking each would leave it.
A full record takes none. -/
theorem Shape.run_field_eq (R0 : layout.Record F E S PT)
    (hR0 : layout.Record.new W.FieldsInst = ok R0) (R : layout.Record F E S PT)
    (hR : (recordParser W).Reach R0 R) (bytes : Slice U8) :
    ∃ n R', layout.Record.run_field W.FieldsInst R bytes = ok (n, R') ∧
      n.val ≤ bytes.val.length ∧ (recordParser W).feed R (bytes.val.take n.val) = (R', []) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hinv := h.reach_inv R0 hR0
  by_cases hfull : (recordParser W).full R = true
  · have hfe := h.full_reach R0 hR0 R hR
    rw [hfull] at hfe
    refine ⟨0#usize, R, ?_, by simp, by simp [Parser.feed, CodecInputProofs.feed]⟩
    rw [layout.Record.run_field]
    simp only [recordParser] at hfe
    simp [hfe]
  have hfull : (recordParser W).full R = false := by simpa using hfull
  rcases hinv R hR with ⟨i, f, pre, ho, hw, hb⟩ | ⟨hat, _⟩
  swap
  · have := fullMeaning_of_eq (recordParser W).bytes R true
      (full_closed W.FieldsInst R d hd (by omega))
    change (recordParser W).full R = true at this
    rw [this] at hfull; cases hfull
  have hlaws := h.fields i f ho.get
  have ha := ho.at_eq
  have hi := lt_of_get ho.get
  obtain ⟨k, piece, hpiece, hkroom, hklim, hrp⟩ :=
    run_part_piece f.L.parseBytewiseInst (f.get R.parts) bytes R.used
      (if f.role.covered then R.left else core.num.Usize.MAX)
  obtain ⟨n, p1, hrun, hn, hfeed⟩ := hlaws.reads.lawful.run_eq _ ho.reach hw piece
  change f.L.parseBytewiseInst.run (f.get R.parts) piece = ok (n, p1) at hrun
  have hnk : n.val ≤ k := by rw [hpiece, List.length_take] at hn; omega
  have hlen : n.val ≤ bytes.val.length := by
    rw [hpiece, List.length_take] at hn; omega
  have hum : R.used.val ≤ Usize.max := by scalar_tac
  have hroom : R.used.val + n.val ≤ Usize.max := by omega
  have hnl : f.role.covered = true → n.val ≤ R.left.val := by
    intro hc; simp only [hc, ↓reduceIte] at hklim; omega
  have htake : piece.val.take n.val = bytes.val.take n.val := by
    rw [hpiece, List.take_take]
    congr 1
    omega
  rw [htake] at hfeed
  have hrun_at : W.FieldsInst.PartsInst.run_at R.parts R.at bytes R.used
      (if f.role.covered then R.left else core.num.Usize.MAX) = ok (n, f.put R.parts p1) := by
    rw [h.run_at i f ho.get R.parts R.at bytes R.used _ ha, hrp, hrun]
    simp
  rw [h.run_open R i f pre ho hw bytes, hrun_at, bind_ok]
  by_cases hz : n = 0#usize
  · subst hz
    have hp1 : p1 = f.get R.parts := by
      simpa [Parser.feed, CodecInputProofs.feed] using (congrArg Prod.fst hfeed).symm
    refine ⟨0#usize, R, ?_, by simp, by simp [Parser.feed, CodecInputProofs.feed]⟩
    simp [hp1, hlaws.put_get]
  · obtain ⟨hfit, _⟩ := h.feed_field d hd (bytes.val.take n.val) R i f pre ho hw hb
      (by rw [List.length_take]; intro hc; have := hnl hc; omega) p1 hfeed
    obtain ⟨U, hU, R', hs, hf⟩ := hfit (by rw [List.length_take]; omega)
    refine ⟨n, R', ?_, hlen, hf⟩
    have hUv : core.num.Usize.saturating_add R.used n = U := by
      have := usize_sat_add_val R.used n
      rw [List.length_take, Nat.min_eq_left hlen] at hU
      apply UScalar.eq_of_val_eq
      rw [this, hU]; omega
    have hsub := sat_sub_spend f R.left n
    rw [List.length_take, Nat.min_eq_left hlen] at hs
    simp only [hz, ↓reduceIte, layout.Record.ran, lift, hUv, hsub, bind_ok]
    rw [settle_pending_of _ d _ R' hd hs]
    simp only [bind_ok]

/-- The record's transitions are lawful on every state it reaches. `run`
gives one field after another what each takes, until one takes none. -/
theorem Shape.lawful (R0 : layout.Record F E S PT)
    (hR0 : layout.Record.new W.FieldsInst = ok R0) :
    (recordParser W).LawfulFrom R0 := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hinv := h.reach_inv R0 hR0
  refine ⟨fun t ht => h.full_reach R0 hR0 t ht, fun t ht b => ?_, fun R hR _ bytes => ?_⟩
  · obtain ⟨R', hb, _⟩ := h.byte_inv d hd t b (hinv t ht)
    change _ = ok (byteMeaning (recordParser W).bytes t b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact hb
  · exact (recordParser W).chunk_loop R0 (layout.Record.run_field W.FieldsInst)
      (h.run_field_eq R0 hR0)
      (layout.Record.Insts.Fictionet_codecParseBytewise.run_loop W.FieldsInst)
      (fun s r t g => by rw [layout.Record.Insts.Fictionet_codecParseBytewise.run_loop])
      R hR bytes

/-- The record, on every state it reaches, ends a full state keeping what
it holds: a full record has given its value or its refusal. So a record
can be a covered field of another. -/
theorem Shape.ends_full (R0 : layout.Record F E S PT)
    (hR0 : layout.Record.new W.FieldsInst = ok R0) :
    (recordParser W).EndsFull R0 := by
  obtain ⟨d, hd, hdv⟩ := h.done
  intro t ht hfull
  rcases h.reach_inv R0 hR0 t ht with ⟨i, f, pre, ho, hw, _⟩ | ⟨hat, _⟩
  · rw [h.record_full_false t i f pre ho hw] at hfull; cases hfull
  · exact settle_done W.FieldsInst t true d hd (by omega)

end Machine

/-! ### Ending the input -/

section Ending

variable {W : layout.Writes F Wi E S PT V} {fs : List (Field E S PT)} {value : S → F}
  {r : Refusals E} {seen0 : S}

/-- What the loop of `end` does, for each ending of the record. -/
def LoopEnds (W : layout.Writes F Wi E S PT V) (fs : List (Field E S PT)) (value : S → F)
    (d : Usize) (R : layout.Record F E S PT) : Ending F E → Prop
  | .refuse x => ∃ R1, layout.Record.settle_loop W.FieldsInst d R true true (.Ok ()) =
      ok (tup R1 (.Err x))
  | .value v => ∃ R1, layout.Record.settle_loop W.FieldsInst d R true true (.Ok ()) =
      ok (tup R1 (.Ok ())) ∧ R1.at.val = fs.length ∧ value R1.seen = v
  | .nothing => ∃ R1, layout.Record.settle_loop W.FieldsInst d R true true (.Ok ()) =
      ok (tup R1 (.Ok ())) ∧ R1.at.val ≠ fs.length ∧ R1.out = none ∧
      ∃ R2, (recordParser W).next R1 = ok (none, R2)
  | .refuseAfter _ => False

variable (h : Shape W fs value r seen0)
include h

/-- Ending the input inside field `i`, whose part ends with `e`: the loop
of `end` settles the field, then the fields after it on no bytes. -/
theorem Shape.loop_end (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (R : layout.Record F E S PT) (f : Field E S PT) (e : Ending f.α f.LE)
    (hg : fs[i]? = some f) (ha : R.at.val = i) (hout : R.out = none)
    (hfresh : ∀ (j : Nat) (g : Field E S PT), fs[j]? = some g → i < j → g.get R.parts = g.start)
    (he : f.parser.Ends (f.get R.parts) e)
    (hun : ((R.used = 0#usize) && (R.at = 0#usize)) = true → f.get R.parts = f.start ∧ i = 0) :
    LoopEnds W fs value d R (endWith f r (fun s k => endRest value r (fs.drop (i + 1)) s k R.used.val)
      R.seen R.left.val R.base.val
      ((R.used = 0#usize) && (R.at = 0#usize)) (f.role.boundary R.left) e) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get hg
  have hmax := h.len_le
  have hlaws := h.fields i f hg
  have hset := h.settle i f hg R true ha
  have hcb : f.role.boundary R.left = true → f.role.covered = true :=
    fun hb => (Role.covered_of_boundary _ _ hb).1
  cases e with
  | refuse x =>
    simp only [endWith, LoopEnds]
    obtain ⟨p1, hs⟩ := he
    refine ⟨{ R with parts := f.put R.parts p1 }, loop_refused _ d R _ true _ (by omega) ?_⟩
    rw [hset, settleAt_err f R true p1 _ (field_stop_err f hlaws _ p1 x true _ _ _ rfl hs)]
  | refuseAfter x =>
    simp only [endWith, LoopEnds]
    obtain ⟨p1, p2, hs, hn⟩ := he
    refine ⟨{ R with parts := f.put R.parts p2 }, loop_refused _ d R _ true _ (by omega) ?_⟩
    rw [hset, settleAt_err f R true p2 _ (field_stop_next_err f hlaws _ p1 p2 x true _ _ _ rfl hs hn)]
  | nothing =>
    obtain ⟨p1, p2, hs, hn⟩ := he
    have hfield := field_stop_none f hlaws _ p1 p2 true (f.role.boundary R.left)
      ((R.used = 0#usize) && (R.at = 0#usize)) R.base rfl hcb hs hn
    by_cases hu : (((R.used = 0#usize) && (R.at = 0#usize)) && !f.role.boundary R.left) = true
    · have hu' := hu
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu'
      obtain ⟨hu1, hb0⟩ := hu'
      obtain ⟨hstart, hi0⟩ := hun (by simp only [Bool.and_eq_true]; exact hu1)
      subst hi0
      have hfield' : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) true
          (f.role.boundary R.left) ((R.used = 0#usize) && (R.at = 0#usize)) R.base =
          ok (.Ok none, p2) := by
        rw [hfield, ite_eq_left hu]
      have hend : endWith f r (fun s k => endRest value r (fs.drop (0 + 1)) s k R.used.val) R.seen
          R.left.val R.base.val
          ((R.used = 0#usize) && (R.at = 0#usize)) (f.role.boundary R.left) .nothing = .nothing := by
        simp only [endWith]; rw [ite_eq_left hu]
      rw [hend]
      simp only [LoopEnds]
      let R1 : layout.Record F E S PT := { R with parts := f.put R.parts p2 }
      have hs1 : W.FieldsInst.settle_field R true = ok (.Ok false, R1) := by
        rw [hset, settleAt_none f R true p2 hfield']
      have hlen : 0 < fs.length := by
        cases fs with
        | nil => exact absurd rfl h.nonempty
        | cons _ _ => simp
      refine ⟨R1, by rw [loop_moved _ d R R1 true false (by omega) hs1, loop_stop], ?_,
        by simp [R1, hout], ?_⟩
      · show R.at.val ≠ fs.length
        omega
      · rw [hstart] at hs
        obtain ⟨p3, hn3⟩ := h.first_nothing f hg p1 p2 hs hn
        have hb1 : f.role.boundary R1.left = false := hb0
        have hs2 : W.FieldsInst.settle_field R1 false =
            ok (.Ok false, { R1 with parts := f.put R1.parts p3 }) := by
          rw [h.settle 0 f hg R1 false ha]
          have : f.get R1.parts = p2 := hlaws.get_put _ _
          apply settleAt_none f R1 false p3
          rw [hb1, this]
          exact field_next_none f _ _ _ _ hn3
        have hset2 : layout.Record.settle W.FieldsInst R1 false =
            ok (.Ok (), { R1 with parts := f.put R1.parts p3 }) := by
          apply settle_open _ R1 _ false d hd (by simp only [R1]; omega)
          · rw [loop_moved _ d R1 _ false false (by simp only [R1]; omega) hs2, loop_stop]
          · show R.at.val ≠ d.val
            omega
        refine ⟨{ R1 with parts := f.put R1.parts p3 }, ?_⟩
        have hR1out : R1.out = none := hout
        have hp := settle_pending_of W.FieldsInst d R1 _ hd (Or.inl hset2)
        simp [recordParser, layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next,
          hR1out, hp, core.option.Option.take]
    · by_cases hb : f.role.boundary R.left = true
      · have hx : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) true
            (f.role.boundary R.left) ((R.used = 0#usize) && (R.at = 0#usize)) R.base =
            ok (.Err r.short, p2) := by
          rw [hfield, ite_eq_right hu, ite_eq_left hb]
        have hex : endWith f r (fun s k => endRest value r (fs.drop (i + 1)) s k R.used.val) R.seen
            R.left.val R.base.val
            ((R.used = 0#usize) && (R.at = 0#usize)) (f.role.boundary R.left) .nothing =
            .refuse r.short := by
          simp only [endWith]; rw [ite_eq_right hu, ite_eq_left hb]
        rw [hex]
        exact ⟨{ R with parts := f.put R.parts p2 }, loop_refused _ d R _ true _ (by omega)
          (by rw [hset, settleAt_err f R true p2 _ hx])⟩
      · have hx : layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) true
            (f.role.boundary R.left) ((R.used = 0#usize) && (R.at = 0#usize)) R.base =
            ok (.Err r.cut, p2) := by
          rw [hfield, ite_eq_right hu, ite_eq_right hb]
        have hex : endWith f r (fun s k => endRest value r (fs.drop (i + 1)) s k R.used.val) R.seen
            R.left.val R.base.val
            ((R.used = 0#usize) && (R.at = 0#usize)) (f.role.boundary R.left) .nothing =
            .refuse r.cut := by
          simp only [endWith]; rw [ite_eq_right hu, ite_eq_right hb]
        rw [hex]
        exact ⟨{ R with parts := f.put R.parts p2 }, loop_refused _ d R _ true _ (by omega)
          (by rw [hset, settleAt_err f R true p2 _ hx])⟩
  | value v =>
    obtain ⟨p1, p2, hs, hn⟩ := he
    have hfield := field_stop_last f hlaws _ p1 p2 v true (f.role.boundary R.left)
      ((R.used = 0#usize) && (R.at = 0#usize)) R.base rfl hs hn
    have hout' := settleAt_out (r := r) f R true p2 v hfield
    simp only [endWith]
    cases hst : f.got r R.seen R.left.val R.base.val v with
    | error x =>
      obtain ⟨R1, hR1⟩ := hout'.1 x hst
      rw [← hset] at hR1
      exact ⟨_, loop_refused _ d R _ true _ (by omega) hR1⟩
    | ok sk =>
      obtain ⟨s, k⟩ := sk
      have hsf := hout'.2 s k hst
      rw [← hset] at hsf
      simp only
      have hm := moved_at f R p2 s k (by omega)
      rw [ha] at hm
      have hk := Field.got_le f r R.seen R.left.val R.base.val v s k (by scalar_tac) hst
      by_cases hl : i + 1 = fs.length
      · have hdrop : fs.drop (i + 1) = [] := by rw [hl]; simp
        simp only [hdrop, endRest, LoopEnds]
        refine ⟨moved f R p2 s k, ?_, by omega, rfl⟩
        rw [loop_moved _ d R _ true true (by omega) hsf, loop_done _ d _ true true _ (by omega)]
      · obtain ⟨g, hg1⟩ : ∃ g, fs[i + 1]? = some g :=
          ⟨fs[i + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
        have hdrop : fs.drop (i + 1) = g :: fs.drop (i + 2) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          rw [List.getElem?_eq_some_iff] at hg1
          obtain ⟨_, hg1⟩ := hg1
          rw [hg1]
        have hglaws := h.fields (i + 1) g hg1
        obtain ⟨e', hends, hend⟩ := Field.Laws.start_ending (F := F) g hglaws
        have hstart : g.get (moved f R p2 s k).parts = g.start :=
          (by rw [h.later i f (i + 1) g hg hg1 (by omega)]; exact hfresh (i + 1) g hg1 (by omega))
        have hrec := Shape.loop_end d hd (i + 1) (moved f R p2 s k) g e' hg1 hm hout
          (fun j g' hg' hij => by
            rw [h.later i f j g' hg hg' (by omega)]; exact hfresh j g' hg' (by omega))
          (by rw [hstart]; exact hends)
          (fun hu => by
            exfalso
            have : (moved f R p2 s k).at ≠ 0#usize := by
              intro h0; rw [h0] at hm; simp at hm
            simp [this] at hu)
        have hu : (((moved f R p2 s k).used = 0#usize) && ((moved f R p2 s k).at = 0#usize)) = false := by
          have : (moved f R p2 s k).at ≠ 0#usize := by
            intro h0; rw [h0] at hm; simp at hm
          simp [this]
        have hbd : g.role.boundary (moved f R p2 s k).left = (g.role.covered && decide (k = 0)) :=
          Role.boundary_of g.role k hk
        have hkv : (moved f R p2 s k).left.val = k := usize_of_val k hk
        have hmu : (moved f R p2 s k).used.val = R.used.val := rfl
        have hmb : (moved f R p2 s k).base.val = R.used.val := rfl
        rw [hu, hbd, hkv, hmu, hmb, show i + 1 + 1 = i + 2 by omega] at hrec
        rw [hdrop]
        rw [hend]
        revert hrec
        cases endWith g r (fun s k => endRest value r (fs.drop (i + 2)) s k R.used.val) s k R.used.val false
            (g.role.covered && decide (k = 0)) e' with
        | refuse x =>
          rintro ⟨R1, hR1⟩
          exact ⟨R1, by rw [loop_moved _ d R _ true true (by omega) hsf]; exact hR1⟩
        | value w =>
          rintro ⟨R1, hR1, hR1a, hR1v⟩
          exact ⟨R1, by rw [loop_moved _ d R _ true true (by omega) hsf]; exact hR1, hR1a, hR1v⟩
        | refuseAfter x => exact fun hf => hf.elim
        | nothing =>
          rintro ⟨R1, hR1, hR1a, hR1o, hR1n⟩
          exact ⟨R1, by rw [loop_moved _ d R _ true true (by omega) hsf]; exact hR1, hR1a, hR1o,
            hR1n⟩
termination_by fs.length - i

/-- The record's ending, from what the loop of `end` does. -/
theorem Shape.ends_of_loop (d : Usize) (hd : W.FieldsInst.DONE = ok d)
    (R : layout.Record F E S PT) (hat : R.at.val < fs.length) (en : Ending F E)
    (hl : LoopEnds W fs value d R en) : (recordParser W).Ends R en := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hstop : ∀ R, (recordParser W).stop R = layout.Record.settle W.FieldsInst R true :=
    fun _ => rfl
  cases en with
  | refuse x =>
    obtain ⟨R1, hl⟩ := hl
    exact ⟨R1, by rw [hstop]; exact settle_refused _ R R1 true d x hd (by omega) hl⟩
  | refuseAfter x => exact hl.elim
  | value v =>
    obtain ⟨R1, hl, ha1, hv⟩ := hl
    refine ⟨_, { R1 with out := none }, by
      rw [hstop]; exact settle_given _ R R1 true d (value R1.seen) hd (by omega) hl (by omega)
        (h.value _), ?_⟩
    rw [← hv]
    exact next_given W.FieldsInst _ _ rfl
  | nothing =>
    obtain ⟨R1, hl, ha1, _, R2, hn⟩ := hl
    exact ⟨R1, R2, by rw [hstop]; exact settle_open _ R R1 true d hd (by omega) hl (by omega), hn⟩

end Ending

/-! ## Verdicts over pieces of the input -/

section Pieces

variable {P α ε : Type} (m : Parser P α ε)

theorem feed_rest_le (s : P) (l : Bytes) : (m.feed s l).2.length ≤ l.length := by
  induction l generalizing s with
  | nil => simp [Parser.feed, CodecInputProofs.feed]
  | cons b l ih =>
    by_cases hf : m.full s = true
    · simp [Parser.feed, CodecInputProofs.feed, hf]
    · have := ih (m.byte s b)
      simp only [Parser.feed, CodecInputProofs.feed, hf, Bool.false_eq_true, ↓reduceIte] at this ⊢
      simp only [List.length_cons]
      omega

/-- A parser that stops after `n` bytes stops there on the first `n`
bytes alone. -/
theorem feed_take (s s1 : P) (l : Bytes) (n : Nat) (hn : n ≤ l.length)
    (h : m.feed s l = (s1, l.drop n)) : m.feed s (l.take n) = (s1, []) := by
  induction l generalizing s n with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hn
    subst hn
    simpa [Parser.feed, CodecInputProofs.feed] using h
  | cons b l ih =>
    by_cases hf : m.full s = true
    · have hl := congrArg (fun x => x.2.length) h
      simp only [Parser.feed, CodecInputProofs.feed, hf, ↓reduceIte, List.length_drop,
        List.length_cons] at hl
      have hn0 : n = 0 := by omega
      subst hn0
      simp only [Parser.feed, CodecInputProofs.feed, hf, ↓reduceIte, List.drop_zero,
        Prod.mk.injEq] at h
      simp [Parser.feed, CodecInputProofs.feed, h.1]
    · have hb : m.feed s (b :: l) = m.feed (m.byte s b) l := by
        simp [Parser.feed, CodecInputProofs.feed, hf]
      cases n with
      | zero =>
        have hl := feed_rest_le m (m.byte s b) l
        rw [← hb, h] at hl
        simp at hl
      | succ k =>
        rw [hb, List.drop_succ_cons] at h
        have := ih (m.byte s b) k (by simp at hn; omega) h
        rw [List.take_succ_cons]
        simpa [Parser.feed, CodecInputProofs.feed, hf] using this

/-- A parser that stops inside a first piece leaves the rest untouched. -/
theorem feed_full_append (s t : P) (a r b : Bytes) (h : m.feed s a = (t, r))
    (ht : m.full t = true) : m.feed s (a ++ b) = (t, r ++ b) := by
  unfold Parser.feed
  rw [CodecInputProofs.feed_cut]
  change (if (m.feed s a).2 = [] then m.feed (m.feed s a).1 b
    else ((m.feed s a).1, (m.feed s a).2 ++ b)) = _
  rw [h]
  by_cases hr : r = []
  · subst hr
    simp [Parser.feed, CodecInputProofs.feed_full _ _ _ _ ht]
  · simp [hr]

/-- A verdict `n` bytes in, after a first piece of `n` bytes taken whole. -/
theorem meets_after {F E : Type} (m : Parser P F E) (s s1 : P) (l : Bytes) (n : Nat)
    (hn : n ≤ l.length) (h : m.feed s (l.take n) = (s1, [])) (V : Verdict F E)
    (hV : ∀ v k rest, V ≠ .more v k rest) (hm : m.MeetsAt s1 (l.drop n) V) :
    m.MeetsAt s l (after n V) := by
  have hfeed : m.feed s l = m.feed s1 (l.drop n) := by
    conv_lhs => rw [← List.take_append_drop n l]
    exact Parser.feed_append_eq m _ _ h
  cases V with
  | last v k =>
    obtain ⟨hk, t1, t2, hf, hfull, hnext⟩ := hm
    refine ⟨by simp at hk; omega, t1, t2, by rw [hfeed, hf, List.drop_drop], hfull, hnext⟩
  | refuse e k =>
    obtain ⟨hk, t1, t2, hf, hfull, hnext⟩ := hm
    refine ⟨by simp at hk; omega, t1, t2, by rw [hfeed, hf, List.drop_drop], hfull, hnext⟩
  | short e =>
    obtain ⟨t1, hf, hfull, hnext, hends⟩ := hm
    exact ⟨t1, by rw [hfeed, hf], hfull, hnext, hends⟩
  | more v k rest => exact absurd rfl (hV v k rest)

end Pieces

theorem thenRest_not_more (f : Field E S PT) (r : Refusals E) (rest : S → Nat → Bytes → Verdict F E)
    (hr : ∀ s k l w k' x, rest s k l ≠ .more w k' x) (seen : S) (left pos : Nat) (v : f.α)
    (n : Nat) (l : Bytes) : ∀ w k' x, thenRest f r rest seen left pos v n l ≠ .more w k' x := by
  intro w k' x
  unfold thenRest
  split
  · simp
  · intro he
    rename_i s k _
    cases hrs : rest s k (l.drop n) with
    | more w' k'' x' => exact hr _ _ _ _ _ _ hrs
    | last _ _ => rw [hrs] at he; simp [after] at he
    | refuse _ _ => rw [hrs] at he; simp [after] at he
    | short _ => rw [hrs] at he; simp [after] at he

theorem readFields_not_more (value : S → F) (r : Refusals E) (fs : List (Field E S PT)) :
    ∀ (seen : S) (first : Bool) (left pos : Nat) (l : Bytes) (v : F) (k : Nat)
    (rest : Verdict F E), readFields value r fs seen first left pos l ≠ .more v k rest := by
  induction fs with
  | nil => simp [readFields]
  | cons f fs ih =>
    intro seen first left pos l v k rest
    have hr : ∀ p s k l w k' x, readFields value r fs s false k p l ≠ .more w k' x :=
      fun p s k l w k' x => ih s false k p l w k' x
    simp only [readFields]
    split
    · split
      · exact thenRest_not_more f r _ (hr _) _ _ _ _ _ _ _ _ _
      · simp
      · split
        · split
          · exact thenRest_not_more f r _ (hr _) _ _ _ _ _ _ _ _ _
          all_goals simp
        · simp
      · simp
    · split
      · exact thenRest_not_more f r _ (hr _) _ _ _ _ _ _ _ _ _
      all_goals simp

theorem capped_after (lim : Nat) (long : E) (l : Bytes) (n : Nat) (V : Verdict F E)
    (hn : n ≤ lim) (hl : n ≤ l.length) (hV : ∀ v k rest, V ≠ .more v k rest) :
    capped lim long l (after n V) = after n (capped (lim - n) long (l.drop n) V) := by
  cases V with
  | last v k =>
    simp only [after, capped]
    by_cases hk : n + k ≤ lim
    · simp [hk, show k ≤ lim - n by omega]
    · simp [hk, show ¬ k ≤ lim - n by omega]; omega
  | refuse e k =>
    simp only [after, capped]
    by_cases hk : n + k ≤ lim
    · simp [hk, show k ≤ lim - n by omega]
    · simp [hk, show ¬ k ≤ lim - n by omega]; omega
  | short e =>
    simp only [after, capped, List.length_drop]
    by_cases hk : l.length ≤ lim
    · simp [hk, show l.length - n ≤ lim - n by omega]
    · simp [hk, show ¬ l.length - n ≤ lim - n by omega]; omega
  | more v k rest => exact absurd rfl (hV v k rest)

theorem capped_over (lim : Nat) (long : E) (l : Bytes) (n : Nat) (V : Verdict F E)
    (hn : lim < n) (hl : n ≤ l.length) (hV : ∀ v k rest, V ≠ .more v k rest) :
    capped lim long l (after n V) = .refuse long (lim + 1) := by
  cases V with
  | last v k => simp only [after, capped]; simp; omega
  | refuse e k => simp only [after, capped]; simp; omega
  | short e => simp only [after, capped]; simp; omega
  | more v k rest => exact absurd rfl (hV v k rest)

theorem capped_not_more (lim : Nat) (long : E) (l : Bytes) (V : Verdict F E)
    (hV : ∀ v k rest, V ≠ .more v k rest) :
    ∀ v k rest, capped lim long l V ≠ .more v k rest := by
  intro v k rest
  cases V with
  | last w n => simp only [capped]; split <;> simp
  | refuse e n => simp only [capped]; split <;> simp
  | short e => simp only [capped]; split <;> simp
  | more w n r => exact absurd rfl (hV w n r)

theorem capped_thenRest_over (lim : Nat) (long : E) (l : Bytes) (f : Field E S PT) (r : Refusals E)
    (rest : S → Nat → Bytes → Verdict F E) (hr : ∀ s k l w k' x, rest s k l ≠ .more w k' x)
    (seen : S) (left pos : Nat) (v : f.α) (n : Nat) (hn : lim < n) (hl : n ≤ l.length) :
    capped lim long l (thenRest f r rest seen left pos v n l) = .refuse long (lim + 1) := by
  unfold thenRest
  split
  · simp only [capped]; split <;> first | rfl | omega
  · rename_i s k _
    exact capped_over lim long l n _ hn hl (fun w k' x => hr s k (l.drop n) w k' x)

/-! ## What the record reads -/

section Meaning

variable {W : layout.Writes F Wi E S PT V} {fs : List (Field E S PT)} {value : S → F}
  {r : Refusals E} {seen0 : S} (h : Shape W fs value r seen0)
include h

/-- A record that has taken the first `n` bytes and is done, giving `o`. -/
theorem Shape.meets_done (d : Usize) (hd : W.FieldsInst.DONE = ok d) (R C : layout.Record F E S PT)
    (l : Bytes) (n : Nat)
    (hf : (recordParser W).feed R (l.take n) = (C, [])) (hCa : C.at.val = fs.length)
    (o : core.result.Result (parse.Fed F) E) (hCo : C.out = some o) :
    (recordParser W).feed R l = (C, l.drop n) ∧ (recordParser W).full C = true ∧
      (recordParser W).next C = ok (some o, { C with out := none }) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hfull : (recordParser W).full C = true :=
    fullMeaning_of_eq (recordParser W).bytes C true (full_closed W.FieldsInst C d hd (by omega))
  refine ⟨?_, hfull, next_given W.FieldsInst C o hCo⟩
  conv_lhs => rw [← List.take_append_drop n l]
  rw [feed_full_append _ R C _ [] _ hf hfull]
  simp

/-- A record whose count overflows inside the first `n` bytes. -/
theorem Shape.meets_long (d : Usize) (hd : W.FieldsInst.DONE = ok d) (R C : layout.Record F E S PT)
    (l : Bytes) (n k : Nat) (hn : n ≤ l.length) (hk : k ≤ n)
    (hf : (recordParser W).feed R (l.take n) = (C, (l.take n).drop k)) (hCa : C.at = d)
    (hCo : C.out = some (.Err r.long)) :
    (recordParser W).MeetsAt R l (.refuse r.long k) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hfull : (recordParser W).full C = true :=
    fullMeaning_of_eq (recordParser W).bytes C true (full_closed W.FieldsInst C _ hd (by rw [hCa]))
  refine ⟨by omega, C, { C with out := none }, ?_, hfull, next_given W.FieldsInst C _ hCo⟩
  conv_lhs => rw [← List.take_append_drop n l]
  rw [feed_full_append _ R C _ _ _ hf hfull,
    ← List.drop_append_of_le_length (by simp; omega), List.take_append_drop]

/-- What the fields after field `i` read, from each state that starts
field `i + 1`: the record theorem's induction. -/
def Later (W : layout.Writes F Wi E S PT V) (fs : List (Field E S PT)) (value : S → F)
    (r : Refusals E) (d : Usize) (i : Nat) : Prop :=
  ∀ (g : Field E S PT) (R2 : layout.Record F E S PT), fs[i + 1]? = some g →
    Open fs R2 (i + 1) g [] → ∀ (l : Bytes) (R' : layout.Record F E S PT),
    Settles W.FieldsInst d R2 R' → (recordParser W).MeetsAt R' l
      (capped (Usize.max - R2.used.val) r.long l
        (readFields value r (fs.drop (i + 1)) R2.seen false R2.left.val R2.used.val l))

/-- Field `i`'s part gives `v` at `Rn`, `n` bytes into `l` from a state `X`
that feeding takes to what settling `Rn` leaves: the record reads as
`thenRest` says, the fields after `i` as `Later` says. -/
theorem Shape.meets_then (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (Rn : layout.Record F E S PT) (f : Field E S PT) (pre : Bytes) (ho : Open fs Rn i f pre)
    (p : f.P) (v : f.α)
    (hfield : layout.field f.L f.fromPart f.fromFlaw (f.get Rn.parts) false
      (f.role.boundary Rn.left) ((Rn.used = 0#usize) && (Rn.at = 0#usize)) Rn.base =
      fieldOut f r v Rn.base p)
    (IH : Later W fs value r d i)
    (X R' : layout.Record F E S PT) (hs : Settles W.FieldsInst d Rn R') (l : Bytes) (n u : Nat)
    (hn : n ≤ l.length) (hu : Rn.used.val = u + n) (hbase : Rn.base.val = u)
    (hfeed : (recordParser W).feed X (l.take n) = (R', [])) :
    (recordParser W).MeetsAt X l (capped (Usize.max - u) r.long l
      (thenRest f r (fun s k => readFields value r (fs.drop (i + 1)) s false k (u + n)) Rn.seen
        Rn.left.val u v n l)) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get ho.get
  have hmax := h.len_le
  have hroom : n ≤ Usize.max - u := by scalar_tac
  have hnm := readFields_not_more value r (fs.drop (i + 1))
  have ha := ho.at_eq
  unfold thenRest
  cases hst : f.got r Rn.seen Rn.left.val u v with
  | error e =>
    rw [← hbase] at hst
    simp only [capped, hroom, ↓reduceIte]
    obtain ⟨R1, hset⟩ := h.settle_some_err Rn i f pre ho false p v e hfield hst
    have hR' := settles_err _ d Rn _ R' e hset hs
    obtain ⟨hfl, hfullC, hnextC⟩ := h.meets_done d hd X R' l n hfeed
      (by rw [hR']; simp only; omega) _ (by rw [hR'])
    exact ⟨hn, R', _, hfl, hfullC, hnextC⟩
  | ok sk =>
    obtain ⟨s, k⟩ := sk
    rw [← hbase] at hst
    simp only
    rw [capped_after _ _ _ _ _ hroom hn (hnm _ _ _ _ _)]
    by_cases hl : i + 1 = fs.length
    · have hset := h.settle_some_last Rn i f pre ho false p v s k hfield hst hl
      have hR' := settles_ok _ d Rn _ R' hset hs
      have hdrop : fs.drop (i + 1) = [] := by rw [hl]; simp
      rw [hdrop]
      simp only [readFields, capped, Nat.zero_le, ↓reduceIte, after, Nat.add_zero]
      have hm := moved_at f Rn p s k (by omega)
      obtain ⟨hfl, hfullC, hnextC⟩ := h.meets_done d hd X R' l n hfeed
        (by rw [hR']; simp only at hm ⊢; rw [hm, ho.at_eq, hl]) _ (by rw [hR'])
      exact ⟨hn, R', _, hfl, hfullC, hnextC⟩
    · obtain ⟨g, hg⟩ : ∃ g, fs[i + 1]? = some g :=
        ⟨fs[i + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨heq, hopen, hk⟩ := h.settle_some_next Rn i f pre ho false p v s k hfield hst g hg
      have hs' : Settles W.FieldsInst d (moved f Rn p s k) R' := by
        unfold Settles at hs ⊢; rw [← heq]; exact hs
      have hrec := IH g _ hg hopen (l.drop n) R' hs'
      have hmu : (moved f Rn p s k).used.val = u + n := hu
      rw [hk, hmu, show Usize.max - (u + n) = Usize.max - u - n by omega] at hrec
      exact meets_after _ X R' l n hn hfeed _ (capped_not_more _ _ _ _ (hnm _ _ _ _ _)) hrec

/-- Field `i`'s part refuses at `Rn`, `n` bytes into `l`: the record
refuses there. -/
theorem Shape.meets_refuse (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (Rn : layout.Record F E S PT) (f : Field E S PT) (pre : Bytes) (ho : Open fs Rn i f pre)
    (p : f.P) (e : E)
    (hfield : layout.field f.L f.fromPart f.fromFlaw (f.get Rn.parts) false
      (f.role.boundary Rn.left) ((Rn.used = 0#usize) && (Rn.at = 0#usize)) Rn.base =
      ok (.Err e, p))
    (X R' : layout.Record F E S PT) (hs : Settles W.FieldsInst d Rn R') (l : Bytes) (n u : Nat)
    (hn : n ≤ l.length) (hu : Rn.used.val = u + n)
    (hfeed : (recordParser W).feed X (l.take n) = (R', [])) :
    (recordParser W).MeetsAt X l (capped (Usize.max - u) r.long l (.refuse e n)) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get ho.get
  have hroom : n ≤ Usize.max - u := by scalar_tac
  have hsf : W.FieldsInst.settle_field Rn false = ok (.Err e, { Rn with parts := f.put Rn.parts p }) := by
    rw [h.settle i f ho.get Rn false ho.at_eq, settleAt_err f Rn false p e hfield]
  have hset := settle_refused _ Rn _ false d e hd (by have := ho.at_eq; omega)
    (loop_refused _ d Rn _ false e (by have := ho.at_eq; omega) hsf)
  have hR' := settles_err _ d Rn _ R' e hset hs
  simp only [capped, hroom, ↓reduceIte]
  obtain ⟨hfl, hfullC, hnextC⟩ := h.meets_done d hd X R' l n hfeed
    (by rw [hR']; simp only; omega) _ (by rw [hR'])
  exact ⟨hn, R', _, hfl, hfullC, hnextC⟩

/-- The input runs out inside field `i`, which waits at `Rn`: the record
takes every byte and wants more, and ending there goes as `endWith` says. -/
theorem Shape.meets_short (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (Rn : layout.Record F E S PT) (f : Field E S PT) (pre : Bytes) (ho : Open fs Rn i f pre)
    (hw : f.parser.full (f.get Rn.parts) = false) (hb : f.role.boundary Rn.left = false)
    (e : Ending f.α f.LE) (hends : f.parser.Ends (f.get Rn.parts) e)
    (X : layout.Record F E S PT) (l : Bytes) (u : Nat) (hu : Rn.used.val = u + l.length)
    (hbase : Rn.base.val = u)
    (hfeed : (recordParser W).feed X l = (Rn, [])) (untouched : Bool)
    (hunt : ((Rn.used = 0#usize) && (Rn.at = 0#usize)) = untouched)
    (hun : untouched = true → f.get Rn.parts = f.start ∧ i = 0) :
    (recordParser W).MeetsAt X l (capped (Usize.max - u) r.long l
      (.short (endWith f r (fun s k => endRest value r (fs.drop (i + 1)) s k (u + l.length)) Rn.seen
        Rn.left.val u untouched
        false e))) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hroom : l.length ≤ Usize.max - u := by scalar_tac
  simp only [capped, hroom, ↓reduceIte]
  refine ⟨Rn, hfeed, h.record_full_false Rn i f pre ho hw, h.next_open Rn i f pre ho hw hb, ?_⟩
  have hL := h.loop_end d hd i Rn f e ho.get ho.at_eq ho.out ho.fresh hends
    (fun hu' => hun (hunt ▸ hu'))
  rw [hunt, hb, hu, hbase] at hL
  exact h.ends_of_loop d hd _ (by have := ho.at_eq; have := lt_of_get ho.get; omega) _ hL

/-- What a covered part whose bytes ran out after `n` gives the record,
by its ending `e`: a value is settled with no bytes left, a part with
nothing to give refuses with `short`. -/
def boundaryVerdict (f : Field E S PT) (r : Refusals E) (rest : S → Nat → Bytes → Verdict F E)
    (seen : S) (pos n : Nat) (l : Bytes) : Ending f.α f.LE → Verdict F E
  | .value v => thenRest f r rest seen 0 pos v n l
  | .refuse x => .refuse (f.into x) n
  | .refuseAfter x => .refuse (f.into x) n
  | .nothing => .refuse r.short n

omit h in
theorem boundaryVerdict_over (lim : Nat) (long : E) (f : Field E S PT) (r : Refusals E)
    (rest : S → Nat → Bytes → Verdict F E) (hr : ∀ s k l w k' x, rest s k l ≠ .more w k' x)
    (seen : S) (pos n : Nat) (l : Bytes) (e : Ending f.α f.LE) (hn : lim < n) (hl : n ≤ l.length) :
    capped lim long l (boundaryVerdict f r rest seen pos n l e) = .refuse long (lim + 1) := by
  cases e with
  | value v => exact capped_thenRest_over lim long l f r rest hr seen 0 pos v n hn hl
  | refuse x => simp only [boundaryVerdict, capped]; split <;> first | rfl | omega
  | refuseAfter x => simp only [boundaryVerdict, capped]; split <;> first | rfl | omega
  | nothing => simp only [boundaryVerdict, capped]; split <;> first | rfl | omega

/-- A covered field whose bytes ran out at `Rn`, its part not full and
ending with `e`, `n` bytes into `l`: the part is ended there. -/
theorem Shape.meets_bound (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (Rn : layout.Record F E S PT) (f : Field E S PT) (pre : Bytes) (ho : Open fs Rn i f pre)
    (hb : f.role.boundary Rn.left = true) (e : Ending f.α f.LE)
    (hends : f.parser.Ends (f.get Rn.parts) e) (IH : Later W fs value r d i)
    (X R' : layout.Record F E S PT) (hs : Settles W.FieldsInst d Rn R') (l : Bytes) (n u : Nat)
    (hn : n ≤ l.length) (hu : Rn.used.val = u + n) (hbase : Rn.base.val = u)
    (hfeed : (recordParser W).feed X (l.take n) = (R', [])) :
    (recordParser W).MeetsAt X l (capped (Usize.max - u) r.long l
      (boundaryVerdict f r (fun s k => readFields value r (fs.drop (i + 1)) s false k (u + n)) Rn.seen u n
        l e)) := by
  have hg := h.field_boundary Rn i f pre ho hb e hends ((Rn.used = 0#usize) && (Rn.at = 0#usize))
  have hl0 : Rn.left.val = 0 := by
    have := (Role.covered_of_boundary _ _ hb).2
    rw [this]; rfl
  cases e with
  | value v =>
    obtain ⟨p, hp⟩ := hg
    have := h.meets_then d hd i Rn f pre ho p v hp IH X R' hs l n u hn hu hbase hfeed
    rw [hl0] at this
    exact this
  | refuse x =>
    obtain ⟨p, hp⟩ := hg
    exact h.meets_refuse d hd i Rn f pre ho p _ hp X R' hs l n u hn hu hfeed
  | refuseAfter x =>
    obtain ⟨p, hp⟩ := hg
    exact h.meets_refuse d hd i Rn f pre ho p _ hp X R' hs l n u hn hu hfeed
  | nothing =>
    obtain ⟨p, hp⟩ := hg
    exact h.meets_refuse d hd i Rn f pre ho p _ hp X R' hs l n u hn hu hfeed

/-- Field `i`'s part, from its start at `R`, which waits, fills after `n`
bytes of `l`, no more than a covering length has left: the record reads its
value or refusal there. -/
theorem Shape.meets_full (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (R : layout.Record F E S PT) (f : Field E S PT) (ho : Open fs R i f [])
    (hw : f.parser.full (f.get R.parts) = false) (hb : f.role.boundary R.left = false)
    (IH : Later W fs value r d i) (l : Bytes) (n : Nat) (hn : n ≤ l.length)
    (hcl : f.role.covered = true → n ≤ R.left.val) (s1 s2 : f.P)
    (htk : f.parser.feed (f.get R.parts) (l.take n) = (s1, [])) (hfull : f.parser.full s1 = true) :
    (∀ v, f.parser.next s1 = ok (some (.Ok (.Last v)), s2) →
      (recordParser W).MeetsAt R l (capped (Usize.max - R.used.val) r.long l
        (thenRest f r (fun s k => readFields value r (fs.drop (i + 1)) s false k (R.used.val + n)) R.seen
          (spend f R.left n).val R.used.val v n l))) ∧
    (∀ x, f.parser.next s1 = ok (some (.Err x), s2) →
      (recordParser W).MeetsAt R l (capped (Usize.max - R.used.val) r.long l
        (.refuse (f.into x) n))) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hlaws := h.fields i f ho.get
  have hlen : (l.take n).length = n := by simp; omega
  obtain ⟨hfit, hover⟩ := h.feed_field d hd (l.take n) R i f [] ho hw hb
    (by rw [hlen]; exact hcl) s1 htk
  have hnm := readFields_not_more value r (fs.drop (i + 1))
  have hum : R.used.val ≤ Usize.max := by scalar_tac
  have hR0 : R.base.val = R.used.val := by
    have := ho.base; simp only [List.length_nil] at this; omega
  by_cases hroom : n ≤ Usize.max - R.used.val
  · obtain ⟨U, hU, R'', hs'', hf⟩ := hfit (by rw [hlen]; omega)
    rw [hlen] at hs''
    have hon : Open fs { R with parts := f.put R.parts s1, used := U, left := spend f R.left n }
        i f (l.take n) :=
      ⟨ho.get, ho.at_eq, ho.out, h.fresh_put R i f [] ho s1, by
        simp only [hlaws.get_put]
        have := ho.part
        simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at this
        rw [this.1]; exact htk, by
        have := ho.base; simp only [List.length_nil] at this
        simp only [List.length_take]; rw [hU, hlen]; omega⟩
    have hUn : U.val = R.used.val + n := by rw [hU, hlen]
    have hR0 : R.base.val = R.used.val := by
      have := ho.base; simp only [List.length_nil] at this; omega
    constructor
    · intro v hnext
      have hp := h.field_full_last _ i f _ hon (by simp only [hlaws.get_put]; exact hfull) s2 v
        (by simp only [hlaws.get_put]; exact hnext)
      exact h.meets_then d hd i _ f _ hon s2 v hp IH R R'' hs'' l n R.used.val hn hUn hR0 hf
    · intro x hnext
      have hp := h.field_full_err _ i f _ hon (by simp only [hlaws.get_put]; exact hfull) s2 x
        (by simp only [hlaws.get_put]; exact hnext)
      exact h.meets_refuse d hd i _ f _ hon s2 _ hp R R'' hs'' l n R.used.val hn hUn hf
  · obtain ⟨C, hCa, hCo, hf⟩ := hover (by rw [hlen]; omega)
    have hlong := h.meets_long d hd R C l n (Usize.max - R.used.val + 1) hn (by omega) hf hCa hCo
    constructor
    · intro v _
      rw [capped_thenRest_over _ _ _ f r _ (fun s k l w k' x => hnm s false k _ l w k' x) _ _ _ v n
        (by omega) hn]
      exact hlong
    · intro x _
      simp only [capped, hroom, ↓reduceIte]
      exact hlong

/-- From field `i`, at its start, the record reads the fields from `i` on,
counting its bytes from `R.used` and the bytes left of a length from
`R.left`. `R'` is what settling `R` leaves: a covered field with no bytes
left is ended at once. -/
theorem Shape.meets (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (R : layout.Record F E S PT) (f : Field E S PT) (ho : Open fs R i f [])
    (hu0 : i = 0 → R.used.val = 0) (l : Bytes) (R' : layout.Record F E S PT)
    (hs : Settles W.FieldsInst d R R') :
    (recordParser W).MeetsAt R' l (capped (Usize.max - R.used.val) r.long l
      (readFields value r (fs.drop i) R.seen (decide (i = 0)) R.left.val R.used.val l)) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get ho.get
  have hmax := h.len_le
  have hlaws := h.fields i f ho.get
  have hum : R.used.val ≤ Usize.max := by scalar_tac
  have hR0 : R.base.val = R.used.val := by
    have := ho.base; simp only [List.length_nil] at this; omega
  have hstartR : f.get R.parts = f.start := by
    have := ho.part
    simp [Parser.feed, CodecInputProofs.feed] at this
    exact this.symm
  have hdrop : fs.drop i = f :: fs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi]
    obtain ⟨_, hf⟩ := List.getElem?_eq_some_iff.mp ho.get
    rw [hf]
  have IH : Later W fs value r d i := by
    intro g R2 hg ho2 l2 R2' hs2
    have := Shape.meets d hd (i + 1) R2 g ho2 (fun h0 => by omega) l2 R2' hs2
    simpa using this
  have hnm := readFields_not_more value r (fs.drop (i + 1))
  rw [hdrop]
  rcases hlaws.opens with hshort | ⟨v, hv, _⟩
  swap
  · have hm := hlaws.reads.meets []
    rw [hv []] at hm
    obtain ⟨_, p1, p2, hp, hfull, hn⟩ := hm
    have hp1 : p1 = f.start := by
      simpa [Parser.feed, CodecInputProofs.feed] using (congrArg Prod.fst hp).symm
    subst hp1
    rw [← hstartR] at hfull hn
    have hfield := h.field_full_last R i f [] ho hfull p2 v hn
    have hfeed : (recordParser W).feed R' (l.take 0) = (R', []) := by
      simp [Parser.feed, CodecInputProofs.feed]
    have hm := h.meets_then d hd i R f [] ho p2 v hfield IH R' R' hs l 0 R.used.val
      (by omega) (by simp) hR0 hfeed
    cases hc : f.role.covered <;>
      simpa only [readFields, hc, hv, Bool.false_eq_true, ↓reduceIte,
        Nat.sub_zero, Nat.add_zero] using hm
  have hw : f.parser.full (f.get R.parts) = false := by
    rw [hstartR]; exact (Field.Laws.at_start f hlaws hshort).1
  simp only [readFields]
  cases hcov : f.role.covered with
  | true =>
    simp only [↓reduceIte]
    have hi0 : i ≠ 0 := by
      intro h0; subst h0
      have := h.first_plain f ho.get
      rw [hcov] at this; cases this
    have hfirst : decide (i = 0) = false := by simp [hi0]
    rw [hfirst]
    by_cases hl0 : R.left.val = 0
    · -- No bytes left: the part is ended at once.
      have hb : f.role.boundary R.left = true := by
        rw [Role.boundary_covered _ _ hcov]; simp; scalar_tac
      obtain ⟨_, _, e, he, hends⟩ := Field.Laws.at_start f hlaws hshort
      simp only [hl0, List.take_zero, he, Nat.zero_le, ↓reduceIte]
      have hb' := h.meets_bound d hd i R f [] ho hb e (by rw [hstartR]; exact hends) IH R' R' hs l 0
        R.used.val (by simp) (by simp) hR0 (by simp [Parser.feed, CodecInputProofs.feed])
      cases e <;> exact hb'
    · have hb : f.role.boundary R.left = false :=
        Role.boundary_false _ _ (fun _ h0 => hl0 (by rw [h0]; rfl))
      have hR' : R' = R :=
        settles_ok _ d R R R' (h.settle_waits R i f [] ho hb (h.waits_next R i f [] ho hw)) hs
      subst hR'
      have hm := hlaws.reads.meets (l.take R'.left.val)
      cases hv : f.reads (l.take R'.left.val) with
      | more w n rest => exact absurd hv (hlaws.single _ w n rest)
      | last v n =>
        rw [hv] at hm
        obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := hm
        have hnl : n ≤ R'.left.val ∧ n ≤ l.length := by simp at hn; omega
        have htk : f.parser.feed (f.get R'.parts) (l.take n) = (s1, []) := by
          rw [hstartR]
          have := feed_take _ _ _ _ _ hn hfeed
          rwa [List.take_take, Nat.min_eq_left hnl.1] at this
        have := (h.meets_full d hd i R' f ho hw hb IH l n hnl.2 (fun _ => hnl.1) s1 s2 htk
          hfull).1 v hnext
        rw [spend_val] at this
        simpa [hcov] using this
      | refuse x n =>
        rw [hv] at hm
        obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := hm
        have hnl : n ≤ R'.left.val ∧ n ≤ l.length := by simp at hn; omega
        have htk : f.parser.feed (f.get R'.parts) (l.take n) = (s1, []) := by
          rw [hstartR]
          have := feed_take _ _ _ _ _ hn hfeed
          rwa [List.take_take, Nat.min_eq_left hnl.1] at this
        exact (h.meets_full d hd i R' f ho hw hb IH l n hnl.2 (fun _ => hnl.1) s1 s2 htk
          hfull).2 x hnext
      | short e =>
        rw [hv] at hm
        obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := hm
        by_cases hwin : R'.left.val ≤ l.length
        · -- The bytes left run out inside the input: the part is ended there.
          simp only [hwin, ↓reduceIte]
          have hlen : (l.take R'.left.val).length = R'.left.val := by simp; omega
          obtain ⟨hfit, hover⟩ := h.feed_field d hd (l.take R'.left.val) R' i f [] ho hw hb
            (fun _ => by rw [hlen]) s1 (by rw [hstartR]; exact hfeed)
          by_cases hroom : R'.left.val ≤ Usize.max - R'.used.val
          · obtain ⟨U, hU, R'', hs'', hf⟩ := hfit (by rw [hlen]; omega)
            rw [hlen] at hs''
            let Rn : layout.Record F E S PT :=
              { R' with parts := f.put R'.parts s1, used := U, left := spend f R'.left R'.left.val }
            have hon : Open fs Rn i f (l.take R'.left.val) :=
              ⟨ho.get, ho.at_eq, ho.out, h.fresh_put R' i f [] ho s1, by
                simp only [Rn, hlaws.get_put]; exact hfeed, by simp only [Rn]; omega⟩
            have hbn : f.role.boundary Rn.left = true := by
              rw [Role.boundary_covered _ _ hcov]
              simp only [Rn, decide_eq_true_eq]
              apply UScalar.eq_of_val_eq
              rw [spend_val]; simp [hcov]
            have hb' := h.meets_bound d hd i Rn f _ hon hbn e
              (by simp only [Rn, hlaws.get_put]; exact hends) IH R' R'' hs'' l R'.left.val
              R'.used.val hwin (by simp only [Rn]; rw [hU, hlen]) hR0 hf
            cases e <;> exact hb'
          · obtain ⟨C, hCa, hCo, hf⟩ := hover (by rw [hlen]; omega)
            have hlong := h.meets_long d hd R' C l R'.left.val (Usize.max - R'.used.val + 1) hwin (by omega) hf hCa hCo
            have := boundaryVerdict_over (Usize.max - R'.used.val) r.long f r
              (fun s k => readFields value r (fs.drop (i + 1)) s false k (R'.used.val + R'.left.val))
              (fun s k l w k' x => hnm s false k (R'.used.val + R'.left.val) l w k' x) R'.seen R'.used.val R'.left.val l e
              (by omega) hwin
            cases e <;> (simp only [boundaryVerdict] at this; rw [this]; exact hlong)
        · -- The input runs out first: every byte is taken, and more are wanted.
          simp only [hwin, ↓reduceIte]
          have htl : l.take R'.left.val = l := List.take_of_length_le (by omega)
          rw [htl] at hfeed
          obtain ⟨hfit, hover⟩ := h.feed_field d hd l R' i f [] ho hw hb
            (fun _ => by omega) s1 (by rw [hstartR]; exact hfeed)
          by_cases hroom : l.length ≤ Usize.max - R'.used.val
          · obtain ⟨U, hU, R'', hs'', hf⟩ := hfit (by omega)
            let Rn : layout.Record F E S PT :=
              { R' with parts := f.put R'.parts s1, used := U, left := spend f R'.left l.length }
            have hon : Open fs Rn i f l :=
              ⟨ho.get, ho.at_eq, ho.out, h.fresh_put R' i f [] ho s1, by
                simp only [Rn, hlaws.get_put]; exact hfeed, by simp only [Rn]; omega⟩
            have hwn : f.parser.full (f.get Rn.parts) = false := by
              simp only [Rn, hlaws.get_put]; exact hfull
            have hleft : Rn.left.val = R'.left.val - l.length := by
              simp only [Rn]; rw [spend_val]; simp [hcov]
            have hbn : f.role.boundary Rn.left = false := by
              rw [Role.boundary_covered _ _ hcov]
              simp only [decide_eq_false_iff_not]
              intro h0; rw [h0] at hleft; simp at hleft; omega
            have hR'' : R'' = Rn :=
              settles_ok _ d Rn Rn R'' (h.settle_waits Rn i f l hon hbn (h.waits_next Rn i f l hon hwn)) hs''
            subst hR''
            have hsh := h.meets_short d hd i Rn f l hon hwn hbn e
              (by simp only [Rn, hlaws.get_put]; exact hends) R' l R'.used.val
              (by simp only [Rn]; rw [hU]) hR0 hf false
              (by
                have hat : Rn.at.val = i := ho.at_eq
                have : Rn.at ≠ 0#usize := by
                  intro h0; rw [h0] at hat; simp at hat; exact hi0 hat
                simp [this])
              (fun h' => by cases h')
            rw [hleft] at hsh
            simpa using hsh
          · obtain ⟨C, hCa, hCo, hf⟩ := hover (by omega)
            have hlong := h.meets_long d hd R' C l l.length (Usize.max - R'.used.val + 1) (le_refl _) (by omega)
              (by rw [List.take_of_length_le (le_refl _)]; exact hf) hCa hCo
            simp only [capped, hroom, ↓reduceIte]
            exact hlong
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hb : f.role.boundary R.left = false := Role.boundary_not_covered _ _ hcov
    have hR' : R' = R :=
      settles_ok _ d R R R' (h.settle_waits R i f [] ho hb (h.waits_next R i f [] ho hw)) hs
    subst hR'
    have hm := hlaws.reads.meets l
    cases hv : f.reads l with
    | more w n rest => exact absurd hv (hlaws.single l w n rest)
    | last v n =>
      rw [hv] at hm
      obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := hm
      have htk : f.parser.feed (f.get R'.parts) (l.take n) = (s1, []) := by
        rw [hstartR]; exact feed_take _ _ _ _ _ hn hfeed
      have := (h.meets_full d hd i R' f ho hw hb IH l n hn (fun hc => by rw [hcov] at hc; cases hc)
        s1 s2 htk hfull).1 v hnext
      rw [spend_val] at this
      simpa [hcov] using this
    | refuse x n =>
      rw [hv] at hm
      obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := hm
      have htk : f.parser.feed (f.get R'.parts) (l.take n) = (s1, []) := by
        rw [hstartR]; exact feed_take _ _ _ _ _ hn hfeed
      exact (h.meets_full d hd i R' f ho hw hb IH l n hn (fun hc => by rw [hcov] at hc; cases hc)
        s1 s2 htk hfull).2 x hnext
    | short e =>
      rw [hv] at hm
      obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := hm
      have hp : f.parser.feed (f.get R'.parts) l = (s1, []) := by rw [hstartR]; exact hfeed
      obtain ⟨hfit, hover⟩ := h.feed_field d hd l R' i f [] ho hw hb
        (fun hc => by rw [hcov] at hc; cases hc) s1 hp
      by_cases hroom : l.length ≤ Usize.max - R'.used.val
      · obtain ⟨U, hU, R'', hs'', hf⟩ := hfit (by omega)
        let Rn : layout.Record F E S PT :=
          { R' with parts := f.put R'.parts s1, used := U, left := spend f R'.left l.length }
        have hon : Open fs Rn i f l :=
          ⟨ho.get, ho.at_eq, ho.out, h.fresh_put R' i f [] ho s1, by
            simp only [Rn, hlaws.get_put]; exact hfeed, by simp only [Rn]; omega⟩
        have hwn : f.parser.full (f.get Rn.parts) = false := by
          simp only [Rn, hlaws.get_put]; exact hfull
        have hbn : f.role.boundary Rn.left = false := Role.boundary_not_covered _ _ hcov
        have hleft : Rn.left = R'.left := by
          simp only [Rn, spend, hcov, Bool.false_eq_true, ↓reduceIte]
        have hR'' : R'' = Rn :=
          settles_ok _ d Rn Rn R'' (h.settle_waits Rn i f l hon hbn (h.waits_next Rn i f l hon hwn)) hs''
        subst hR''
        have hunt : ((U = 0#usize) && (R'.at = 0#usize)) = (decide (i = 0) && l.isEmpty) := by
          by_cases hi0 : i = 0
          · have hu := hu0 hi0
            have hat : R'.at = 0#usize := by have := ho.at_eq; scalar_tac
            cases l with
            | nil =>
              have : U = 0#usize := by simp at hU; scalar_tac
              simp [this, hat, hi0]
            | cons c l =>
              have : U ≠ 0#usize := by intro h0; rw [h0] at hU; simp at hU
              simp [this, hi0]
          · have hat : R'.at ≠ 0#usize := by
              intro h0; have := ho.at_eq; rw [h0] at this; simp at this; omega
            simp [hat, hi0]
        have hsh := h.meets_short d hd i Rn f l hon hwn hbn e
          (by simp only [Rn, hlaws.get_put]; exact hends) R' l R'.used.val
          (by simp only [Rn]; rw [hU]) hR0 hf (decide (i = 0) && l.isEmpty) hunt
          (fun hu => by
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hu
            obtain ⟨hi0, hl0⟩ := hu
            subst hl0
            simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hfeed
            simp only [Rn, hlaws.get_put]
            exact ⟨hfeed.1.symm, hi0⟩)
        rw [hleft] at hsh
        exact hsh
      · obtain ⟨C, hCa, hCo, hf⟩ := hover (by omega)
        have hlong := h.meets_long d hd R' C l l.length (Usize.max - R'.used.val + 1) (le_refl _) (by omega)
          (by rw [List.take_of_length_le (le_refl _)]; exact hf) hCa hCo
        simp only [capped, hroom, ↓reduceIte]
        exact hlong
termination_by fs.length - i
decreasing_by have := lt_of_get hg; omega

end Meaning

/-! ## The record theorem -/

/-- `Record<F>`, from its start, reads its fields one after another: on
every input it does what `recordReads` says, from the struct's field list,
and its transitions are lawful on every state it reaches. The struct's
facts are `Shape`, which a struct's proof discharges from the code
`layout!` writes for it. -/
theorem record_reads (W : layout.Writes F Wi E S PT V) (fs : List (Field E S PT))
    (value : S → F) (r : Refusals E) (seen0 : S) (h : Shape W fs value r seen0)
    (R0 : layout.Record F E S PT) (hR0 : layout.Record.new W.FieldsInst = ok R0) :
    (recordParser W).ReadsFrom R0 (recordReads value r fs seen0) := by
  obtain ⟨d, hd, _⟩ := h.done
  refine ⟨h.lawful R0 hR0, fun l => ?_⟩
  obtain ⟨R, f, ho, hu, hl, hs, hset, _⟩ := h.start_settles R0 hR0 d hd
  have := h.meets d hd 0 R f ho (fun _ => hu) l R0 hset
  simpa [recordReads, hu, hl, hs] using this

/-- `Record<F>` ends a full state it reaches keeping what it holds: a
record can be a covered field of another. -/
theorem record_ends_full (W : layout.Writes F Wi E S PT V) (fs : List (Field E S PT))
    (value : S → F) (r : Refusals E) (seen0 : S) (h : Shape W fs value r seen0)
    (R0 : layout.Record F E S PT) (hR0 : layout.Record.new W.FieldsInst = ok R0) :
    (recordParser W).EndsFull R0 :=
  h.ends_full R0 hR0

#print axioms record_reads
#print axioms record_ends_full

/-! ## A struct's parts, place by place

`layout!` writes a struct's parts as nested pairs, `(A, (B, ()))`. These
give `full_at`, `byte_at` and `run_at` at place zero and one place further
in, so a struct's `Shape` follows by rewriting once per place. -/

section Places

variable {A B O Er : Type} (PP : parse.Parse A O Er) (BP : parse.Bytewise A)
  (PI : layout.Parts B)

/-- Past the last field, a parts list cannot consume or change a byte. -/
structure PartsPast {P : Type} (parts : layout.Parts P) (pt : P) (count : Nat) : Prop where
  full : ∀ a : Usize, count ≤ a.val → parts.full_at pt a = ok false
  byte : ∀ (a : Usize) (x : U8), count ≤ a.val → parts.byte_at pt a x = ok pt
  run : ∀ (a : Usize) (bytes : Slice U8) (used limit : Usize),
    count ≤ a.val → parts.run_at pt a bytes used limit = ok (0#usize, pt)

theorem tuple_parts_past :
    PartsPast Tuple.Insts.Fictionet_codecLayoutParts () 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    rfl
  · intro a x _
    rfl
  · intro a bytes used limit _
    rfl

theorem usize_sub_one_zero (a : Usize) (h : a.val = 0) : Usize.checked_sub a 1#usize = none := by
  have hs := Usize.checked_sub_bv_spec a 1#usize
  cases he : Usize.checked_sub a 1#usize with
  | none => rfl
  | some b => rw [he] at hs; scalar_tac

theorem usize_sub_one_succ (a : Usize) (k : Nat) (h : a.val = k + 1) :
    ∃ b, Usize.checked_sub a 1#usize = some b ∧ b.val = k := by
  have hs := Usize.checked_sub_bv_spec a 1#usize
  cases he : Usize.checked_sub a 1#usize with
  | none => rw [he] at hs; scalar_tac
  | some b => rw [he] at hs; exact ⟨b, rfl, by scalar_tac⟩

theorem pair_full_at_zero (pt : A × B) (a : Usize) (h : a.val = 0) :
    Pair.Insts.Fictionet_codecLayoutParts.full_at PP BP PI pt a = BP.full pt.1 := by
  obtain ⟨p, q⟩ := pt
  simp [Pair.Insts.Fictionet_codecLayoutParts.full_at, lift, usize_sub_one_zero a h]

theorem pair_full_at_succ (pt : A × B) (a : Usize) (k : Nat) (h : a.val = k + 1) :
    ∃ b : Usize, b.val = k ∧
      Pair.Insts.Fictionet_codecLayoutParts.full_at PP BP PI pt a = PI.full_at pt.2 b := by
  obtain ⟨b, hb, hbv⟩ := usize_sub_one_succ a k h
  obtain ⟨p, q⟩ := pt
  exact ⟨b, hbv, by simp [Pair.Insts.Fictionet_codecLayoutParts.full_at, lift, hb]⟩

theorem pair_byte_at_zero (pt : A × B) (a : Usize) (x : U8) (h : a.val = 0) :
    Pair.Insts.Fictionet_codecLayoutParts.byte_at PP BP PI pt a x =
      Std.bind (BP.byte pt.1 x) (fun p => ok (p, pt.2)) := by
  obtain ⟨p, q⟩ := pt
  simp [Pair.Insts.Fictionet_codecLayoutParts.byte_at, lift, usize_sub_one_zero a h]

theorem pair_byte_at_succ (pt : A × B) (a : Usize) (x : U8) (k : Nat) (h : a.val = k + 1) :
    ∃ b : Usize, b.val = k ∧
      Pair.Insts.Fictionet_codecLayoutParts.byte_at PP BP PI pt a x =
        Std.bind (PI.byte_at pt.2 b x) (fun q => ok (pt.1, q)) := by
  obtain ⟨b, hb, hbv⟩ := usize_sub_one_succ a k h
  obtain ⟨p, q⟩ := pt
  exact ⟨b, hbv, by simp [Pair.Insts.Fictionet_codecLayoutParts.byte_at, lift, hb]⟩

theorem pair_run_at_zero (pt : A × B) (a : Usize) (bytes : Slice U8) (used limit : Usize)
    (h : a.val = 0) :
    Pair.Insts.Fictionet_codecLayoutParts.run_at PP BP PI pt a bytes used limit =
      Std.bind (layout.run_part BP pt.1 bytes used limit) (fun np => ok (np.1, (np.2, pt.2))) := by
  obtain ⟨p, q⟩ := pt
  simp only [Pair.Insts.Fictionet_codecLayoutParts.run_at, lift, usize_sub_one_zero a h, bind_ok]
  congr 1

theorem pair_run_at_succ (pt : A × B) (a : Usize) (bytes : Slice U8) (used limit : Usize)
    (k : Nat) (h : a.val = k + 1) :
    ∃ b : Usize, b.val = k ∧
      Pair.Insts.Fictionet_codecLayoutParts.run_at PP BP PI pt a bytes used limit =
        Std.bind (PI.run_at pt.2 b bytes used limit) (fun nq => ok (nq.1, (pt.1, nq.2))) := by
  obtain ⟨b, hb, hbv⟩ := usize_sub_one_succ a k h
  obtain ⟨p, q⟩ := pt
  exact ⟨b, hbv, by
    simp only [Pair.Insts.Fictionet_codecLayoutParts.run_at, lift, hb, bind_ok]
    congr 1⟩

theorem pair_parts_past (pt : A × B) (count : Nat)
    (h : PartsPast PI pt.2 count) :
    PartsPast (Pair.Insts.Fictionet_codecLayoutParts PP BP PI) pt (count + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hpos : a.val = (a.val - 1) + 1 := by omega
    obtain ⟨b, hb, hpair⟩ := pair_full_at_succ PP BP PI pt a (a.val - 1) hpos
    change Pair.Insts.Fictionet_codecLayoutParts.full_at PP BP PI pt a = ok false
    rw [hpair]
    exact h.full b (by omega)
  · intro a x ha
    have hpos : a.val = (a.val - 1) + 1 := by omega
    obtain ⟨b, hb, hpair⟩ := pair_byte_at_succ PP BP PI pt a x (a.val - 1) hpos
    change Pair.Insts.Fictionet_codecLayoutParts.byte_at PP BP PI pt a x = ok pt
    rw [hpair, h.byte b x (by omega)]
    cases pt
    simp

  · intro a bytes used limit ha
    have hpos : a.val = (a.val - 1) + 1 := by omega
    obtain ⟨b, hb, hpair⟩ := pair_run_at_succ PP BP PI pt a bytes used limit (a.val - 1) hpos
    change Pair.Insts.Fictionet_codecLayoutParts.run_at PP BP PI pt a bytes used limit =
      ok (0#usize, pt)
    rw [hpair, h.run b bytes used limit (by omega)]
    cases pt
    simp

#print axioms tuple_parts_past
#print axioms pair_parts_past

/-- A struct's `run_at` takes its pair's result apart and puts it back. -/
theorem bind_pair_ok {X Y : Type} (x : Result (X × Y)) :
    (do let (i, p) ← x; ok (i, p)) = x := by
  exact (congrArg (Std.bind x) (funext fun ip => by cases ip; rfl)).trans (Std.bind_pure x)

/-- `COVERED` shifts zero bits: a struct with no `covers` has none. -/
theorem zero_shl_u32 (y : U32) (hy : y.val < 64) : 0#u64 <<< y = ok 0#u64 := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.ShiftLeft_spec 0#u64 y _ hy rfl)
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hzv.1]
  simp

/-- A struct with no `covers`: `COVERED` is zero, and no field is covered. -/
theorem covered_none {fs : List (Field E S PT)}
    (h : ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → f.role.covered = false) :
    ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → (0#u64).val.testBit i = f.role.covered :=
  fun i f hf => by rw [h i f hf]; simp

/-- `settle_field` tests the place against a cast of an `isize` literal. -/
theorem at_place (a : Usize) (x : Isize) (n : Nat) (hx : x.val = n) (hn : n < 2 ^ 32) :
    (a = IScalar.hcast .Usize x) ↔ a.val = n := by
  rw [UScalar.eq_equiv, IScalar.hcast_val_eq, hx]
  have hb : (n : Int) < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [UScalarTy.numBits, h] <;> omega
  rw [Int.emod_eq_of_lt (by omega) hb]
  simp

/-! The same facts, chained: a struct's place `i` is reached by `i` steps
`there` and one `here`, so `repeat' first | apply …_here | apply …_there`
discharges `full_at`, `byte_at` and `run_at` at every place. -/

theorem full_at_here (pt : A × B) (X : Result Bool) (h : BP.full pt.1 = X) :
    ∀ a : Usize, a.val = 0 → Pair.Insts.Fictionet_codecLayoutParts.full_at PP BP PI pt a = X :=
  fun a ha => (pair_full_at_zero PP BP PI pt a ha).trans h

theorem full_at_there (pt : A × B) (k : Nat) (X : Result Bool)
    (h : ∀ b : Usize, b.val = k → PI.full_at pt.2 b = X) :
    ∀ a : Usize, a.val = k + 1 → Pair.Insts.Fictionet_codecLayoutParts.full_at PP BP PI pt a = X := by
  intro a ha
  obtain ⟨b, hb, h1⟩ := pair_full_at_succ PP BP PI pt a k ha
  rw [h1, h b hb]

theorem byte_at_here (pt : A × B) (x : U8) (put : A → A × B)
    (hp : ∀ p, put p = (p, pt.2)) :
    ∀ a : Usize, a.val = 0 → Pair.Insts.Fictionet_codecLayoutParts.byte_at PP BP PI pt a x =
      Std.bind (BP.byte pt.1 x) (fun p => ok (put p)) := by
  intro a ha
  rw [pair_byte_at_zero PP BP PI pt a x ha]
  simp [hp]

theorem byte_at_there {P : Type} (pt : A × B) (k : Nat) (x : U8) (m : Result P)
    (put : P → A × B) (put' : P → B) (hp : ∀ p, put p = (pt.1, put' p))
    (h : ∀ b : Usize, b.val = k → PI.byte_at pt.2 b x = Std.bind m (fun p => ok (put' p))) :
    ∀ a : Usize, a.val = k + 1 → Pair.Insts.Fictionet_codecLayoutParts.byte_at PP BP PI pt a x =
      Std.bind m (fun p => ok (put p)) := by
  intro a ha
  obtain ⟨b, hb, h1⟩ := pair_byte_at_succ PP BP PI pt a x k ha
  rw [h1, h b hb]
  simp [hp]
/-- `run_at`'s result at a place: the count, and the parts with the place's
part put back. A name of its own, so chaining keeps it folded. -/
def runOk {P Q : Type} (put : P → Q) (np : Usize × P) : Result (Usize × Q) := ok (np.1, put np.2)

theorem run_at_here (pt : A × B) (bytes : Slice U8) (used limit : Usize) (put : A → A × B)
    (hp : ∀ p, put p = (p, pt.2)) :
    ∀ a : Usize, a.val = 0 → Pair.Insts.Fictionet_codecLayoutParts.run_at PP BP PI pt a bytes used
      limit = Std.bind (layout.run_part BP pt.1 bytes used limit) (runOk put) := by
  intro a ha
  rw [pair_run_at_zero PP BP PI pt a bytes used limit ha]
  congr 1
  funext np
  simp [runOk, hp]

theorem run_at_there {P : Type} (pt : A × B) (k : Nat) (bytes : Slice U8) (used limit : Usize)
    (m : Result (Usize × P)) (put : P → A × B) (put' : P → B) (hp : ∀ p, put p = (pt.1, put' p))
    (h : ∀ b : Usize, b.val = k → PI.run_at pt.2 b bytes used limit = Std.bind m (runOk put')) :
    ∀ a : Usize, a.val = k + 1 → Pair.Insts.Fictionet_codecLayoutParts.run_at PP BP PI pt a bytes
      used limit = Std.bind m (runOk put) := by
  intro a ha
  obtain ⟨b, hb, h1⟩ := pair_run_at_succ PP BP PI pt a bytes used limit k ha
  rw [h1, h b hb]
  simp only [Std.bind_assoc, runOk, bind_ok]
  congr 1
  funext np
  simp [runOk, hp]

end Places

end CodecMeaning
