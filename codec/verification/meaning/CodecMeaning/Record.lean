import CodecMeaning
import Proofs

/-! # `Record<F>`: one field after another

`Record<F>` is the parser of every `layout!` struct. What it reads is
stated from the struct's field list: each field's part reads what its own
theorem says, the fields are read one after another, each field's rule is
checked on the fields read so far, and the value is the struct of the
values. The record refuses with the first part's refusal (through the
conversions the code applies) or the first rule that fails. When the input
stops inside a field, ending follows `take`: the part's own ending, then
the next fields' endings on no bytes; a part that has nothing to give
refuses with `Cut`, unless the message has had no byte at all, which gives
nothing.

This file covers fields with no length covering them (no `covers`) and no
counted lists. The facts a struct must give are one structure, `Shape`,
which the struct's proof discharges field by field from the code
`layout!` writes. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- One field of a struct: its wire type's layout, what its part reads,
how the part's refusal becomes the struct's, what the field sets among the
fields read so far, its rule (the refusal of the first rule that fails, or
none), and where its part sits among the struct's parts. -/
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
  get : PT → P
  put : PT → P → PT

variable {F E S PT : Type}

namespace Field

variable (f : Field E S PT)

/-- The field's part. -/
abbrev parser : Parser f.P f.α f.LE := layoutParser f.L

/-- What a field needs for the record theorem: its part's theorem, a part
that gives one value and wants at least one byte, spans that need no
shifting (no `bytes` fields yet), the conversions it is read through, and
its place among the parts. -/
structure Laws (cut : E) : Prop where
  reads : f.parser.ReadsFrom f.start f.reads
  single : ∀ l v n rest, f.reads l ≠ .more v n rest
  opens : ∃ e, f.reads [] = .short e
  shifted : ∀ v b, f.L.shifted v b = ok (.Ok v)
  into : ∀ e, Std.bind (f.L.coreconvertIntoInst.into e) f.fromPart.from = ok (f.into e)
  cut : f.fromFlaw.from .Cut = ok cut
  get_put : ∀ pt p, f.get (f.put pt p) = p
  put_get : ∀ pt, f.put pt (f.get pt) = pt
  put_put : ∀ pt p q, f.put (f.put pt p) q = f.put pt q

end Field

/-! ## What a record reads -/

/-- A verdict `n` bytes later. -/
def after (n : Nat) : Verdict F E → Verdict F E
  | .last v k => .last v (n + k)
  | .more v k rest => .more v (n + k) rest
  | .refuse e k => .refuse e (n + k)
  | .short e => .short e

/-- What ending the input inside field `f` gives the record, when the part
ends with `e`: a value is set and its rule checked, then the fields after
it end with no bytes (`rest`); a part with nothing refuses with `cut`,
unless the message is untouched. -/
def endWith (f : Field E S PT) (cut : E) (rest : S → Ending F E) (seen : S)
    (untouched : Bool) : Ending f.α f.LE → Ending F E
  | .value v => match f.rule (f.set seen v) with
    | some e => .refuse e
    | none => rest (f.set seen v)
  | .refuse e => .refuse (f.into e)
  | .refuseAfter e => .refuse (f.into e)
  | .nothing => if untouched then .nothing else .refuse cut

/-- What ending the input gives once the fields `fs` are left, none of them
started. -/
def endRest (value : S → F) (cut : E) : List (Field E S PT) → S → Ending F E
  | [], seen => .value (value seen)
  | f :: fs, seen => match f.reads [] with
    | .short e => endWith f cut (endRest value cut fs) seen false e
    | _ => .refuse cut

/-- What the fields `fs` read from `l`, given the fields read so far:
each field's part on the bytes the fields before it left. `first` says the
first field of the struct is among them. -/
def readFields (value : S → F) (cut : E) :
    List (Field E S PT) → S → Bool → Bytes → Verdict F E
  | [], seen, _, _ => .last (value seen) 0
  | f :: fs, seen, first, l => match f.reads l with
    | .last v n => match f.rule (f.set seen v) with
      | some e => .refuse e n
      | none => after n (readFields value cut fs (f.set seen v) false (l.drop n))
    | .refuse e n => .refuse (f.into e) n
    | .short e => .short (endWith f cut (endRest value cut fs) seen (first && l.isEmpty) e)
    | .more _ _ _ => .refuse cut 0

/-- A record counts the bytes it has taken in a `usize`: the byte past
`lim` is refused with `long`. -/
def capped (lim : Nat) (long : E) (l : Bytes) : Verdict F E → Verdict F E
  | .last v n => if n ≤ lim then .last v n else .refuse long (lim + 1)
  | .refuse e n => if n ≤ lim then .refuse e n else .refuse long (lim + 1)
  | .short e => if l.length ≤ lim then .short e else .refuse long (lim + 1)
  | .more v n rest => .more v n rest

/-- What a record with fields `fs` reads: the fields one after another,
from no field read (`seen0`), refusing with `long` past `usize::MAX`
bytes. -/
def recordReads (value : S → F) (cut long : E) (fs : List (Field E S PT)) (seen0 : S)
    (l : Bytes) : Verdict F E :=
  capped Usize.max long l (readFields value cut fs seen0 true l)

/-! ## The translated record -/

variable {Wi V : Type}

/-- The translated `Record<F>`. -/
def recordParser (W : layout.Writes F Wi E S PT V) :
    Parser (layout.Record F E S PT) F E where
  bytes := layout.Record.Insts.Fictionet_codecParseBytewise W.FieldsInst
  next := layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next W.FieldsInst
  stop := layout.Record.Insts.Fictionet_codecParseParse.end W

/-- What `settle_field` does at a field's place, as `layout!` writes it for
a field no length covers: the part's value, if it has one, is set, its rule
checked, and the record moves to the next field. -/
def settleAt (f : Field E S PT) (R : layout.Record F E S PT) (ending : Bool) :
    Result (core.result.Result Bool E × layout.Record F E S PT) := do
  let (r, p) ← layout.field f.L f.fromPart f.fromFlaw (f.get R.parts) ending false
    ((R.used = 0#usize) && (R.at = 0#usize)) R.base
  match r with
  | .Ok none => ok (.Ok false, { R with parts := f.put R.parts p })
  | .Ok (some v) => match f.rule (f.set R.seen v) with
    | none => ok (.Ok true,
        { R with
          «at» := core.num.Usize.saturating_add R.at 1#usize
          base := R.used
          seen := f.set R.seen v
          parts := f.put R.parts p })
    | some e => ok (.Err e, { R with seen := f.set R.seen v, parts := f.put R.parts p })
  | .Err e => ok (.Err e, { R with parts := f.put R.parts p })

/-- What a struct's code gives the record theorem: each field's laws, its
place among the parts, and the code `layout!` writes for it. A struct's
proof discharges it field by field. -/
structure Shape (W : layout.Writes F Wi E S PT V) (fs : List (Field E S PT))
    (value : S → F) (cut long : E) (seen0 : S) : Prop where
  fields : ∀ (i : Nat) (f : Field E S PT), fs[i]? = some f → f.Laws cut
  nonempty : fs ≠ []
  first_nothing : ∀ f : Field E S PT, fs[0]? = some f → ∀ p2 p3,
    f.parser.stop f.start = ok (.Ok (), p2) → f.parser.next p2 = ok (none, p3) →
    ∃ p4, f.parser.next p3 = ok (none, p4)
  done : ∃ d, W.FieldsInst.DONE = ok d ∧ d.val = fs.length
  covered : W.FieldsInst.COVERED = ok 0#u64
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
    W.FieldsInst.settle_field R ending = settleAt f R ending
  value : ∀ seen, W.FieldsInst.value seen = ok (value seen)
  long : core.convert.IntoFrom.into W.FieldsInst.coreconvertFromSelf_ErrorFlawInst .Long = ok long

/-! ## A field's part through `take` and `field` -/

section Take

variable (f : Field E S PT) {cut : E} (hf : f.Laws cut)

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
      ok (.Ok (some v), p') := by
  simp only [Field.parser, layoutParser] at h
  simp [layout.field, layout.take, h, hf.shifted]

include hf in
theorem field_next_err (p p' : f.P) (x : f.LE) (untouched : Bool) (base : Usize)
    (h : f.parser.next p = ok (some (.Err x), p')) :
    layout.field f.L f.fromPart f.fromFlaw p false false untouched base =
      ok (.Err (f.into x), p') := by
  obtain ⟨t, ht, hft⟩ := Field.Laws.into_ok f hf x
  simp only [Field.parser, layoutParser] at h
  simp [layout.field, layout.take, h, ht, hft]

include hf in
theorem field_stop_err (p p1 : f.P) (x : f.LE) (untouched : Bool) (base : Usize)
    (h : f.parser.stop p = ok (.Err x, p1)) :
    layout.field f.L f.fromPart f.fromFlaw p true false untouched base =
      ok (.Err (f.into x), p1) := by
  obtain ⟨t, ht, hft⟩ := Field.Laws.into_ok f hf x
  simp only [Field.parser, layoutParser] at h
  simp [layout.field, layout.take, h, ht, hft]

include hf in
theorem field_stop_last (p p1 p2 : f.P) (v : f.α) (untouched : Bool) (base : Usize)
    (hs : f.parser.stop p = ok (.Ok (), p1))
    (h : f.parser.next p1 = ok (some (.Ok (.Last v)), p2)) :
    layout.field f.L f.fromPart f.fromFlaw p true false untouched base =
      ok (.Ok (some v), p2) := by
  simp only [Field.parser, layoutParser] at hs h
  simp [layout.field, layout.take, hs, h, hf.shifted]

include hf in
theorem field_stop_next_err (p p1 p2 : f.P) (x : f.LE) (untouched : Bool) (base : Usize)
    (hs : f.parser.stop p = ok (.Ok (), p1))
    (h : f.parser.next p1 = ok (some (.Err x), p2)) :
    layout.field f.L f.fromPart f.fromFlaw p true false untouched base =
      ok (.Err (f.into x), p2) := by
  obtain ⟨t, ht, hft⟩ := Field.Laws.into_ok f hf x
  simp only [Field.parser, layoutParser] at hs h
  simp [layout.field, layout.take, hs, h, ht, hft]

include hf in
theorem field_stop_none (p p1 p2 : f.P) (untouched : Bool) (base : Usize)
    (hs : f.parser.stop p = ok (.Ok (), p1))
    (h : f.parser.next p1 = ok (none, p2)) :
    layout.field f.L f.fromPart f.fromFlaw p true false untouched base =
      if untouched then ok (.Ok none, p2) else ok (.Err cut, p2) := by
  simp only [Field.parser, layoutParser] at hs h
  cases untouched <;> simp [layout.field, layout.take, hs, h, hf.cut]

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

end Loop

/-! ## One field settled -/

section SettleAt

variable (f : Field E S PT) {cut : E} (hf : f.Laws cut) (R : layout.Record F E S PT)
include hf

theorem settleAt_waits (h : f.parser.next (f.get R.parts) = ok (none, f.get R.parts)) :
    settleAt f R false = ok (.Ok false, R) := by
  simp [settleAt, field_next_none f (f.get R.parts) (f.get R.parts) _ _ h, hf.put_get]

theorem settleAt_value (p : f.P) (v : f.α)
    (h : f.parser.next (f.get R.parts) = ok (some (.Ok (.Last v)), p))
    (hr : f.rule (f.set R.seen v) = none) :
    settleAt f R false = ok (.Ok true,
      { R with
        «at» := core.num.Usize.saturating_add R.at 1#usize
        base := R.used
        seen := f.set R.seen v
        parts := f.put R.parts p }) := by
  simp [settleAt, field_next_last f hf (f.get R.parts) p v _ _ h, hr]

theorem settleAt_rule (p : f.P) (v : f.α) (e : E)
    (h : f.parser.next (f.get R.parts) = ok (some (.Ok (.Last v)), p))
    (hr : f.rule (f.set R.seen v) = some e) :
    settleAt f R false = ok (.Err e,
      { R with seen := f.set R.seen v, parts := f.put R.parts p }) := by
  simp [settleAt, field_next_last f hf (f.get R.parts) p v _ _ h, hr]

theorem settleAt_err (p : f.P) (x : f.LE)
    (h : f.parser.next (f.get R.parts) = ok (some (.Err x), p)) :
    settleAt f R false = ok (.Err (f.into x), { R with parts := f.put R.parts p }) := by
  simp [settleAt, field_next_err f hf (f.get R.parts) p x _ _ h]

omit R in
/-- A field's part at its start waits for a byte, and its ending there is
what it reads from no bytes. -/
theorem Field.Laws.at_start :
    f.parser.full f.start = false ∧ f.parser.next f.start = ok (none, f.start) ∧
      ∃ e, f.reads [] = .short e ∧ f.parser.Ends f.start e := by
  obtain ⟨e, he⟩ := hf.opens
  have hm := hf.reads.meets []
  rw [he] at hm
  obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := hm
  have hs : s1 = f.start := by
    simp [Parser.feed, CodecInputProofs.feed] at hfeed
    exact hfeed.symm
  subst hs
  exact ⟨hfull, hnext, e, he, hends⟩

end SettleAt

/-! ## The record under a struct's shape -/

section Machine

variable {W : layout.Writes F Wi E S PT V} {fs : List (Field E S PT)} {value : S → F}
  {cut long : E} {seen0 : S}

/-- A record reading field `i`, `f`, whose part has taken `pre` and is
waiting for more, with the parts after it at their start. -/
structure Open (fs : List (Field E S PT)) (R : layout.Record F E S PT) (i : Nat)
    (f : Field E S PT) (pre : Bytes) : Prop where
  get : fs[i]? = some f
  at_eq : R.at.val = i
  out : R.out = none
  fresh : ∀ (j : Nat) (g : Field E S PT), fs[j]? = some g → i < j → g.get R.parts = g.start
  part : f.parser.feed f.start pre = (f.get R.parts, [])

theorem lt_of_get {fs : List (Field E S PT)} {i : Nat} {f : Field E S PT} (h : fs[i]? = some f) :
    i < fs.length := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hi, _⟩
  exact hi

variable (h : Shape W fs value cut long seen0)
include h

theorem Shape.covered_false (R : layout.Record F E S PT) :
    layout.Record.covered W.FieldsInst R = ok false := by
  unfold layout.Record.covered
  split
  · rename_i ha
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.ShiftRight_spec 0#u64 R.at (by scalar_tac))
    have hz0 : z = 0#u64 := by
      have : z.val = 0 := by rw [hzv.1]; simp
      scalar_tac
    simp [h.covered, hz, hz0, lift]
  · rfl

theorem Shape.settle_waits (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre)
    (hn : f.parser.next (f.get R.parts) = ok (none, f.get R.parts)) :
    layout.Record.settle W.FieldsInst R false = ok (.Ok (), R) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  have hs : W.FieldsInst.settle_field R false = ok (.Ok false, R) := by
    rw [h.settle i f ho.get R false ho.at_eq]
    exact settleAt_waits f (h.fields i f ho.get) R hn
  apply settle_open _ R R false d hd (by omega)
  · rw [loop_moved _ d R R false false (by omega) hs, loop_stop]
  · omega

/-- The record after field `f` gives `v` and its rule holds. -/
abbrev moved (f : Field E S PT) (R : layout.Record F E S PT) (p : f.P) (v : f.α) :
    layout.Record F E S PT :=
  { R with
    «at» := core.num.Usize.saturating_add R.at 1#usize
    base := R.used
    seen := f.set R.seen v
    parts := f.put R.parts p }

omit h in
theorem moved_at (f : Field E S PT) (R : layout.Record F E S PT) (p : f.P) (v : f.α)
    (hb : R.at.val < Usize.max) : (moved f R p v).at.val = R.at.val + 1 := by
  have := usize_sat_add_val R.at 1#usize
  scalar_tac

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

/-- The last field gives its value and its rule holds: the record gives
the struct. -/
theorem Shape.settle_last (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (p : f.P) (v : f.α)
    (hn : f.parser.next (f.get R.parts) = ok (some (.Ok (.Last v)), p))
    (hr : f.rule (f.set R.seen v) = none) (hl : i + 1 = fs.length) :
    layout.Record.settle W.FieldsInst R false =
      ok (.Ok (), { moved f R p v with out := some (.Ok (.Last (value (f.set R.seen v)))) }) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  have hmax := h.len_le
  have hs : W.FieldsInst.settle_field R false = ok (.Ok true, moved f R p v) := by
    rw [h.settle i f ho.get R false ho.at_eq]
    exact settleAt_value f (h.fields i f ho.get) R p v hn hr
  have hm := moved_at f R p v (by omega)
  apply settle_given _ R (moved f R p v) false d _ hd (by omega)
  · rw [loop_moved _ d R _ false true (by omega) hs, loop_done _ d _ false true _ (by omega)]
  · omega
  · exact h.value _

/-- A field before the last gives its value and its rule holds: the record
moves to the next field, which waits for a byte. -/
theorem Shape.settle_next (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (p : f.P) (v : f.α)
    (hn : f.parser.next (f.get R.parts) = ok (some (.Ok (.Last v)), p))
    (hr : f.rule (f.set R.seen v) = none) (g : Field E S PT) (hg : fs[i + 1]? = some g) :
    layout.Record.settle W.FieldsInst R false = ok (.Ok (), moved f R p v) ∧
      Open fs (moved f R p v) (i + 1) g [] := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get hg
  have ha := ho.at_eq
  have hmax := h.len_le
  have hs : W.FieldsInst.settle_field R false = ok (.Ok true, moved f R p v) := by
    rw [h.settle i f ho.get R false ho.at_eq]
    exact settleAt_value f (h.fields i f ho.get) R p v hn hr
  have hm := moved_at f R p v (by omega)
  have hlaws := h.fields (i + 1) g hg
  have hstart : g.get (moved f R p v).parts = g.start :=
    h.fresh_put R i f pre ho p (i + 1) g hg (by omega)
  have hopen : Open fs (moved f R p v) (i + 1) g [] :=
    ⟨hg, hm.trans (by rw [ha]), ho.out,
      fun j g' hg' hij => h.fresh_put R i f pre ho p j g' hg' (by omega),
      by rw [hstart]; simp [Parser.feed, CodecInputProofs.feed]⟩
  have hs2 : W.FieldsInst.settle_field (moved f R p v) false = ok (.Ok false, moved f R p v) := by
    rw [h.settle (i + 1) g hg _ false (by rw [hm, ha])]
    apply settleAt_waits g hlaws
    rw [hstart]
    exact (Field.Laws.at_start g hlaws).2.1
  refine ⟨?_, hopen⟩
  apply settle_open _ R (moved f R p v) false d hd (by omega)
  · rw [loop_moved _ d R _ false true (by omega) hs,
      loop_moved _ d _ _ false false (by omega) hs2, loop_stop]
  · omega

/-- A field gives its value and its rule fails: the record refuses. -/
theorem Shape.settle_rule (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (p : f.P) (v : f.α) (e : E)
    (hn : f.parser.next (f.get R.parts) = ok (some (.Ok (.Last v)), p))
    (hr : f.rule (f.set R.seen v) = some e) :
    layout.Record.settle W.FieldsInst R false =
      ok (.Err e, { R with seen := f.set R.seen v, parts := f.put R.parts p }) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  have hs : W.FieldsInst.settle_field R false =
      ok (.Err e, { R with seen := f.set R.seen v, parts := f.put R.parts p }) := by
    rw [h.settle i f ho.get R false ho.at_eq]
    exact settleAt_rule f (h.fields i f ho.get) R p v e hn hr
  exact settle_refused _ R _ false d e hd (by omega) (loop_refused _ d R _ false e (by omega) hs)

/-- A field's part refuses: the record refuses with the refusal converted. -/
theorem Shape.settle_err (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (p : f.P) (x : f.LE)
    (hn : f.parser.next (f.get R.parts) = ok (some (.Err x), p)) :
    layout.Record.settle W.FieldsInst R false =
      ok (.Err (f.into x), { R with parts := f.put R.parts p }) := by
  obtain ⟨d, hd, hdv⟩ := h.done
  have hi := lt_of_get ho.get
  have ha := ho.at_eq
  have hs : W.FieldsInst.settle_field R false =
      ok (.Err (f.into x), { R with parts := f.put R.parts p }) := by
    rw [h.settle i f ho.get R false ho.at_eq]
    exact settleAt_err f (h.fields i f ho.get) R p x hn
  exact settle_refused _ R _ false d _ hd (by omega) (loop_refused _ d R _ false _ (by omega) hs)

/-! ### The part of the field being read -/

omit h in
theorem Open.reach {R : layout.Record F E S PT} {i : Nat} {f : Field E S PT} {pre : Bytes}
    (ho : Open fs R i f pre) : f.parser.Reach f.start (f.get R.parts) := by
  have := f.parser.feed_reach (s := f.start) Parser.Reach.start pre
  rw [ho.part] at this
  exact this

/-- The part being read, when not full, has nothing to give. -/
theorem Shape.waits_next (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) :
    f.parser.next (f.get R.parts) = ok (none, f.get R.parts) := by
  have hf := h.fields i f ho.get
  have hm := hf.reads.meets pre
  have hp := ho.part
  cases hv : f.reads pre with
  | short e =>
    rw [hv] at hm
    obtain ⟨s1, hfeed, _, hnext, _⟩ := hm
    rw [hp] at hfeed
    cases hfeed
    exact hnext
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

/-! ### The states a record reaches -/

omit h in
/-- What a record reaches: reading a field whose part waits for a byte, or
done, holding a value or a refusal. -/
def Inv (fs : List (Field E S PT)) (R : layout.Record F E S PT) : Prop :=
  (∃ i f pre, Open fs R i f pre ∧ f.parser.full (f.get R.parts) = false) ∨
    (R.at.val = fs.length ∧ ∀ v, R.out ≠ some (.Ok (.More v)))

omit h in
/-- What settling leaves of `R0`: the record settled, or, on a refusal, the
record done with the refusal to give. -/
def Settles (FI : layout.Fields F E S PT) (d : Usize) (R0 R' : layout.Record F E S PT) : Prop :=
  layout.Record.settle FI R0 false = ok (.Ok (), R') ∨
    ∃ e R1, layout.Record.settle FI R0 false = ok (.Err e, R1) ∧
      R' = { R1 with «at» := d, out := some (.Err e) }

/-- Settling a record that reads a field leaves a state it reaches. -/
theorem Shape.settle_inv (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (d : Usize) (hd : W.FieldsInst.DONE = ok d) :
    ∃ R', Settles W.FieldsInst d R R' ∧ Inv fs R' := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get ho.get
  have hmax := h.len_le
  cases hw : f.parser.full (f.get R.parts) with
  | false =>
    exact ⟨R, Or.inl (h.settle_waits R i f pre ho (h.waits_next R i f pre ho hw)),
      Or.inl ⟨i, f, pre, ho, hw⟩⟩
  | true =>
    rcases h.full_next R i f pre ho hw with ⟨v, p, hn⟩ | ⟨x, p, hn⟩
    · cases hr : f.rule (f.set R.seen v) with
      | some e =>
        refine ⟨_, Or.inr ⟨e, _, h.settle_rule R i f pre ho p v e hn hr, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
        · simp only; omega
        · intro w; simp
      | none =>
        by_cases hl : i + 1 = fs.length
        · refine ⟨_, Or.inl (h.settle_last R i f pre ho p v hn hr hl), Or.inr ⟨?_, ?_⟩⟩
          · have := moved_at f R p v (by have := ho.at_eq; omega)
            simp only at this ⊢
            rw [this, ho.at_eq, hl]
          · intro w; simp
        · have hg : ∃ g, fs[i + 1]? = some g := by
            have : i + 1 < fs.length := by omega
            exact ⟨fs[i + 1], List.getElem?_eq_getElem this⟩
          obtain ⟨g, hg⟩ := hg
          obtain ⟨hs, hopen⟩ := h.settle_next R i f pre ho p v hn hr g hg
          refine ⟨_, Or.inl hs, Or.inl ⟨i + 1, g, [], hopen, ?_⟩⟩
          have hstart : g.get (moved f R p v).parts = g.start := by
            have := hopen.part
            simp [Parser.feed, CodecInputProofs.feed] at this
            exact this.symm
          rw [hstart]
          exact (Field.Laws.at_start g (h.fields (i + 1) g hg)).1
    · refine ⟨_, Or.inr ⟨_, _, h.settle_err R i f pre ho p x hn, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
      · simp only; omega
      · intro w; simp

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
theorem usize_add_one_none (n : Usize) (hn : n.val = Usize.max) :
    Usize.checked_add n 1#usize = none := by
  have hs := Usize.checked_add_bv_spec n 1#usize
  cases he : Usize.checked_add n 1#usize with
  | none => rfl
  | some m => rw [he] at hs; scalar_tac

/-- One byte into a record whose field waits, with room left in its count:
the field's part takes it, and the record settles. -/
theorem Shape.byte_step (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) (b : U8)
    (d : Usize) (hd : W.FieldsInst.DONE = ok d) (hu : R.used.val < Usize.max) :
    ∃ m : Usize, m.val = R.used.val + 1 ∧ ∀ R2,
      Settles W.FieldsInst d
        { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m } R2 →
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
  have hsub : core.num.Usize.saturating_sub R.left 0#usize = R.left := by
    have := usize_sat_sub_val R.left 0#usize
    scalar_tac
  have hfed : layout.Record.fed W.FieldsInst
      { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b) } 0#usize =
      layout.Record.settle W.FieldsInst
        { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m } false := by
    simp [layout.Record.fed, lift, hm, hsub]
  have hadv : layout.Record.advance_byte W.FieldsInst R b =
      layout.Record.settle W.FieldsInst
        { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m } false := by
    rw [layout.Record.advance_byte, ← hfed]
    simp [hd, hlt, h.full_at i f ho.get R.parts R.at ha, hfull, hw,
      h.byte_at i f ho.get R.parts R.at b ha, hbyte, h.covered_false]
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
        out := some (.Err long) } := by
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
  show layout.Record.Insts.Fictionet_codecParseBytewise.byte W.FieldsInst R b = _
  rw [layout.Record.Insts.Fictionet_codecParseBytewise.byte, h.full_open R i f pre ho, hw]
  simp [layout.Record.advance_byte, layout.Record.fed, hd, hlt,
    h.full_at i f ho.get R.parts R.at ha, hfull, hw, h.byte_at i f ho.get R.parts R.at b ha,
    hbyte, h.covered_false, lift, usize_add_one_none R.used hu, h.long]

/-- A byte into the field's part keeps the record reading the field. -/
theorem Shape.open_byte (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) (b : U8) (m : Usize) :
    Open fs { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m }
      i f (pre ++ [b]) := by
  have hlaws := h.fields i f ho.get
  refine ⟨ho.get, ho.at_eq, ho.out, h.fresh_put R i f pre ho _, ?_⟩
  simp only [hlaws.get_put]
  rw [Parser.feed_append_eq _ pre [b] ho.part]
  simp [Parser.feed, CodecInputProofs.feed, hw]

theorem Shape.record_full_false (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT)
    (pre : Bytes) (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) :
    (recordParser W).full R = false := by
  apply fullMeaning_of_eq
  rw [← hw]
  exact h.full_open R i f pre ho

/-- Bytes into the field being read, all of which its part takes: the
record takes them and settles once, unless its count overflows, when it
refuses with `long` at the byte past `usize::MAX`. -/
theorem Shape.feed_field (d : Usize) (hd : W.FieldsInst.DONE = ok d) (l : Bytes) :
    ∀ (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes),
    Open fs R i f pre → f.parser.full (f.get R.parts) = false →
    ∀ p' : f.P, f.parser.feed (f.get R.parts) l = (p', []) →
    (R.used.val + l.length ≤ Usize.max → ∃ U : Usize, U.val = R.used.val + l.length ∧
      ∃ R', Settles W.FieldsInst d { R with parts := f.put R.parts p', used := U } R' ∧
        (recordParser W).feed R l = (R', [])) ∧
    (Usize.max < R.used.val + l.length → ∃ C : layout.Record F E S PT,
      C.at = d ∧ C.out = some (.Err long) ∧
        (recordParser W).feed R l = (C, l.drop (Usize.max - R.used.val + 1))) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  induction l with
  | nil =>
    intro R i f pre ho hw p' hp
    have hlaws := h.fields i f ho.get
    simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hp
    rw [← hp.1]
    refine ⟨fun _ => ⟨R.used, by simp, R, Or.inl ?_, by simp [Parser.feed, CodecInputProofs.feed]⟩,
      fun hlt => by simp at hlt; scalar_tac⟩
    simp only [hlaws.put_get]
    exact h.settle_waits R i f pre ho (h.waits_next R i f pre ho hw)
  | cons b l ih =>
    intro R i f pre ho hw p' hp
    have hlaws := h.fields i f ho.get
    have hi := lt_of_get ho.get
    have hp' : f.parser.feed (f.parser.byte (f.get R.parts) b) l = (p', []) := by
      simpa [Parser.feed, CodecInputProofs.feed, hw] using hp
    have hfull := h.record_full_false R i f pre ho hw
    have hfeedR : (recordParser W).feed R (b :: l) =
        (recordParser W).feed ((recordParser W).byte R b) l := by
      simp [Parser.feed, CodecInputProofs.feed, hfull]
    by_cases hu : R.used.val = Usize.max
    · have hb := h.byte_long R i f pre ho hw b d hd hu
      have hbm := byteMeaning_of_eq _ _ _ _ hb
      have hC : (recordParser W).full
          { R with
            parts := f.put R.parts (f.parser.byte (f.get R.parts) b)
            «at» := d
            out := some (.Err long) } = true :=
        fullMeaning_of_eq _ _ _ (full_closed _ _ d hd (by simp))
      refine ⟨fun hle => by simp at hle; omega, fun _ => ⟨{ R with
          parts := f.put R.parts (f.parser.byte (f.get R.parts) b)
          «at» := d
          out := some (.Err long) }, rfl, rfl, ?_⟩⟩
      rw [hfeedR]
      change (recordParser W).feed (byteMeaning (recordParser W).bytes R b) l = _
      rw [hbm]
      simp only [Parser.feed] at hC ⊢
      rw [CodecInputProofs.feed_full _ _ _ _ hC, hu]
      simp
    · have hu' : R.used.val < Usize.max := by scalar_tac
      obtain ⟨m, hmv, hstep⟩ := h.byte_step R i f pre ho hw b d hd hu'
      have hob := h.open_byte R i f pre ho hw b m
      by_cases hl : l = []
      · subst hl
        simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hp'
        obtain ⟨R', hs, _⟩ := h.settle_inv _ i f _ hob d hd
        have hb := byteMeaning_of_eq _ _ _ _ (hstep R' hs)
        refine ⟨fun _ => ⟨m, by simp [hmv], R', by rw [← hp'.1]; exact hs, ?_⟩,
          fun hlt => by simp at hlt; omega⟩
        rw [hfeedR]
        change (byteMeaning (recordParser W).bytes R b, []) = _
        rw [hb]
      · have hwb : f.parser.full (f.parser.byte (f.get R.parts) b) = false := by
          cases hc : f.parser.full (f.parser.byte (f.get R.parts) b) with
          | false => rfl
          | true =>
            cases l with
            | nil => exact absurd rfl hl
            | cons c l =>
              simp [Parser.feed, CodecInputProofs.feed, hc] at hp'
        have hw' : f.parser.full (f.get
            ({ R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m } :
              layout.Record F E S PT).parts) = false := by
          simpa [hlaws.get_put] using hwb
        have hset := h.settle_waits _ i f _ hob (h.waits_next _ i f _ hob hw')
        have hb := byteMeaning_of_eq _ _ _ _ (hstep _ (Or.inl hset))
        have hp'' : f.parser.feed (f.get
            ({ R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m } :
              layout.Record F E S PT).parts) l = (p', []) := by
          simpa [hlaws.get_put] using hp'
        obtain ⟨ih1, ih2⟩ := ih _ i f _ hob hw' p' hp''
        have hfeedb : (recordParser W).feed R (b :: l) = (recordParser W).feed
            { R with parts := f.put R.parts (f.parser.byte (f.get R.parts) b), used := m } l := by
          rw [hfeedR]
          change (recordParser W).feed (byteMeaning (recordParser W).bytes R b) l = _
          rw [hb]
        refine ⟨fun hle => ?_, fun hlt => ?_⟩
        · obtain ⟨U, hU, R', hs, hf⟩ := ih1 (by simp only at hle ⊢; simp at hle; omega)
          refine ⟨U, by simp only at hU; simp [hU, hmv]; omega, R', ?_, by rw [hfeedb, hf]⟩
          simpa [hlaws.put_put] using hs
        · obtain ⟨C, hCa, hCo, hf⟩ := ih2 (by simp only at hlt ⊢; simp at hlt; omega)
          refine ⟨C, hCa, hCo, ?_⟩
          rw [hfeedb, hf]
          simp only [hmv]
          have : Usize.max - R.used.val + 1 = (Usize.max - (R.used.val + 1) + 1) + 1 := by omega
          rw [this, List.drop_succ_cons]

/-! ### `next`, `run` and the start -/

theorem Shape.next_open (R : layout.Record F E S PT) (i : Nat) (f : Field E S PT) (pre : Bytes)
    (ho : Open fs R i f pre) (hw : f.parser.full (f.get R.parts) = false) :
    (recordParser W).next R = ok (none, R) := by
  have hs := h.settle_waits R i f pre ho (h.waits_next R i f pre ho hw)
  have hout := ho.out
  simp [recordParser, layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next, ho.out,
    hs, core.option.Option.take]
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
  simp [recordParser, layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next, ho,
    hs, core.option.Option.take]
  cases R; simp_all

omit h in
theorem run_part_max {P : Type} (BI : parse.Bytewise P) (p : P) (bytes : Slice U8) (used : Usize) :
    ∃ piece : Slice U8, piece.val = bytes.val.take (Usize.max - used.val) ∧
      layout.run_part BI p bytes used core.num.Usize.MAX = BI.run p piece := by
  let available := core.cmp.impls.OrdUsize.min
    (core.cmp.impls.OrdUsize.min (Slice.len bytes)
      (core.num.Usize.saturating_sub core.num.Usize.MAX used)) core.num.Usize.MAX
  have hav : available.val = min bytes.val.length (Usize.max - used.val) := by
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
  refine ⟨piece, ?_, ?_⟩
  · rw [hpv, hav]
    rcases Nat.le_total bytes.val.length (Usize.max - used.val) with hle | hle
    · rw [Nat.min_eq_left hle, List.take_of_length_le (le_refl _),
        List.take_of_length_le hle]
    · rw [Nat.min_eq_right hle]
  · simp [layout.run_part, lift, available, hget]

/-- At its start, a record reads its first field, which waits for a byte. -/
theorem Shape.start_open (R0 : layout.Record F E S PT)
    (hR0 : layout.Record.new W.FieldsInst = ok R0) :
    ∃ f, Open fs R0 0 f [] ∧ f.parser.full (f.get R0.parts) = false ∧ R0.used.val = 0 ∧
      R0.seen = seen0 := by
  obtain ⟨pt, hpt, hstart⟩ := h.parts
  have hR : R0 =
      { «at» := 0#usize
        used := 0#usize
        base := 0#usize
        left := 0#usize
        seen := seen0
        parts := pt
        out := none } := by
    simp [layout.Record.new, hpt, h.nothing] at hR0
    exact hR0.symm
  subst hR
  obtain ⟨f, hf⟩ : ∃ f, fs[0]? = some f := by
    cases fs with
    | nil => exact absurd rfl h.nonempty
    | cons f _ => exact ⟨f, rfl⟩
  refine ⟨f, ⟨hf, by simp, rfl, fun j g hg _ => hstart j g hg, ?_⟩, ?_, by simp, rfl⟩
  · rw [hstart 0 f hf]; simp [Parser.feed, CodecInputProofs.feed]
  · simp only
    rw [hstart 0 f hf]
    exact (Field.Laws.at_start f (h.fields 0 f hf)).1

/-- The record's transitions are lawful on every state it reaches. -/
theorem Shape.lawful (R0 : layout.Record F E S PT)
    (hR0 : layout.Record.new W.FieldsInst = ok R0) :
    (recordParser W).LawfulFrom R0 := by
  obtain ⟨d, hd, hdv⟩ := h.done
  -- Every state the record reaches takes a byte to a state it reaches.
  have step : ∀ R b, Inv fs R → ∃ R', (recordParser W).bytes.byte R b = ok R' ∧ Inv fs R' := by
    intro R b hR
    rcases hR with ⟨i, f, pre, ho, hw⟩ | ⟨hat, hout⟩
    · by_cases hu : R.used.val = Usize.max
      · refine ⟨_, h.byte_long R i f pre ho hw b d hd hu, Or.inr ⟨by simp [hdv], ?_⟩⟩
        intro v; simp
      · obtain ⟨m, _, hstep⟩ := h.byte_step R i f pre ho hw b d hd (by scalar_tac)
        obtain ⟨R', hs, hinv⟩ := h.settle_inv _ i f _ (h.open_byte R i f pre ho hw b m) d hd
        exact ⟨R', hstep R' hs, hinv⟩
    · refine ⟨R, ?_, Or.inr ⟨hat, hout⟩⟩
      show layout.Record.Insts.Fictionet_codecParseBytewise.byte W.FieldsInst R b = ok R
      rw [layout.Record.Insts.Fictionet_codecParseBytewise.byte,
        full_closed _ R d hd (by omega)]
      simp
  have fulls : ∀ R, Inv fs R → ∃ v, (recordParser W).bytes.full R = ok v := by
    intro R hR
    rcases hR with ⟨i, f, pre, ho, _⟩ | ⟨hat, _⟩
    · exact ⟨_, h.full_open R i f pre ho⟩
    · exact ⟨true, full_closed _ R d hd (by omega)⟩
  obtain ⟨f0, ho0, hw0, _, _⟩ := h.start_open R0 hR0
  apply Parser.lawfulFrom_of_inv _ (Inv fs) (Or.inl ⟨0, f0, [], ho0, hw0⟩)
  · intro R b hR
    obtain ⟨R', hb, hinv⟩ := step R b hR
    change Inv fs (byteMeaning (recordParser W).bytes R b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact hinv
  · intro R R' v hR hn
    exfalso
    rcases hR with ⟨i, f, pre, ho, hw⟩ | ⟨hat, hout⟩
    · rw [h.next_open R i f pre ho hw] at hn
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
  · intro R hR
    obtain ⟨v, hv⟩ := fulls R hR
    change _ = ok (fullMeaning (recordParser W).bytes R)
    rw [fullMeaning_of_eq _ _ _ hv]
    exact hv
  · intro R hR b
    obtain ⟨R', hb, _⟩ := step R b hR
    change _ = ok (byteMeaning (recordParser W).bytes R b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact hb
  · intro R hR hfull bytes
    rcases hR with ⟨i, f, pre, ho, hw⟩ | ⟨hat, _⟩
    swap
    · have := fullMeaning_of_eq (recordParser W).bytes R true
        (full_closed W.FieldsInst R d hd (by omega))
      change (recordParser W).full R = true at this
      rw [this] at hfull; cases hfull
    have hlaws := h.fields i f ho.get
    have ha := ho.at_eq
    have hi := lt_of_get ho.get
    obtain ⟨piece, hpiece, hrp⟩ := run_part_max f.L.parseBytewiseInst (f.get R.parts) bytes R.used
    obtain ⟨n, p1, hrun, hn, hfeed⟩ := hlaws.reads.lawful.run_eq _ ho.reach hw piece
    change f.L.parseBytewiseInst.run (f.get R.parts) piece = ok (n, p1) at hrun
    have hlen : n.val ≤ bytes.val.length := by
      rw [hpiece, List.length_take] at hn; omega
    have hroom : R.used.val + n.val ≤ Usize.max := by
      rw [hpiece, List.length_take] at hn; scalar_tac
    have htake : piece.val.take n.val = bytes.val.take n.val := by
      rw [hpiece, List.take_take]
      congr 1
      rw [hpiece, List.length_take] at hn
      omega
    rw [htake] at hfeed
    have hrun_at : W.FieldsInst.PartsInst.run_at R.parts R.at bytes R.used core.num.Usize.MAX =
        ok (n, f.put R.parts p1) := by
      rw [h.run_at i f ho.get R.parts R.at bytes R.used _ ha, hrp, hrun]
      simp
    have hlt : ¬ d.val ≤ R.at.val := by omega
    have hfullR : layout.Record.Insts.Fictionet_codecParseBytewise.full W.FieldsInst R = ok false := by
      rw [h.full_open R i f pre ho, hw]
    by_cases hz : n = 0#usize
    · subst hz
      have hp1 : p1 = f.get R.parts := by
        simpa [Parser.feed, CodecInputProofs.feed] using (congrArg Prod.fst hfeed).symm
      refine ⟨0#usize, R, ?_, by simp, by simp [Parser.feed, CodecInputProofs.feed]⟩
      show layout.Record.Insts.Fictionet_codecParseBytewise.run W.FieldsInst R bytes = _
      rw [layout.Record.Insts.Fictionet_codecParseBytewise.run]
      simp [hfullR, h.covered_false, hrun_at, hp1, hlaws.put_get]
    · obtain ⟨hfit, _⟩ := h.feed_field d hd (bytes.val.take n.val) R i f pre ho hw p1 hfeed
      obtain ⟨U, hU, R', hs, hf⟩ := hfit (by rw [List.length_take]; omega)
      refine ⟨n, R', ?_, hlen, hf⟩
      have hUv : core.num.Usize.saturating_add R.used n = U := by
        have := usize_sat_add_val R.used n
        rw [List.length_take, Nat.min_eq_left hlen] at hU
        apply UScalar.eq_of_val_eq
        rw [this, hU]; omega
      have hsub : core.num.Usize.saturating_sub R.left 0#usize = R.left := by
        have := usize_sat_sub_val R.left 0#usize
        scalar_tac
      show layout.Record.Insts.Fictionet_codecParseBytewise.run W.FieldsInst R bytes = _
      rw [layout.Record.Insts.Fictionet_codecParseBytewise.run]
      simp only [hfullR, h.covered_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
      simp [hrun_at, hz, layout.Record.ran, lift, hUv, hsub]
      rcases hs with hs | ⟨e, R1, hs, rfl⟩
      · simp [hs]
      · simp [hs, hd]

/-! ### Ending the input -/

omit h in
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

/-- Ending the input inside field `i`, whose part ends with `e`: the loop
of `end` settles the field, then the fields after it on no bytes. -/
theorem Shape.loop_end (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (R : layout.Record F E S PT) (f : Field E S PT) (e : Ending f.α f.LE)
    (hg : fs[i]? = some f) (ha : R.at.val = i) (hout : R.out = none)
    (hfresh : ∀ (j : Nat) (g : Field E S PT), fs[j]? = some g → i < j → g.get R.parts = g.start)
    (he : f.parser.Ends (f.get R.parts) e)
    (hun : ((R.used = 0#usize) && (R.at = 0#usize)) = true → f.get R.parts = f.start ∧ i = 0) :
    LoopEnds W fs value d R (endWith f cut (endRest value cut (fs.drop (i + 1))) R.seen
      ((R.used = 0#usize) && (R.at = 0#usize)) e) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get hg
  have hmax := h.len_le
  have hlaws := h.fields i f hg
  have hset := h.settle i f hg R true ha
  cases e with
  | refuse x =>
    simp only [endWith, LoopEnds]
    obtain ⟨p1, hs⟩ := he
    refine ⟨{ R with parts := f.put R.parts p1 }, loop_refused _ d R _ true _ (by omega) ?_⟩
    rw [hset]
    simp [settleAt, field_stop_err f hlaws _ p1 x _ _ hs]
  | refuseAfter x =>
    simp only [endWith, LoopEnds]
    obtain ⟨p1, p2, hs, hn⟩ := he
    refine ⟨{ R with parts := f.put R.parts p2 }, loop_refused _ d R _ true _ (by omega) ?_⟩
    rw [hset]
    simp [settleAt, field_stop_next_err f hlaws _ p1 p2 x _ _ hs hn]
  | nothing =>
    obtain ⟨p1, p2, hs, hn⟩ := he
    by_cases hu : ((R.used = 0#usize) && (R.at = 0#usize)) = true
    · obtain ⟨hstart, hi0⟩ := hun hu
      subst hi0
      simp only [endWith, hu, ↓reduceIte, LoopEnds]
      have hfield := field_stop_none f hlaws _ p1 p2 true R.base hs hn
      simp only [↓reduceIte] at hfield
      let R1 : layout.Record F E S PT := { R with parts := f.put R.parts p2 }
      have hs1 : W.FieldsInst.settle_field R true = ok (.Ok false, R1) := by
        rw [hset]
        simp [settleAt, hu, hfield, R1]
      refine ⟨R1, by rw [loop_moved _ d R R1 true false (by omega) hs1, loop_stop], ?_,
        by simp [R1, hout], ?_⟩
      · show R.at.val ≠ fs.length
        have hlen : 0 < fs.length := by
          cases fs with
          | nil => exact absurd rfl h.nonempty
          | cons _ _ => simp
        omega
      · rw [hstart] at hs
        obtain ⟨p3, hn3⟩ := h.first_nothing f hg p1 p2 hs hn
        have hs2 : W.FieldsInst.settle_field R1 false = ok (.Ok false, { R1 with parts := f.put R1.parts p3 }) := by
          rw [h.settle 0 f hg R1 false ha]
          have : f.get R1.parts = p2 := hlaws.get_put _ _
          simp [settleAt, this, field_next_none f _ _ _ _ hn3]
        have hset2 : layout.Record.settle W.FieldsInst R1 false =
            ok (.Ok (), { R1 with parts := f.put R1.parts p3 }) := by
          apply settle_open _ R1 _ false d hd (by simp only [R1]; omega)
          · rw [loop_moved _ d R1 _ false false (by simp only [R1]; omega) hs2, loop_stop]
          · show R.at.val ≠ d.val
            have hlen : 0 < fs.length := by
              cases fs with
              | nil => exact absurd rfl h.nonempty
              | cons _ _ => simp
            omega
        refine ⟨{ R1 with parts := f.put R1.parts p3 }, ?_⟩
        have hR1out : R1.out = none := hout
        simp [recordParser, layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next,
          hR1out, hset2, core.option.Option.take]
    · have hu' : ((R.used = 0#usize) && (R.at = 0#usize)) = false := by simpa using hu
      simp only [endWith, hu', Bool.false_eq_true, ↓reduceIte, LoopEnds]
      have hfield := field_stop_none f hlaws _ p1 p2 false R.base hs hn
      simp only [Bool.false_eq_true, ↓reduceIte] at hfield
      refine ⟨{ R with parts := f.put R.parts p2 }, loop_refused _ d R _ true _ (by omega) ?_⟩
      rw [hset]
      simp [settleAt, hu', hfield]
  | value v =>
    obtain ⟨p1, p2, hs, hn⟩ := he
    have hfield := field_stop_last f hlaws _ p1 p2 v
      ((R.used = 0#usize) && (R.at = 0#usize)) R.base hs hn
    cases hr : f.rule (f.set R.seen v) with
    | some r =>
      simp only [endWith, hr, LoopEnds]
      refine ⟨{ R with seen := f.set R.seen v, parts := f.put R.parts p2 },
        loop_refused _ d R _ true _ (by omega) ?_⟩
      rw [hset]
      simp [settleAt, hfield, hr]
    | none =>
      simp only [endWith, hr]
      have hs1 : W.FieldsInst.settle_field R true = ok (.Ok true, moved f R p2 v) := by
        rw [hset]
        simp [settleAt, hfield, hr]
      have hm := moved_at f R p2 v (by omega)
      rw [ha] at hm
      by_cases hl : i + 1 = fs.length
      · have hdrop : fs.drop (i + 1) = [] := by rw [hl]; simp
        simp only [hdrop, endRest, LoopEnds]
        refine ⟨moved f R p2 v, ?_, by omega, rfl⟩
        rw [loop_moved _ d R _ true true (by omega) hs1, loop_done _ d _ true true _ (by omega)]
      · obtain ⟨g, hg1⟩ : ∃ g, fs[i + 1]? = some g :=
          ⟨fs[i + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
        have hdrop : fs.drop (i + 1) = g :: fs.drop (i + 2) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          rw [List.getElem?_eq_some_iff] at hg1
          obtain ⟨_, hg1⟩ := hg1
          rw [hg1]
        have hglaws := h.fields (i + 1) g hg1
        obtain ⟨_, _, e', he', hends⟩ := Field.Laws.at_start g hglaws
        have hstart : g.get (moved f R p2 v).parts = g.start :=
          (by rw [h.later i f (i + 1) g hg hg1 (by omega)]; exact hfresh (i + 1) g hg1 (by omega))
        have hrec := Shape.loop_end d hd (i + 1) (moved f R p2 v) g e' hg1 hm hout
          (fun j g' hg' hij => by
            rw [h.later i f j g' hg hg' (by omega)]; exact hfresh j g' hg' (by omega))
          (by rw [hstart]; exact hends)
          (fun hu => by
            exfalso
            have : (moved f R p2 v).at ≠ 0#usize := by
              intro h0; rw [h0] at hm; simp at hm
            simp [this] at hu)
        have hu : (((moved f R p2 v).used = 0#usize) && ((moved f R p2 v).at = 0#usize)) = false := by
          have : (moved f R p2 v).at ≠ 0#usize := by
            intro h0; rw [h0] at hm; simp at hm
          simp [this]
        rw [hu, show i + 1 + 1 = i + 2 by omega] at hrec
        rw [hdrop]
        simp only [endRest, he']
        revert hrec
        cases endWith g cut (endRest value cut (fs.drop (i + 2))) (f.set R.seen v) false e' with
        | refuse x =>
          rintro ⟨R1, hR1⟩
          exact ⟨R1, by rw [loop_moved _ d R _ true true (by omega) hs1]; exact hR1⟩
        | value w =>
          rintro ⟨R1, hR1, hR1a, hR1v⟩
          exact ⟨R1, by rw [loop_moved _ d R _ true true (by omega) hs1]; exact hR1, hR1a, hR1v⟩
        | refuseAfter x => exact fun hf => hf.elim
        | nothing =>
          rintro ⟨R1, hR1, hR1a, hR1o, hR1n⟩
          exact ⟨R1, by rw [loop_moved _ d R _ true true (by omega) hs1]; exact hR1, hR1a, hR1o,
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

end Machine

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

theorem readFields_not_more (value : S → F) (cut : E) (fs : List (Field E S PT)) (seen : S)
    (first : Bool) (l : Bytes) (v : F) (k : Nat) (rest : Verdict F E) :
    readFields value cut fs seen first l ≠ .more v k rest := by
  induction fs generalizing seen first l v k rest with
  | nil => simp [readFields]
  | cons f fs ih =>
    simp only [readFields]
    cases hv : f.reads l with
    | last w n =>
      simp only
      cases f.rule (f.set seen w) with
      | some e => simp
      | none =>
        simp only
        intro he
        cases hr : readFields value cut fs (f.set seen w) false (l.drop n) with
        | more v' k' rest' => exact ih _ _ _ _ _ _ hr
        | last _ _ => rw [hr] at he; simp [after] at he
        | refuse _ _ => rw [hr] at he; simp [after] at he
        | short _ => rw [hr] at he; simp [after] at he
    | refuse _ _ => simp
    | short _ => simp
    | more _ _ _ => simp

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

/-! ## What the record reads -/

section Meaning

variable {W : layout.Writes F Wi E S PT V} {fs : List (Field E S PT)} {value : S → F}
  {cut long : E} {seen0 : S} (h : Shape W fs value cut long seen0)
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
    (hCo : C.out = some (.Err long)) :
    (recordParser W).MeetsAt R l (.refuse long k) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hfull : (recordParser W).full C = true :=
    fullMeaning_of_eq (recordParser W).bytes C true (full_closed W.FieldsInst C _ hd (by rw [hCa]))
  refine ⟨by omega, C, { C with out := none }, ?_, hfull, next_given W.FieldsInst C _ hCo⟩
  conv_lhs => rw [← List.take_append_drop n l]
  rw [feed_full_append _ R C _ _ _ hf hfull,
    ← List.drop_append_of_le_length (by simp; omega), List.take_append_drop]

/-- From field `i`, at its start, the record reads the fields from `i` on,
counting its bytes from `R.used`. -/
theorem Shape.meets (d : Usize) (hd : W.FieldsInst.DONE = ok d) (i : Nat)
    (R : layout.Record F E S PT) (f : Field E S PT) (ho : Open fs R i f [])
    (hu0 : i = 0 → R.used.val = 0) (l : Bytes) :
    (recordParser W).MeetsAt R l (capped (Usize.max - R.used.val) long l
      (readFields value cut (fs.drop i) R.seen (decide (i = 0)) l)) := by
  obtain ⟨d', hd', hdv⟩ := h.done
  rw [hd, Result.ok.injEq] at hd'
  subst hd'
  have hi := lt_of_get ho.get
  have hmax := h.len_le
  have hlaws := h.fields i f ho.get
  have hum : R.used.val ≤ Usize.max := by scalar_tac
  have hstartR : f.get R.parts = f.start := by
    have := ho.part
    simp [Parser.feed, CodecInputProofs.feed] at this
    exact this.symm
  have hw : f.parser.full (f.get R.parts) = false := by
    rw [hstartR]; exact (Field.Laws.at_start f hlaws).1
  have hdrop : fs.drop i = f :: fs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi]
    obtain ⟨_, hf⟩ := List.getElem?_eq_some_iff.mp ho.get
    rw [hf]
  have hnm := readFields_not_more value cut (fs.drop (i + 1))
  rw [hdrop]
  simp only [readFields]
  have hm := hlaws.reads.meets l
  cases hv : f.reads l with
  | more w n rest => exact absurd hv (hlaws.single l w n rest)
  | short e =>
    rw [hv] at hm
    obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := hm
    have hp : f.parser.feed (f.get R.parts) l = (s1, []) := by rw [hstartR]; exact hfeed
    obtain ⟨hfit, hover⟩ := h.feed_field d hd l R i f [] ho hw s1 hp
    simp only [capped]
    split
    · rename_i hle
      obtain ⟨U, hU, R', hs, hf⟩ := hfit (by omega)
      have ho0 : Open fs { R with parts := f.put R.parts s1, used := U } i f l :=
        ⟨ho.get, ho.at_eq, ho.out, h.fresh_put R i f [] ho s1, by simp [hlaws.get_put, hfeed]⟩
      have hw0 : f.parser.full (f.get
          ({ R with parts := f.put R.parts s1, used := U } : layout.Record F E S PT).parts) = false := by
        simp [hlaws.get_put, hfull]
      have hset := h.settle_waits _ i f l ho0 (h.waits_next _ i f l ho0 hw0)
      have hR' : R' = { R with parts := f.put R.parts s1, used := U } := by
        rcases hs with hs | ⟨e', R1, hs, _⟩
        · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs
          exact hs.2.symm
        · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs
          cases hs.1
      subst hR'
      refine ⟨_, hf, h.record_full_false _ i f l ho0 hw0, h.next_open _ i f l ho0 hw0, ?_⟩
      have hb : ((U = 0#usize) && (R.at = 0#usize)) = (decide (i = 0) && l.isEmpty) := by
        by_cases hi0 : i = 0
        · have hu := hu0 hi0
          have hat : R.at = 0#usize := by have := ho.at_eq; scalar_tac
          cases l with
          | nil =>
            have : U = 0#usize := by simp at hU; scalar_tac
            simp [this, hat, hi0]
          | cons c l =>
            have : U ≠ 0#usize := by intro h0; rw [h0] at hU; simp at hU
            simp [this, hi0]
        · have hat : R.at ≠ 0#usize := by intro h0; have := ho.at_eq; rw [h0] at this; simp at this; omega
          simp [hat, hi0]
      have hL := h.loop_end d hd i { R with parts := f.put R.parts s1, used := U } f e ho.get
        ho.at_eq ho.out (h.fresh_put R i f [] ho s1)
        (by simp only [hlaws.get_put]; exact hends)
        (fun hu => by
          simp only at hu
          rw [hb] at hu
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hu
          obtain ⟨hi0, hl0⟩ := hu
          subst hl0
          simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hfeed
          simp only [hlaws.get_put]
          exact ⟨hfeed.1.symm, hi0⟩)
      simp only at hL
      rw [hb] at hL
      exact h.ends_of_loop d hd _ (by simp only; have := ho.at_eq; omega) _ hL
    · rename_i hgt
      obtain ⟨C, hCa, hCo, hf⟩ := hover (by omega)
      have hfull : (recordParser W).full C = true :=
        fullMeaning_of_eq (recordParser W).bytes C true (full_closed W.FieldsInst C _ hd (by rw [hCa]))
      exact ⟨by omega, C, { C with out := none }, hf, hfull, next_given W.FieldsInst C _ hCo⟩
  | refuse x n =>
    rw [hv] at hm
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := hm
    have htk : f.parser.feed (f.get R.parts) (l.take n) = (s1, []) := by
      rw [hstartR]; exact feed_take _ _ _ _ _ hn hfeed
    obtain ⟨hfit, hover⟩ := h.feed_field d hd (l.take n) R i f [] ho hw s1 htk
    have hlen : (l.take n).length = n := by simp; omega
    simp only [capped]
    split
    · rename_i hroom
      obtain ⟨U, hU, R', hs, hf⟩ := hfit (by omega)
      have ho0 : Open fs { R with parts := f.put R.parts s1, used := U } i f (l.take n) :=
        ⟨ho.get, ho.at_eq, ho.out, h.fresh_put R i f [] ho s1, by
          simp only [hlaws.get_put]; rw [← hstartR]; exact htk⟩
      have hn0 : f.parser.next (f.get
          ({ R with parts := f.put R.parts s1, used := U } : layout.Record F E S PT).parts) =
          ok (some (.Err x), s2) := by simp [hlaws.get_put, hnext]
      have hset := h.settle_err _ i f _ ho0 s2 x hn0
      obtain ⟨R1, hR'⟩ : ∃ R1 : layout.Record F E S PT, R' = { R1 with «at» := d, out := some (.Err (f.into x)) } := by
        rcases hs with hs | ⟨e', R1, hs, hR'⟩
        · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs; cases hs.1
        · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs
          obtain ⟨he, _⟩ := hs
          cases he
          exact ⟨R1, hR'⟩
      obtain ⟨hfl, hfullC, hnextC⟩ := h.meets_done d hd R R' l n hf
        (by rw [hR']; simp only; omega) _ (by rw [hR'])
      exact ⟨hn, R', _, hfl, hfullC, hnextC⟩
    · rename_i hroom
      obtain ⟨C, hCa, hCo, hf⟩ := hover (by omega)
      exact h.meets_long d hd R C l n _ hn (by omega) hf hCa hCo
  | last v n =>
    rw [hv] at hm
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := hm
    have htk : f.parser.feed (f.get R.parts) (l.take n) = (s1, []) := by
      rw [hstartR]; exact feed_take _ _ _ _ _ hn hfeed
    obtain ⟨hfit, hover⟩ := h.feed_field d hd (l.take n) R i f [] ho hw s1 htk
    have hlen : (l.take n).length = n := by simp; omega
    by_cases hroom : n ≤ Usize.max - R.used.val
    · obtain ⟨U, hU, R', hs, hf⟩ := hfit (by omega)
      have ho0 : Open fs { R with parts := f.put R.parts s1, used := U } i f (l.take n) :=
        ⟨ho.get, ho.at_eq, ho.out, h.fresh_put R i f [] ho s1, by
          simp only [hlaws.get_put]; rw [← hstartR]; exact htk⟩
      have hn0 : f.parser.next (f.get
          ({ R with parts := f.put R.parts s1, used := U } : layout.Record F E S PT).parts) =
          ok (some (.Ok (.Last v)), s2) := by simp [hlaws.get_put, hnext]
      cases hr : f.rule (f.set R.seen v) with
      | some e =>
        simp only [hr, capped, hroom, ↓reduceIte]
        have hset := h.settle_rule _ i f _ ho0 s2 v e hn0 hr
        obtain ⟨R1, hR'⟩ : ∃ R1 : layout.Record F E S PT, R' = { R1 with «at» := d, out := some (.Err e) } := by
          rcases hs with hs | ⟨e', R1, hs, hR'⟩
          · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs; cases hs.1
          · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs
            obtain ⟨he, _⟩ := hs
            cases he
            exact ⟨R1, hR'⟩
        obtain ⟨hfl, hfullC, hnextC⟩ := h.meets_done d hd R R' l n hf
          (by rw [hR']; simp only; omega) _ (by rw [hR'])
        exact ⟨hn, R', _, hfl, hfullC, hnextC⟩
      | none =>
        simp only [hr]
        rw [capped_after _ _ _ _ _ hroom hn (hnm _ _ _)]
        by_cases hl : i + 1 = fs.length
        · have hset := h.settle_last _ i f _ ho0 s2 v hn0 hr hl
          have hR' : R' = { moved f { R with parts := f.put R.parts s1, used := U } s2 v with
              out := some (.Ok (.Last (value (f.set R.seen v)))) } := by
            rcases hs with hs | ⟨e', R1, hs, _⟩
            · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs; exact hs.2.symm
            · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs; cases hs.1
          have hm := moved_at f { R with parts := f.put R.parts s1, used := U } s2 v
            (by simp only; have := ho.at_eq; omega)
          have hdrop : fs.drop (i + 1) = [] := by rw [hl]; simp
          rw [hdrop]
          simp only [readFields, capped, Nat.zero_le, ↓reduceIte, after, Nat.add_zero]
          obtain ⟨hfl, hfullC, hnextC⟩ := h.meets_done d hd R R' l n hf
            (by rw [hR']; simp only at hm ⊢; rw [hm, ho.at_eq, hl]) _ (by rw [hR'])
          exact ⟨hn, R', _, hfl, hfullC, hnextC⟩
        · obtain ⟨g, hg1⟩ : ∃ g, fs[i + 1]? = some g :=
            ⟨fs[i + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨hset, hopen⟩ := h.settle_next _ i f _ ho0 s2 v hn0 hr g hg1
          have hR' : R' = moved f { R with parts := f.put R.parts s1, used := U } s2 v := by
            rcases hs with hs | ⟨e', R1, hs, _⟩
            · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs; exact hs.2.symm
            · rw [hset, Result.ok.injEq, Prod.mk.injEq] at hs; cases hs.1
          subst hR'
          have hrec := Shape.meets d hd (i + 1) _ g hopen (fun h0 => by omega) (l.drop n)
          simp only [show decide (i + 1 = 0) = false by simp] at hrec
          have hUv : U.val = R.used.val + n := by rw [hU, hlen]
          simp only [hUv, show Usize.max - (R.used.val + n) = Usize.max - R.used.val - n by omega]
            at hrec
          exact meets_after _ R _ l n hn hf _
            (capped_not_more _ _ _ _ (hnm _ _ _)) hrec
    · obtain ⟨C, hCa, hCo, hf⟩ := hover (by omega)
      have hlong := h.meets_long d hd R C l n _ hn (by omega) hf hCa hCo
      cases hr : f.rule (f.set R.seen v) with
      | some e =>
        simp only [hr, capped, hroom, ↓reduceIte]
        exact hlong
      | none =>
        simp only [hr]
        rw [capped_over _ _ _ _ _ (by omega) hn (hnm _ _ _)]
        exact hlong
termination_by fs.length - i

end Meaning

/-! ## The record theorem -/

/-- `Record<F>`, from its start, reads its fields one after another: on
every input it does what `recordReads` says, from the struct's field list,
and its transitions are lawful on every state it reaches. The struct's
facts are `Shape`, which a struct's proof discharges from the code
`layout!` writes for it. -/
theorem record_reads (W : layout.Writes F Wi E S PT V) (fs : List (Field E S PT))
    (value : S → F) (cut long : E) (seen0 : S) (h : Shape W fs value cut long seen0)
    (R0 : layout.Record F E S PT) (hR0 : layout.Record.new W.FieldsInst = ok R0) :
    (recordParser W).ReadsFrom R0 (recordReads value cut long fs seen0) := by
  obtain ⟨d, hd, _⟩ := h.done
  refine ⟨h.lawful R0 hR0, fun l => ?_⟩
  obtain ⟨f, ho, _, hu, hs⟩ := h.start_open R0 hR0
  have := h.meets d hd 0 R0 f ho (fun _ => hu) l
  simpa [recordReads, hu, hs] using this

#print axioms record_reads

/-! ## A struct's parts, place by place

`layout!` writes a struct's parts as nested pairs, `(A, (B, ()))`. These
give `full_at`, `byte_at` and `run_at` at place zero and one place further
in, so a struct's `Shape` follows by rewriting once per place. -/

section Places

variable {A B O Er : Type} (PP : parse.Parse A O Er) (BP : parse.Bytewise A)
  (PI : layout.Parts B)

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
/-- `layout!` rules match on literal patterns, `v#uscalar`. -/
theorem uscalar_mk_val {ty : UScalarTy} (b : BitVec ty.numBits) : (UScalar.mk b : UScalar ty).val = b.toNat :=
  rfl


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
