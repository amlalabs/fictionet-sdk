import FictionetProtoTcp
import CodecMeaning.TakeBytes

/-! # The TCP header parser's and option list's runs

`HeaderParser::run` takes the fixed header's first nineteen bytes at once
when they are all there and `byte` would take every one of them
(`fixed_run`). `Options::run` takes one whole option, or one zero byte of
padding after End of Option List, at once (`whole_option`). `run_takes` and
`options_run_takes`: each takes a prefix of what it is given and leaves the
state the translated `byte` leaves taking that prefix one byte at a time
(`RunTakes`), over the whole translation of `protocols/tcp/src/tcp.rs`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp fictionet_codec CodecMeaning

namespace TcpHeaderRun

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The parser's `Bytewise` instance. -/
noncomputable abbrev bytes := tcp.HeaderParser.Insts.Fictionet_codecParseBytewise

/-- When the parser is full: it has finished or holds an output. -/
def full (s : tcp.HeaderParser) : Bool := s.done || s.out.isSome

theorem full_spec (s : tcp.HeaderParser) :
    tcp.HeaderParser.Insts.Fictionet_codecParseBytewise.full s = ok (full s) := by
  unfold tcp.HeaderParser.Insts.Fictionet_codecParseBytewise.full full
  cases s.done <;> simp [core.option.Option.is_some]

/-- The option list's `Bytewise` instance. -/
noncomputable abbrev obytes := tcp.Options.Insts.Fictionet_codecParseBytewise

/-- When the option list is full: it has finished or holds an output. -/
def ofull (s : tcp.Options) : Bool := s.done || s.out.isSome

theorem ofull_spec (s : tcp.Options) :
    tcp.Options.Insts.Fictionet_codecParseBytewise.full s = ok (ofull s) := by
  unfold tcp.Options.Insts.Fictionet_codecParseBytewise.full ofull
  cases s.done <;> simp [core.option.Option.is_some]

/-! ## The operations both paths take, as values -/

theorem shl8_u16 (x : U16) : x <<< 8#i32 = ok ⟨x.bv.shiftLeft 8⟩ := by
  show UScalar.shiftLeft_IScalar x 8#i32 = _
  rfl

theorem shl8_u32 (x : U32) : x <<< 8#i32 = ok ⟨x.bv.shiftLeft 8⟩ := by
  show UScalar.shiftLeft_IScalar x 8#i32 = _
  rfl

theorem shr4_u8 (x : U8) : x >>> 4#i32 = ok ⟨x.bv.ushiftRight 4⟩ := by
  show UScalar.shiftRight_IScalar x 4#i32 = _
  rfl

theorem residual_same (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  have spec := core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    T (core.convert.FromSame E) e e rfl
  revert spec
  cases core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
    (core.convert.FromSame E) (.Err e) <;> simp

@[simp] theorem uscalar_mk_val (n : BitVec 8) : (UScalar.mk n : U8).val = n.toNat := rfl

/-- One past a position inside the fixed header. -/
theorem checked_add_one (x : Usize) (h : x.val < 60) :
    Usize.checked_add x 1#usize =
      some (UScalar.ofNatCore (x.val + 1) (by scalar_tac)) := by
  have spec := Usize.checked_add_bv_spec x 1#usize
  cases hAdd : Usize.checked_add x 1#usize with
  | none => rw [hAdd] at spec; simp at spec; scalar_tac
  | some result =>
    rw [hAdd] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

/-- A sum that fits. -/
theorem usize_checked_add (x y z : Usize) (h : z.val = x.val + y.val) :
    Usize.checked_add x y = some z := by
  have spec := Usize.checked_add_bv_spec x y
  cases hAdd : Usize.checked_add x y with
  | none => rw [hAdd] at spec; simp at spec; scalar_tac
  | some result =>
    rw [hAdd] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem u8_checked_add (x z : U8) (h : z.val = x.val + 1) :
    U8.checked_add x 1#u8 = some z := by
  have spec := U8.checked_add_bv_spec x 1#u8
  cases hAdd : U8.checked_add x 1#u8 with
  | none => rw [hAdd] at spec; simp at spec; scalar_tac
  | some result =>
    rw [hAdd] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

/-- A position one past another. -/
theorem usize_succ (x : Usize) (h : x.val < 60) : ∃ z : Usize, z.val = x.val + 1 :=
  ⟨UScalar.ofNatCore (x.val + 1) (by scalar_tac), by simp⟩

theorem usize_lt (x y : Usize) : (x < y) = (x.val < y.val) := rfl

theorem u8_lt (x y : U8) : (x < y) = (x.val < y.val) := rfl

theorem u8_le (x y : U8) : (x ≤ y) = (x.val ≤ y.val) := rfl

theorem usize_le (x y : Usize) : (x ≤ y) = (x.val ≤ y.val) := rfl

theorem usize_eq (x y : Usize) : (x = y) = (x.val = y.val) := by
  apply propext
  constructor
  · intro h; rw [h]
  · exact UScalar.eq_of_val_eq

theorem u8_eq (x y : U8) : (x = y) = (x.val = y.val) := by
  apply propext
  constructor
  · intro h; rw [h]
  · exact UScalar.eq_of_val_eq

theorem usize_ne (x y : Usize) : (x != y) = !decide (x.val = y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

theorem u8_ne (x y : U8) : (x != y) = !decide (x.val = y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

theorem get_u8 (bytes : Slice U8) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes i =
      ok bytes.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]

/-! ## The option list's steps -/

/-- The list after an option, as `finish_option` leaves it. -/
def fo (o : tcp.Options) (v : tcp.TcpOption) : tcp.Options :=
  { o with
    option := { «at» := 0#u8, length := 0#u8, value := .End, done := false, out := none },
    start := o.at,
    padding := (match v with | .End => true | _ => false),
    out := some (.Ok (.More (.Option v))) }

theorem finish_option_eq (o : tcp.Options) (v : tcp.TcpOption) :
    tcp.Options.finish_option o v = ok (fo o v) := by
  cases v <;> simp [tcp.Options.finish_option, fo,
    tcp.OptionParser.Insts.Fictionet_codecParseParseTcpOptionError.reset, tcp.TcpOption.parser]

theorem fo_option (o : tcp.Options) (p : tcp.OptionParser) (a' : Usize) (v : tcp.TcpOption) :
    fo { o with option := p, «at» := a' } v = fo { o with «at» := a' } v := rfl

/-- Bytes the option list's `advance_byte` takes one after another with no
error: no output before the last, and the last leaves none or the option. -/
inductive Chain : tcp.Options → List U8 → tcp.Options → Prop
  | last {o o' : tcp.Options} {b : U8} :
      tcp.Options.advance_byte o b = ok (.Ok (), o') →
      (o'.out = none ∨ ∃ v, o'.out = some (.Ok v)) → o'.ended = o.ended → Chain o [b] o'
  | cons {o o1 o' : tcp.Options} {b : U8} {l : List U8} :
      tcp.Options.advance_byte o b = ok (.Ok (), o1) → o1.out = none → o1.done = o.done →
      o1.ended = o.ended → Chain o1 l o' → Chain o (b :: l) o'

theorem Chain.ne_nil {o l o'} (c : Chain o l o') : l ≠ [] := by
  cases c <;> simp

theorem obyte (o : tcp.Options) (b : U8) (o1 : tcp.Options) (hd : o.done = false)
    (ho : o.out = none) (h : tcp.Options.advance_byte o b = ok (.Ok (), o1)) :
    obytes.byte o b = ok o1 := by
  simp [tcp.Options.Insts.Fictionet_codecParseBytewise.byte, ofull_spec, ofull, hd, ho, h]

/-- The option list's byte path over a chain. -/
theorem Chain.takes {o l o'} (c : Chain o l o') :
    o.done = false → o.out = none → takeBytes obytes ofull o l = ok (l.length, o') := by
  induction c with
  | @last o o' b hadv _ _ =>
    intro hd ho
    rw [takeBytes_cons _ _ _ _ _ (by simp [ofull, hd, ho]), obyte o b o' hd ho hadv]
    simp [takeBytes]
  | @cons o o1 o' b l hadv hout hdone _ _ ih =>
    intro hd ho
    rw [takeBytes_cons _ _ _ _ _ (by simp [ofull, hd, ho]), obyte o b o1 hd ho hadv, bind_ok,
      ih (by rw [hdone, hd]) hout]
    simp

/-! ## The option parser's steps -/

/-- An option parser at position `pos` of an option of length `len`. -/
def opAt (q : tcp.OptionParser) (pos len : U8) (v : tcp.TcpOption) : tcp.OptionParser :=
  { q with «at» := pos, length := len, value := v }

/-- An option parser that has read its option's last byte. -/
def opEnd (q : tcp.OptionParser) (pos len : U8) (v : tcp.TcpOption) : tcp.OptionParser :=
  { q with «at» := pos, length := len, value := v, done := true, out := some (.Ok (.Last v)) }

/-- End of Option List or No Operation, by its kind byte. -/
def shortv (k : U8) : tcp.TcpOption := if k.val = 0 then .End else .Nop

/-- The option a kind byte of two or more starts. -/
def kindv (k : U8) : tcp.TcpOption :=
  if k.val = 2 then .MaximumSegmentSize 0#u16
  else if k.val = 3 then .WindowScale 0#u8
  else if k.val = 8 then .Timestamp 0#u32 0#u32
  else .Other k { start := 2#usize, «end» := 2#usize }

/-- The option once its length byte is read. -/
def lenv (v : tcp.TcpOption) (len : U8) : tcp.TcpOption :=
  match v with
  | .Other i d => .Other i { d with «end» := core.convert.num.FromUsizeU8.from len }
  | v => v

/-- A byte appended to a 16-bit value, big-endian. -/
def sh16 (x : U16) (c : U8) : U16 :=
  (⟨x.bv.shiftLeft 8⟩ : U16) ||| core.convert.num.FromU16U8.from c

/-- A byte appended to a 32-bit value, big-endian. -/
def sh32 (x : U32) (c : U8) : U32 :=
  (⟨x.bv.shiftLeft 8⟩ : U32) ||| core.convert.num.FromU32U8.from c

/-- A body byte as the option parser takes it at position `pos`. -/
def bodyv (pos : U8) (v : tcp.TcpOption) (b : U8) : tcp.TcpOption :=
  match v with
  | .MaximumSegmentSize x => .MaximumSegmentSize (sh16 x b)
  | .WindowScale _ => .WindowScale b
  | .Timestamp x y => if pos.val < 6 then .Timestamp (sh32 x b) y else .Timestamp x (sh32 y b)
  | v => v

/-- Neither End of Option List nor No Operation. -/
def Long (v : tcp.TcpOption) : Prop :=
  match v with
  | .End => False
  | .Nop => False
  | _ => True

/-- The length byte the kind's format allows. -/
def Fits (v : tcp.TcpOption) (len : U8) : Prop :=
  match v with
  | .MaximumSegmentSize _ => len.val = 4
  | .WindowScale _ => len.val = 3
  | .Timestamp _ _ => len.val = 10
  | .Other _ _ => True
  | _ => False

theorem ck (x y : U8) (h : y.val = x.val + 1) : U8.checked_add x 1#u8 = some y :=
  u8_checked_add x y h

/-- End of Option List or No Operation: the option ends at its kind byte. -/
theorem op_short (q : tcp.OptionParser) (k : U8) (hq : q.at = 0#u8) (hk : k.val ≤ 1) :
    tcp.OptionParser.advance_byte q k = ok (.Ok (), opEnd q 1#u8 1#u8 (shortv k)) := by
  have hc : U8.checked_add 0#u8 1#u8 = some 1#u8 := ck _ _ rfl
  obtain ⟨qa, ql, qv, qd, qo⟩ := q
  simp only at hq
  subst hq
  unfold tcp.OptionParser.advance_byte tcp.OptionParser.finish_byte
  split
  · split
    all_goals first
      | (exfalso; simp_all [u8_eq]; omega)
      | simp_all [lift, hc, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          opEnd, shortv, u8_le, u8_eq]
  all_goals (exfalso; simp_all [u8_eq])

/-- A kind byte of two or more: the option starts, its length to come. -/
theorem op_kind (q : tcp.OptionParser) (k : U8) (hq : q.at = 0#u8) (hl : q.length = 0#u8)
    (hk : 2 ≤ k.val) :
    tcp.OptionParser.advance_byte q k = ok (.Ok (), opAt q 1#u8 0#u8 (kindv k)) := by
  have hc : U8.checked_add 0#u8 1#u8 = some 1#u8 := ck _ _ rfl
  have hle : ¬ k ≤ 1#u8 := by rw [u8_le]; simp; omega
  have hk1 : (k.val ≤ 1) = False := by simp; omega
  obtain ⟨qa, ql, qv, qd, qo⟩ := q
  simp only at hq hl
  subst hq hl
  unfold tcp.OptionParser.advance_byte tcp.OptionParser.finish_byte
  split
  · split
    all_goals first
      | (exfalso; simp_all [u8_eq]; omega)
      | (simp_all [lift, hc, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          opAt, kindv, u8_le, u8_eq, hk1]; done)
      | (simp_all [lift, hc, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          opAt, kindv, u8_le, u8_eq, hk1]
         split <;> (try simp_all) <;> omega)
  all_goals (exfalso; simp_all [u8_eq])

/-- A length byte the kind's format allows: the option goes on, or ends at
a length of two. -/
theorem op_len (q : tcp.OptionParser) (v : tcp.TcpOption) (len : U8) (h2 : 2 ≤ len.val)
    (h40 : len.val ≤ 40) (hv : Fits v len) :
    tcp.OptionParser.advance_byte (opAt q 1#u8 0#u8 v) len =
      ok (.Ok (), if len.val = 2 then opEnd q 2#u8 len (lenv v len)
        else opAt q 2#u8 len (lenv v len)) := by
  have hc : U8.checked_add 1#u8 1#u8 = some 2#u8 := ck _ _ rfl
  have hlt : ((len < 2#u8) || (len > 40#u8)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, u8_lt]
    simp; omega
  unfold tcp.OptionParser.advance_byte tcp.OptionParser.finish_byte
  split
  · exfalso; simp_all [opAt, u8_eq]
  · cases v <;> simp only [Fits] at hv
    all_goals
      simp [opAt, hlt, lift, hc, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, lenv, opEnd, u8_eq, hv]
    all_goals
      first
        | omega
        | (by_cases hl2 : len.val = 2 <;> simp [hl2] <;> omega)
        | skip
  · exfalso; simp_all [opAt, u8_eq]

/-- A body byte: the option's value takes it, and the option ends at its
length. -/
theorem op_body (q : tcp.OptionParser) (pos len y b : U8) (v : tcp.TcpOption) (hv : Long v)
    (h2 : 2 ≤ pos.val) (hc : U8.checked_add pos 1#u8 = some y) :
    tcp.OptionParser.advance_byte (opAt q pos len v) b =
      ok (.Ok (), if y = len then opEnd q y len (bodyv pos v b)
        else opAt q y len (bodyv pos v b)) := by
  have hp0 : ¬ pos = 0#u8 := by rw [u8_eq]; simp; omega
  have hp1 : ¬ pos = 1#u8 := by rw [u8_eq]; simp; omega
  cases v with
  | End => simp [Long] at hv
  | Nop => simp [Long] at hv
  | MaximumSegmentSize x =>
    unfold tcp.OptionParser.advance_byte tcp.OptionParser.finish_byte
    split
    · exfalso; simp_all [opAt, u8_eq]
    · exfalso; simp_all [opAt, u8_eq]
    · simp [opAt, lift, shl8_u16, hc, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, bodyv, opEnd, sh16]
      by_cases hy : y = len <;> simp [hy]
  | WindowScale x =>
    unfold tcp.OptionParser.advance_byte tcp.OptionParser.finish_byte
    split
    · exfalso; simp_all [opAt, u8_eq]
    · exfalso; simp_all [opAt, u8_eq]
    · simp [opAt, lift, hc, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, bodyv, opEnd]
      by_cases hy : y = len <;> simp [hy]
  | Timestamp x e =>
    unfold tcp.OptionParser.advance_byte tcp.OptionParser.finish_byte
    split
    · exfalso; simp_all [opAt, u8_eq]
    · exfalso; simp_all [opAt, u8_eq]
    · by_cases h6 : pos.val < 6
      · have : pos < 6#u8 := by rw [u8_lt]; simpa using h6
        simp [opAt, lift, shl8_u32, hc, core.option.Option.ok_or, this,
          core.result.Result.Insts.CoreOpsTry.branch, bodyv, opEnd, sh32, h6]
        by_cases hy : y = len <;> simp [hy]
      · have : ¬ pos < 6#u8 := by rw [u8_lt]; simpa using h6
        simp [opAt, lift, shl8_u32, hc, core.option.Option.ok_or, this,
          core.result.Result.Insts.CoreOpsTry.branch, bodyv, opEnd, sh32, h6]
        by_cases hy : y = len <;> simp [hy]
  | Other k d =>
    unfold tcp.OptionParser.advance_byte tcp.OptionParser.finish_byte
    split
    · exfalso; simp_all [opAt, u8_eq]
    · exfalso; simp_all [opAt, u8_eq]
    · simp [opAt, lift, hc, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, bodyv, opEnd]
      by_cases hy : y = len <;> simp [hy]

/-! ## The option list's steps, one byte each -/

/-- A byte inside an option. -/
theorem adv_mid (o : tcp.Options) (b : U8) (p : tcp.OptionParser) (a : Usize)
    (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40) (hpad : o.padding = false)
    (hp : tcp.OptionParser.advance_byte o.option b = ok (.Ok (), p)) (hpo : p.out = none) :
    tcp.Options.advance_byte o b = ok (.Ok (), { o with option := p, «at» := a }) := by
  have hc := usize_checked_add o.at 1#usize a (by simp [ha])
  have hgt : ¬ a > tcp.MAX_OPTIONS := by simp [tcp.MAX_OPTIONS, usize_lt]; omega
  unfold tcp.Options.advance_byte
  simp only [lift, hc, bind_ok, hgt, ↓reduceIte, hpad, Bool.false_eq_true, hp,
    core.result.Result.Insts.CoreOpsTry.branch,
    tcp.OptionParser.Insts.Fictionet_coreSourceResultFedTcpOptionError.next,
    core.option.Option.take, hpo]
  cases p
  simp_all

/-- Not an unknown option. -/
def NotOther (v : tcp.TcpOption) : Prop :=
  match v with
  | .Other _ _ => False
  | _ => True

/-- The last byte of an option of a known kind: the list holds the option. -/
theorem adv_done (o : tcp.Options) (b : U8) (p : tcp.OptionParser) (a : Usize)
    (v : tcp.TcpOption) (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40)
    (hpad : o.padding = false)
    (hp : tcp.OptionParser.advance_byte o.option b = ok (.Ok (), p))
    (hpo : p.out = some (.Ok (.Last v))) (hv : NotOther v) :
    tcp.Options.advance_byte o b = ok (.Ok (), fo { o with «at» := a } v) := by
  have hc := usize_checked_add o.at 1#usize a (by simp [ha])
  have hgt : ¬ a > tcp.MAX_OPTIONS := by simp [tcp.MAX_OPTIONS, usize_lt]; omega
  have hgt' : ¬ tcp.MAX_OPTIONS.val < a.val := by simp [tcp.MAX_OPTIONS]; omega
  unfold tcp.Options.advance_byte
  cases v <;> simp only [NotOther] at hv <;>
    simp [lift, hc, hgt, hpad, hp, core.result.Result.Insts.CoreOpsTry.branch,
      tcp.OptionParser.Insts.Fictionet_coreSourceResultFedTcpOptionError.next,
      core.option.Option.take, hpo, parse.Fed.found, finish_option_eq, fo, hgt']

/-- The last byte of an unknown option: its data span counts from the list's
start. -/
theorem adv_done_other (o : tcp.Options) (b : U8) (p : tcp.OptionParser) (a : Usize)
    (k : U8) (d d' : parse.Span) (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40)
    (hpad : o.padding = false)
    (hp : tcp.OptionParser.advance_byte o.option b = ok (.Ok (), p))
    (hpo : p.out = some (.Ok (.Last (.Other k d))))
    (hs : parse.Span.shifted d o.start = ok (some d')) :
    tcp.Options.advance_byte o b = ok (.Ok (), fo { o with «at» := a } (.Other k d')) := by
  have hc := usize_checked_add o.at 1#usize a (by simp [ha])
  have hgt : ¬ a > tcp.MAX_OPTIONS := by simp [tcp.MAX_OPTIONS, usize_lt]; omega
  unfold tcp.Options.advance_byte
  have hgt' : ¬ tcp.MAX_OPTIONS.val < a.val := by simp [tcp.MAX_OPTIONS]; omega
  simp [lift, hc, hgt, hgt', hpad, hp, core.result.Result.Insts.CoreOpsTry.branch,
    tcp.OptionParser.Insts.Fictionet_coreSourceResultFedTcpOptionError.next,
    core.option.Option.take, hpo, parse.Fed.found, hs, core.option.Option.ok_or, finish_option_eq,
    fo]


/-! ## Whole options, one Options step per byte -/

/-- What a list at an option's start needs: not in the padding, its option
parser at an option's start with no output, and no output of its own. -/
structure Clean (o : tcp.Options) : Prop where
  pad : o.padding = false
  at0 : o.option.at = 0#u8
  len0 : o.option.length = 0#u8
  pout : o.option.out = none
  out : o.out = none

theorem not_other_bodyv (pos b : U8) (v : tcp.TcpOption) (hv : NotOther v) :
    NotOther (bodyv pos v b) := by
  cases v with
  | Timestamp x y => simp only [bodyv]; split <;> trivial
  | Other k d => exact absurd hv id
  | _ => trivial

/-- End of Option List or No Operation, from an option's start. -/
theorem step_short (o : tcp.Options) (k : U8) (a : Usize) (hc : Clean o) (hk : k.val ≤ 1)
    (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40) :
    tcp.Options.advance_byte o k = ok (.Ok (), fo { o with «at» := a } (shortv k)) :=
  adv_done o k _ a _ ha h40 hc.pad (op_short o.option k hc.at0 hk) rfl
    (by simp only [shortv]; split <;> trivial)

/-- A kind byte of two or more, from an option's start. -/
theorem step_kind (o : tcp.Options) (k : U8) (a : Usize) (hc : Clean o) (hk : 2 ≤ k.val)
    (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40) :
    tcp.Options.advance_byte o k =
      ok (.Ok (), { o with option := opAt o.option 1#u8 0#u8 (kindv k), «at» := a }) :=
  adv_mid o k _ a ha h40 hc.pad (op_kind o.option k hc.at0 hc.len0 hk) (by simp [opAt, hc.pout])

/-- A length byte above two. -/
theorem step_len (o : tcp.Options) (q : tcp.OptionParser) (v : tcp.TcpOption) (len : U8)
    (a : Usize) (hopt : o.option = opAt q 1#u8 0#u8 v) (h2 : 2 ≤ len.val) (h40' : len.val ≤ 40)
    (hv : Fits v len) (hne : len.val ≠ 2) (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40)
    (hpad : o.padding = false) (hq : q.out = none) :
    tcp.Options.advance_byte o len =
      ok (.Ok (), { o with option := opAt q 2#u8 len (lenv v len), «at» := a }) := by
  have hp := op_len q v len h2 h40' hv
  simp only [hne, ↓reduceIte] at hp
  rw [← hopt] at hp
  exact adv_mid o len _ a ha h40 hpad hp (by simp [opAt, hq])

/-- A length byte of two, the end of an unknown option. -/
theorem step_len_end (o : tcp.Options) (q : tcp.OptionParser) (k : U8) (d d' : parse.Span)
    (len : U8) (a : Usize) (hopt : o.option = opAt q 1#u8 0#u8 (.Other k d)) (h2 : len.val = 2)
    (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40) (hpad : o.padding = false)
    (hs : parse.Span.shifted { d with «end» := core.convert.num.FromUsizeU8.from len } o.start =
      ok (some d')) :
    tcp.Options.advance_byte o len = ok (.Ok (), fo { o with «at» := a } (.Other k d')) := by
  have hp := op_len q (.Other k d) len (by omega) (by omega) trivial
  simp only [h2, ↓reduceIte] at hp
  rw [← hopt] at hp
  exact adv_done_other o len _ a k _ d' ha h40 hpad hp rfl hs

/-- A body byte before the option's last. -/
theorem step_mid (o : tcp.Options) (q : tcp.OptionParser) (pos len y b : U8) (v : tcp.TcpOption)
    (a : Usize) (hopt : o.option = opAt q pos len v) (hv : Long v) (h2 : 2 ≤ pos.val)
    (hc : U8.checked_add pos 1#u8 = some y) (hy : ¬ y = len) (ha : a.val = o.at.val + 1)
    (h40 : a.val ≤ 40) (hpad : o.padding = false) (hq : q.out = none) :
    tcp.Options.advance_byte o b =
      ok (.Ok (), { o with option := opAt q y len (bodyv pos v b), «at» := a }) := by
  have hp := op_body q pos len y b v hv h2 hc
  simp only [hy, ↓reduceIte] at hp
  rw [← hopt] at hp
  exact adv_mid o b _ a ha h40 hpad hp (by simp [opAt, hq])

/-- The last body byte of an option of a known kind. -/
theorem step_last (o : tcp.Options) (q : tcp.OptionParser) (pos len y b : U8) (v : tcp.TcpOption)
    (a : Usize) (hopt : o.option = opAt q pos len v) (hv : Long v)
    (hk : NotOther v) (h2 : 2 ≤ pos.val)
    (hc : U8.checked_add pos 1#u8 = some y) (hy : y = len) (ha : a.val = o.at.val + 1)
    (h40 : a.val ≤ 40) (hpad : o.padding = false) :
    tcp.Options.advance_byte o b = ok (.Ok (), fo { o with «at» := a } (bodyv pos v b)) := by
  have hp := op_body q pos len y b v hv h2 hc
  simp only [hy, ↓reduceIte] at hp
  rw [← hopt] at hp
  exact adv_done o b _ a _ ha h40 hpad hp rfl (not_other_bodyv pos b v hk)

/-- The last body byte of an unknown option. -/
theorem step_last_other (o : tcp.Options) (q : tcp.OptionParser) (pos len y b k : U8)
    (d d' : parse.Span) (a : Usize) (hopt : o.option = opAt q pos len (.Other k d))
    (h2 : 2 ≤ pos.val) (hc : U8.checked_add pos 1#u8 = some y) (hy : y = len)
    (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40) (hpad : o.padding = false)
    (hs : parse.Span.shifted d o.start = ok (some d')) :
    tcp.Options.advance_byte o b = ok (.Ok (), fo { o with «at» := a } (.Other k d')) := by
  have hp := op_body q pos len y b (.Other k d) trivial h2 hc
  simp only [hy, ↓reduceIte, bodyv] at hp
  rw [← hopt] at hp
  exact adv_done_other o b _ a k d d' ha h40 hpad hp rfl hs

/-! ## Whole options as chains -/

theorem chain_short (o : tcp.Options) (k : U8) (a : Usize) (hc : Clean o) (hk : k.val ≤ 1)
    (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40) :
    Chain o [k] (fo { o with «at» := a } (shortv k)) :=
  Chain.last (step_short o k a hc hk ha h40) (Or.inr ⟨_, rfl⟩) rfl

theorem chain_mss (o : tcp.Options) (b2 b3 : U8) (a : Usize) (hc : Clean o)
    (ha : a.val = o.at.val + 4) (h40 : a.val ≤ 40) :
    Chain o [2#u8, 4#u8, b2, b3]
      (fo { o with «at» := a } (.MaximumSegmentSize (sh16 (sh16 0#u16 b2) b3))) := by
  obtain ⟨a1, ha1⟩ := usize_succ o.at (by omega)
  obtain ⟨a2, ha2⟩ := usize_succ a1 (by omega)
  obtain ⟨a3, ha3⟩ := usize_succ a2 (by omega)
  have c := Chain.cons (step_kind o 2#u8 a1 hc (by simp) ha1 (by omega)) (by simp [hc.out]) rfl rfl
    (Chain.cons (step_len _ o.option (kindv 2#u8) 4#u8 a2 rfl (by simp) (by simp)
        (by simp [kindv, Fits]) (by simp) (by simp; omega) (by omega) (by simp [hc.pad]) hc.pout)
      (by simp [hc.out]) rfl rfl
      (Chain.cons (step_mid _ o.option 2#u8 4#u8 3#u8 b2 _ a3 rfl (by simp [kindv, lenv, Long])
          (by simp) (ck _ _ rfl) (by simp [u8_eq]) (by simp; omega) (by omega) (by simp [hc.pad])
          hc.pout)
        (by simp [hc.out]) rfl rfl
        (Chain.last (step_last _ o.option 3#u8 4#u8 4#u8 b3 _ a rfl
            (by simp [kindv, lenv, bodyv, Long]) (by simp [kindv, lenv, bodyv, NotOther]) (by simp)
            (ck _ _ rfl) rfl (by simp; omega) h40 (by simp [hc.pad]))
          (Or.inr ⟨_, rfl⟩) rfl)))
  have hV : bodyv 3#u8 (bodyv 2#u8 (lenv (kindv 2#u8) 4#u8) b2) b3 =
      .MaximumSegmentSize (sh16 (sh16 0#u16 b2) b3) := by simp [bodyv, lenv, kindv]
  rw [hV] at c
  exact c

theorem chain_ws (o : tcp.Options) (b2 : U8) (a : Usize) (hc : Clean o)
    (ha : a.val = o.at.val + 3) (h40 : a.val ≤ 40) :
    Chain o [3#u8, 3#u8, b2] (fo { o with «at» := a } (.WindowScale b2)) := by
  obtain ⟨a1, ha1⟩ := usize_succ o.at (by omega)
  obtain ⟨a2, ha2⟩ := usize_succ a1 (by omega)
  have c := Chain.cons (step_kind o 3#u8 a1 hc (by simp) ha1 (by omega)) (by simp [hc.out]) rfl rfl
    (Chain.cons (step_len _ o.option (kindv 3#u8) 3#u8 a2 rfl (by simp) (by simp)
        (by simp [kindv, Fits]) (by simp) (by simp; omega) (by omega) (by simp [hc.pad]) hc.pout)
      (by simp [hc.out]) rfl rfl
      (Chain.last (step_last _ o.option 2#u8 3#u8 3#u8 b2 _ a rfl
          (by simp [kindv, lenv, Long]) (by simp [kindv, lenv, NotOther]) (by simp)
          (ck _ _ rfl) rfl (by simp; omega) h40 (by simp [hc.pad]))
        (Or.inr ⟨_, rfl⟩) rfl))
  have hV : bodyv 2#u8 (lenv (kindv 3#u8) 3#u8) b2 = .WindowScale b2 := by
    simp [bodyv, lenv, kindv]
  rw [hV] at c
  exact c

/-- The list in the middle of an option: the parser `p` and the position `a`,
all else as in `o`. -/
def st (o : tcp.Options) (p : tcp.OptionParser) (a : Usize) : tcp.Options :=
  { o with option := p, «at» := a }

theorem s_kind (o : tcp.Options) (k : U8) (a : Usize) (hc : Clean o) (hk : 2 ≤ k.val)
    (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40) :
    tcp.Options.advance_byte o k = ok (.Ok (), st o (opAt o.option 1#u8 0#u8 (kindv k)) a) :=
  step_kind o k a hc hk ha h40

theorem s_len (o : tcp.Options) (v : tcp.TcpOption) (len : U8) (a a' : Usize)
    (h2 : 2 ≤ len.val) (h40' : len.val ≤ 40) (hv : Fits v len) (hne : len.val ≠ 2)
    (ha : a'.val = a.val + 1) (h40 : a'.val ≤ 40) (hpad : o.padding = false)
    (hq : o.option.out = none) :
    tcp.Options.advance_byte (st o (opAt o.option 1#u8 0#u8 v) a) len =
      ok (.Ok (), st o (opAt o.option 2#u8 len (lenv v len)) a') :=
  step_len (st o (opAt o.option 1#u8 0#u8 v) a) o.option v len a' rfl h2 h40' hv hne ha h40
    hpad hq

theorem s_mid (o : tcp.Options) (pos len y b : U8) (v : tcp.TcpOption) (a a' : Usize)
    (hv : Long v) (h2 : 2 ≤ pos.val) (hc : U8.checked_add pos 1#u8 = some y) (hy : ¬ y = len)
    (ha : a'.val = a.val + 1) (h40 : a'.val ≤ 40) (hpad : o.padding = false)
    (hq : o.option.out = none) :
    tcp.Options.advance_byte (st o (opAt o.option pos len v) a) b =
      ok (.Ok (), st o (opAt o.option y len (bodyv pos v b)) a') :=
  step_mid (st o (opAt o.option pos len v) a) o.option pos len y b v a' rfl hv h2 hc hy ha h40
    hpad hq

theorem s_last (o : tcp.Options) (pos len y b : U8) (v : tcp.TcpOption) (a a' : Usize)
    (hv : Long v) (hk : NotOther v) (h2 : 2 ≤ pos.val) (hc : U8.checked_add pos 1#u8 = some y)
    (hy : y = len) (ha : a'.val = a.val + 1) (h40 : a'.val ≤ 40) (hpad : o.padding = false) :
    tcp.Options.advance_byte (st o (opAt o.option pos len v) a) b =
      ok (.Ok (), fo { o with «at» := a' } (bodyv pos v b)) :=
  step_last (st o (opAt o.option pos len v) a) o.option pos len y b v a' rfl hv hk h2 hc hy ha
    h40 hpad

/-- The two values of a Timestamps option from its eight body bytes. -/
def tsv (b2 b3 b4 b5 b6 b7 b8 b9 : U8) : tcp.TcpOption :=
  .Timestamp (sh32 (sh32 (sh32 (sh32 0#u32 b2) b3) b4) b5) (sh32 (sh32 (sh32 (sh32 0#u32 b6) b7) b8) b9)

theorem chain_ts (o : tcp.Options) (b2 b3 b4 b5 b6 b7 b8 b9 : U8) (a : Usize) (hc : Clean o)
    (ha : a.val = o.at.val + 10) (h40 : a.val ≤ 40) :
    Chain o [8#u8, 10#u8, b2, b3, b4, b5, b6, b7, b8, b9]
      (fo { o with «at» := a } (tsv b2 b3 b4 b5 b6 b7 b8 b9)) := by
  obtain ⟨a1, ha1⟩ := usize_succ o.at (by omega)
  obtain ⟨a2, ha2⟩ := usize_succ a1 (by omega)
  obtain ⟨a3, ha3⟩ := usize_succ a2 (by omega)
  obtain ⟨a4, ha4⟩ := usize_succ a3 (by omega)
  obtain ⟨a5, ha5⟩ := usize_succ a4 (by omega)
  obtain ⟨a6, ha6⟩ := usize_succ a5 (by omega)
  obtain ⟨a7, ha7⟩ := usize_succ a6 (by omega)
  obtain ⟨a8, ha8⟩ := usize_succ a7 (by omega)
  obtain ⟨a9, ha9⟩ := usize_succ a8 (by omega)
  have c := (Chain.cons (s_kind o 8#u8 a1 hc (by simp) ha1 (by omega)) (by simp [st, hc.out]) rfl rfl
    (Chain.cons (s_len o (kindv 8#u8) 10#u8 a1 a2 (by simp) (by simp) (by simp [kindv, Fits]) (by simp) ha2 (by omega) hc.pad hc.pout) (by simp [st, hc.out]) rfl rfl
    (Chain.cons (s_mid o 2#u8 10#u8 3#u8 b2 _ a2 a3 (by simp [kindv, lenv, bodyv, Long]) (by simp) (ck _ _ rfl) (by simp [u8_eq]) ha3 (by omega) hc.pad hc.pout) (by simp [st, hc.out]) rfl rfl
    (Chain.cons (s_mid o 3#u8 10#u8 4#u8 b3 _ a3 a4 (by simp [kindv, lenv, bodyv, Long]) (by simp) (ck _ _ rfl) (by simp [u8_eq]) ha4 (by omega) hc.pad hc.pout) (by simp [st, hc.out]) rfl rfl
    (Chain.cons (s_mid o 4#u8 10#u8 5#u8 b4 _ a4 a5 (by simp [kindv, lenv, bodyv, Long]) (by simp) (ck _ _ rfl) (by simp [u8_eq]) ha5 (by omega) hc.pad hc.pout) (by simp [st, hc.out]) rfl rfl
    (Chain.cons (s_mid o 5#u8 10#u8 6#u8 b5 _ a5 a6 (by simp [kindv, lenv, bodyv, Long]) (by simp) (ck _ _ rfl) (by simp [u8_eq]) ha6 (by omega) hc.pad hc.pout) (by simp [st, hc.out]) rfl rfl
    (Chain.cons (s_mid o 6#u8 10#u8 7#u8 b6 _ a6 a7 (by simp [kindv, lenv, bodyv, Long]) (by simp) (ck _ _ rfl) (by simp [u8_eq]) ha7 (by omega) hc.pad hc.pout) (by simp [st, hc.out]) rfl rfl
    (Chain.cons (s_mid o 7#u8 10#u8 8#u8 b7 _ a7 a8 (by simp [kindv, lenv, bodyv, Long]) (by simp) (ck _ _ rfl) (by simp [u8_eq]) ha8 (by omega) hc.pad hc.pout) (by simp [st, hc.out]) rfl rfl
    (Chain.cons (s_mid o 8#u8 10#u8 9#u8 b8 _ a8 a9 (by simp [kindv, lenv, bodyv, Long]) (by simp) (ck _ _ rfl) (by simp [u8_eq]) ha9 (by omega) hc.pad hc.pout) (by simp [st, hc.out]) rfl rfl
    (Chain.last (s_last o 9#u8 10#u8 10#u8 b9 _ a9 a (by simp [kindv, lenv, bodyv, Long]) (by simp [kindv, lenv, bodyv, NotOther]) (by simp) (ck _ _ rfl) rfl (by omega) h40 hc.pad) (Or.inr ⟨_, rfl⟩) rfl))))))))))
  have hV : bodyv 9#u8 (bodyv 8#u8 (bodyv 7#u8 (bodyv 6#u8 (bodyv 5#u8 (bodyv 4#u8 (bodyv 3#u8
      (bodyv 2#u8 (lenv (kindv 8#u8) 10#u8) b2) b3) b4) b5) b6) b7) b8) b9 =
      tsv b2 b3 b4 b5 b6 b7 b8 b9 := by
    simp [bodyv, lenv, kindv, tsv]
  rw [hV] at c
  exact c

/-- The body bytes of an unknown option from position `pos` on. -/
theorem chain_other_body (q : tcp.OptionParser) (k len : U8) (d d' : parse.Span)
    (hq : q.out = none) (hlen : len.val ≤ 40) :
    ∀ (n : Nat) (o : tcp.Options) (pos : U8) (bs : List U8) (a : Usize),
      bs.length = n + 1 → o.option = opAt q pos len (.Other k d) → 2 ≤ pos.val →
      pos.val + n + 1 = len.val → a.val = o.at.val + n + 1 → a.val ≤ 40 →
      o.padding = false → o.out = none → parse.Span.shifted d o.start = ok (some d') →
      Chain o bs (fo { o with «at» := a } (.Other k d')) := by
  intro n
  induction n with
  | zero =>
    intro o pos bs a hl hopt h2 hp ha h40 hpad hout hs
    obtain ⟨b, rfl⟩ : ∃ b, bs = [b] := by
      cases bs with
      | nil => simp at hl
      | cons b t => cases t <;> simp_all
    have hy := ck pos len (by omega)
    exact Chain.last (step_last_other o q pos len len b k d d' a hopt h2 hy rfl (by omega) h40
      hpad hs) (Or.inr ⟨_, rfl⟩) rfl
  | succ n ih =>
    intro o pos bs a hl hopt h2 hp ha h40 hpad hout hs
    obtain ⟨b, t, rfl⟩ : ∃ b t, bs = b :: t := by
      cases bs with
      | nil => simp at hl
      | cons b t => exact ⟨b, t, rfl⟩
    have hpos := pos.hmax
    let y : U8 := UScalar.ofNatCore (pos.val + 1) (by simp; omega)
    have hyv : y.val = pos.val + 1 := by simp [y]
    have hy := ck pos y hyv
    have hne : ¬ y = len := by rw [u8_eq]; omega
    obtain ⟨a1, ha1⟩ := usize_succ o.at (by omega)
    have st := step_mid o q pos len y b (.Other k d) a1 hopt trivial h2 hy hne ha1 (by omega)
      hpad hq
    simp only [bodyv] at st
    have c := ih { o with option := opAt q y len (.Other k d), «at» := a1 } y t a
      (by simp at hl; omega) rfl (by omega) (by omega) (by simp; omega) h40 (by simp [hpad])
      (by simp [hout]) hs
    exact Chain.cons st (by simp [hout]) rfl rfl c

/-- An unknown option of length `len`, its data counted from the list's start. -/
theorem chain_other (o : tcp.Options) (k len : U8) (body : List U8) (d' : parse.Span) (a : Usize)
    (hc : Clean o) (hk2 : 2 ≤ k.val) (hk : k.val ≠ 2 ∧ k.val ≠ 3 ∧ k.val ≠ 8)
    (h2 : 2 ≤ len.val) (h40' : len.val ≤ 40) (hb : body.length + 2 = len.val)
    (ha : a.val = o.at.val + len.val) (h40 : a.val ≤ 40)
    (hs : parse.Span.shifted
      { start := 2#usize, «end» := core.convert.num.FromUsizeU8.from len } o.start =
      ok (some d')) :
    Chain o (k :: len :: body) (fo { o with «at» := a } (.Other k d')) := by
  obtain ⟨a1, ha1⟩ := usize_succ o.at (by omega)
  obtain ⟨a2, ha2⟩ := usize_succ a1 (by omega)
  have hkv : kindv k = .Other k { start := 2#usize, «end» := 2#usize } := by
    simp [kindv, hk.1, hk.2.1, hk.2.2]
  have st1 := step_kind o k a1 hc hk2 ha1 (by omega)
  rw [hkv] at st1
  refine Chain.cons st1 (by simp [hc.out]) rfl rfl ?_
  by_cases hl2 : len.val = 2
  · have hbody : body = [] := by
      cases body with
      | nil => rfl
      | cons _ _ => simp at hb; omega
    subst hbody
    have hA : a = a2 := UScalar.eq_of_val_eq (by omega)
    subst hA
    exact Chain.last (step_len_end _ o.option k _ d' len a rfl hl2 (by simp; omega) h40
      (by simp [hc.pad]) hs) (Or.inr ⟨_, rfl⟩) rfl
  · have st2 := step_len ({ o with option := opAt o.option 1#u8 0#u8 (.Other k { start := 2#usize, «end» := 2#usize }), «at» := a1 } : tcp.Options) o.option
      (.Other k { start := 2#usize, «end» := 2#usize }) len a2 rfl h2 h40' trivial hl2
      (by simp; omega) (by omega) (by simp [hc.pad]) hc.pout
    simp only [lenv] at st2
    refine Chain.cons st2 (by simp [hc.out]) rfl rfl ?_
    obtain ⟨n, hn⟩ : ∃ n, body.length = n + 1 := ⟨body.length - 1, by omega⟩
    exact chain_other_body o.option k len _ d' hc.pout h40' n _ 2#u8 body a hn rfl (by simp)
      (by simp; omega) (by simp; omega) h40 (by simp [hc.pad]) (by simp [hc.out]) hs


/-! ## `whole`: the option at the slice's start -/

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (Usize.add_spec h)

theorem usize_sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z : Usize, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, -⟩ := ok_of_spec (Usize.sub_spec h)
  exact ⟨z, hz, hv⟩

theorem idx (r : Slice U8) (i : Usize) (b : U8) (h : r.val[i.val]? = some b) :
    Slice.index_usize r i = ok b := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, h]

theorem whole_nil (r : Slice U8) (hr : r.val = []) : tcp.whole r = ok (0#usize, .End) := by
  unfold tcp.whole tcp.whole_mss tcp.whole_window_scale tcp.whole_timestamps
  simp [get_u8, hr]

theorem whole_short (r : Slice U8) (k : U8) (rest : List U8) (hr : r.val = k :: rest)
    (hk : k.val ≤ 1) : tcp.whole r = ok (1#usize, shortv k) := by
  unfold tcp.whole tcp.whole_mss tcp.whole_window_scale tcp.whole_timestamps
  rcases (show k.val = 0 ∨ k.val = 1 by omega) with h | h
  · simp [get_u8, hr, u8_eq, h, shortv]
  · simp [get_u8, hr, u8_eq, h, shortv]

theorem whole_one (r : Slice U8) (k : U8) (hr : r.val = [k]) (hk : 2 ≤ k.val) :
    tcp.whole r = ok (0#usize, .End) := by
  unfold tcp.whole tcp.whole_mss tcp.whole_window_scale tcp.whole_timestamps
  have h0 : ¬ k.val = 0 := by omega
  have h1 : ¬ k.val = 1 := by omega
  simp [get_u8, hr, u8_eq, h0, h1]

/-- The checks on the length byte, as `whole` makes them. -/
theorem whole_bad (r : Slice U8) (k len : U8) (rest : List U8) (hr : r.val = k :: len :: rest)
    (hk : 2 ≤ k.val) (hbad : len.val < 2 ∨ 40 < len.val ∨ r.val.length < len.val) :
    tcp.whole r = ok (0#usize, .End) := by
  unfold tcp.whole tcp.whole_mss tcp.whole_window_scale tcp.whole_timestamps
  have h0 : ¬ k.val = 0 := by omega
  have h1 : ¬ k.val = 1 := by omega
  have hc : ((core.convert.num.FromUsizeU8.from len < 2#usize) ||
      (core.convert.num.FromUsizeU8.from len > tcp.MAX_OPTIONS) ||
      (Slice.len r < core.convert.num.FromUsizeU8.from len)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, usize_lt,
      core.convert.num.FromUsizeU8.from_val_eq, Slice.len_val, tcp.MAX_OPTIONS]
    simp only [Slice.length] at *
    rw [hr] at hbad ⊢
    simp at hbad ⊢
    omega
  have hrl : r.val.length = rest.length + 2 := by simp [hr]
  simp [get_u8, hr, u8_eq, h0, h1, lift, hc]
  intros
  simp [tcp.MAX_OPTIONS] at *
  omega

/-- The length checks pass. -/
theorem whole_good_cond (r : Slice U8) (len : U8) (rest : List U8) (k : U8)
    (hr : r.val = k :: len :: rest) (h2 : 2 ≤ len.val) (h40 : len.val ≤ 40)
    (hl : len.val ≤ r.val.length) :
    ((core.convert.num.FromUsizeU8.from len < 2#usize) ||
      (core.convert.num.FromUsizeU8.from len > tcp.MAX_OPTIONS) ||
      (Slice.len r < core.convert.num.FromUsizeU8.from len)) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, usize_lt,
    core.convert.num.FromUsizeU8.from_val_eq, Slice.len_val, tcp.MAX_OPTIONS]
  simp only [Slice.length]
  simp
  omega

macro "kill" : tactic => `(tactic| (exfalso; simp_all [u8_eq, tcp.MAX_OPTIONS]; try omega))

theorem whole_mss (r : Slice U8) (b2 b3 : U8) (rest : List U8)
    (hr : r.val = 2#u8 :: 4#u8 :: b2 :: b3 :: rest) :
    tcp.whole r = ok (4#usize, .MaximumSegmentSize (sh16 (sh16 0#u16 b2) b3)) := by
  unfold tcp.whole tcp.whole_mss tcp.whole_window_scale tcp.whole_timestamps
  have hc := whole_good_cond r 4#u8 (b2 :: b3 :: rest) 2#u8 hr (by simp) (by simp) (by simp [hr])
  simp only [get_u8, hr, lift, bind_ok, hc, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first
    | (kill; done)
    | (simp [idx r 2#usize b2 (by simp [hr]), idx r 3#usize b3 (by simp [hr]), shl8_u16, sh16,
        usize_eq]; done)
    | (simp_all [usize_eq]; done)

theorem whole_ws (r : Slice U8) (b2 : U8) (rest : List U8)
    (hr : r.val = 3#u8 :: 3#u8 :: b2 :: rest) :
    tcp.whole r = ok (3#usize, .WindowScale b2) := by
  unfold tcp.whole tcp.whole_mss tcp.whole_window_scale tcp.whole_timestamps
  have hc := whole_good_cond r 3#u8 (b2 :: rest) 3#u8 hr (by simp) (by simp) (by simp [hr])
  simp only [get_u8, hr, lift, bind_ok, hc, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first
    | (kill; done)
    | (simp [idx r 2#usize b2 (by simp [hr]), usize_eq]; done)
    | (simp_all [usize_eq]; done)

theorem whole_ts (r : Slice U8) (b2 b3 b4 b5 b6 b7 b8 b9 : U8) (rest : List U8)
    (hr : r.val = 8#u8 :: 10#u8 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: rest) :
    tcp.whole r = ok (10#usize, tsv b2 b3 b4 b5 b6 b7 b8 b9) := by
  unfold tcp.whole tcp.whole_mss tcp.whole_window_scale tcp.whole_timestamps
  have hc := whole_good_cond r 10#u8 (b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: rest) 8#u8 hr
    (by simp) (by simp) (by simp [hr])
  simp only [get_u8, hr, lift, bind_ok, hc, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first
    | (kill; done)
    | (simp [idx r 2#usize b2 (by simp [hr]), idx r 3#usize b3 (by simp [hr]),
        idx r 4#usize b4 (by simp [hr]), idx r 5#usize b5 (by simp [hr]),
        idx r 6#usize b6 (by simp [hr]), idx r 7#usize b7 (by simp [hr]),
        idx r 8#usize b8 (by simp [hr]), idx r 9#usize b9 (by simp [hr]), shl8_u32, sh32, tsv,
        usize_eq]; done)
    | (simp_all [usize_eq]; done)

/-- A known kind whose length byte its format does not allow. -/
theorem whole_misfit (r : Slice U8) (k len : U8) (rest : List U8) (hr : r.val = k :: len :: rest)
    (h2 : 2 ≤ len.val) (h40 : len.val ≤ 40) (hl : len.val ≤ r.val.length)
    (hbad : (k.val = 2 ∧ len.val ≠ 4) ∨ (k.val = 3 ∧ len.val ≠ 3) ∨ (k.val = 8 ∧ len.val ≠ 10)) :
    tcp.whole r = ok (0#usize, .End) := by
  unfold tcp.whole tcp.whole_mss tcp.whole_window_scale tcp.whole_timestamps
  have hc := whole_good_cond r len rest k hr h2 h40 hl
  have h0 : ¬ k = 0#u8 := by rw [u8_eq]; simp; omega
  have h1 : ¬ k = 1#u8 := by rw [u8_eq]; simp; omega
  simp only [get_u8, hr, lift, bind_ok, hc, h0, h1, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first
    | (kill; done)
    | (simp_all [usize_eq, core.convert.num.FromUsizeU8.from_val_eq]; done)
    | (simp [usize_eq, core.convert.num.FromUsizeU8.from_val_eq] at *; omega)

/-- An unknown kind. -/
theorem whole_other (r : Slice U8) (k len : U8) (rest : List U8) (hr : r.val = k :: len :: rest)
    (hk2 : 2 ≤ k.val) (hk : k.val ≠ 2 ∧ k.val ≠ 3 ∧ k.val ≠ 8)
    (h2 : 2 ≤ len.val) (h40 : len.val ≤ 40) (hl : len.val ≤ r.val.length) :
    tcp.whole r = ok (core.convert.num.FromUsizeU8.from len, .Other k
      { start := 2#usize, «end» := core.convert.num.FromUsizeU8.from len }) := by
  unfold tcp.whole tcp.whole_mss tcp.whole_window_scale tcp.whole_timestamps
  have hc := whole_good_cond r len rest k hr h2 h40 hl
  have h0 : ¬ k = 0#u8 := by rw [u8_eq]; simp; omega
  have h1 : ¬ k = 1#u8 := by rw [u8_eq]; simp; omega
  simp only [get_u8, hr, lift, bind_ok, hc, h0, h1, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first
    | (kill; done)
    | rfl
    | (simp_all; done)


/-! ## `whole_option`: one whole option, or one byte of padding -/

theorem wo_unclean (o : tcp.Options) (r : Slice U8) (room : Usize) (hpad : o.padding = false)
    (h : ¬ (o.option.at = 0#u8 ∧ o.option.length = 0#u8 ∧ o.option.out = none)) :
    tcp.Options.whole_option o r room = ok (0#usize, o) := by
  unfold tcp.Options.whole_option tcp.Options.took
  by_cases h1 : o.option.at = 0#u8
  · by_cases h2 : o.option.length = 0#u8
    · cases h3 : o.option.out with
      | none => exact absurd ⟨h1, h2, h3⟩ h
      | some x => simp [hpad, h1, h2, h3, core.option.Option.is_some]
    · simp [hpad, h1, h2]
  · simp [hpad, h1]

/-- A whole option of a known kind. -/
theorem wo_known (o : tcp.Options) (r : Slice U8) (room size : Usize) (V : tcp.TcpOption)
    (hc : Clean o) (hw : tcp.whole r = ok (size, V)) (hs : size.val ≠ 0) (hV : NotOther V) :
    (room.val < size.val ∨ 40 < o.at.val + size.val →
      tcp.Options.whole_option o r room = ok (0#usize, o)) ∧
    (size.val ≤ room.val → o.at.val + size.val ≤ 40 → ∃ a : Usize,
      a.val = o.at.val + size.val ∧
      tcp.Options.whole_option o r room = ok (size, fo { o with «at» := a } V)) := by
  have hs0 : ¬ size = 0#usize := by rw [usize_eq]; simpa using hs
  constructor
  · intro h
    unfold tcp.Options.whole_option tcp.Options.took
    have spec := Usize.checked_add_bv_spec o.at size
    cases hca : Usize.checked_add o.at size with
    | none =>
      simp [hc.pad, hc.at0, hc.len0, hc.pout, hw, hs0, hca, lift]
    | some z =>
      rw [hca] at spec
      simp only at spec
      simp [hc.pad, hc.at0, hc.len0, hc.pout, hw, hs0, hca, lift, tcp.MAX_OPTIONS]
      all_goals (intros; exfalso; omega)
  · intro h1 h2
    have hlen := o.at.hmax
    refine ⟨UScalar.ofNatCore (o.at.val + size.val) (by scalar_tac), by simp, ?_⟩
    have hca := usize_checked_add o.at size (UScalar.ofNatCore (o.at.val + size.val)
      (by scalar_tac)) (by simp)
    have hr : ¬ room.val < size.val := by omega
    have hz : ¬ 40 < o.at.val + size.val := by omega
    unfold tcp.Options.whole_option tcp.Options.took
    cases V <;> simp only [NotOther] at hV <;>
      simp [hc.pad, hc.at0, hc.len0, hc.pout, hw, hs0, hca, lift, tcp.MAX_OPTIONS, hr, hz,
        finish_option_eq, fo]

/-- A whole option of an unknown kind. -/
theorem wo_other (o : tcp.Options) (r : Slice U8) (room size : Usize) (k : U8) (d : parse.Span)
    (hc : Clean o) (hw : tcp.whole r = ok (size, .Other k d)) (hs : size.val ≠ 0) :
    (room.val < size.val ∨ 40 < o.at.val + size.val ∨ parse.Span.shifted d o.start = ok none →
      tcp.Options.whole_option o r room = ok (0#usize, o)) ∧
    (∀ d', parse.Span.shifted d o.start = ok (some d') → size.val ≤ room.val →
      o.at.val + size.val ≤ 40 → ∃ a : Usize, a.val = o.at.val + size.val ∧
      tcp.Options.whole_option o r room = ok (size, fo { o with «at» := a } (.Other k d'))) := by
  have hs0 : ¬ size = 0#usize := by rw [usize_eq]; simpa using hs
  constructor
  · intro h
    unfold tcp.Options.whole_option tcp.Options.took
    have spec := Usize.checked_add_bv_spec o.at size
    cases hca : Usize.checked_add o.at size with
    | none =>
      simp [hc.pad, hc.at0, hc.len0, hc.pout, hw, hs0, hca, lift]
    | some z =>
      rw [hca] at spec
      simp only at spec
      rcases h with h | h | h
      · simp [hc.pad, hc.at0, hc.len0, hc.pout, hw, hs0, hca, lift, h]
      · have : 40 < z.val := by omega
        simp [hc.pad, hc.at0, hc.len0, hc.pout, hw, hs0, hca, lift, tcp.MAX_OPTIONS, this]
      · simp [hc.pad, hc.at0, hc.len0, hc.pout, hw, hs0, hca, lift, h]
  · intro d' hsh h1 h2
    have hlen := o.at.hmax
    refine ⟨UScalar.ofNatCore (o.at.val + size.val) (by scalar_tac), by simp, ?_⟩
    have hca := usize_checked_add o.at size (UScalar.ofNatCore (o.at.val + size.val)
      (by scalar_tac)) (by simp)
    have hr : ¬ room.val < size.val := by omega
    have hz : ¬ 40 < o.at.val + size.val := by omega
    unfold tcp.Options.whole_option tcp.Options.took
    simp [hc.pad, hc.at0, hc.len0, hc.pout, hw, hs0, hca, lift, tcp.MAX_OPTIONS, hr, hz, hsh,
      finish_option_eq, fo]

/-- A zero byte of padding. -/
theorem adv_pad (o : tcp.Options) (a : Usize) (hpad : o.padding = true)
    (ha : a.val = o.at.val + 1) (h40 : a.val ≤ 40) :
    tcp.Options.advance_byte o 0#u8 = ok (.Ok (), { o with «at» := a }) := by
  have hc := usize_checked_add o.at 1#usize a (by simp [ha])
  have hgt : ¬ 40 < a.val := by omega
  unfold tcp.Options.advance_byte
  simp [lift, hc, hgt, hpad, tcp.MAX_OPTIONS]

/-- What `whole_option` takes: nothing, or a whole option or one byte of
padding that the byte path takes as a chain. -/
def Took (o : tcp.Options) (r : Slice U8) (room : Usize) (k : Usize) (o' : tcp.Options) : Prop :=
  (k.val = 0 ∧ o' = o) ∨
  (0 < k.val ∧ k.val ≤ room.val ∧ k.val ≤ r.val.length ∧ Chain o (r.val.take k.val) o')

theorem wo_pad (o : tcp.Options) (r : Slice U8) (room : Usize) (hpad : o.padding = true)
    (ho : o.out = none) :
    ∃ k o', tcp.Options.whole_option o r room = ok (k, o') ∧ Took o r room k o' := by
  unfold tcp.Options.whole_option tcp.Options.padding_run
  cases hr : r.val with
  | nil => exact ⟨0#usize, o, by simp [hpad, get_u8, hr], Or.inl ⟨rfl, rfl⟩⟩
  | cons b rest =>
    by_cases hok : b.val = 0 ∧ room.val ≠ 0 ∧ o.at.val < 40
    · obtain ⟨hb, hroom, hat⟩ := hok
      obtain ⟨z, hz, hzv⟩ := usize_add_ok o.at 1#usize (by simp; scalar_tac)
      have hb' : b = 0#u8 := UScalar.eq_of_val_eq (by simp [hb])
      have hroom' : ¬ room = 0#usize := by rw [usize_eq]; simpa using hroom
      refine ⟨1#usize, { o with «at» := z }, ?_, Or.inr ⟨by simp, by simp; omega, by simp [hr], ?_⟩⟩
      · simp [hpad, get_u8, hr, hb', hroom', hz, tcp.MAX_OPTIONS, hat]
        try (intro h; omega)
      · subst hb'
        simp only [hr, show (1#usize : Usize).val = 1 from rfl, List.take_succ_cons, List.take_zero]
        exact Chain.last (adv_pad o z hpad (by simp at hzv; omega) (by simp at hzv; omega))
          (Or.inl (by simp [ho])) rfl
    · refine ⟨0#usize, o, ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp [hpad, get_u8, hr, tcp.MAX_OPTIONS]
      intro h1 h2 h3
      exfalso
      exact hok ⟨by simpa using h1, by simpa [usize_eq] using h2, by omega⟩


theorem shifted_total (d : parse.Span) (n : Usize) : ∃ x, parse.Span.shifted d n = ok x := by
  unfold parse.Span.shifted
  simp only [lift, bind_ok]
  split <;> (try split) <;> simp

theorem take_two (k len : U8) (rest : List U8) (n : Nat) (h : 2 ≤ n) :
    (k :: len :: rest).take n = k :: len :: rest.take (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp

/-- `whole_option` takes nothing, or a whole option or a byte of padding as
the byte path takes it. -/
theorem whole_option_spec (o : tcp.Options) (r : Slice U8) (room : Usize) (ho : o.out = none) :
    ∃ k o', tcp.Options.whole_option o r room = ok (k, o') ∧ Took o r room k o' := by
  cases hpad : o.padding
  swap
  · exact wo_pad o r room hpad ho
  by_cases hcl : o.option.at = 0#u8 ∧ o.option.length = 0#u8 ∧ o.option.out = none
  swap
  · exact ⟨0#usize, o, wo_unclean o r room hpad hcl, Or.inl ⟨rfl, rfl⟩⟩
  have hc : Clean o := ⟨hpad, hcl.1, hcl.2.1, hcl.2.2, ho⟩
  have known : ∀ (size : Usize) (V : tcp.TcpOption), tcp.whole r = ok (size, V) →
      size.val ≠ 0 → NotOther V → size.val ≤ r.val.length →
      (∀ a : Usize, a.val = o.at.val + size.val → a.val ≤ 40 →
        Chain o (r.val.take size.val) (fo { o with «at» := a } V)) →
      ∃ k o', tcp.Options.whole_option o r room = ok (k, o') ∧ Took o r room k o' := by
    intro size V hw hs hV hlen hch
    obtain ⟨hz, hy⟩ := wo_known o r room size V hc hw hs hV
    by_cases hb : room.val < size.val ∨ 40 < o.at.val + size.val
    · exact ⟨0#usize, o, hz hb, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨a, ha, hwo⟩ := hy (by omega) (by omega)
      exact ⟨size, _, hwo, Or.inr ⟨by omega, by omega, hlen, hch a ha (by omega)⟩⟩
  have zero : tcp.whole r = ok (0#usize, .End) →
      ∃ k o', tcp.Options.whole_option o r room = ok (k, o') ∧ Took o r room k o' := by
    intro hw
    refine ⟨0#usize, o, ?_, Or.inl ⟨rfl, rfl⟩⟩
    unfold tcp.Options.whole_option tcp.Options.took
    simp [hc.pad, hc.at0, hc.len0, hc.pout, hw]
  cases hr : r.val with
  | nil => exact zero (whole_nil r hr)
  | cons k rest =>
    by_cases hk1 : k.val ≤ 1
    · refine known 1#usize (shortv k) (whole_short r k rest hr hk1) (by simp)
        (by simp only [shortv]; split <;> trivial) (by simp [hr]) ?_
      intro a ha h40
      simp only [hr, show (1#usize : Usize).val = 1 from rfl, List.take_succ_cons, List.take_zero]
      exact chain_short o k a hc hk1 (by simpa using ha) h40
    cases hrest : rest with
    | nil => exact zero (whole_one r k (by rw [hr, hrest]) (by omega))
    | cons len rest' =>
    have hr2 : r.val = k :: len :: rest' := by rw [hr, hrest]
    have hrl : r.val.length = rest'.length + 2 := by simp [hr2]
    by_cases hbad : len.val < 2 ∨ 40 < len.val ∨ r.val.length < len.val
    · exact zero (whole_bad r k len rest' hr2 (by omega) hbad)
    have h2 : 2 ≤ len.val := by omega
    have h40 : len.val ≤ 40 := by omega
    have hl : len.val ≤ r.val.length := by omega
    by_cases hmis : (k.val = 2 ∧ len.val ≠ 4) ∨ (k.val = 3 ∧ len.val ≠ 3) ∨
        (k.val = 8 ∧ len.val ≠ 10)
    · exact zero (whole_misfit r k len rest' hr2 h2 h40 hl hmis)
    by_cases hk2 : k.val = 2
    · have hk : k = 2#u8 := UScalar.eq_of_val_eq (by simp [hk2])
      have hlv : len = 4#u8 := UScalar.eq_of_val_eq (by simp; omega)
      subst hk hlv
      obtain ⟨b2, b3, rest'', hr3⟩ : ∃ b2 b3 rest'', rest' = b2 :: b3 :: rest'' := by
        rcases rest' with _ | ⟨b2, _ | ⟨b3, rest''⟩⟩
        · simp at hl hrl; omega
        · simp at hl hrl; omega
        · exact ⟨b2, b3, rest'', rfl⟩
      have hrr : r.val = 2#u8 :: 4#u8 :: b2 :: b3 :: rest'' := by rw [hr2, hr3]
      refine known 4#usize _ (whole_mss r b2 b3 rest'' hrr) (by simp) trivial (by simp [hrr]) ?_
      intro a ha h40'
      simp only [hrr, show (4#usize : Usize).val = 4 from rfl, List.take_succ_cons,
        List.take_zero]
      exact chain_mss o b2 b3 a hc (by simpa using ha) h40'
    by_cases hk3 : k.val = 3
    · have hk : k = 3#u8 := UScalar.eq_of_val_eq (by simp [hk3])
      have hlv : len = 3#u8 := UScalar.eq_of_val_eq (by simp; omega)
      subst hk hlv
      obtain ⟨b2, rest'', hr3⟩ : ∃ b2 rest'', rest' = b2 :: rest'' := by
        rcases rest' with _ | ⟨b2, rest''⟩
        · simp at hl hrl; omega
        · exact ⟨b2, rest'', rfl⟩
      have hrr : r.val = 3#u8 :: 3#u8 :: b2 :: rest'' := by rw [hr2, hr3]
      refine known 3#usize _ (whole_ws r b2 rest'' hrr) (by simp) trivial (by simp [hrr]) ?_
      intro a ha h40'
      simp only [hrr, show (3#usize : Usize).val = 3 from rfl, List.take_succ_cons,
        List.take_zero]
      exact chain_ws o b2 a hc (by simpa using ha) h40'
    by_cases hk8 : k.val = 8
    · have hk : k = 8#u8 := UScalar.eq_of_val_eq (by simp [hk8])
      have hlv : len = 10#u8 := UScalar.eq_of_val_eq (by simp; omega)
      subst hk hlv
      obtain ⟨b2, b3, b4, b5, b6, b7, b8, b9, rest'', hr3⟩ : ∃ b2 b3 b4 b5 b6 b7 b8 b9 rest'',
          rest' = b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: rest'' := by
        rcases rest' with _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8,
          _ | ⟨b9, rest''⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals first
          | (simp at hl hrl; omega)
          | exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
      have hrr : r.val = 8#u8 :: 10#u8 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: rest'' := by
        rw [hr2, hr3]
      refine known 10#usize _ (whole_ts r b2 b3 b4 b5 b6 b7 b8 b9 rest'' hrr) (by simp) trivial
        (by simp [hrr]) ?_
      intro a ha h40'
      simp only [hrr, show (10#usize : Usize).val = 10 from rfl, List.take_succ_cons,
        List.take_zero]
      exact chain_ts o b2 b3 b4 b5 b6 b7 b8 b9 a hc (by simpa using ha) h40'
    -- an unknown kind
    have hk' : k.val ≠ 2 ∧ k.val ≠ 3 ∧ k.val ≠ 8 := ⟨hk2, hk3, hk8⟩
    have hw := whole_other r k len rest' hr2 (by omega) hk' h2 h40 hl
    have hsz : (core.convert.num.FromUsizeU8.from len).val = len.val :=
      core.convert.num.FromUsizeU8.from_val_eq len
    obtain ⟨hz, hy⟩ := wo_other o r room _ k _ hc hw (by omega)
    obtain ⟨x, hx⟩ := shifted_total
      { start := 2#usize, «end» := core.convert.num.FromUsizeU8.from len } o.start
    cases x with
    | none => exact ⟨0#usize, o, hz (Or.inr (Or.inr hx)), Or.inl ⟨rfl, rfl⟩⟩
    | some d' =>
      by_cases hb : room.val < len.val ∨ 40 < o.at.val + len.val
      · exact ⟨0#usize, o, hz (by rw [hsz]; rcases hb with h | h <;> simp [h]), Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨a, ha, hwo⟩ := hy d' hx (by omega) (by omega)
      refine ⟨_, _, hwo, Or.inr ⟨by omega, by omega, by omega, ?_⟩⟩
      rw [hsz, hr2, take_two k len rest' len.val h2]
      exact chain_other o k len (rest'.take (len.val - 2)) d' a hc (by omega) hk' h2 h40
        (by simp; omega) (by omega) (by omega) hx

/-! ## The option list's run -/

/-- The option list's `run` takes nothing, or a whole option or a byte of
padding, and leaves the state its `byte` leaves taking those bytes one at a
time. -/
theorem options_run_takes : RunTakes obytes ofull := by
  intro o r ho
  have hd : o.done = false := by simp [ofull] at ho; exact ho.1
  have hout : o.out = none := by
    simp [ofull] at ho
    cases h : o.out <;> simp_all
  obtain ⟨k, o', hwo, htook⟩ := whole_option_spec o r tcp.MAX_OPTIONS hout
  refine ⟨k, o', ?_, ?_, ?_⟩
  · show tcp.Options.Insts.Fictionet_codecParseBytewise.run o r = _
    unfold tcp.Options.Insts.Fictionet_codecParseBytewise.run
    simp [ofull_spec, ho, hwo]
  · rcases htook with ⟨hk0, -⟩ | ⟨-, -, hlen, -⟩ <;> omega
  · rcases htook with ⟨hk0, rfl⟩ | ⟨hpos, hroom, hlen, c⟩
    · simp [hk0, takeBytes]
    · have := c.takes hd hout
      simp only [List.length_take] at this
      rw [this]
      simp
      omega



/-! ## The nineteen bytes -/

/-- A list of at least nineteen, cut after nineteen. -/
theorem nineteen (l : List U8) (h : 19 ≤ l.length) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 : U8,
    ∃ rest : List U8,
      l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 ::
        b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: rest := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16,
    _ | ⟨b17, _ | ⟨b18, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    rest, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
/-- From a state that is not full, `fixed_run` takes a prefix of what it is
given, and taking that prefix one byte at a time leaves what it leaves. -/
theorem fixed_run_takes (s : tcp.HeaderParser) (r : Slice U8) (hs : full s = false) :
    ∃ n t, tcp.HeaderParser.fixed_run s r = ok (n, t) ∧ n.val ≤ r.val.length ∧
      takeBytes bytes full s (r.val.take n.val) = ok (n.val, t) := by
  have hdone : s.done = false := by
    simp only [full, Bool.or_eq_false_iff] at hs; exact hs.1
  have hout : s.out = none := by
    simp only [full, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      at hs
    exact hs.2
  generalize hrun : tcp.HeaderParser.fixed_run s r = res
  -- Every way `fixed_run` gives up takes nothing.
  have zero : ok (0#usize, s) = res → ∃ n t, res = ok (n, t) ∧ n.val ≤ r.val.length ∧
      takeBytes bytes full s (r.val.take n.val) = ok (n.val, t) :=
    fun h => ⟨0#usize, s, h.symm, by simp, by simp [takeBytes]⟩
  unfold tcp.HeaderParser.fixed_run at hrun
  rw [full_spec, hs] at hrun
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hrun
  split at hrun
  · exact zero hrun
  rename_i hat
  have hat0 : s.at.val = 0 := by
    rw [usize_ne] at hat
    simp at hat
    exact hat
  split at hrun
  · exact zero hrun
  rename_i hstart
  have hstart' : 20 ≤ s.length.val := by
    rw [usize_lt] at hstart
    simp [tcp.HEADER_LEN] at hstart
    omega
  by_cases hlen : 19 ≤ r.val.length
  swap
  · have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) r
        { «end» := tcp.FIXED_RUN } = ok none := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, tcp.FIXED_RUN]
      omega
    rw [hget, bind_ok] at hrun
    exact zero hrun
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    rest, hr⟩ := nineteen r.val hlen
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) r
      { «end» := tcp.FIXED_RUN } = ok (some (Slice.from [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
        b10, b11, b12, b13, b14, b15, b16, b17, b18] (by simp; scalar_tac))) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      tcp.FIXED_RUN]
    rw [ite_eq_left_iff.mpr (fun h => absurd (by simp; omega) h)]
    congr 2
    apply Slice.ext
    simp [hr, List.slice]
  rw [hget, bind_ok] at hrun
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Slice.from_val, List.getElem?_cons_succ,
    List.getElem?_cons_zero, UScalar.ofNatCore_val_eq, shr4_u8, shl8_u16, shl8_u32, bind_ok,
    lift] at hrun
  split at hrun
  · exact zero hrun
  rename_i hwords
  split at hrun
  · exact zero hrun
  rename_i length hmul
  -- The Data Offset, at least five words.
  -- `hwords` with its numbers as the byte path's `simp` leaves them.
  have hw : ¬ (UScalar.val _ < 5) := hwords
  have hlong : 20 ≤ length.val := by
    have spec := Usize.checked_mul_bv_spec (core.convert.num.FromUsizeU8.from
      (⟨b12.bv.ushiftRight 4⟩ : U8)) 4#usize
    rw [hmul] at spec
    have hv := core.convert.num.FromUsizeU8.from_val_eq (⟨b12.bv.ushiftRight 4⟩ : U8)
    have hlv : length.val = (core.convert.num.FromUsizeU8.from
        (⟨b12.bv.ushiftRight 4⟩ : U8)).val * 4 := by
      simp only at spec
      exact spec.2.1
    rw [hlv, hv]
    have h5 : 5 ≤ (⟨b12.bv.ushiftRight 4⟩ : U8).val := Nat.le_of_not_lt hw
    omega
  have hne : ∀ k, k < 20 → (k = length.val) = False := fun k hk => by simp; omega
  have hne' : ∀ k, k < 20 → (k = s.length.val) = False := fun k hk => by simp; omega
  simp at hrun
  subst hrun
  refine ⟨_, _, rfl, by simp [hr, tcp.FIXED_RUN], ?_⟩
  have hat' : s.at = 0#usize := UScalar.eq_of_val_eq (by simp [hat0])
  have hw' : ¬ (b12.bv.ushiftRight 4).toNat < 5 := by simpa using hw
  simp (maxSteps := 20000000) [hr, takeBytes, full, bytes, tcp.FIXED_RUN, tcp.HEADER_LEN,
    tcp.HeaderParser.Insts.Fictionet_codecParseBytewise.byte,
    tcp.HeaderParser.Insts.Fictionet_codecParseBytewise.full, tcp.HeaderParser.advance_byte,
    tcp.HeaderParser.fixed, tcp.HeaderParser.finish_byte, hdone, hout, hat', checked_add_one,
    usize_eq, hne, hne', hmul, hw, hw', -BitVec.ushiftRight_eq, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some, lift, shl8_u16,
    shl8_u32, shr4_u8]

/-- The parser's `run` takes a prefix of what it is given and leaves the
state its `byte` leaves taking that prefix one byte at a time. -/
theorem run_takes : RunTakes bytes full :=
  fun s r hs => fixed_run_takes s r hs

#print axioms run_takes
#print axioms options_run_takes

end TcpHeaderRun
