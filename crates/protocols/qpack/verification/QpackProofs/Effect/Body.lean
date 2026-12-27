module

public import QpackProofs.Effect.Resolve
public import QpackProofs.Effect.Lines
import all FictionetProtoQpack.Groups.decoder_Decoder_decode_body
import all FictionetProtoQpack.Groups.decoder_Decoder_decode_lines_loop
import all FictionetProtoQpack.Groups.decoder_Decoder_line
import all FictionetProtoQpack.Groups.decoder_Decoder_resolve_line

@[expose] public section

set_option autoImplicit false

/-! # The representations of a field section (RFC 9204 section 4.5)

`decode_lines_spec`: the translated `decode_lines`, on the representations
of a section with Required Insert Count `ric` and Base `base`, gives exactly
`Qpack.decodeLines`: the same lines in the same order and the same largest
reference, or the same error; or `TooLarge` exactly when the lines overrun
the arena's budget (`Exceeds`). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]

/-- Resolved pieces of one representation against `Qpack.resolveRep`. -/
structure ResolvedLine (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (wire : List U8) (spec : Qpack.Rep) (p : decoder.Prefix)
    (pair : decoder.Pair) (never : Bool) (n : U64) where
  line : Qpack.FieldLine
  abs : Option Nat
  resolves : Qpack.resolveRep st.table p.required.val p.base.val spec = .ok (line, abs)
  namePiece : PieceHolds wire d.table pair.name line.name
  value : PieceHolds wire d.table pair.value line.value
  neverEq : never = line.neverIndex
  need : n.val = needOf abs

theorem resolve_line_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (wire : List U8) (rep : decoder.Representation) (spec : Qpack.Rep)
    (hr : RepHolds wire rep spec) (hb : RepBounded (2 ^ 62 - 1) spec)
    (p : decoder.Prefix) (hp : PrefixOk p) :
    ∃ r, decoder.Decoder.resolve_line so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d rep p = ok r ∧
      match r with
      | .Ok (pair, never, n) => Nonempty (ResolvedLine d st wire spec p pair never n)
      | .Err s => Qpack.resolveRep st.table p.required.val p.base.val spec = .error (scopeError s) := by
  unfold decoder.Decoder.resolve_line
  cases rep with
  | Indexed ref =>
    simp only [RepHolds] at hr
    subst hr
    obtain ⟨r, hres, hrv⟩ := resolve_spec d st hd wire ref
      (by simp only [RepBounded] at hb; omega) p hp
    simp only [hres, bind_ok]
    cases r with
    | Ok q =>
      obtain ⟨pair, n⟩ := q
      obtain ⟨ro⟩ := hrv
      refine ⟨_, rfl, ⟨{
        line := ⟨ro.entry.name, ro.entry.value, false⟩, abs := ro.abs,
        resolves := by simp only [Qpack.resolveRep, ro.resolves],
        namePiece := ro.namePiece, value := ro.value, neverEq := rfl, need := ro.need }⟩⟩
    | Err s =>
      refine ⟨_, rfl, ?_⟩
      simp only [Qpack.resolveRep, hrv]
  | NameReference never nm value =>
    obtain ⟨v, hvt, rfl⟩ := hr
    obtain ⟨r, hres, hrv⟩ := resolve_spec d st hd wire nm
      (by simp only [RepBounded] at hb; omega) p hp
    simp only [hres, bind_ok]
    cases r with
    | Ok q =>
      obtain ⟨pair, n⟩ := q
      obtain ⟨ro⟩ := hrv
      refine ⟨_, rfl, ⟨{
        line := ⟨ro.entry.name, v, never⟩, abs := ro.abs,
        resolves := by simp only [Qpack.resolveRep, ro.resolves],
        namePiece := ro.namePiece, value := hvt, neverEq := rfl, need := ro.need }⟩⟩
    | Err s =>
      refine ⟨_, rfl, ?_⟩
      simp only [Qpack.resolveRep, hrv]
  | Literal never nm value =>
    obtain ⟨lp⟩ := hr
    exact ⟨_, rfl, ⟨{
      line := ⟨lp.nameBytes, lp.value, never⟩, abs := none,
      resolves := congrArg (Qpack.resolveRep st.table p.required.val p.base.val) lp.specEq,
      namePiece := lp.nameHolds, value := lp.valueHolds, neverEq := rfl, need := rfl }⟩⟩

abbrev limsOf (d : decoder.Decoder O R S H) : Qpack.Limits := limitsOf d.limits

/-- Outcome when `decoder.Decoder.line` decodes one line into the arena. -/
structure LineDecoded (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (body : Slice U8) (here next : Usize) (p : decoder.Prefix)
    (out out' : decoder.Lines LO LL) (ls : List Qpack.FieldLine) (n : U64) where
  rep : Qpack.Rep
  line : Qpack.FieldLine
  abs : Option Nat
  parses : Qpack.parseRep (limsOf d) (octs (body.val.drop here.val)) =
    .ok (rep, octs (body.val.drop next.val))
  resolves : Qpack.resolveRep st.table p.required.val p.base.val rep = .ok (line, abs)
  need : n.val = needOf abs
  holds : LinesHolds out' (ls ++ [line])
  budget : out'.budget = out.budget
  fits : linesSize ls + lineSize line ≤ out.budget.val
  advances : here.val < next.val
  inBounds : next.val ≤ body.val.length

/-- Outcome when `decoder.Decoder.line` hits the arena's budget. -/
structure LineTooLarge (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (body : Slice U8) (here : Usize) (p : decoder.Prefix)
    (out out' : decoder.Lines LO LL) (ls : List Qpack.FieldLine) where
  unchanged : out' = out
  rep : Qpack.Rep
  rest : Qpack.Bytes
  line : Qpack.FieldLine
  abs : Option Nat
  parses : Qpack.parseRep (limsOf d) (octs (body.val.drop here.val)) = .ok (rep, rest)
  resolves : Qpack.resolveRep st.table p.required.val p.base.val rep = .ok (line, abs)
  over : out.budget.val < linesSize ls + lineSize line

/-- One representation at `here`. -/
theorem line_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (body : Slice U8) (hb : 2 * body.val.length ≤ Usize.max) (here : Usize)
    (hat : here.val < body.val.length) (p : decoder.Prefix)
    (hp : PrefixOk p) (carrier : decoder.Carrier) (out : decoder.Lines LO LL)
    (ls : List Qpack.FieldLine) (ho : LinesHolds out ls) :
    ∃ r out', decoder.Decoder.line so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body here p carrier out = ok (r, out') ∧
      match r with
      | .Ok (next, n) => Nonempty (LineDecoded d st body here next p out out' ls n)
      | .Err (.Failed s) => out'.budget = out.budget ∧ ∃ ls', LinesHolds out' ls' ∧
          (match Qpack.parseRep (limsOf d) (octs (body.val.drop here.val)) with
           | .error f => scopeError s = Qpack.sectionFail f (isRequest carrier)
           | .ok (rep, _) => Qpack.resolveRep st.table p.required.val p.base.val rep =
               .error (scopeError s))
      | .Err .TooLarge => Nonempty (LineTooLarge d st body here p out out' ls) := by
  unfold decoder.Decoder.line
  obtain ⟨r, hr, hrv⟩ := read_representation_spec d.limits hd.limits body hb here hat
  simp only [hr, bind_ok]
  cases r with
  | Err f =>
    obtain ⟨s, hs, hsv⟩ := section_fail_spec f carrier
    simp only [hs, bind_ok]
    exists .Err (.Failed s), out
    refine ⟨rfl, rfl, ?_⟩
    exists ls
    refine ⟨ho, ?_⟩
    rw [hrv]
    exact hsv
  | Ok q =>
    obtain ⟨rep, next⟩ := q
    obtain ⟨rok⟩ := hrv
    have hparse := rok.parses
    have hrep := rok.holds
    have hlt := rok.lt
    have hle := rok.le
    let spec := rok.spec
    have hbd : RepBounded (2 ^ 62 - 1) spec := parseRep_bounded hparse
    obtain ⟨r2, hr2, hr2v⟩ := resolve_line_spec d st hd body.val rep spec hrep hbd p hp
    simp only [uncurry_apply_pair, hr2, bind_ok]
    cases r2 with
    | Err s =>
      exists .Err (.Failed s), out
      refine ⟨rfl, rfl, ?_⟩
      exists ls
      refine ⟨ho, ?_⟩
      simp only [hparse]
      exact hr2v
    | Ok q2 =>
      obtain ⟨pair, never, n⟩ := q2
      obtain ⟨hr2v⟩ := hr2v
      obtain ⟨r3, out1, hput, hputv⟩ := put_spec out ls ho pair never body d.table
        hr2v.line.name hr2v.line.value hr2v.namePiece hr2v.value
      have hline : (⟨hr2v.line.name, hr2v.line.value, never⟩ : Qpack.FieldLine) = hr2v.line := by
        have hnev := hr2v.neverEq
        revert hnev
        generalize hr2v.line = fl
        cases fl
        intro hnev
        simp [hnev]
      rw [hline] at hputv
      simp only [uncurry_apply_pair, hput, bind_ok]
      cases r3 with
      | Ok u =>
        obtain ⟨hfit, hholds, hbud⟩ := hputv
        exact ⟨.Ok (next, n), out1, rfl, ⟨{
          rep := spec, line := hr2v.line, abs := hr2v.abs,
          parses := hparse, resolves := hr2v.resolves, need := hr2v.need, holds := hholds,
          budget := hbud, fits := hfit, advances := hlt, inBounds := hle }⟩⟩
      | Err e =>
        obtain ⟨rfl, hover, rfl⟩ := hputv
        exact ⟨.Err .TooLarge, out1, rfl, ⟨{
          unchanged := rfl, rep := spec,
          rest := octs (body.val.drop next.val), line := hr2v.line, abs := hr2v.abs,
          parses := hparse, resolves := hr2v.resolves, over := hover }⟩⟩

/-- What `decode_lines` may give, against `Qpack.decodeLines`. -/
def LinesOutcome (lim : Qpack.Limits) (t : Qpack.DynTable) (ric base : Nat) (req : Bool)
    (bytes : Qpack.Bytes) (budget : Nat) (ls : List Qpack.FieldLine) :
    core.result.Result U64 decoder.Fault → Prop
  | .Ok n => Qpack.decodeLines lim t ric base bytes req = .ok (ls, n.val) ∧ linesSize ls ≤ budget
  | .Err (.Failed s) => Qpack.decodeLines lim t ric base bytes req = .error (scopeError s)
  | .Err .TooLarge => Exceeds lim t ric base budget bytes

/-- Result of running `decode_lines_loop` or `decode_lines`. -/
structure DecodeLinesResult (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (body : Slice U8) (p : decoder.Prefix) (carrier : decoder.Carrier)
    (out : decoder.Lines LO LL) (m : Result (core.result.Result U64 decoder.Fault × decoder.Lines LO LL)) where
  r : core.result.Result U64 decoder.Fault
  out' : decoder.Lines LO LL
  eq : m = ok (r, out')
  budget : out'.budget = out.budget
  ls : List Qpack.FieldLine
  holds : LinesHolds out' ls
  outcome : LinesOutcome (limsOf d) st.table p.required.val p.base.val (isRequest carrier)
    (octs body.val) out.budget.val ls r

theorem go_nil (lim : Qpack.Limits) (t : Qpack.DynTable) (ric base : Nat) (req : Bool)
    (fuel : Nat) (acc : List Qpack.FieldLine) (need : Nat) :
    Qpack.decodeLines.go lim t ric base req (fuel + 1) acc need [] = .ok (acc.reverse, need) := by
  rw [Qpack.decodeLines.go]; simp

theorem decode_lines_loop_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (hd : DecoderHolds d st) (body : Slice U8) (hb : 2 * body.val.length ≤ Usize.max) (p : decoder.Prefix) (hp : PrefixOk p)
    (carrier : decoder.Carrier) :
    ∀ (k : Nat) (here : Usize) (need : U64) (out : decoder.Lines LO LL) (acc : List Qpack.FieldLine),
      here.val ≤ body.val.length → body.val.length - here.val = k → LinesHolds out acc →
      need.val ≤ p.required.val →
      Trail (limsOf d) st.table p.required.val p.base.val (octs body.val) acc
        (octs (body.val.drop here.val)) →
      (∃ fuel, (octs (body.val.drop here.val)).length < fuel ∧
        Qpack.decodeLines (limsOf d) st.table p.required.val p.base.val (octs body.val)
          (isRequest carrier) = Qpack.decodeLines.go (limsOf d) st.table p.required.val
            p.base.val (isRequest carrier) fuel acc.reverse need.val (octs (body.val.drop here.val))) →
      Nonempty (DecodeLinesResult d st body p carrier out
        (decoder.Decoder.decode_lines_loop so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out here need)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro here need out acc hle hk ho hneed htrail hgo
  obtain ⟨fuel, hfuel, hdec⟩ := hgo
  by_cases hlt : here < Slice.len body
  · have hlt' : here.val < body.val.length := by
      have := (UScalar.lt_equiv _ _).mp hlt; simpa using this
    obtain ⟨r, out1, hline, hlv⟩ := line_spec d st hd body hb here hlt' p hp carrier out acc ho
    have hstep : decoder.Decoder.decode_lines_loop so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out here need =
        (match r with
        | .Ok (next, n) =>
          if n > need then
            decoder.Decoder.decode_lines_loop so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out1 next n
          else
            decoder.Decoder.decode_lines_loop so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out1 next need
        | .Err e => ok (.Err e, out1)) := by
      rw [decoder.Decoder.decode_lines_loop]
      simp only [hlt, ↓reduceIte, hline, bind_ok]
      cases r <;> rfl
    have hne : octs (body.val.drop here.val) ≠ [] := by
      simp [octs]; omega
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
      have : 0 < (octs (body.val.drop here.val)).length := List.length_pos_of_ne_nil hne
      omega⟩
    cases r with
    | Ok q =>
      obtain ⟨next, n⟩ := q
      obtain ⟨hlv⟩ := hlv
      have hparse := hlv.parses
      have hres := hlv.resolves
      have hn := hlv.need
      have hholds := hlv.holds
      have hbud := hlv.budget
      have hnext := hlv.advances
      have hnle := hlv.inBounds
      have hgo := go_cons _ _ _ _ (isRequest carrier) f acc.reverse need.val _ _ hlv.rep hlv.line hlv.abs hne
        hparse hres
      have hrev : hlv.line :: acc.reverse = (acc ++ [hlv.line]).reverse := by simp
      rw [hrev] at hgo
      have hnr : n.val ≤ p.required.val := by
        rw [hn]
        cases ha : hlv.abs with
        | none => simp [needOf]
        | some a =>
          simp only [needOf]
          rw [ha] at hres
          have := resolveRep_lt hres; omega
      by_cases hgt : n > need
      · have hm : max need.val (needOf hlv.abs) = n.val := by
          have := (UScalar.lt_equiv _ _).mp hgt; rw [← hn]; omega
        rw [hm] at hgo
        obtain ⟨res⟩ := ih (body.val.length - next.val) (by omega)
          next n out1 (acc ++ [hlv.line]) hnle rfl hholds hnr (htrail.snoc hparse hres)
          ⟨f, by have := parseRep_shorter hparse; omega, by rw [hdec, hgo]⟩
        exact ⟨{
          r := res.r, out' := res.out',
          eq := by rw [hstep]; simp only [hgt, ↓reduceIte]; exact res.eq,
          budget := by rw [res.budget, hbud], ls := res.ls, holds := res.holds,
          outcome := by rw [← hbud]; exact res.outcome }⟩
      · have hm : max need.val (needOf hlv.abs) = need.val := by
          have : ¬ need.val < n.val := fun x => hgt ((UScalar.lt_equiv _ _).mpr x)
          rw [← hn]; omega
        rw [hm] at hgo
        obtain ⟨res⟩ := ih (body.val.length - next.val) (by omega)
          next need out1 (acc ++ [hlv.line]) hnle rfl hholds hneed (htrail.snoc hparse hres)
          ⟨f, by have := parseRep_shorter hparse; omega, by rw [hdec, hgo]⟩
        exact ⟨{
          r := res.r, out' := res.out',
          eq := by rw [hstep]; simp only [hgt, ↓reduceIte]; exact res.eq,
          budget := by rw [res.budget, hbud], ls := res.ls, holds := res.holds,
          outcome := by rw [← hbud]; exact res.outcome }⟩
    | Err e =>
      cases e with
      | Failed s =>
        obtain ⟨hbud, ls, hls, hm⟩ := hlv
        refine ⟨{
          r := .Err (.Failed s), out' := out1, eq := hstep, budget := hbud,
          ls := ls, holds := hls, outcome := ?_ }⟩
        simp only [LinesOutcome]
        rw [hdec, Qpack.decodeLines.go]
        have he : (octs (body.val.drop here.val)).isEmpty = false := by
          cases h : octs (body.val.drop here.val) with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        simp only [he, Bool.false_eq_true, ↓reduceIte]
        cases hpr : Qpack.parseRep (limsOf d) (octs (body.val.drop here.val)) with
        | error f2 =>
          rw [hpr] at hm
          simp only [hm]
        | ok q =>
          obtain ⟨rep, rest⟩ := q
          rw [hpr] at hm
          simp only [hm]
      | TooLarge =>
        obtain ⟨hlv⟩ := hlv
        have hsame := hlv.unchanged
        refine ⟨{
          r := .Err .TooLarge, out' := out1, eq := hstep, budget := by rw [hsame],
          ls := acc, holds := by rw [hsame]; exact ho, outcome := ?_ }⟩
        simp only [LinesOutcome]
        have hfits : linesSize acc ≤ out.budget.val := by
          rw [← ho.charged]; exact ho.fits
        have hover := hlv.over
        exact htrail.exceeds _ hfits (.here hlv.parses hlv.resolves (by omega))
  · have heq : here.val = body.val.length := by
      have : ¬ here.val < body.val.length := fun x => hlt ((UScalar.lt_equiv _ _).mpr (by
        simpa using x))
      omega
    have hnil : octs (body.val.drop here.val) = [] := by simp [octs, heq]
    rw [hnil] at hdec hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    rw [go_nil, List.reverse_reverse] at hdec
    refine ⟨{
      r := .Ok need, out' := out, eq := ?_, budget := rfl, ls := acc, holds := ho,
      outcome := ⟨hdec, by rw [← ho.charged]; exact ho.fits⟩ }⟩
    rw [decoder.Decoder.decode_lines_loop]
    simp only [hlt, ↓reduceIte]

/-- Section 4.5: the representations of `body`, against `Qpack.decodeLines`. -/
theorem decode_lines_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (body : Slice U8) (hb : 2 * body.val.length ≤ Usize.max) (p : decoder.Prefix) (hp : PrefixOk p) (carrier : decoder.Carrier)
    (out : decoder.Lines LO LL) (hs : Storage out) :
    Nonempty (DecodeLinesResult d st body p carrier out
      (decoder.Decoder.decode_lines so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out)) := by
  obtain ⟨cl⟩ := clear_spec out hs
  obtain ⟨res⟩ := decode_lines_loop_spec d st hd body hb p hp carrier
    body.val.length 0#usize 0#u64 cl.out [] (by simp) (by simp) cl.holds (by simp) .nil
    ⟨body.val.length + 1, by simp [octs], by simp [Qpack.decodeLines, octs]⟩
  exact ⟨{
    r := res.r, out' := res.out',
    eq := by unfold decoder.Decoder.decode_lines; simp only [cl.eq, bind_ok]; exact res.eq,
    budget := by rw [res.budget, cl.budget], ls := res.ls, holds := res.holds,
    outcome := by rw [← cl.budget]; exact res.outcome }⟩

/-- What `decode_body` may give, against `Qpack.decodeBody`. -/
def BodyOutcome (lim : Qpack.Limits) (pol : Qpack.DecoderPolicy) (t : Qpack.DynTable)
    (ric base : Nat) (req : Bool) (bytes : Qpack.Bytes) (budget : Nat)
    (ls : List Qpack.FieldLine) : decoder.Outcome → Prop
  | .Decoded r => r.val = ric ∧ Qpack.decodeBody lim pol t ric base bytes req = .decoded ric ls ∧
      linesSize ls ≤ budget
  | .Failed s => Qpack.decodeBody lim pol t ric base bytes req = .error (scopeError s)
  | .TooLarge => Exceeds lim t ric base budget bytes
  | _ => False

/-- Result of running `decoder.Decoder.decode_body`. -/
structure DecodeBodyResult (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (body : Slice U8) (p : decoder.Prefix) (carrier : decoder.Carrier)
    (out : decoder.Lines LO LL) where
  o : decoder.Outcome
  out' : decoder.Lines LO LL
  eq : decoder.Decoder.decode_body so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out = ok (o, out')
  budget : out'.budget = out.budget
  ls : List Qpack.FieldLine
  holds : LinesHolds out' ls
  outcome : BodyOutcome (limsOf d) (policyOf d.excess) st.table p.required.val p.base.val
    (isRequest carrier) (octs body.val) out.budget.val ls o

theorem decode_body_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (body : Slice U8) (hb : 2 * body.val.length ≤ Usize.max) (p : decoder.Prefix) (hp : PrefixOk p) (carrier : decoder.Carrier)
    (out : decoder.Lines LO LL) (hs : Storage out) :
    Nonempty (DecodeBodyResult d st body p carrier out) := by
  obtain ⟨res⟩ := decode_lines_spec d st hd body hb p hp carrier out hs
  have hbase : decoder.Decoder.decode_body so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out =
      (match res.r with
      | .Ok need =>
        if p.required > need then
          match d.excess with
          | .Accept => ok (.Decoded p.required, res.out')
          | .Reject => ok (.Failed .Connection, res.out')
        else ok (.Decoded p.required, res.out')
      | .Err .TooLarge => ok (.TooLarge, res.out')
      | .Err (.Failed s) => ok (.Failed s, res.out')) := by
    unfold decoder.Decoder.decode_body
    simp only [res.eq, bind_ok, uncurry_apply_pair]
    cases res.r with
    | Ok need =>
      by_cases hgt : p.required > need
      · simp only [hgt, ↓reduceIte]
        cases d.excess <;> simp [bind_ok]
      · simp only [hgt, ↓reduceIte]
    | Err f => cases f <;> rfl
  have hout := res.outcome
  cases hr : res.r with
  | Ok need =>
    rw [hr] at hbase hout
    obtain ⟨hdec, hfit⟩ := hout
    by_cases hgt : p.required > need
    · have hgt' := (UScalar.lt_equiv _ _).mp hgt
      cases hx : d.excess with
      | Accept =>
        refine ⟨{
          o := .Decoded p.required, out' := res.out',
          eq := by rw [hbase]; simp only [hgt, hx, ↓reduceIte],
          budget := res.budget, ls := res.ls, holds := res.holds,
          outcome := ⟨rfl, ?_, hfit⟩ }⟩
        simp only [Qpack.decodeBody, hdec, hx, policyOf]
        simp
      | Reject =>
        refine ⟨{
          o := .Failed .Connection, out' := res.out',
          eq := by rw [hbase]; simp only [hgt, hx, ↓reduceIte],
          budget := res.budget, ls := res.ls, holds := res.holds,
          outcome := ?_ }⟩
        simp only [BodyOutcome, Qpack.decodeBody, hdec, hx, policyOf]
        rw [ite_eq_left (by simp; omega)]
        rfl
    · have hle : ¬ need.val < p.required.val := fun x => hgt ((UScalar.lt_equiv _ _).mpr x)
      refine ⟨{
        o := .Decoded p.required, out' := res.out',
        eq := by rw [hbase]; simp only [hgt, ↓reduceIte],
        budget := res.budget, ls := res.ls, holds := res.holds,
        outcome := ⟨rfl, ?_, hfit⟩ }⟩
      simp only [Qpack.decodeBody, hdec]
      rw [ite_eq_right (by simp; omega)]
  | Err f =>
    rw [hr] at hbase hout
    cases f with
    | Failed s =>
      refine ⟨{
        o := .Failed s, out' := res.out', eq := hbase,
        budget := res.budget, ls := res.ls, holds := res.holds, outcome := ?_ }⟩
      simp only [BodyOutcome, Qpack.decodeBody]
      simp only [LinesOutcome] at hout
      rw [hout]
    | TooLarge =>
      exact ⟨{
        o := .TooLarge, out' := res.out', eq := hbase,
        budget := res.budget, ls := res.ls, holds := res.holds, outcome := hout }⟩

end QpackRefines
