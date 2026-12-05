module

public import QpackProofs.Lemmas.Resolve
public import QpackProofs.Lemmas.Lines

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
set_option linter.unusedSectionVars false

theorem resolve_line_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (wire : List U8) (rep : decoder.Representation) (spec : Qpack.Rep)
    (hr : RepHolds wire rep spec) (hb : RepBounded (2 ^ 62 - 1) spec)
    (p : decoder.Prefix) (hp : PrefixOk p) :
    ∃ r, decoder.Decoder.resolve_line so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d rep p = ok r ∧
      match r with
      | .Ok (pair, never, n) => ∃ line a,
          Qpack.resolveRep st.table p.required.val p.base.val spec = .ok (line, a) ∧
          PieceHolds wire d.table pair.name line.name ∧ PieceHolds wire d.table pair.value line.value ∧
          never = line.neverIndex ∧ n.val = needOf a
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
      obtain ⟨e, a, he, hn, hv, hnv⟩ := hrv
      refine ⟨_, rfl, ⟨e.name, e.value, false⟩, a, ?_, hn, hv, rfl, hnv⟩
      simp only [Qpack.resolveRep, he]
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
      obtain ⟨e, a, he, hn, _, hnv⟩ := hrv
      refine ⟨_, rfl, ⟨e.name, v, never⟩, a, ?_, hn, hvt, rfl, hnv⟩
      simp only [Qpack.resolveRep, he]
    | Err s =>
      refine ⟨_, rfl, ?_⟩
      simp only [Qpack.resolveRep, hrv]
  | Literal never nm value =>
    obtain ⟨n, v, hn, hv, rfl⟩ := hr
    exact ⟨_, rfl, ⟨n, v, never⟩, none, rfl, hn, hv, rfl, rfl⟩


abbrev limsOf (d : decoder.Decoder O R S H) : Qpack.Limits := limitsOf d.limits

/-- One representation at `here`. -/
theorem line_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (body : Slice U8) (hb : 2 * body.val.length ≤ Usize.max) (here : Usize)
    (hat : here.val < body.val.length) (p : decoder.Prefix)
    (hp : PrefixOk p) (carrier : decoder.Carrier) (out : decoder.Lines LO LL)
    (ls : List Qpack.FieldLine) (ho : LinesHolds out ls) :
    ∃ r out', decoder.Decoder.line so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body here p carrier out = ok (r, out') ∧
      match r with
      | .Ok (next, n) => ∃ rep line a,
          Qpack.parseRep (limsOf d) (octs (body.val.drop here.val)) =
            .ok (rep, octs (body.val.drop next.val)) ∧
          Qpack.resolveRep st.table p.required.val p.base.val rep = .ok (line, a) ∧
          n.val = needOf a ∧ LinesHolds out' (ls ++ [line]) ∧ out'.budget = out.budget ∧
          linesSize ls + lineSize line ≤ out.budget.val ∧
          here.val < next.val ∧ next.val ≤ body.val.length
      | .Err (.Failed s) => out'.budget = out.budget ∧ ∃ ls', LinesHolds out' ls' ∧
          (match Qpack.parseRep (limsOf d) (octs (body.val.drop here.val)) with
           | .error f => scopeError s = Qpack.sectionFail f (isRequest carrier)
           | .ok (rep, _) => Qpack.resolveRep st.table p.required.val p.base.val rep =
               .error (scopeError s))
      | .Err .TooLarge => out' = out ∧ ∃ rep rest line a,
          Qpack.parseRep (limsOf d) (octs (body.val.drop here.val)) = .ok (rep, rest) ∧
          Qpack.resolveRep st.table p.required.val p.base.val rep = .ok (line, a) ∧
          out.budget.val < linesSize ls + lineSize line := by
  unfold decoder.Decoder.line
  obtain ⟨r, hr, hrv⟩ := read_representation_spec d.limits hd.limits body hb here hat
  simp only [hr, bind_ok]
  cases r with
  | Err f =>
    obtain ⟨s, hs, hsv⟩ := section_fail_spec f carrier
    simp only [hs, bind_ok]
    refine ⟨.Err (.Failed s), _, rfl, rfl, ls, ho, ?_⟩
    rw [hrv]
    exact hsv
  | Ok q =>
    obtain ⟨rep, next⟩ := q
    obtain ⟨spec, hparse, hrep, hlt, hle⟩ := hrv
    have hbd : RepBounded (2 ^ 62 - 1) spec := parseRep_bounded hparse
    obtain ⟨r2, hr2, hr2v⟩ := resolve_line_spec d st hd body.val rep spec hrep hbd p hp
    simp only [uncurry_apply_pair, hr2, bind_ok]
    cases r2 with
    | Err s =>
      refine ⟨.Err (.Failed s), _, rfl, rfl, ls, ho, ?_⟩
      simp only [hparse]
      exact hr2v
    | Ok q2 =>
      obtain ⟨pair, never, n⟩ := q2
      obtain ⟨line, a, hres, hn, hv, hnever, hnv⟩ := hr2v
      obtain ⟨r3, out1, hput, hputv⟩ := put_spec out ls ho pair never body d.table
        line.name line.value hn hv
      have hline : (⟨line.name, line.value, never⟩ : Qpack.FieldLine) = line := by
        rw [hnever]
      rw [hline] at hputv
      simp only [uncurry_apply_pair, hput, bind_ok]
      cases r3 with
      | Ok u =>
        obtain ⟨hfit, hholds, hbud⟩ := hputv
        exact ⟨.Ok (next, n), _, rfl, spec, line, a, hparse, hres, hnv, hholds, hbud, hfit, hlt, hle⟩
      | Err e =>
        obtain ⟨rfl, hover, rfl⟩ := hputv
        exact ⟨.Err .TooLarge, _, rfl, rfl, spec, _, line, a, hparse, hres, hover⟩


/-- What `decode_lines` may give, against `Qpack.decodeLines`. -/
def LinesOutcome (lim : Qpack.Limits) (t : Qpack.DynTable) (ric base : Nat) (req : Bool)
    (bytes : Qpack.Bytes) (budget : Nat) (ls : List Qpack.FieldLine) :
    core.result.Result U64 decoder.Fault → Prop
  | .Ok n => Qpack.decodeLines lim t ric base bytes req = .ok (ls, n.val) ∧ linesSize ls ≤ budget
  | .Err (.Failed s) => Qpack.decodeLines lim t ric base bytes req = .error (scopeError s)
  | .Err .TooLarge => Exceeds lim t ric base budget bytes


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
      ∃ r out', decoder.Decoder.decode_lines_loop so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out here need = ok (r, out') ∧
        out'.budget = out.budget ∧ ∃ ls, LinesHolds out' ls ∧
        LinesOutcome (limsOf d) st.table p.required.val p.base.val (isRequest carrier)
          (octs body.val) out.budget.val ls r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro here need out acc hle hk ho hneed htrail hgo
  obtain ⟨fuel, hfuel, hdec⟩ := hgo
  rw [decoder.Decoder.decode_lines_loop]
  by_cases hlt : here < Slice.len body
  · simp only [hlt, ↓reduceIte]
    have hlt' : here.val < body.val.length := by
      have := (UScalar.lt_equiv _ _).mp hlt; simpa using this
    obtain ⟨r, out1, hline, hlv⟩ := line_spec d st hd body hb here hlt' p hp carrier out acc ho
    simp only [hline, bind_ok]
    have hne : octs (body.val.drop here.val) ≠ [] := by
      simp [octs]; omega
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
      have : 0 < (octs (body.val.drop here.val)).length := List.length_pos_of_ne_nil hne
      omega⟩
    cases r with
    | Ok q =>
      obtain ⟨next, n⟩ := q
      obtain ⟨rep, line, a, hparse, hres, hn, hholds, hbud, hfit, hnext, hnle⟩ := hlv
      have hgo := go_cons _ _ _ _ (isRequest carrier) f acc.reverse need.val _ _ rep line a hne
        hparse hres
      have hrev : line :: acc.reverse = (acc ++ [line]).reverse := by simp
      rw [hrev] at hgo
      have hnr : n.val ≤ p.required.val := by
        rw [hn]
        cases a with
        | none => simp [needOf]
        | some a =>
          simp only [needOf]
          have := resolveRep_lt hres; omega
      by_cases hgt : n > need
      · simp only [uncurry_apply_pair, hgt, ↓reduceIte]
        have hm : max need.val (needOf a) = n.val := by
          have := (UScalar.lt_equiv _ _).mp hgt; rw [← hn]; omega
        rw [hm] at hgo
        obtain ⟨r, out2, hl, hb2, ls, hls, hout⟩ := ih (body.val.length - next.val) (by omega)
          next n out1 (acc ++ [line]) hnle rfl hholds hnr (htrail.snoc hparse hres)
          ⟨f, by have := parseRep_shorter hparse; omega, by rw [hdec, hgo]⟩
        exact ⟨r, out2, hl, by rw [hb2, hbud], ls, hls, by rw [← hbud]; exact hout⟩
      · simp only [uncurry_apply_pair, hgt, ↓reduceIte]
        have hm : max need.val (needOf a) = need.val := by
          have : ¬ need.val < n.val := fun x => hgt ((UScalar.lt_equiv _ _).mpr x)
          rw [← hn]; omega
        rw [hm] at hgo
        obtain ⟨r, out2, hl, hb2, ls, hls, hout⟩ := ih (body.val.length - next.val) (by omega)
          next need out1 (acc ++ [line]) hnle rfl hholds hneed (htrail.snoc hparse hres)
          ⟨f, by have := parseRep_shorter hparse; omega, by rw [hdec, hgo]⟩
        exact ⟨r, out2, hl, by rw [hb2, hbud], ls, hls, by rw [← hbud]; exact hout⟩
    | Err e =>
      cases e with
      | Failed s =>
        obtain ⟨hbud, ls, hls, hm⟩ := hlv
        refine ⟨_, _, rfl, hbud, ls, hls, ?_⟩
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
        obtain ⟨hsame, rep, rest, line, a, hparse, hres, hover⟩ := hlv
        refine ⟨_, _, rfl, by rw [hsame], acc, by rw [hsame]; exact ho, ?_⟩
        simp only [LinesOutcome]
        have hfits : linesSize acc ≤ out.budget.val := by
          rw [← ho.charged]; exact ho.fits
        exact htrail.exceeds _ hfits (.here hparse hres (by omega))
  · simp only [hlt, ↓reduceIte]
    have heq : here.val = body.val.length := by
      have : ¬ here.val < body.val.length := fun x => hlt ((UScalar.lt_equiv _ _).mpr (by
        simpa using x))
      omega
    have hnil : octs (body.val.drop here.val) = [] := by simp [octs, heq]
    rw [hnil] at hdec hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    rw [go_nil, List.reverse_reverse] at hdec
    refine ⟨_, _, rfl, rfl, acc, ho, hdec, ?_⟩
    rw [← ho.charged]; exact ho.fits


/-- Section 4.5: the representations of `body`, against `Qpack.decodeLines`. -/
theorem decode_lines_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (body : Slice U8) (hb : 2 * body.val.length ≤ Usize.max) (p : decoder.Prefix) (hp : PrefixOk p) (carrier : decoder.Carrier)
    (out : decoder.Lines LO LL) (hs : Storage out) :
    ∃ r out', decoder.Decoder.decode_lines so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out = ok (r, out') ∧
      out'.budget = out.budget ∧ ∃ ls, LinesHolds out' ls ∧
      LinesOutcome (limsOf d) st.table p.required.val p.base.val (isRequest carrier)
        (octs body.val) out.budget.val ls r := by
  unfold decoder.Decoder.decode_lines
  obtain ⟨o1, hc, ho1, hb1, -, -⟩ := clear_spec out hs
  simp only [hc, bind_ok]
  obtain ⟨r, out2, hl, hb2, ls, hls, hout⟩ := decode_lines_loop_spec d st hd body hb p hp carrier
    body.val.length 0#usize 0#u64 o1 [] (by simp) (by simp) ho1 (by simp) .nil
    ⟨body.val.length + 1, by simp [octs], by simp [Qpack.decodeLines, octs]⟩
  exact ⟨r, out2, hl, by rw [hb2, hb1], ls, hls, by rw [← hb1]; exact hout⟩

/-- What `decode_body` may give, against `Qpack.decodeBody`. -/
def BodyOutcome (lim : Qpack.Limits) (pol : Qpack.DecoderPolicy) (t : Qpack.DynTable)
    (ric base : Nat) (req : Bool) (bytes : Qpack.Bytes) (budget : Nat)
    (ls : List Qpack.FieldLine) : decoder.Outcome → Prop
  | .Decoded r => r.val = ric ∧ Qpack.decodeBody lim pol t ric base bytes req = .decoded ric ls ∧
      linesSize ls ≤ budget
  | .Failed s => Qpack.decodeBody lim pol t ric base bytes req = .error (scopeError s)
  | .TooLarge => Exceeds lim t ric base budget bytes
  | _ => False

theorem decode_body_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (body : Slice U8) (hb : 2 * body.val.length ≤ Usize.max) (p : decoder.Prefix) (hp : PrefixOk p) (carrier : decoder.Carrier)
    (out : decoder.Lines LO LL) (hs : Storage out) :
    ∃ o out', decoder.Decoder.decode_body so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d body p carrier out = ok (o, out') ∧
      out'.budget = out.budget ∧ ∃ ls, LinesHolds out' ls ∧
      BodyOutcome (limsOf d) (policyOf d.excess) st.table p.required.val p.base.val
        (isRequest carrier) (octs body.val) out.budget.val ls o := by
  unfold decoder.Decoder.decode_body
  obtain ⟨r, out1, hl, hb, ls, hls, hout⟩ := decode_lines_spec d st hd body hb p hp carrier out hs
  simp only [hl, bind_ok, uncurry_apply_pair]
  cases r with
  | Ok need =>
    obtain ⟨hdec, hfit⟩ := hout
    simp only [BodyOutcome, Qpack.decodeBody, hdec]
    by_cases hgt : p.required > need
    · simp only [hgt, ↓reduceIte]
      have hgt' := (UScalar.lt_equiv _ _).mp hgt
      cases hx : d.excess with
      | Accept =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, rfl, hb, ls, hls, rfl, ?_, hfit⟩
        simp [policyOf]
      | Reject =>
        simp only [bind_ok, ↓reduceIte]
        refine ⟨_, _, rfl, hb, ls, hls, ?_⟩
        simp only [policyOf]
        rw [ite_eq_left (by simp; omega)]
        rfl
    · simp only [hgt, ↓reduceIte]
      have hle : ¬ need.val < p.required.val := fun x => hgt ((UScalar.lt_equiv _ _).mpr x)
      refine ⟨_, _, rfl, hb, ls, hls, rfl, ?_, hfit⟩
      rw [ite_eq_right (by simp; omega)]
  | Err f =>
    cases f with
    | Failed s =>
      refine ⟨_, _, rfl, hb, ls, hls, ?_⟩
      simp only [BodyOutcome, Qpack.decodeBody]
      simp only [LinesOutcome] at hout
      rw [hout]
    | TooLarge => exact ⟨_, _, rfl, hb, ls, hls, hout⟩

end QpackRefines
