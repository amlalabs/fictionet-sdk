import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Effect.Responder.Resolve.Unsupported

/-! # `Server::reply_to`, the one place proofs read it

Answers the query `query` that came on `on`, into `out`, truncated as
`truncate` says: `answer` and `answer_truncated` are this call. A message shorter
than a header or with QR set is dropped. A query with an OPCODE other than
QUERY goes to `unsupported`, one the reader refused to `error` with FORMERR. A whole
query without exactly one question is FORMERR (BADVERS with no question and
an EDNS version other than 0); one whose question name does not expand into
the stage is dropped. Then BADVERS for an EDNS version other than 0,
REFUSED for AXFR and IXFR (RFC 1034 4.3.5), and otherwise the question
echoed and answered by `standard`.

`Head` is the header test and the read; `Whole` adds the OPCODE, the whole
read and the EDNS version; `Expanded` the question's name in the stage. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The RCODE of a whole query without exactly one question. -/
def countRcode (qdcount : Std.U16) (versionOk : Bool) : Std.U16 :=
  if qdcount = 0#u16 then (if versionOk then responder.write.FORMERR else responder.write.BADVERS)
  else responder.write.FORMERR

/-- Whether the header test drops the message: shorter than a header, or QR
set (the third octet, `flags`, at 128 or above). -/
def shortB (query : Slice U8) (flags : Std.U8) : Bool :=
  (Slice.len query < 12#usize) || (flags >= 128#u8)

/-- AXFR or IXFR. -/
def transferB (kind : Std.U16) : Bool := (kind = 251#u16) || (kind = 252#u16)

variable {M Z R B O S X : Type}

namespace ReplyTo

/-- The header test passed (the third octet `flags`) and the reader read `q`. -/
structure Head (query : Slice U8) (flags : Std.U8) (q : responder.read.Query) : Prop where
  octet : responder.names.octet query 2#usize = ok flags
  kept : shortB query flags = false
  read : responder.read.read query = ok q

/-- A whole standard query `q` (OPCODE `op`), its OPT read as `o` and `vok`. -/
structure Whole (query : Slice U8) (flags : Std.U8) (q : responder.read.Query) (op : Std.U16)
    (o : Option responder.read.Opt) (vok : Bool) : Prop where
  head : Head query flags q
  opcode : responder.read.Query.opcode q = ok op
  isQuery : op = 0#u16
  whole : q.whole = true
  version : Version q o vok

/-- The one question `asked`, the empty reply, its ANY policy `aa`, and its
name expanded into the stage (`st` lent out and handed back as `st1`, the
length as `o1`). -/
structure Expanded (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (on : responder.Transport) (query : Slice U8) (q : responder.read.Query)
    (asked : responder.read.Asked) (reply : responder.write.Reply)
    (aa : responder.write.AnyAnswer) (st : Slice U8) (back : Slice U8 → S) (st1 : Slice U8)
    (o1 : Option Usize) : Prop where
  one : q.qdcount = 1#u16
  first : q.first = some asked
  empty : responder.write.Reply.empty (core.option.Option.is_some q.opt) = ok reply
  any : responder.write.AnyAnswer.on on = ok aa
  view : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (st, back)
  expand : responder.read.expand query asked.name.start st 0#usize = ok (o1, st1)

/-- What a run of `reply_to` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (on : responder.Transport) (truncate : responder.Truncate) (query out : Slice U8) (ask : responder.Ask) :
    responder.Outcome × responder.Server M Z R B O S X × Slice U8 → Prop
  | dropped {flags : Std.U8} (octet : responder.names.octet query 2#usize = ok flags)
      (short : shortB query flags = true) :
      Run MI s on truncate query out ask (.Dropped, s, out)
  | unsupported {flags : Std.U8} {q : responder.read.Query} {op : Std.U16}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (head : Head query flags q) (opcode : responder.read.Query.opcode q = ok op)
      (notQuery : op ≠ 0#u16)
      (unsup : responder.resolve.Server.unsupported MI s q on truncate out = ok res) :
      Run MI s on truncate query out ask res
  | malformed {flags : Std.U8} {q : responder.read.Query} {op : Std.U16}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (head : Head query flags q) (opcode : responder.read.Query.opcode q = ok op)
      (isQuery : op = 0#u16) (notWhole : q.whole = false)
      (mal : responder.resolve.Server.error MI s q query responder.write.FORMERR on truncate out = ok res) :
      Run MI s on truncate query out ask res
  | count {flags : Std.U8} {q : responder.read.Query} {op : Std.U16} {o : Option responder.read.Opt}
      {vok : Bool} {r : responder.write.Reply}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (whole : Whole query flags q op o vok) (notOne : q.qdcount ≠ 1#u16)
      (empty : responder.write.Reply.empty (core.option.Option.is_some q.opt) = ok r)
      (fin : responder.write.Server.finish MI s { q with opt := o }
        { r with rcode := countRcode q.qdcount vok } on truncate out = ok res) :
      Run MI s on truncate query out ask res
  | noQuestion {flags : Std.U8} {q : responder.read.Query} {op : Std.U16}
      {o : Option responder.read.Opt} {vok : Bool}
      (whole : Whole query flags q op o vok) (one : q.qdcount = 1#u16) (noFirst : q.first = none) :
      Run MI s on truncate query out ask (.Dropped, s, out)
  | unexpanded {flags : Std.U8} {q : responder.read.Query} {op : Std.U16}
      {o : Option responder.read.Opt} {vok : Bool} {asked : responder.read.Asked}
      {reply : responder.write.Reply} {aa : responder.write.AnyAnswer} {st st1 : Slice U8}
      {back : Slice U8 → S}
      (whole : Whole query flags q op o vok)
      (expanded : Expanded MI s on query q asked reply aa st back st1 none) :
      Run MI s on truncate query out ask
        (.Dropped, { s with arenas := { s.arenas with stage := back st1 } }, out)
  | badVersion {flags : Std.U8} {q : responder.read.Query} {op : Std.U16}
      {o : Option responder.read.Opt} {vok : Bool} {asked : responder.read.Asked}
      {reply : responder.write.Reply} {aa : responder.write.AnyAnswer} {st st1 : Slice U8}
      {back : Slice U8 → S} {len : Usize}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (whole : Whole query flags q op o vok) (versionBad : vok = false)
      (expanded : Expanded MI s on query q asked reply aa st back st1 (some len))
      (fin : responder.write.Server.finish MI { s with arenas := { s.arenas with stage := back st1 } }
        { q with opt := o }
        { reply with
            rcode := responder.write.BADVERS,
            echo := true,
            qname_len := len,
            qtype := asked.kind,
            qclass := asked.class,
            staged := len,
            any := aa } on truncate out = ok res) :
      Run MI s on truncate query out ask res
  | transfer {flags : Std.U8} {q : responder.read.Query} {op : Std.U16}
      {o : Option responder.read.Opt} {vok : Bool} {asked : responder.read.Asked}
      {reply : responder.write.Reply} {aa : responder.write.AnyAnswer} {st st1 : Slice U8}
      {back : Slice U8 → S} {len : Usize}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (whole : Whole query flags q op o vok) (versionOk : vok = true)
      (expanded : Expanded MI s on query q asked reply aa st back st1 (some len))
      (xfr : transferB asked.kind = true)
      (fin : responder.write.Server.finish MI { s with arenas := { s.arenas with stage := back st1 } }
        { q with opt := o }
        { reply with
            rcode := responder.write.REFUSED,
            echo := true,
            qname_len := len,
            qtype := asked.kind,
            qclass := asked.class,
            staged := len,
            any := aa } on truncate out = ok res) :
      Run MI s on truncate query out ask res
  | standard {flags : Std.U8} {q : responder.read.Query} {op : Std.U16}
      {o : Option responder.read.Opt} {vok : Bool} {asked : responder.read.Asked}
      {reply : responder.write.Reply} {aa : responder.write.AnyAnswer} {st st1 : Slice U8}
      {back : Slice U8 → S} {len : Usize}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (whole : Whole query flags q op o vok) (versionOk : vok = true)
      (expanded : Expanded MI s on query q asked reply aa st back st1 (some len))
      (notXfr : transferB asked.kind = false)
      (std : responder.resolve.Server.standard MI
        { s with arenas := { s.arenas with stage := back st1 } } { q with opt := o }
        { reply with
            echo := true,
            qname_len := len,
            qtype := asked.kind,
            qclass := asked.class,
            staged := len,
            any := aa } on truncate out ask = ok res) :
      Run MI s on truncate query out ask res

variable {MI : responder.Memory M Z R B O S X}

private theorem short_eq (query : Slice U8) (flags : Std.U8) :
    ((Slice.len query < 12#usize) || (flags >= 128#u8)) = shortB query flags := rfl

private theorem transfer_eq (kind : Std.U16) :
    ((kind = 251#u16) || (kind = 252#u16)) = transferB kind := rfl

/-- Forgetting the optional question leaves the underlying result unchanged. -/
private theorem forget_question {A B C D : Type} (answer : Result (A × B × C)) (asked : D) :
    (do
      let ((o, _), s, out) ← (do
        let (a, b, c) ← answer
        ok ((a, asked), b, c))
      ok (o, s, out)) = answer := by
  rw [Aeneas.Std.bind_assoc]
  refine Eq.trans ?_ (show (answer >>= fun x => ok x) = answer from Aeneas.Std.bind_pure _)
  apply congrArg (Aeneas.Std.bind answer)
  funext x
  rcases x with ⟨_, _, _⟩
  simp only [uncurry_apply_pair, bind_ok]

private theorem count_ok (qdcount : Std.U16) (vok : Bool) :
    (if qdcount = 0#u16 then (if vok then ok responder.write.FORMERR else ok responder.write.BADVERS)
      else ok responder.write.FORMERR : Result Std.U16) = ok (countRcode qdcount vok) := by
  unfold countRcode; split <;> (try split) <;> rfl

set_option hygiene false in
/-- `reply_to` up to the OPCODE test, off a `Head` named `head`. -/
local macro "head_mpr" : tactic => `(tactic| (
    rw [head.octet, bind_ok, short_eq, head.kept]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [head.read, bind_ok]))

set_option hygiene false in
/-- `reply_to` past the EDNS version, off a `Whole` named `whole`; `q.opt` is
rewritten in `empty` and in `fin` too. -/
local macro "whole_mpr" : tactic => `(tactic| (
    have head := whole.head
    head_mpr
    have hq : (op != 0#u16) = false := by simp [whole.isQuery]
    rw [whole.opcode, bind_ok]
    simp only [hq, Bool.false_eq_true, ↓reduceIte, eq_true whole.whole]
    have version := whole.version
    rcases version with ⟨noOpt⟩ | ⟨hasOpt, ver⟩
    all_goals (first
      | simp only [noOpt, bind_ok, uncurry_apply_pair, Bool.true_eq_false] at *
      | simp only [hasOpt, ver, bind_ok, uncurry_apply_pair] at *)))

theorem of_run {s : responder.Server M Z R B O S X} {on : responder.Transport} {truncate : responder.Truncate} {query out : Slice U8}
    {ask : responder.Ask} {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
    (run : Run MI s on truncate query out ask res) :
    responder.resolve.Server.reply_to MI s on truncate query out ask = ok res := by
  unfold responder.resolve.Server.reply_to responder.resolve.Server.respond
  match run with
  | .dropped (octet := octet) (short := short) .. =>
    rw [octet, bind_ok, short_eq, short]
    simp only [↓reduceIte, bind_ok, uncurry_apply_pair]
  | .unsupported (op := op) (head := head) (opcode := opcode) (notQuery := notQuery) (unsup := unsup) .. =>
    head_mpr
    have hq : (op != 0#u16) = true := by simp [notQuery]
    simp only [opcode, bind_ok, hq, ↓reduceIte, forget_question]
    exact unsup
  | .malformed (op := op) (head := head) (opcode := opcode) (isQuery := isQuery) (notWhole := notWhole) (mal := mal) .. =>
    head_mpr
    have hq : (op != 0#u16) = false := by simp [isQuery]
    simp only [opcode, bind_ok, hq, Bool.false_eq_true, ↓reduceIte, notWhole, forget_question]
    exact mal
  | .count (q := q) (op := op) (vok := vok) (whole := whole) (notOne := notOne) (empty := empty) (fin := fin) .. =>
    have hc := count_ok q.qdcount vok
    whole_mpr
    all_goals
      have hn : (q.qdcount != 1#u16) = true := by simp [notOne]
      rw [hc]
      simp only [eq_true hn, ite_true, bind_ok, empty, forget_question]
      exact fin
  | .noQuestion (q := q) (op := op) (whole := whole) (one := one) (noFirst := noFirst) .. =>
    whole_mpr
    all_goals
      have hn : (q.qdcount != 1#u16) = false := by simp [one]
      simp only [hn, Bool.false_eq_true, ↓reduceIte, noFirst, bind_ok, uncurry_apply_pair]
  | .unexpanded (q := q) (op := op) (whole := whole) (expanded := expanded) .. =>
    have one := expanded.one; have first := expanded.first; have empty := expanded.empty
    have any := expanded.any; have view := expanded.view; have expand := expanded.expand
    whole_mpr
    all_goals
      have hn : (q.qdcount != 1#u16) = false := by simp [one]
      simp only [hn, Bool.false_eq_true, ↓reduceIte, first, empty, any, view, expand, bind_ok,
        uncurry_apply_pair]
  | .badVersion (q := q) (op := op) (whole := whole) (versionBad := versionBad) (expanded := expanded) (fin := fin) .. =>
    have one := expanded.one; have first := expanded.first; have empty := expanded.empty
    have any := expanded.any; have view := expanded.view; have expand := expanded.expand
    whole_mpr
    all_goals
      have hn : (q.qdcount != 1#u16) = false := by simp [one]
      simp only [hn, Bool.false_eq_true, ↓reduceIte, first, empty, any, view, expand, bind_ok,
        uncurry_apply_pair, versionBad, Bool.false_eq_true, forget_question]
      rw [← first]; exact fin
  | .transfer (q := q) (op := op) (whole := whole) (versionOk := versionOk) (expanded := expanded) (xfr := xfr) (fin := fin) .. =>
    have one := expanded.one; have first := expanded.first; have empty := expanded.empty
    have any := expanded.any; have view := expanded.view; have expand := expanded.expand
    whole_mpr
    all_goals
      have hn : (q.qdcount != 1#u16) = false := by simp [one]
      simp only [hn, Bool.false_eq_true, ↓reduceIte, first, empty, any, view, expand, bind_ok,
        uncurry_apply_pair, versionOk, eq_self_iff_true, ite_true, ↓reduceIte]
      rw [transfer_eq, xfr]
      simp only [↓reduceIte, forget_question]
      rw [← first]; exact fin
  | .standard (q := q) (op := op) (whole := whole) (versionOk := versionOk) (expanded := expanded) (notXfr := notXfr) (std := std) .. =>
    have one := expanded.one; have first := expanded.first; have empty := expanded.empty
    have any := expanded.any; have view := expanded.view; have expand := expanded.expand
    whole_mpr
    all_goals
      have hn : (q.qdcount != 1#u16) = false := by simp [one]
      simp only [hn, Bool.false_eq_true, ↓reduceIte, first, empty, any, view, expand, bind_ok,
        uncurry_apply_pair, versionOk, eq_self_iff_true, ite_true, ↓reduceIte]
      rw [transfer_eq, notXfr]
      simp only [Bool.false_eq_true, ↓reduceIte, forget_question]
      rw [← first]; exact std

theorem to_run {s : responder.Server M Z R B O S X} {on : responder.Transport} {truncate : responder.Truncate} {query out : Slice U8}
    {ask : responder.Ask} {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
    (h : responder.resolve.Server.reply_to MI s on truncate query out ask = ok res) :
    Run MI s on truncate query out ask res := by
  simp only [responder.resolve.Server.reply_to, responder.resolve.Server.respond, Aeneas.Std.bind_assoc] at h
  obtain ⟨flags, octet, h⟩ := bind_inv h
  rw [short_eq] at h
  cases hs : shortB query flags
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc] at h
    obtain ⟨q, read, h⟩ := bind_inv h
    have head : Head query flags q := { octet := octet, kept := hs, read := read }
    obtain ⟨op, opcode, h⟩ := bind_inv h
    by_cases isQuery : op = 0#u16
    · have hq : (op != 0#u16) = false := by simp [isQuery]
      simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      cases hw : q.whole
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, forget_question] at h
        exact .malformed head opcode isQuery hw h
      · simp only [hw, ↓reduceIte, Aeneas.Std.bind_assoc] at h
        obtain ⟨⟨o, vok⟩, hv, h⟩ := bind_inv h
        have version : Version q o vok := by
          cases hopt : q.opt with
          | none =>
            simp only [hopt] at hv
            obtain ⟨rfl, rfl⟩ := pair_inj hv
            exact .none hopt
          | some o1 =>
            simp only [hopt] at hv
            obtain ⟨v, ver, hv⟩ := bind_inv hv
            obtain ⟨rfl, rfl⟩ := pair_inj hv
            rw [← hopt]; exact .some hopt ver
        have whole : Whole query flags q op o vok :=
          { head := head, opcode := opcode, isQuery := isQuery, whole := hw, version := version }
        simp only [uncurry_apply_pair] at h
        by_cases one : q.qdcount = 1#u16
        · have hn : (q.qdcount != 1#u16) = false := by simp [one]
          simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
          cases hf : q.first with
          | none =>
            simp only [hf, bind_ok, uncurry_apply_pair] at h
            rw [← DnsEffect.Lib.ok_inj h]
            exact .noQuestion whole one hf
          | some asked =>
            simp only [hf, Aeneas.Std.bind_assoc] at h
            obtain ⟨reply, empty, h⟩ := bind_inv h
            obtain ⟨aa, any, h⟩ := bind_inv h
            obtain ⟨⟨st, back⟩, view, h⟩ := bind_inv h
            simp only [uncurry_apply_pair, Aeneas.Std.bind_assoc] at h
            obtain ⟨⟨o1, st1⟩, expand, h⟩ := bind_inv h
            have expanded : Expanded MI s on query q asked reply aa st back st1 o1 :=
              { one := one, first := hf, empty := empty, any := any, view := view, expand := expand }
            simp only [uncurry_apply_pair] at h
            cases o1 with
            | none =>
              simp only [bind_ok, uncurry_apply_pair] at h
              rw [← DnsEffect.Lib.ok_inj h]
              exact .unexpanded whole expanded
            | some len =>
              simp only at h
              cases hv : vok
              · simp only [hv, Bool.false_eq_true, ↓reduceIte, forget_question] at h
                exact .badVersion whole hv expanded h
              · simp only [hv, ↓reduceIte] at h
                rw [transfer_eq] at h
                cases hx : transferB asked.kind
                · simp only [hx, Bool.false_eq_true, ↓reduceIte, forget_question] at h
                  exact .standard whole hv expanded hx h
                · simp only [hx, ↓reduceIte, forget_question] at h
                  exact .transfer whole hv expanded hx h
        · have hn : (q.qdcount != 1#u16) = true := by simp [one]
          simp only [hn, ↓reduceIte, count_ok, bind_ok, Aeneas.Std.bind_assoc] at h
          obtain ⟨r, empty, h⟩ := bind_inv h
          rw [← Aeneas.Std.bind_assoc, forget_question] at h
          exact .count whole one empty h
    · have hq : (op != 0#u16) = true := by simp [isQuery]
      simp only [hq, ↓reduceIte, forget_question] at h
      exact .unsupported head opcode isQuery h
  · simp only [hs, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
    rw [← DnsEffect.Lib.ok_inj h]
    exact .dropped octet hs

end ReplyTo

/-- The effect lemma of `reply_to`. -/
theorem reply_to_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (on : responder.Transport) (truncate : responder.Truncate) (query out : Slice U8) (ask : responder.Ask)
    (res : responder.Outcome × responder.Server M Z R B O S X × Slice U8) :
    responder.resolve.Server.reply_to MI s on truncate query out ask = ok res ↔
      ReplyTo.Run MI s on truncate query out ask res :=
  ⟨ReplyTo.to_run, ReplyTo.of_run⟩

namespace ReplyTo

variable {MI : responder.Memory M Z R B O S X}

/-! Equations over whole `Result`s for the branches past the header test,
which the effect lemma over `ok` results cannot give. -/

theorem eq_unsupported {s : responder.Server M Z R B O S X} {on : responder.Transport} {truncate : responder.Truncate}
    {query out : Slice U8} {ask : responder.Ask} {flags : Std.U8} {q : responder.read.Query}
    {op : Std.U16} (head : Head query flags q) (opcode : responder.read.Query.opcode q = ok op)
    (notQuery : op ≠ 0#u16) :
    responder.resolve.Server.reply_to MI s on truncate query out ask =
      responder.resolve.Server.unsupported MI s q on truncate out := by
  unfold responder.resolve.Server.reply_to responder.resolve.Server.respond
  rw [head.octet, bind_ok, short_eq, head.kept]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [head.read, bind_ok]
  have hq : (op != 0#u16) = true := by simp [notQuery]
  simp only [opcode, bind_ok, hq, ↓reduceIte, forget_question]

theorem eq_malformed {s : responder.Server M Z R B O S X} {on : responder.Transport} {truncate : responder.Truncate}
    {query out : Slice U8} {ask : responder.Ask} {flags : Std.U8} {q : responder.read.Query}
    {op : Std.U16} (head : Head query flags q) (opcode : responder.read.Query.opcode q = ok op)
    (isQuery : op = 0#u16) (notWhole : q.whole = false) :
    responder.resolve.Server.reply_to MI s on truncate query out ask =
      responder.resolve.Server.error MI s q query responder.write.FORMERR on truncate out := by
  unfold responder.resolve.Server.reply_to responder.resolve.Server.respond
  rw [head.octet, bind_ok, short_eq, head.kept]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [head.read, bind_ok]
  have hq : (op != 0#u16) = false := by simp [isQuery]
  simp only [opcode, bind_ok, hq, Bool.false_eq_true, ↓reduceIte, notWhole, forget_question]

set_option hygiene false in
/-- `reply_to` past the EDNS version, off a `Whole` named `whole`. -/
local macro "whole_eq" : tactic => `(tactic| (
    unfold responder.resolve.Server.reply_to responder.resolve.Server.respond
    rw [whole.head.octet, bind_ok, short_eq, whole.head.kept]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [whole.head.read, bind_ok]
    have hq : (op != 0#u16) = false := by simp [whole.isQuery]
    rw [whole.opcode, bind_ok]
    simp only [hq, Bool.false_eq_true, ↓reduceIte, eq_true whole.whole]
    have version := whole.version
    rcases version with ⟨noOpt⟩ | ⟨hasOpt, ver⟩
    all_goals (first
      | simp only [noOpt, bind_ok, uncurry_apply_pair, Bool.true_eq_false] at *
      | simp only [hasOpt, ver, bind_ok, uncurry_apply_pair] at *)))

/-- A whole query without exactly one question: `finish` of the empty reply
with `countRcode`. -/
theorem eq_count {s : responder.Server M Z R B O S X} {on : responder.Transport} {truncate : responder.Truncate}
    {query out : Slice U8} {ask : responder.Ask} {flags : Std.U8} {q : responder.read.Query}
    {op : Std.U16} {o : Option responder.read.Opt} {vok : Bool} {r : responder.write.Reply}
    (whole : Whole query flags q op o vok) (notOne : q.qdcount ≠ 1#u16)
    (empty : responder.write.Reply.empty (core.option.Option.is_some q.opt) = ok r) :
    responder.resolve.Server.reply_to MI s on truncate query out ask =
      responder.write.Server.finish MI s { q with opt := o }
        { r with rcode := countRcode q.qdcount vok } on truncate out := by
  have hc := count_ok q.qdcount vok
  whole_eq
  all_goals
    have hn : (q.qdcount != 1#u16) = true := by simp [notOne]
    rw [hc]
    simp only [eq_true hn, ite_true, bind_ok, empty, forget_question]

/-- One question staged as `len` octets and a VERSION other than 0: `finish`
of the BADVERS reply echoing the question. -/
theorem eq_badVersion {s : responder.Server M Z R B O S X} {on : responder.Transport} {truncate : responder.Truncate}
    {query out : Slice U8} {ask : responder.Ask} {flags : Std.U8} {q : responder.read.Query}
    {op : Std.U16} {o : Option responder.read.Opt} {vok : Bool} {asked : responder.read.Asked}
    {reply : responder.write.Reply} {aa : responder.write.AnyAnswer} {st st1 : Slice U8}
    {back : Slice U8 → S} {len : Usize}
    (whole : Whole query flags q op o vok) (versionBad : vok = false)
    (expanded : Expanded MI s on query q asked reply aa st back st1 (some len)) :
    responder.resolve.Server.reply_to MI s on truncate query out ask =
      responder.write.Server.finish MI { s with arenas := { s.arenas with stage := back st1 } }
        { q with opt := o }
        { reply with
            rcode := responder.write.BADVERS,
            echo := true,
            qname_len := len,
            qtype := asked.kind,
            qclass := asked.class,
            staged := len,
            any := aa } on truncate out := by
  have one := expanded.one; have first := expanded.first; have empty := expanded.empty
  have any := expanded.any; have view := expanded.view; have expand := expanded.expand
  whole_eq
  all_goals
    have hn : (q.qdcount != 1#u16) = false := by simp [one]
    simp only [hn, Bool.false_eq_true, ↓reduceIte, first, empty, any, view, expand, bind_ok,
      uncurry_apply_pair, versionBad, Bool.false_eq_true, forget_question]

/-- One question staged as `len` octets, VERSION 0, AXFR or IXFR: `finish`
of the REFUSED reply echoing the question. -/
theorem eq_transfer {s : responder.Server M Z R B O S X} {on : responder.Transport} {truncate : responder.Truncate}
    {query out : Slice U8} {ask : responder.Ask} {flags : Std.U8} {q : responder.read.Query}
    {op : Std.U16} {o : Option responder.read.Opt} {vok : Bool} {asked : responder.read.Asked}
    {reply : responder.write.Reply} {aa : responder.write.AnyAnswer} {st st1 : Slice U8}
    {back : Slice U8 → S} {len : Usize}
    (whole : Whole query flags q op o vok) (versionOk : vok = true)
    (expanded : Expanded MI s on query q asked reply aa st back st1 (some len))
    (xfr : transferB asked.kind = true) :
    responder.resolve.Server.reply_to MI s on truncate query out ask =
      responder.write.Server.finish MI { s with arenas := { s.arenas with stage := back st1 } }
        { q with opt := o }
        { reply with
            rcode := responder.write.REFUSED,
            echo := true,
            qname_len := len,
            qtype := asked.kind,
            qclass := asked.class,
            staged := len,
            any := aa } on truncate out := by
  have one := expanded.one; have first := expanded.first; have empty := expanded.empty
  have any := expanded.any; have view := expanded.view; have expand := expanded.expand
  whole_eq
  all_goals
    have hn : (q.qdcount != 1#u16) = false := by simp [one]
    simp only [hn, Bool.false_eq_true, ↓reduceIte, first, empty, any, view, expand, bind_ok,
      uncurry_apply_pair, versionOk, eq_self_iff_true, ite_true, ↓reduceIte]
    rw [transfer_eq, xfr]
    simp only [↓reduceIte, forget_question]

/-- One question staged as `len` octets, VERSION 0, not a transfer: `standard`
with the reply echoing the question. -/
theorem eq_standard {s : responder.Server M Z R B O S X} {on : responder.Transport} {truncate : responder.Truncate}
    {query out : Slice U8} {ask : responder.Ask} {flags : Std.U8} {q : responder.read.Query}
    {op : Std.U16} {o : Option responder.read.Opt} {vok : Bool} {asked : responder.read.Asked}
    {reply : responder.write.Reply} {aa : responder.write.AnyAnswer} {st st1 : Slice U8}
    {back : Slice U8 → S} {len : Usize}
    (whole : Whole query flags q op o vok) (versionOk : vok = true)
    (expanded : Expanded MI s on query q asked reply aa st back st1 (some len))
    (notXfr : transferB asked.kind = false) :
    responder.resolve.Server.reply_to MI s on truncate query out ask =
      responder.resolve.Server.standard MI
        { s with arenas := { s.arenas with stage := back st1 } } { q with opt := o }
        { reply with
            echo := true,
            qname_len := len,
            qtype := asked.kind,
            qclass := asked.class,
            staged := len,
            any := aa } on truncate out ask := by
  have one := expanded.one; have first := expanded.first; have empty := expanded.empty
  have any := expanded.any; have view := expanded.view; have expand := expanded.expand
  whole_eq
  all_goals
    have hn : (q.qdcount != 1#u16) = false := by simp [one]
    simp only [hn, Bool.false_eq_true, ↓reduceIte, first, empty, any, view, expand, bind_ok,
      uncurry_apply_pair, versionOk, eq_self_iff_true, ite_true, ↓reduceIte]
    rw [transfer_eq, notXfr]
    simp only [Bool.false_eq_true, ↓reduceIte, forget_question]

/-- The OPT a `Version` names is the query's own. -/
theorem _root_.DnsEffect.Responder.Resolve.Version.opt_eq {q : responder.read.Query}
    {o : Option responder.read.Opt} {vok : Bool} (v : Version q o vok) : o = q.opt := by
  cases v with
  | none noOpt => exact noOpt.symm
  | some _ _ => rfl

end ReplyTo

end DnsEffect.Responder.Resolve
