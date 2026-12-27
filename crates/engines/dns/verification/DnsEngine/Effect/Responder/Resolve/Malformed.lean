import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::malformed`, the one place proofs read it

A query the reader refused, with a whole header and QR clear: FORMERR (RFC
1035 4.1.1) from an empty reply (`Reply::empty`), with the one question of a
standard query echoed when the question section was read whole and its name
expands into the stage (`read::expand`), and OPT when the query carried one
(RFC 6891 7). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Whether `malformed` echoes the question: OPCODE QUERY (`op`), one
question, and every question read. -/
def echoB (q : responder.read.Query) (op : Std.U16) : Bool :=
  ((op = 0#u16) && (q.qdcount = 1#u16)) && (q.questions = UScalar.cast .Usize q.qdcount)

variable {M Z R B O S X : Type}

namespace Malformed

/-- What a run of `malformed` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (q : responder.read.Query) (query : Slice U8) (on : responder.Transport) (out : Slice U8) :
    responder.Outcome × responder.Server M Z R B O S X × Slice U8 → Prop
  | plain {r : responder.write.Reply} {op : Std.U16}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (empty : responder.write.Reply.empty q.opt_present = ok r)
      (opcode : responder.read.Query.opcode q = ok op) (noEcho : echoB q op = false)
      (fin : responder.write.Server.finish MI s q { r with rcode := responder.write.FORMERR } on out =
        ok res) :
      Run MI s q query on out res
  | noQuestion {r : responder.write.Reply} {op : Std.U16}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (empty : responder.write.Reply.empty q.opt_present = ok r)
      (opcode : responder.read.Query.opcode q = ok op) (echo : echoB q op = true)
      (noFirst : q.first = none)
      (fin : responder.write.Server.finish MI s { q with first := none }
        { r with rcode := responder.write.FORMERR } on out = ok res) :
      Run MI s q query on out res
  | unread {r : responder.write.Reply} {op : Std.U16} {asked : responder.read.Asked}
      {st st1 : Slice U8} {back : Slice U8 → S}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (empty : responder.write.Reply.empty q.opt_present = ok r)
      (opcode : responder.read.Query.opcode q = ok op) (echo : echoB q op = true)
      (first : q.first = some asked)
      (view : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (st, back))
      (expand : responder.read.expand query asked.name.start st 0#usize = ok (none, st1))
      (fin : responder.write.Server.finish MI { s with arenas := { s.arenas with stage := back st1 } } q
        { r with rcode := responder.write.FORMERR } on out = ok res) :
      Run MI s q query on out res
  | echoed {r : responder.write.Reply} {op : Std.U16} {asked : responder.read.Asked}
      {st st1 : Slice U8} {back : Slice U8 → S} {len : Usize}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (empty : responder.write.Reply.empty q.opt_present = ok r)
      (opcode : responder.read.Query.opcode q = ok op) (echo : echoB q op = true)
      (first : q.first = some asked)
      (view : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (st, back))
      (expand : responder.read.expand query asked.name.start st 0#usize = ok (some len, st1))
      (fin : responder.write.Server.finish MI { s with arenas := { s.arenas with stage := back st1 } } q
        { r with
            rcode := responder.write.FORMERR,
            echo := true,
            qname_len := len,
            qtype := asked.kind,
            qclass := asked.class,
            staged := len } on out = ok res) :
      Run MI s q query on out res

variable {MI : responder.Memory M Z R B O S X}

private theorem echo_eq (q : responder.read.Query) (op : Std.U16) :
    (((op = 0#u16) && (q.qdcount = 1#u16)) && (q.questions = UScalar.cast .Usize q.qdcount)) =
      echoB q op := rfl

theorem of_run {s : responder.Server M Z R B O S X} {q : responder.read.Query} {query : Slice U8}
    {on : responder.Transport} {out : Slice U8}
    {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
    (run : Run MI s q query on out res) :
    responder.resolve.Server.malformed MI s q query on out = ok res := by
  unfold responder.resolve.Server.malformed
  cases run with
  | plain empty opcode noEcho fin =>
    simp only [empty, lift, opcode, bind_ok]
    rw [echo_eq, noEcho]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    exact fin
  | noQuestion empty opcode echo noFirst fin =>
    simp only [empty, lift, opcode, bind_ok]
    rw [echo_eq, echo]
    simp only [↓reduceIte, noFirst, bind_ok, uncurry_apply_pair]
    exact fin
  | unread empty opcode echo first view expand fin =>
    simp only [empty, lift, opcode, bind_ok]
    rw [echo_eq, echo]
    simp only [↓reduceIte, first, view, expand, bind_ok, uncurry_apply_pair]
    rw [← first]
    exact fin
  | echoed empty opcode echo first view expand fin =>
    simp only [empty, lift, opcode, bind_ok]
    rw [echo_eq, echo]
    simp only [↓reduceIte, first, view, expand, bind_ok, uncurry_apply_pair]
    rw [← first]
    exact fin

theorem to_run {s : responder.Server M Z R B O S X} {q : responder.read.Query} {query : Slice U8}
    {on : responder.Transport} {out : Slice U8}
    {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
    (h : responder.resolve.Server.malformed MI s q query on out = ok res) :
    Run MI s q query on out res := by
  unfold responder.resolve.Server.malformed at h
  obtain ⟨r, empty, h⟩ := bind_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨op, opcode, h⟩ := bind_inv h
  rw [echo_eq] at h
  cases he : echoB q op
  · simp only [he, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
    exact .plain empty opcode he h
  · simp only [he, ↓reduceIte] at h
    cases hf : q.first with
    | none =>
      simp only [hf, bind_ok, uncurry_apply_pair] at h
      exact .noQuestion empty opcode he hf h
    | some asked =>
      simp only [hf] at h
      obtain ⟨tup, inner, h⟩ := bind_inv h
      obtain ⟨⟨st, back⟩, view, inner⟩ := bind_inv inner
      obtain ⟨⟨o1, st1⟩, expand, inner⟩ := bind_inv inner
      cases o1 with
      | none =>
        simp only [bind_ok, uncurry_apply_pair] at inner
        rw [← DnsEffect.Lib.ok_inj inner] at h
        simp only [uncurry_apply_pair] at h
        refine .unread empty opcode he hf view expand ?_
        rw [← hf] at h; exact h
      | some len =>
        simp only [bind_ok, uncurry_apply_pair] at inner
        rw [← DnsEffect.Lib.ok_inj inner] at h
        simp only [uncurry_apply_pair] at h
        refine .echoed empty opcode he hf view expand ?_
        rw [← hf] at h; exact h

end Malformed

/-- The effect lemma of `malformed`. -/
theorem malformed_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (q : responder.read.Query) (query : Slice U8) (on : responder.Transport) (out : Slice U8)
    (res : responder.Outcome × responder.Server M Z R B O S X × Slice U8) :
    responder.resolve.Server.malformed MI s q query on out = ok res ↔
      Malformed.Run MI s q query on out res :=
  ⟨Malformed.to_run, Malformed.of_run⟩

namespace Malformed

variable {MI : responder.Memory M Z R B O S X}

/-- `malformed` without the echo is `finish` of the empty FORMERR reply: an
equation over whole `Result`s, which the effect lemma cannot give. -/
theorem eq_plain {s : responder.Server M Z R B O S X} {q : responder.read.Query} {query : Slice U8}
    {on : responder.Transport} {out : Slice U8} {r : responder.write.Reply} {op : Std.U16}
    (empty : responder.write.Reply.empty q.opt_present = ok r)
    (opcode : responder.read.Query.opcode q = ok op) (noEcho : echoB q op = false) :
    responder.resolve.Server.malformed MI s q query on out =
      responder.write.Server.finish MI s q { r with rcode := responder.write.FORMERR } on out := by
  unfold responder.resolve.Server.malformed
  simp only [empty, lift, opcode, bind_ok]
  rw [echo_eq, noEcho]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]

/-- `malformed` with the question echoed, its name staged as `len` octets:
`finish` of the FORMERR reply that echoes it. -/
theorem eq_echoed {s : responder.Server M Z R B O S X} {q : responder.read.Query} {query : Slice U8}
    {on : responder.Transport} {out : Slice U8} {r : responder.write.Reply} {op : Std.U16}
    {asked : responder.read.Asked} {st st1 : Slice U8} {back : Slice U8 → S} {len : Usize}
    (empty : responder.write.Reply.empty q.opt_present = ok r)
    (opcode : responder.read.Query.opcode q = ok op) (echo : echoB q op = true)
    (first : q.first = some asked)
    (view : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (st, back))
    (expand : responder.read.expand query asked.name.start st 0#usize = ok (some len, st1)) :
    responder.resolve.Server.malformed MI s q query on out =
      responder.write.Server.finish MI { s with arenas := { s.arenas with stage := back st1 } } q
        { r with
            rcode := responder.write.FORMERR,
            echo := true,
            qname_len := len,
            qtype := asked.kind,
            qclass := asked.class,
            staged := len } on out := by
  unfold responder.resolve.Server.malformed
  simp only [empty, lift, opcode, bind_ok]
  rw [echo_eq, echo]
  simp only [↓reduceIte, first, view, expand, bind_ok, uncurry_apply_pair]
  all_goals rw [← first]

end Malformed

end DnsEffect.Responder.Resolve
