import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::unsupported`, the one place proofs read it

A query with an OPCODE other than QUERY: NOTIMP, or BADVERS for a whole
query whose OPT asks for a VERSION other than 0 (RFC 8906 3.1.4), finished
from an empty reply (`Reply::empty`) with the query's OPT. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The query's OPT as the answer reads it, and whether its VERSION is 0
(true without OPT). -/
inductive Version (q : responder.read.Query) : Option responder.read.Opt → Bool → Prop
  | none (noOpt : q.opt = none) : Version q none true
  | some {o1 : responder.read.Opt} {v : Std.U32} (hasOpt : q.opt = some o1)
      (version : responder.read.Opt.version o1 = ok v) : Version q q.opt (v = 0#u32)

/-- The RCODE `unsupported` answers. -/
def unsupportedRcode (whole versionOk : Bool) : Std.U16 :=
  if whole && (¬ versionOk) then responder.write.BADVERS else responder.write.NOTIMP

variable {M Z R B O S X : Type}

namespace Unsupported

/-- What a run of `unsupported` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (q : responder.read.Query) (on : responder.Transport) (truncate : responder.Truncate) (out : Slice U8) :
    responder.Outcome × responder.Server M Z R B O S X × Slice U8 → Prop
  | mk {o : Option responder.read.Opt} {vok : Bool} {r : responder.write.Reply}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (version : Version q o vok)
      (empty : responder.write.Reply.empty q.opt_present = ok r)
      (fin : responder.write.Server.finish MI s { q with opt := o }
        { r with rcode := unsupportedRcode q.whole vok } on truncate out = ok res) :
      Run MI s q on truncate out res

variable {MI : responder.Memory M Z R B O S X}

private theorem rcode_ok (whole vok : Bool) :
    (if whole && (¬ vok) then ok responder.write.BADVERS else ok responder.write.NOTIMP :
      Result Std.U16) = ok (unsupportedRcode whole vok) := by
  unfold unsupportedRcode; split <;> rfl

theorem of_run {s : responder.Server M Z R B O S X} {q : responder.read.Query} {on : responder.Transport} {truncate : responder.Truncate}
    {out : Slice U8} {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
    (run : Run MI s q on truncate out res) : responder.resolve.Server.unsupported MI s q on truncate out = ok res := by
  cases run with
  | mk version empty fin =>
    unfold responder.resolve.Server.unsupported
    cases version with
    | none noOpt =>
      simp only [noOpt, bind_ok, uncurry_apply_pair, rcode_ok, empty]
      exact fin
    | some hasOpt version =>
      simp only [hasOpt, version, bind_ok, uncurry_apply_pair, rcode_ok, empty]
      rw [hasOpt] at fin
      exact fin

theorem to_run {s : responder.Server M Z R B O S X} {q : responder.read.Query} {on : responder.Transport} {truncate : responder.Truncate}
    {out : Slice U8} {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
    (h : responder.resolve.Server.unsupported MI s q on truncate out = ok res) : Run MI s q on truncate out res := by
  unfold responder.resolve.Server.unsupported at h
  cases hopt : q.opt with
  | none =>
    simp only [hopt, bind_ok, uncurry_apply_pair, rcode_ok] at h
    obtain ⟨r, empty, h⟩ := bind_inv h
    refine .mk (.none hopt) empty ?_
    exact h
  | some o1 =>
    simp only [hopt] at h
    obtain ⟨⟨o, vok⟩, hv, h⟩ := bind_inv h
    obtain ⟨v, version, hv⟩ := bind_inv hv
    obtain ⟨rfl, rfl⟩ := pair_inj hv
    simp only [uncurry_apply_pair, rcode_ok, bind_ok] at h
    obtain ⟨r, empty, h⟩ := bind_inv h
    have ver : Version q (some o1) (v = 0#u32) := by rw [← hopt]; exact .some hopt version
    exact .mk ver empty h

end Unsupported

/-- The effect lemma of `unsupported`. -/
theorem unsupported_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (q : responder.read.Query) (on : responder.Transport) (truncate : responder.Truncate) (out : Slice U8)
    (res : responder.Outcome × responder.Server M Z R B O S X × Slice U8) :
    responder.resolve.Server.unsupported MI s q on truncate out = ok res ↔ Unsupported.Run MI s q on truncate out res :=
  ⟨Unsupported.to_run, Unsupported.of_run⟩

namespace Unsupported

variable {MI : responder.Memory M Z R B O S X}

/-- `unsupported` is `finish` of the empty reply with its RCODE: an equation
over whole `Result`s, which the effect lemma over `ok` results cannot give. -/
theorem eq_finish {s : responder.Server M Z R B O S X} {q : responder.read.Query}
    {on : responder.Transport} {truncate : responder.Truncate} {out : Slice U8} {o : Option responder.read.Opt} {vok : Bool}
    {r : responder.write.Reply} (version : Version q o vok)
    (empty : responder.write.Reply.empty q.opt_present = ok r) :
    responder.resolve.Server.unsupported MI s q on truncate out =
      responder.write.Server.finish MI s { q with opt := o }
        { r with rcode := unsupportedRcode q.whole vok } on truncate out := by
  unfold responder.resolve.Server.unsupported
  cases version with
  | none noOpt =>
    simp only [noOpt, bind_ok, uncurry_apply_pair, rcode_ok, empty]
  | some hasOpt version =>
    simp only [hasOpt, version, bind_ok, uncurry_apply_pair, rcode_ok, empty]

end Unsupported

end DnsEffect.Responder.Resolve
