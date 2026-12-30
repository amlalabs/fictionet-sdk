import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::answer_or_fail`, the one place proofs read it

`answer` over TCP, and when its reply has no room (`Outcome::NoRoom`), the
error reply with SERVFAIL in its place. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

variable {M Z R B O S X : Type}

/-- What a run of `answer_or_fail` answered. -/
inductive AnswerOrFail (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (query out : Slice U8) (ask : responder.Ask) :
    responder.Outcome × responder.Server M Z R B O S X × Slice U8 → Prop
  | answered {o : responder.Outcome} {s1 : responder.Server M Z R B O S X} {out1 : Slice U8}
      (answer : responder.resolve.Server.answer MI s .Tcp query out ask = ok (o, s1, out1))
      (room : ∀ length, o ≠ .NoRoom length) : AnswerOrFail MI s query out ask (o, s1, out1)
  | failed {length : Usize} {s1 : responder.Server M Z R B O S X} {out1 : Slice U8}
      {q : responder.read.Query}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (answer : responder.resolve.Server.answer MI s .Tcp query out ask =
        ok (.NoRoom length, s1, out1))
      (read : responder.read.read query = ok q)
      (error : responder.resolve.Server.error MI s1 q query responder.write.SERVFAIL .Tcp .AsNeeded out1 =
        ok res) : AnswerOrFail MI s query out ask res

/-- The effect lemma of `answer_or_fail`. -/
theorem answer_or_fail_effect (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (query out : Slice U8) (ask : responder.Ask)
    (res : responder.Outcome × responder.Server M Z R B O S X × Slice U8) :
    responder.resolve.Server.answer_or_fail MI s query out ask = ok res ↔
      AnswerOrFail MI s query out ask res := by
  unfold responder.resolve.Server.answer_or_fail
  constructor
  · intro h
    obtain ⟨⟨o, s1, out1⟩, answer, h⟩ := bind_inv h
    cases o with
    | NoRoom length =>
      obtain ⟨q, read, h⟩ := bind_inv h
      exact .failed answer read h
    | Dropped | Reply | Missing =>
      rw [← DnsEffect.Lib.ok_inj h]
      exact .answered answer (by simp)
  · intro run
    cases run with
    | @answered o _ _ answer room =>
      cases o with
      | NoRoom length => exact absurd rfl (room length)
      | Dropped | Reply | Missing => simp only [answer, bind_ok, uncurry_apply_pair]
    | failed answer read error =>
      simp only [answer, bind_ok, uncurry_apply_pair, read, error]

end DnsEffect.Responder.Resolve
