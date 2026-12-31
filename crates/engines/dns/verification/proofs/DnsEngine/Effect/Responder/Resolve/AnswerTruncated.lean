import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Bind

/-! # `Server::answer_truncated`, the one place proofs read it

The reply of `reply_to`, truncated, unless it is longer than the query: then nothing is sent. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Resolve

/-- The octets that the reply has, or would have with room for it. -/
def replyLength : responder.Outcome → Nat
  | .Reply length | .NoRoom length => length.val
  | _ => 0

namespace AnswerTruncated

variable {M Z R B O S X : Type}

/-- What a run of `answer_truncated` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (query out : Slice U8) (ask : responder.Ask)
    (outcome : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice U8) : Prop
  | short (reply : responder.resolve.Server.reply_to MI s .Udp .Always query out ask = ok (outcome, s', out'))
      (few : replyLength outcome ≤ query.length)
  | withheld {longer} (reply : responder.resolve.Server.reply_to MI s .Udp .Always query out ask = ok (longer, s', out'))
      (more : query.length < replyLength longer) (silent : outcome = .Dropped)

end AnswerTruncated

theorem answer_truncated_effect {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (query out : Slice U8) (ask : responder.Ask) (outcome : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice U8) :
    responder.resolve.Server.answer_truncated MI s query out ask = ok (outcome, s', out') ↔
      AnswerTruncated.Run MI s query out ask outcome s' out' := by
  have ends {o s1 out1} (reply : responder.resolve.Server.reply_to MI s .Udp .Always query out ask = ok (o, s1, out1)) :
      responder.resolve.Server.answer_truncated MI s query out ask =
        ok (if query.length < replyLength o then .Dropped else o, s1, out1) := by
    rw [responder.resolve.Server.answer_truncated, reply]
    by_cases more : query.length < replyLength o <;> simp only [more, ↓reduceIte] <;> cases o <;>
      simp_all [replyLength, UScalar.lt_equiv, -not_lt, -Nat.not_lt]
  constructor
  · intro run
    obtain ⟨⟨o, s1, out1⟩, reply, -⟩ := Library.bind_eq_ok.mp run
    rw [ends reply] at run
    split at run <;> cases DnsEffect.Lib.ok_inj run
    next more => exact .withheld reply more rfl
    next few => exact .short reply (not_lt.mp few)
  · rintro (⟨reply, few⟩ | ⟨reply, more, rfl⟩)
    · rw [ends reply, ite_eq_right (not_lt.mpr few)]
    · rw [ends reply, ite_eq_left more]

end DnsEffect.Responder.Resolve
