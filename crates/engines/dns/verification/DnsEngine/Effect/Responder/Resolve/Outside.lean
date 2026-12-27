import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::outside`, the one place proofs read it

A name in no zone held here: REFUSED, or NXDOMAIN with the Blocked error for
a blocked name. The server is kept; the reply changes only its RCODE and
its blocked flag. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace Outside

/-- What a run of `outside` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (at_ : Usize) : responder.write.Reply → Prop
  | blocked {st : Slice U8}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (isBlocked : responder.store.Server.is_blocked MI s st at_ = ok true) :
      Run MI s reply at_ { reply with rcode := responder.write.NXDOMAIN, blocked := true }
  | refused {st : Slice U8}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (notBlocked : responder.store.Server.is_blocked MI s st at_ = ok false) :
      Run MI s reply at_ { reply with rcode := responder.write.REFUSED }

variable {MI : responder.Memory M Z R B O S X}

theorem of_run {s : responder.Server M Z R B O S X} {reply reply' : responder.write.Reply}
    {at_ : Usize} (run : Run MI s reply at_ reply') :
    responder.resolve.Server.outside MI s reply at_ = ok (s, reply') := by
  unfold responder.resolve.Server.outside
  cases run with
  | blocked view isBlocked => simp only [view, isBlocked, bind_ok, ↓reduceIte]
  | refused view notBlocked => simp only [view, notBlocked, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem to_run {s s' : responder.Server M Z R B O S X} {reply reply' : responder.write.Reply}
    {at_ : Usize} (h : responder.resolve.Server.outside MI s reply at_ = ok (s', reply')) :
    s' = s ∧ Run MI s reply at_ reply' := by
  unfold responder.resolve.Server.outside at h
  obtain ⟨st, view, h⟩ := bind_inv h
  obtain ⟨b, hb, h⟩ := bind_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := pair_inj h
    exact ⟨rfl, .refused view hb⟩
  · simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := pair_inj h
    exact ⟨rfl, .blocked view hb⟩

end Outside

/-- The effect lemma of `outside`: the server is kept. -/
theorem outside_effect (MI : responder.Memory M Z R B O S X) (s s' : responder.Server M Z R B O S X)
    (reply reply' : responder.write.Reply) (at_ : Usize) :
    responder.resolve.Server.outside MI s reply at_ = ok (s', reply') ↔
      s' = s ∧ Outside.Run MI s reply at_ reply' :=
  ⟨Outside.to_run, fun ⟨e, run⟩ => by subst e; exact Outside.of_run run⟩

end DnsEffect.Responder.Resolve
