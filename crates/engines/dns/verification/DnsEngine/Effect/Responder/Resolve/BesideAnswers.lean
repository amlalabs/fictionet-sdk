import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::beside_answers`, the one place proofs read it

Whether the name at `at` owns in zone `z` an RRset of TYPE `qtype`, for a
TYPE that may be beside a CNAME (`store::beside_cname`, RFC 2181 10.1, RFC
4035 2.5): then the query is answered from it and a CNAME there is not
followed. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace BesideAnswers

/-- What a run of `beside_answers` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (z at_ : Usize) (qtype : Std.U16) : Bool → Prop
  | notBeside (beside : responder.store.beside_cname qtype = ok false) :
      Run MI s z at_ qtype false
  | beside {st : Slice U8} {o : Option Usize}
      (beside : responder.store.beside_cname qtype = ok true)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (first : responder.store.Server.first_at MI s z st at_ (some qtype) = ok o) :
      Run MI s z at_ qtype o.isSome

variable {MI : responder.Memory M Z R B O S X}

theorem of_run {s : responder.Server M Z R B O S X} {z at_ : Usize} {qtype : Std.U16} {b : Bool}
    (run : Run MI s z at_ qtype b) :
    responder.resolve.Server.beside_answers MI s z at_ qtype = ok b := by
  unfold responder.resolve.Server.beside_answers
  cases run with
  | notBeside beside => simp only [beside, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | beside beside view first =>
    simp only [beside, bind_ok, ↓reduceIte, view, first]
    rfl

theorem to_run {s : responder.Server M Z R B O S X} {z at_ : Usize} {qtype : Std.U16} {b : Bool}
    (h : responder.resolve.Server.beside_answers MI s z at_ qtype = ok b) :
    Run MI s z at_ qtype b := by
  unfold responder.resolve.Server.beside_answers at h
  obtain ⟨c, beside, h⟩ := bind_inv h
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← DnsEffect.Lib.ok_inj h]; exact .notBeside beside
  · simp only [↓reduceIte] at h
    obtain ⟨st, view, h⟩ := bind_inv h
    obtain ⟨o, first, h⟩ := bind_inv h
    rw [← DnsEffect.Lib.ok_inj h]; exact .beside beside view first

end BesideAnswers

/-- The effect lemma of `beside_answers`. -/
theorem beside_answers_effect (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (z at_ : Usize) (qtype : Std.U16) (b : Bool) :
    responder.resolve.Server.beside_answers MI s z at_ qtype = ok b ↔
      BesideAnswers.Run MI s z at_ qtype b :=
  ⟨BesideAnswers.to_run, BesideAnswers.of_run⟩

end DnsEffect.Responder.Resolve
