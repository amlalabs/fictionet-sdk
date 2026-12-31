import DnsEngine.Effect.Names.Copied
import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Record.Responder.Arena

/-! # Answering with the question for a log

Both calls make the same reply. The ordinary call leaves out the description
of the question. The logging call takes the indicated prefix of the stage
when there is a question. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
set_option autoImplicit false

namespace DnsEffect.Responder.Resolve

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}
  {s s' : responder.Server M Z R B O S X} {on : responder.Transport}
  {query out out' : Slice U8} {ask : responder.Ask} {answer : responder.Outcome}

theorem answer_and_question_agrees (law : DnsResponderArena.MemoryLawful MI)
    (call : responder.resolve.Server.answer MI s on query out ask = ok (answer, s', out')) :
    ∃ question, responder.resolve.Server.answer_and_question MI s on query out ask =
      ok ((answer, question), s', out') := by
  unfold responder.resolve.Server.answer responder.resolve.Server.reply_to at call
  obtain ⟨⟨⟨result, asked⟩, next, written⟩, run, same⟩ := bind_inv call
  simp only [uncurry_apply_pair] at same
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj same
  unfold responder.resolve.Server.answer_and_question
  simp only [run, bind_ok, uncurry_apply_pair]
  rcases asked with _ | ⟨len, kind, cls⟩
  · exact ⟨none, rfl⟩
  obtain ⟨stage, _, view⟩ := law.stage next.arenas.stage
  simp only [view.as_ref, bind_ok, responder.names.NAME_MAX, uncurry_apply_pair]
  split
  · exact ⟨none, rfl⟩
  rename_i fits
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at fits
  obtain ⟨nm, copied, _⟩ := DnsEffect.Names.copied_eq stage 0#usize len
    (by simp only [Slice.length]; scalar_tac) (by scalar_tac)
  rw [copied, bind_ok]
  exact ⟨_, rfl⟩

end DnsEffect.Responder.Resolve
