import DnsEngine.Lemmas.Responder.Lookup.Full.Lookup
import DnsEngine.Lemmas.Responder.Lookup.Missing
import DnsEngine.Lemmas.Responder.Writes.Taken

/-! # The query whose name is reported as missing

`answer` reports a missing name for a query that decodes and has one question, when the lookup does (`answer_missed`). No reply that is
written is such a report. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Write DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
  {out out' : Slice U8} {on : responder.Transport} {truncate : responder.Truncate} {ask : responder.Ask} {missing : names.Name}

theorem finish_never_missing {query : responder.read.Query} {reply : responder.write.Reply} :
    responder.write.Server.finish MI s query reply on truncate out ≠ ok (.Missing missing, s', out') := by
  intro run
  have emitted {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {tc : Bool} {count size : Usize}
      (run : responder.write.Server.emit MI s query reply tc count size out = ok (.Missing missing, s', out')) : False := by
    generalize isMissing : responder.Outcome.Missing missing = outcome at run
    cases (emit_effect MI s query reply tc count size out _ _ _).mp run with
    | unfit | refused => cases isMissing
    | encoded => split at isMissing <;> cases isMissing
  have sized {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {room : Usize}
      (run : Sized MI s query reply room out (.Missing missing) s' out') : False := by
    cases run with
    | whole _ _ emit | required _ _ _ _ _ emit => exact emitted emit
    | truncated _ _ _ _ _ emit =>
      cases (emit_truncated_effect MI s query reply out _ _ _).mp emit with
      | emitted _ _ _ _ _ _ emit => exact emitted emit
  obtain ⟨_, _, _, run⟩ := (finish_effect MI s query reply on truncate out _ _ _).mp run
  cases run with
  | plain _ run | placed _ _ _ _ run => exact sized run

/-- A name that `answer` reports is the one that the lookup of the query's question found missing. -/
theorem answer_missed (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} (good : DnsResponderStore.StoreGood MI config s)
    {query : Slice U8} (short : query.val.length + 65600 ≤ Usize.max)
    (run : responder.resolve.Server.reply_to MI s on truncate query out ask = ok (.Missing missing, s', out')) :
    ∃ message question n, Dns.decodeLenient (wireOf query.val) = .ok message ∧ message.question = [question] ∧ IsName missing n ∧
      DnsResponderLookupMissing.Missed ask (dataOf MI s).zones message question n := by
  cases (reply_to_effect MI s on truncate query out ask _).mp run with
  | unsupported _ _ _ unsupported =>
    cases (unsupported_effect MI s _ on truncate out _).mp unsupported with
    | mk _ _ finish => exact absurd finish finish_never_missing
  | malformed _ _ _ _ error =>
    cases (error_effect MI s _ query _ on truncate out _).mp error with
    | plain _ _ _ finish | noQuestion _ _ _ _ finish | unread _ _ _ _ _ _ finish | echoed _ _ _ _ _ _ finish =>
      exact absurd finish finish_never_missing
  | count _ _ _ finish | badVersion _ _ _ finish | transfer _ _ _ _ finish => exact absurd finish finish_never_missing
  | standard whole version expanded _ standard =>
    cases (standard_effect MI _ _ _ on truncate out ask _).mp standard with
    | refused _ finish | ended _ _ _ _ _ finish | noRoom _ _ _ _ _ finish | full _ _ finish => exact absurd finish finish_never_missing
    | missing _ lookup view' copied =>
      obtain ⟨message, question, taken⟩ := question_taken hlaw good short whole version expanded
      rw [DnsResponderEchoed.echoReply_noerror_of_empty expanded.empty] at lookup
      obtain ⟨_, _, _, keeps, -, -, follow⟩ := taken.last_run hlaw lookup
      obtain ⟨_, seats⟩ := DnsResponderFull.seats_of taken.good
      obtain ⟨n, ⟨valid, isLength, staged⟩, missed⟩ :=
        DnsResponderLookupMissing.follow_missed hlaw taken.question_eq (DnsResponderFull.starts taken seats keeps _ _) follow
      obtain ⟨_, same, isName⟩ := DnsResponderLookupDone.copied_isName valid isLength (staged _ view')
      rw [copied, ok.injEq] at same
      exact ⟨message, question, n, taken.decode, taken.question_eq, same ▸ isName, missed⟩

end DnsResponderWrites
