import DnsEngine.Lemmas.Responder.Lookup.Missing
import DnsEngine.Lemmas.Responder.Lookup.Start
import DnsEngine.Lemmas.Responder.Writes.Answer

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

/-- `answer` looks up no query but one that decodes. -/
theorem whole_decodes {query : Slice U8} (short : query.val.length + 65600 ≤ Usize.max) {flags : U8} {q : responder.read.Query} {op : U16}
    {opt : Option responder.read.Opt} {versionOk : Bool} (whole : ReplyTo.Whole query flags q op opt versionOk) :
    ∃ message, Dns.decodeLenient (wireOf query.val) = .ok message ∧ message.header.qr = false := by
  obtain ⟨long, isQuery⟩ := DnsResponderAnswer.query_of_head whole.head
  obtain ⟨_, _, reads⟩ := DnsResponderRead.read_events query short (by simpa [wireOf] using long)
  have same := reads.ok_eq
  rw [whole.head.read, ok.injEq] at same
  subst same
  obtain ⟨message, decoded⟩ := reads.whole_iff.mp whole.whole
  refine ⟨message, decoded, ?_⟩
  rw [(DnsResponderQuery.decoded_header _ _ _ decoded).2]
  show (Dns.octet (wireOf query.val) 2 / 128 % 2 == 1) = false
  rw [Nat.div_eq_of_lt isQuery]
  rfl

/-- A name that `answer` reports is the one that the lookup of the query's question found missing. -/
theorem answer_missed (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} (good : DnsResponderStore.StoreGood MI config s)
    {query : Slice U8} (short : query.val.length + 65600 ≤ Usize.max)
    (run : responder.resolve.Server.reply_to MI s on truncate query out ask = ok (.Missing missing, s', out')) :
    ∃ message question answer n, Dns.decodeLenient (wireOf query.val) = .ok message ∧ message.question = [question] ∧ IsName missing n ∧
      DnsResponderLookupMissing.Missed ask (dataOf MI s).held (dataOf MI s).zones question answer n := by
  cases (reply_to_effect MI s on truncate query out ask _).mp run with
  | unsupported _ _ _ unsupported =>
    cases (unsupported_effect MI s _ on truncate out _).mp unsupported with
    | mk _ _ finish => exact absurd finish finish_never_missing
  | malformed _ _ _ _ error =>
    cases (error_effect MI s _ query _ on truncate out _).mp error with
    | plain _ _ _ finish | noQuestion _ _ _ _ finish | unread _ _ _ _ _ _ finish | echoed _ _ _ _ _ _ finish =>
      exact absurd finish finish_never_missing
  | count _ _ _ finish | badVersion _ _ _ finish | transfer _ _ _ _ finish => exact absurd finish finish_never_missing
  | standard whole _ expanded _ standard =>
    cases (standard_effect MI _ _ _ on truncate out ask _).mp standard with
    | refused _ finish | ended _ _ _ _ _ finish | noRoom _ _ _ _ _ finish | full _ _ finish => exact absurd finish finish_never_missing
    | missing _ follow view' copied =>
      obtain ⟨message, decoded, isQuery⟩ := whole_decodes short whole
      obtain ⟨_, _, reads⟩ := DnsResponderBare.decoded_reads query short message decoded isQuery
      have same := reads.ok_eq
      rw [whole.head.read, ok.injEq] at same
      subst same
      obtain ⟨question, one⟩ := List.length_eq_one_iff.mp (reads.qdcount_val.symm.trans (congrArg UScalar.val expanded.one))
      obtain ⟨asked, first⟩ := DnsResponderEcho.first_asked query message decoded _ _ reads.kept reads.events question [] one
      have same := first.first_eq
      rw [expanded.first, Option.some.injEq] at same
      subst same
      -- The name of the question is staged.
      obtain ⟨stage, view, long, few⟩ := (DnsResponderUndecoded.store_ready MI config s good).stage
      obtain ⟨_, _, lawful⟩ := hlaw.stage s.arenas.stage
      have same := lawful.as_ref
      rw [view, ok.injEq] at same
      subst same
      have same := lawful.as_mut
      rw [expanded.view, ok.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨_, _, expand, length, sameLength, atFront⟩ := DnsResponderLookup.asked_staged first long few short
      rw [expanded.expand, ok.injEq, Prod.mk.injEq, Option.some.injEq] at expand
      obtain ⟨rfl, rfl⟩ := expand
      have written := lawful.write_back _ sameLength
      have frame := DnsResponderLookup.frame_staged MI s _ _ _ view written sameLength
      -- The lookup starts there.
      rw [DnsResponderEchoed.echoReply_noerror_of_empty expanded.empty] at follow
      obtain ⟨good, empty, -⟩ := DnsResponderLookupDone.lookup_start MI good first.name_valid written length
        (fun _ isView => by rw [view, ok.injEq] at isView; exact isView ▸ sameLength) atFront _ _ _
      obtain ⟨answer, n, ⟨valid, isLength, staged⟩, missed⟩ := DnsResponderLookupMissing.follow_missed hlaw one
        (.start (.start good empty) rfl ⟨first.name_valid, length, fun _ isView => by rw [written, ok.injEq] at isView; exact isView ▸ atFront⟩
          first.kind_eq first.class_eq) follow
      rw [frame.data] at missed
      obtain ⟨_, same, isName⟩ := DnsResponderLookupDone.copied_isName valid isLength (staged _ view')
      rw [copied, ok.injEq] at same
      exact ⟨message, question, answer, n, decoded, one, same ▸ isName, missed⟩

end DnsResponderWrites
