import DnsEngine.Lemmas.Responder.Writes.Ends
import DnsEngine.Top.Loaded.AnswerReturns
import DnsWork.Answer.ReplyTo
import FictionetEngineDnsCounted.responder_resolve_Server_answer_truncated

/-! # The work to answer a query with a truncated reply

The server makes the truncated reply and then drops it if it is longer than the query. Made or dropped, it has 512 octets at most. -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupDone DnsResponderWrites DnsEffect.Responder.Resolve
open DnsResponderFull (Seats)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat}
  {s : responder.Server M Z R B O S X} {query out : Slice U8}

/-- The longest reply, which the buffer may have no room for. -/
def longest : responder.Truncate → Nat
  | .Always => 512
  | .AsNeeded => DnsLoaded.longestMessage

theorem reply_short (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) (good : StoreGood MI config s)
    (small : query.length + 65600 ≤ Usize.max) (short : out.length + 65600 ≤ Usize.max) (on : responder.Transport)
    (truncate : responder.Truncate) (ask : responder.Ask) :
    ∃ outcome s' out', responder.resolve.Server.reply_to MI s on truncate query out ask = ok (outcome, s', out') ∧
      DnsLoaded.replyOctets outcome ≤ longest truncate := by
  by_cases asks : DnsLoaded.IsQuery (wireOf query.val)
  swap
  · exact ⟨_, _, _, not_query_dropped asks, Nat.zero_le _⟩
  obtain ⟨_, _, _, answer⟩ := DnsLoaded.answer_returns law good on ask small short
  cases reply_ends law content good small asks answer with
  | missing run => exact ⟨_, _, _, run, Nat.zero_le _⟩
  | replies sends =>
    have is := sends.sendable
    cases truncate with
    | Always =>
      obtain ⟨_, _, _, finish, said⟩ := is.always law on short
      exact ⟨_, _, _, sends.run finish, octets_sent said ▸ is.bare_short _⟩
    | AsNeeded =>
      obtain ⟨_, _, limit, enough, chosen, -, answers⟩ := is.as_needed law on
      obtain ⟨_, _, _, finish, said, -⟩ := answers short
      obtain ⟨_, same, -, most⟩ := DnsResponderError.limit_range on _ _
      cases DnsEffect.Lib.ok_inj (same.symm.trans limit)
      exact ⟨_, _, _, sends.run finish,
        octets_sent said ▸ (chosen.length_le ((DnsResponderFinish.truncated_short _ is.one is.valid).trans enough)).trans most⟩

theorem answer_truncated_returns (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) (good : StoreGood MI config s)
    (small : query.length + 65600 ≤ Usize.max) (short : out.length + 65600 ≤ Usize.max) (ask : responder.Ask) :
    ∃ outcome s' out', responder.resolve.Server.answer_truncated MI s query out ask = ok (outcome, s', out') ∧
      DnsLoaded.replyOctets outcome ≤ 512 := by
  obtain ⟨outcome, _, _, run, least⟩ := reply_short law content good small short .Udp .Always ask
  by_cases few : replyLength outcome ≤ query.length
  · exact ⟨_, _, _, (answer_truncated_effect ..).mpr (.short run few), least⟩
  · exact ⟨_, _, _, (answer_truncated_effect ..).mpr (.withheld run (not_le.mp few) rfl), Nat.zero_le _⟩

theorem answer_truncated_work (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) (good : StoreGood MI config s)
    (seats : Seats MI s most) (small : query.length + 65600 ≤ Usize.max) (short : out.length + 65600 ≤ Usize.max) (ask : responder.Ask) :
    Bounded (Counted.responder.resolve.Server.answer_truncated MI s query out ask)
      (lookupWork MI s most + 118 * 512 + 807 * query.length + 2_000) := by
  obtain ⟨outcome, _, _, run, least⟩ := reply_short law content good small short .Udp .Always ask
  refine Gives.bounded ?_
  unfold Counted.responder.resolve.Server.answer_truncated
  refine .after .tick fun _ _ _ => .bind ((reply_to_gives law content good seats small short .Udp .Always ask).known
    (fun _ => Counted.responder.resolve.Server.reply_to.erase ..) run) ?_
  rintro _ _ ⟨rfl, few⟩
  rw [Slice.len_val, longest] at *
  dsimp only at few
  cases outcome <;> gives_walk <;> omega

end DnsWork
