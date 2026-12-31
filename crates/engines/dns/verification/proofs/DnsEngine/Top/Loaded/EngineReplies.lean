import DnsEngine.Lemmas.Responder.Finish.Opt
import DnsEngine.Lemmas.Responder.Writes.Ends
import DnsEngine.Lemmas.Responder.Writes.Missing
import DnsEngine.Top.Loaded.AnswerReturns
import DnsEngine.Top.Loaded.EngineReturns
import DnsEngine.Top.Loaded.Replies

/-! # The server that runs replies to every query

For a query it finishes one reply or reports a missing name (`reply_ends`). `finish` writes the reply, or says how long it is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsResponderWrites

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

theorem engine_replies (hlaw : DnsResponderArena.MemoryLawful MI) : RepliesToEveryQuery (engine MI) := by
  intro s reached on query out out' ask outcome s' isSlice isOut run
  by_cases isQuery : IsQuery (wireOf query.val)
  swap
  · cases DnsEffect.Lib.ok_inj ((not_query_dropped isQuery).symm.trans run)
    exact .dropped isQuery
  obtain ⟨config, good⟩ := reached_good hlaw reached
  cases reply_ends hlaw (DnsResponderLookupMeets.doneContent MI hlaw) good isSlice.short isQuery run with
  | missing missing =>
    cases DnsEffect.Lib.ok_inj (missing.symm.trans run)
    obtain ⟨_, _, _, -, -, -, missed⟩ := answer_missed hlaw good isSlice.short run
    exact .missing isQuery missed.asks
  | replies sends _ =>
    obtain ⟨_, sent, limit, enough, chosen, -, answers⟩ := sends.sendable.as_needed hlaw on
    obtain ⟨_, _, _, finish, said, -⟩ := answers isOut.short
    cases DnsEffect.Lib.ok_inj ((sends.run finish).symm.trans run)
    cases said with
    | whole wrote =>
      have octets := congrArg List.length wrote.octets
      have kept := (answer_writes hlaw (DnsResponderLookup.storeGood_rowsShort MI hlaw good) run).length
      have inside := wrote.1
      simp only [wireOf, List.length_map, List.length_take, Slice.length] at octets kept
      exact .reply isQuery (by simp only [Slice.length]; omega)
    | noRoom isLength over =>
      obtain ⟨_, same, -, small⟩ := DnsResponderError.limit_range on _ _
      obtain rfl := DnsEffect.Lib.ok_inj (limit.symm.trans same)
      have few := chosen.length_le ((truncated_short _ sends.sendable.one sends.sendable.valid).trans enough)
      refine .noRoom isQuery over (by omega) fun more isMore long => ?_
      obtain ⟨_, _, _, finish, said, -⟩ := answers isMore.short
      cases said with
      | whole wrote =>
        rw [UScalar.eq_of_val_eq (isLength.trans wrote.1.symm)]
        exact ⟨_, _, sends.run finish⟩
      | noRoom isLength' over => simp only [Slice.length] at long over; omega

end DnsLoaded
