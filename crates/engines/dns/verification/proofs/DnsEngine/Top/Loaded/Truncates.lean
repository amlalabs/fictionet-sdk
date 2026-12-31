import DnsEngine.Effect.Responder.Resolve.AnswerTruncated
import DnsEngine.Lemmas.Responder.Writes.Ends
import DnsEngine.Top.Loaded.AnswerReturns
import DnsEngine.Top.Loaded.CutShort
import DnsEngine.Top.Loaded.EngineReturns
import DnsEngine.Top.Loaded.Replies
import DnsEngine.Top.Loaded.TruncatedLength

/-! # The server that runs truncates its own answers

`answer` and `answer_truncated` build the same reply (`reply_ends`). What `answer` sends, cut short, is what `answer_truncated` sends, or
withholds because it is longer than the query. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsResponderWrites DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- No truncated reply is longer than its query. -/
theorem engine_truncates_within : TruncatesWithinTheQuery (engine MI) := by
  intro _ _ _ _ _ _ _ _ _ _ run
  cases (answer_truncated_effect ..).mp run with
  | short _ few => exact few
  | withheld _ _ silent => cases silent

/-- For every query, `answer_truncated` gives the reply of `answer` without the records, or withholds it. -/
theorem engine_truncates (hlaw : DnsResponderArena.MemoryLawful MI) : TruncatesWhatItAnswers (engine MI) := by
  intro s reached query large out ask isQuery isLarge enough isOut
  by_cases asks : IsQuery (wireOf query.val)
  swap
  · exact ⟨_, _, _, _, _, _, not_query_dropped asks,
      (answer_truncated_effect ..).mpr (.short (not_query_dropped asks) (Nat.zero_le _)), .dropped⟩
  obtain ⟨config, good⟩ := reached_good hlaw reached
  obtain ⟨_, _, _, answer⟩ := answer_returns hlaw good .Udp ask isQuery.short isLarge.short
  cases reply_ends hlaw (DnsResponderLookupMeets.doneContent MI hlaw) good isQuery.short asks answer with
  | missing run => exact ⟨_, _, _, _, _, _, run, (answer_truncated_effect ..).mpr (.short run (Nat.zero_le _)), .missing _⟩
  | @replies s Q rp _ _ _ _ _ sends _ =>
    have is := sends.sendable
    obtain ⟨_, full, -, atLeast, chosen, fits, answers⟩ := is.as_needed hlaw .Udp
    obtain ⟨_, _, _, finish, said, whole⟩ := answers isLarge.short
    obtain ⟨_, rfl⟩ := whole enough
    obtain ⟨outcome, _, _, always, short⟩ := is.always hlaw .Udp isOut.short
    rw [← cutShort_chosen is atLeast chosen] at short
    have few : (Dns.Encode.message (cutShort full)).length ≤ 512 := by
      rw [cutShort_chosen is atLeast chosen, is.bare_length, ← is.bare_length true]
      exact truncated_short (Q := Q) (rp := { rp with blocked := false }) _ is.one is.valid
    cases said with | whole wrote =>
    have isFull := (congrArg Dns.decode wrote.octets).trans (Dns.Wire.decode_message false fits)
    have isLength : replyLength outcome = (Dns.Encode.message (cutShort full)).length := by
      cases short with | whole wrote => exact wrote.1 | noRoom isLength => exact isLength
    by_cases more : query.length < (Dns.Encode.message (cutShort full)).length
    · exact ⟨_, _, _, _, _, _, sends.run finish, (answer_truncated_effect ..).mpr (.withheld (sends.run always) (isLength ▸ more) rfl),
        .withheld isFull (fun _ read => not_lt.mpr
          (cutShort_sent hlaw good isQuery isLarge (sends.run finish) fits wrote.octets (question_chosen chosen ▸ is.one) read) more) more⟩
    refine ⟨_, _, _, _, _, _, sends.run finish, (answer_truncated_effect ..).mpr (.short (sends.run always) (isLength ▸ not_lt.mp more)), ?_⟩
    cases short with
    | whole wrote => exact .reply isFull wrote.1 (wrote.1.trans_le few) wrote.octets
    | noRoom isLength over => exact .noRoom isFull isLength (isLength.trans_le few) over

end DnsLoaded
