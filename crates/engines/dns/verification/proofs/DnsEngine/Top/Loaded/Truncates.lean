import DnsEngine.Lemmas.Responder.Finish.Always
import DnsEngine.Lemmas.Responder.Writes.Ends
import DnsEngine.Top.Loaded.AnswerReturns
import DnsEngine.Top.Loaded.EngineReturns
import DnsEngine.Top.Loaded.Replies
import DnsEngine.Top.Loaded.Truncated

/-! # The server that runs truncates its own answers

`answer` and `answer_truncated` build the same reply (`reply_ends`), and differ in what `finish` leaves of it. What `answer` sends, cut short,
is what `answer_truncated` sends (`cutShort_chosen`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsResponderWrites

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

theorem cutShort_reply (payload : U16) (Q : responder.read.Query) (rp : responder.write.Reply) (tc : Bool) (qs : List Dns.Question)
    (an ns ar : List Dns.RR) : cutShort (DnsResponderTrunc.reply (replyHeader Q rp tc) qs an ns (optFor payload Q rp) ar) =
      bareOf payload Q rp qs (tc || mustAskAgain rp an ns) := by
  rw [cutShort, DnsResponderTrunc.reply_opt, bareOf, replyHeader_tc Q rp tc, replyHeader_tc Q rp (tc || _)]
  simp only [DnsResponderTrunc.reply, optFor, mustAskAgain, List.map_nil, List.append_nil]
  cases rp.opt <;> cases rp.blocked <;> simp [optOf, DnsResponderError.addsOf, Bool.or_assoc]

/-- Whichever reply `answer` chose, the truncated one is that reply cut short. When `answer` had to leave out all records, some were required,
for the question and an OPT record always fit. -/
theorem cutShort_chosen {s : responder.Server M Z R B O S X} {Q : responder.read.Query} {rp : responder.write.Reply} {qs : List Dns.Question}
    {an ns glue extra : List Dns.RR} (is : Sendable MI s Q rp qs an ns glue extra) {payload : U16} {room : Nat} (enough : 512 ≤ room)
    {sent : Dns.Message} (chosen : Chosen room (messageOf payload Q rp qs an ns (glue ++ extra)) (messageOf payload Q rp qs an ns glue)
      (truncatedOf payload Q rp qs) sent) : cutShort sent = bareOf payload Q rp qs (mustAskAgain rp an ns) := by
  cases chosen with
  | whole | required => exact cutShort_reply payload Q rp false ..
  | truncated _ over =>
    have must : mustAskAgain rp an ns = true := by
      by_contra not
      simp only [mustAskAgain, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, not_or, not_not] at not
      obtain ⟨⟨rfl, rfl⟩, -⟩ := not
      obtain rfl := is.referral rfl
      have few := truncated_short (Q := Q) (rp := rp) payload is.one is.valid
      rw [truncatedOf, DnsResponderTrunc.message_length_header (replyHeader Q rp false)] at few
      exact absurd (few.trans enough) (not_le.mpr over)
    rw [must]
    exact cutShort_reply payload Q rp true ..

/-- For every query, `answer_truncated` gives the reply of `answer` without the records. -/
theorem engine_truncates (hlaw : DnsResponderArena.MemoryLawful MI) : TruncatesWhatItAnswers (engine MI) := by
  intro s reached query large out ask isQuery isLarge enough isOut
  by_cases asks : IsQuery (wireOf query.val)
  swap
  · exact ⟨_, _, _, _, _, _, not_query_dropped asks, not_query_dropped asks, .dropped⟩
  obtain ⟨config, good⟩ := reached_good hlaw reached
  obtain ⟨_, _, _, answer⟩ := answer_returns hlaw good .Udp ask isQuery.short isLarge.short
  cases reply_ends hlaw (DnsResponderLookupMeets.doneContent MI hlaw) good isQuery.short asks answer with
  | missing run => exact ⟨_, _, _, _, _, _, run, run, .missing _⟩
  | @replies s Q rp _ _ _ _ _ sends _ =>
    have is := sends.sendable
    obtain ⟨_, full, -, atLeast, chosen, fits, answers⟩ := is.as_needed hlaw .Udp
    obtain ⟨_, _, _, finish, said, whole⟩ := answers isLarge.short
    obtain ⟨_, rfl⟩ := whole enough
    obtain ⟨_, _, _, always, short⟩ := is.always hlaw .Udp isOut.short
    rw [← cutShort_chosen is atLeast chosen] at short
    have few : (Dns.Encode.message (cutShort full)).length ≤ 512 := by
      rw [cutShort_chosen is atLeast chosen, is.bare_length, ← is.bare_length true]
      exact truncated_short (Q := Q) (rp := { rp with blocked := false }) _ is.one is.valid
    refine ⟨_, _, _, _, _, _, sends.run finish, sends.run always, ?_⟩
    cases said with | whole wrote =>
    have isFull := (congrArg Dns.decode wrote.octets).trans (Dns.Wire.decode_message false fits)
    cases short with
    | whole wrote => exact .reply isFull wrote.1 (wrote.1.trans_le few) wrote.octets
    | noRoom isLength over => exact .noRoom isFull isLength (isLength.trans_le few) over

end DnsLoaded
