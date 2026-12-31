import Dns.Facts.DecodedLength
import DnsEngine.Lemmas.Responder.Finish.Always
import DnsEngine.Lemmas.Responder.Writes.Rcode
import DnsEngine.Top.Loaded.FromLoads
import DnsEngine.Top.Loaded.Holds
import DnsEngine.Top.Loaded.Truncated

/-! # A reply cut short

`answer` and `answer_truncated` build the same reply, and differ in what `finish` leaves of it. What `answer` sends, cut short, is what
`answer_truncated` builds (`cutShort_chosen`). It has the header, at most one question and an OPT record of 11 octets (`cutShort_length`). The
question is one of the query, and the OPT record is there only if the query has one, which is no shorter. So it is no longer than a query that
decodes (`cutShort_sent`). -/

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

theorem cutShort_length (m : Dns.Message) : (Dns.Encode.message (cutShort m)).length =
    12 + (m.question.map fun qn => qn.qname.wireLength + 4).sum + if m.opt?.isSome then 11 else 0 := by
  have same : cutShort m = DnsResponderTrunc.reply (cutShort m).header m.question [] [] (m.opt?.map fun opt => { opt with options := [] }) [] := by
    cases opt : m.opt? <;> simp [cutShort, DnsResponderTrunc.reply, DnsResponderError.addsOf, opt]
  rw [same, message_length, List.length_flatMap]
  cases m.opt? <;> simp [Dns.Encode.question, Dns.Wire.length_flat, DnsResponderError.addsOf, Dns.Encode.additional, Dns.Encode.opt]

/-- Messages that differ in the case of letters alone are cut to the same length. -/
theorem cutShort_canon (m : Dns.Message) : (Dns.Encode.message (cutShort m.canon)).length = (Dns.Encode.message (cutShort m)).length := by
  rw [cutShort_length, cutShort_length, canon_opt]
  simp [Dns.Message.canon, Function.comp_def, DnsNameWire.wireLength_canon]

theorem cutShort_within {octets : Dns.Bytes} {q reply : Dns.Message} (read : Dns.decodeLenient octets = .ok q) (to_ : Dns.ResponseTo q reply)
    (one : reply.question.length ≤ 1) : (Dns.Encode.message (cutShort reply)).length ≤ octets.length := by
  obtain ⟨header, questions⟩ := Dns.decodeWith_length read
  have to_ := DnsResponderSpec.responseTo_iff.mp to_
  have opt : (if reply.opt?.isSome then 11 else 0) ≤ 11 * q.additional.length := by
    split
    next has =>
      cases none_ : q.opt? with
      | none => simp [to_.no_opt none_] at has
      | some opt =>
        have := List.length_pos_of_mem (List.exists_of_findSome?_eq_some none_).choose_spec.1
        omega
    next => omega
  have asked : reply.question ⊆ q.question := by
    rcases to_.questions with same | ⟨_, _, sub⟩ | ⟨_, none_⟩
    · exact same ▸ List.Subset.refl _
    · exact sub.subset
    · simp [none_]
  rw [cutShort_length]
  match isQuestion : reply.question with
  | [] => simp only [List.map_nil, List.sum_nil]; omega
  | [qn] =>
    have := questions qn (asked (by simp [isQuestion]))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | _ :: _ :: _ => simp [isQuestion] at one

theorem question_chosen {payload : U16} {Q : responder.read.Query} {rp : responder.write.Reply} {qs : List Dns.Question} {an ns ar glue : List Dns.RR}
    {room : Nat} {sent : Dns.Message}
    (chosen : Chosen room (messageOf payload Q rp qs an ns ar) (messageOf payload Q rp qs an ns glue) (truncatedOf payload Q rp qs) sent) :
    sent.question = qs := by
  cases chosen <;> rfl

/-- What `answer` sent for a query that decodes is, cut short, no longer than the query. -/
theorem cutShort_sent (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    (good : DnsResponderStore.StoreGood MI config s) {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} (isQuery : RustSlice query)
    (isOut : RustSlice out) (run : (engine MI).answer s .Udp query out ask = ok (.Reply length, s', out')) {sent : Dns.Message}
    (fits : Dns.Wire.MessageFits sent) (octets : wireOf (out'.val.take length.val) = Dns.Encode.message sent) (one : sent.question.length ≤ 1)
    {q : Dns.Message} (read : Dns.decodeLenient (wireOf query.val) = .ok q) :
    (Dns.Encode.message (cutShort sent)).length ≤ query.length := by
  obtain ⟨_, reply, allowed⟩ := allowed_of_good hlaw good isQuery.short isOut.short run read
  obtain ⟨_, -, -, -, to_, encodes, -⟩ := allowed.cut
  have same := canon_sent fits (octets ▸ encodes)
  have one' : reply.question.length ≤ 1 := by
    have := congrArg (·.question.length) same
    simp only [Dns.Message.canon, List.length_map] at this
    exact this ▸ one
  rw [← cutShort_canon, same, cutShort_canon]
  exact (cutShort_within read to_ one').trans_eq (by simp [wireOf])

end DnsLoaded
