import Dns.Facts.DecodedLength
import DnsEngine.Lemmas.Responder.Writes.Rcode
import DnsEngine.Top.Loaded.FromLoads
import DnsEngine.Top.Loaded.TruncatedLength
import DnsEngine.Top.Loaded.Truncates

/-! # The server that runs truncates to no more than the query

A truncated reply has the header, at most one question and an OPT record of 11 octets (`cutShort_length`). The question is one of the query, and
the OPT record is there only if the query has one, which is no shorter (`cutShort_within`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsResponderWrites

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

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

theorem engine_truncates_within (hlaw : DnsResponderArena.MemoryLawful MI) : TruncatesWithinTheQuery (engine MI) := by
  intro s reached query out out' ask length s' q isQuery isOut run read
  obtain ⟨_, good⟩ := reached_good hlaw reached
  obtain ⟨large, -, enough, isLarge⟩ := longer_buffer (out := Slice.new _) (by simp only [Slice.length]; scalar_tac)
  obtain ⟨_, _, _, answer⟩ := answer_returns hlaw good .Udp ask isQuery.short isLarge
  cases reply_ends hlaw (DnsResponderLookupMeets.doneContent MI hlaw) good isQuery.short (query_of_reply run) answer with
  | missing missing => cases DnsEffect.Lib.ok_inj (missing.symm.trans run)
  | replies sends _ =>
    have is := sends.sendable
    obtain ⟨_, sent, -, atLeast, chosen, fits, answers⟩ := is.as_needed hlaw .Udp
    obtain ⟨_, _, _, finish, said, whole⟩ := answers isLarge
    obtain ⟨_, rfl⟩ := whole enough
    cases DnsEffect.Lib.ok_inj ((sends.run finish).symm.trans answer)
    cases said with | whole wrote =>
    obtain ⟨_, reply, allowed⟩ := allowed_of_good hlaw good isQuery.short isLarge answer read
    obtain ⟨_, -, -, -, to_, encodes, -⟩ := allowed.cut
    rw [wrote.octets] at encodes
    have same := canon_sent fits encodes
    obtain ⟨_, _, _, always, short⟩ := is.always hlaw .Udp isOut.short
    cases DnsEffect.Lib.ok_inj ((sends.run always).symm.trans run)
    cases short with | whole wrote =>
    have one : reply.question.length ≤ 1 := by
      have := congrArg (·.question.length) same
      simp only [Dns.Message.canon, List.length_map, question_chosen chosen] at this
      exact this ▸ is.one
    rw [wrote.1, ← cutShort_chosen is atLeast chosen, ← cutShort_canon, same, cutShort_canon]
    exact (cutShort_within read to_ one).trans_eq (by simp [wireOf])

end DnsLoaded
