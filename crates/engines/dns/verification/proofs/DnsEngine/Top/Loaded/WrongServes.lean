import DnsEngine.Top.Loaded.ServesAnswers
import DnsEngine.Top.Loaded.WrongErrors

/-! # Servers whose `serve` says something else than `answer`

One query is in the stream, and `out` and `buffer` have 512 octets each. Each server below takes the query and writes a reply to it, but
not the one that it owes.

* It writes a server failure, though there is room for the reply of `answer`, which is another one (`failing_refuted`).
* There is no room for the reply of `answer`, and it refuses the query, which is no failure of the server (`refusing_refuted`).
* `answer` is silent, and it writes a reply (`talking_refuted`).

A server failure takes the place of an answer alone. The other two have no room either, and fail where the RFCs want an error of its own, for a
query with an unknown VERSION (`bad_version_refuted`) and for one with an unknown OPCODE (`unknown_opcode_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongServes

open Example WrongErrors

def query : Dns.Bytes := Dns.Encode.message question

/-- The reply with this RCODE that `serve` writes. -/
def said (code : Fin (2 ^ 4)) : Slice U8 := octets (Dns.Encode.message (empty code))

/-- `answer` ends with `outcome` and leaves a refusal in the buffer. `serve` answers a stream that is the one message `asked` with `said code`, and
takes nothing from any other. -/
def server (outcome : responder.Outcome) (asked : Dns.Bytes) (code : Fin (2 ^ 4)) : Calls Unit :=
  { WrongErrors.server 5 with
    answer := fun _ _ _ _ _ => ok (outcome, (), said 5)
    serve := fun _ stream out buffer _ => if stream ≠ octets (Dns.tcpFrame asked) then
      ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, (), out, buffer) else
      let framed := octets (Dns.tcpFrame (Dns.Encode.message (empty code)))
      ok ({ consumed := stream.len, written := framed.len, stop := .Incomplete }, (), framed, buffer) }

/-- What the statement says of the one reply to `query`. -/
theorem reply_of {outcome : responder.Outcome} {query : Dns.Bytes} {code : Fin (2 ^ 4)}
    (one : Dns.deframe (wireOf (octets (Dns.tcpFrame query)).val) = ([query], [])) (small : (Dns.Encode.message (empty code)).length ≤ 510)
    (serves : ServesWhatItAnswers (server outcome query code)) : ∃ asked : Slice U8, wireOf asked.val = query ∧
      SaysTo (server outcome query code) loads 512 () 512 .Never asked (some (Dns.Encode.message (empty code))) := by
  obtain ⟨room, isRoom, long⟩ := a_buffer
  obtain ⟨replies, each, wrote⟩ := serves (loads := loads) (limits := Example.room) (udp := 512) (s := ())
    (.zone (loads := ⟨[], [], []⟩) (s := ()) (.made trivial) origin_ok rfl) (rustSlice_octets (Dns.tcpFrame query)) isRoom isRoom
    (ask := .Never) (ite_eq_right (by simp))
  rw [Slice.len_val, List.take_of_length_le le_rfl, one] at each
  obtain ⟨reply, _, ⟨_, asked, -, -, isQuery, passed⟩, no_more, rfl⟩ := List.forall₂_cons_left_iff.mp each
  cases no_more
  rw [Slice.len_val, List.take_of_length_le le_rfl, wireOf_octets, List.take_of_length_le (by simp [Dns.tcpFrame, Dns.beBytes]; omega)] at wrote
  cases reply with
  | none => simp [Dns.tcpFrame, Dns.beBytes] at wrote
  | some reply =>
    obtain rfl : Dns.Encode.message (empty code) = reply := by
      have := congrArg (List.drop 2) wrote
      simpa [Dns.tcpFrame, Dns.beBytes] using this
    exact ⟨asked, isQuery, long ▸ passed⟩

/-- Without room, the reply is a server failure that the RFCs allow. -/
theorem failure_of {code : Fin (2 ^ 4)} {asked : Dns.Message} (read : Dns.decodeLenient (Dns.Encode.message asked) = .ok asked)
    (one : Dns.deframe (wireOf (octets (Dns.tcpFrame (Dns.Encode.message asked))).val) = ([Dns.Encode.message asked], []))
    (small : (Dns.Encode.message (empty code)).length ≤ 510) (serves : ServesWhatItAnswers (server (.NoRoom 600#usize) (Dns.Encode.message asked) code)) :
    ∃ data full reply, Allowed (authority data 512) (.tcp 0) asked full reply (Dns.Encode.message (empty code)) ∧
      reply.rcode = Dns.Rcode.servFail := by
  obtain ⟨_, isQuery, comes⟩ := reply_of one small serves
  generalize isReply : some (Dns.Encode.message (empty code)) = reply at comes
  cases comes with
  | silent => cases isReply
  | answer _ answer => cases DnsEffect.Lib.ok_inj answer
  | failure _ _ read' _ allowed isFailure =>
    rw [isQuery, read] at read'
    cases read'
    exact ⟨_, _, _, Option.some.inj isReply ▸ allowed, isFailure⟩

/-- The server refuses the query when it answers, and `serve` does not. -/
theorem failing_refuted : ¬ ServesWhatItAnswers (server (.Reply (said 5).len) query 2) := fun serves => by
  obtain ⟨_, -, comes⟩ := reply_of (query := query) (by decide +kernel) (by decide +kernel) serves
  generalize isReply : some (Dns.Encode.message (empty 2)) = reply at comes
  cases comes with
  | silent => cases isReply
  | answer _ answer =>
    simp only [server, ok.injEq, Prod.mk.injEq, responder.Outcome.Reply.injEq] at answer
    obtain ⟨rfl, -, rfl⟩ := answer
    rw [Slice.len_val, List.take_of_length_le le_rfl, said, wireOf_octets] at isReply
    exact absurd isReply (by decide +kernel)
  | failure _ answer => cases DnsEffect.Lib.ok_inj answer

theorem refusing_refuted : ¬ ServesWhatItAnswers (server (.NoRoom 600#usize) query 5) := fun serves => by
  obtain ⟨_, _, _, allowed, isFailure⟩ := failure_of (asked := question) (by decide +kernel) (by decide +kernel) (by decide +kernel) serves
  have sent : wireOf ((said 5).val.take (said 5).len.val) = Dns.Encode.message (empty 5) := by decide +kernel
  exact absurd ((read_code (.inr rfl) (sent ▸ allowed)).symm.trans isFailure) (by decide)

theorem talking_refuted : ¬ ServesWhatItAnswers (server .Dropped query 2) := fun serves => by
  obtain ⟨_, -, comes⟩ := reply_of (query := query) (by decide +kernel) (by decide +kernel) serves
  generalize isReply : some (Dns.Encode.message (empty 2)) = reply at comes
  cases comes with
  | silent => cases isReply
  | answer _ answer | failure _ answer => cases DnsEffect.Lib.ok_inj answer

/-- The query with the EDNS version 1. -/
def badVersion : Dns.Message := { question with
  additional := [.opt { udpPayloadSize := 1232, extendedRcode := 0, version := 1, dnssecOk := false, z := 0, options := [] }] }

/-- The query with an OPCODE that the server does not have. -/
def unknownOpcode : Dns.Message := { question with header := { question.header with opcode := 2 } }

/-- BADVERS is what a query with VERSION 1 gets (RFC 6891, section 6.1.3). -/
theorem bad_version_refuted : ¬ ServesWhatItAnswers (server (.NoRoom 600#usize) (Dns.Encode.message badVersion) 2) := fun serves => by
  obtain ⟨_, _, _, allowed, isFailure⟩ :=
    failure_of (asked := badVersion) (by decide +kernel) (by decide +kernel) (by decide +kernel) serves
  obtain ⟨_, truncation⟩ := allowed.cut
  have response := DnsResponderSpec.responseTo_iff.mp (DnsResponderSpec.truncation_iff.mp truncation).sent_response
  exact absurd (((response.opt _ rfl).badvers (by decide)).mp (by decide)) (isFailure ▸ by decide)

/-- NOTIMP is what a query with OPCODE 2 gets (RFC 1035, section 4.1.1). -/
theorem unknown_opcode_refuted : ¬ ServesWhatItAnswers (server (.NoRoom 600#usize) (Dns.Encode.message unknownOpcode) 2) := fun serves => by
  obtain ⟨_, _, _, allowed, isFailure⟩ := failure_of (asked := unknownOpcode) (by decide +kernel) (by decide +kernel) (by decide +kernel) serves
  obtain ⟨_, -, -, -, -, notImplemented, -⟩ := allowed.rules
  have code := (notImplemented rfl (by decide)).2.2 (by simp [unknownOpcode, question, Dns.Message.opt?])
  obtain ⟨_, truncation⟩ := allowed.cut
  have fields := DnsResponderSpec.truncation_iff.mp truncation
  rw [Dns.Message.rcode, (DnsResponderSpec.responseTo_iff.mp fields.full_response).no_opt rfl] at code
  rw [Dns.Message.rcode, (DnsResponderSpec.responseTo_iff.mp fields.sent_response).no_opt rfl,
    (DnsResponderSpec.truncates_iff.mp fields.truncates).header] at isFailure
  exact absurd (code.symm.trans isFailure) (by decide)

end DnsLoaded.WrongServes
