import DnsEngine.Lemmas.Responder.Writes.Failure
import DnsEngine.Top.Loaded.Stream
import DnsEngine.Top.Responder.LookupMeets

/-! # What `serve` does with one message

`serve` gives each message to `answer_or_fail`, with a buffer of any length. `turn` says what comes of it. If the buffer had room, the answer is
the one for a buffer that takes every message (`answer_elsewhere`), which meets the RFCs. If it had none, a server failure takes its place. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderStore DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
  {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {outcome : responder.Outcome}

/-- What comes of `message`, with a buffer of `room` octets that is `out` afterwards. `lacks` holds for a name that is reported missing. -/
inductive Turn (lacks : names.Name → Prop) (message : Dns.Bytes) (room : Nat) (out : Slice U8) : responder.Outcome → Prop
  | dropped (noQuery : ¬ IsQuery message) : Turn lacks message room out .Dropped
  | reply {length : Usize} (isQuery : IsQuery message) (answers : Answers message (wireOf (out.val.take length.val)))
      (inBuffer : length.val ≤ room) (most : length.val ≤ longestMessage) : Turn lacks message room out (.Reply length)
  | noRoom {length : Usize} (over : room < length.val) (most : length.val ≤ longestFailure) :
      Turn lacks message room out (.NoRoom length)
  | missing {missing : names.Name} (is : lacks missing) : Turn lacks message room out (.Missing missing)

/-- Only a query gets more than nothing. -/
theorem answered_query (run : responder.resolve.Server.answer MI s on query out ask = ok (outcome, s', out')) (kept : outcome ≠ .Dropped) :
    IsQuery (wireOf query.val) := by
  cases (reply_to_effect MI s on .AsNeeded query out ask _).mp run with
  | dropped | noQuestion | unexpanded => exact absurd rfl kept
  | unsupported head | malformed head => exact DnsResponderAnswer.query_of_head head
  | count whole | badVersion whole | transfer whole | standard whole => exact DnsResponderAnswer.query_of_head whole.head

/-- A reply whose header, as it is decoded, has QR set and the ID of the query. -/
theorem answers_of_decoded {query reply : Dns.Bytes} {opaque_ : Bool} {message : Dns.Message} (decoded : Dns.decodeWith opaque_ reply = .ok message)
    (qr : message.header.qr = true) (id : message.header.id.val = Dns.be16 query 0) : Answers query reply := by
  obtain ⟨whole, header⟩ := DnsResponderQuery.decoded_header _ _ _ decoded
  rw [header] at qr id
  simp only [Dns.decodeHeader, Dns.bits, beq_iff_eq] at qr id
  exact ⟨whole, by omega, by rwa [Nat.mod_eq_of_lt (DnsMessage.be16_lt _ _)] at id⟩

theorem answers_of_encoded {query reply : Dns.Bytes} {message : Dns.Message} (encodes : Dns.Encodes message reply)
    (qr : message.header.qr = true) (id : message.header.id.val = Dns.be16 query 0) : Answers query reply := by
  obtain ⟨⟨actual, decoded, same⟩, -⟩ := encodes
  have header : actual.header = message.header :=
    show actual.canon.header = message.canon.header from congrArg _ same
  exact answers_of_decoded decoded (header ▸ qr) (header ▸ id)

/-- A reply over TCP that the RFCs allow is a reply to the query, and fits a TCP message. -/
theorem answers_of_served {p : Dns.Run.Responder} {connection : Nat} {src dst rs rd : Dns.Endpoint} {query reply : Dns.Bytes}
    (served : Dns.Run.ServedOk p { on := .tcp connection, src, dst, query, reply := some (rs, rd, reply), sessionUnavailable := false }) :
    Answers query reply ∧ reply.length ≤ longestMessage := by
  obtain ⟨-, -, -, allowed⟩ := served
  obtain ⟨-, -, -, undecoded, decoded⟩ := allowed rs rd reply rfl
  cases read : Dns.decodeWith p.opq query with
  | error err =>
    obtain ⟨_, encodes, answer, -, -, limit, -⟩ := undecoded err read
    refine ⟨?_, limit⟩
    cases opcode : p.supportedOpcode (Dns.Run.receivedOpcode query) with
    | true =>
      obtain ⟨-, -, -, qr, id, -⟩ := answer.1 opcode
      exact answers_of_encoded encodes qr id
    | false =>
      obtain ⟨-, -, -, qr, id, -⟩ := answer.2 opcode
      exact answers_of_encoded encodes qr id
  | ok q =>
    obtain ⟨_, _, _, truncation, -⟩ := decoded q read
    obtain ⟨-, -, -, response, encodes, limit, -⟩ := truncation
    obtain ⟨-, qr, id, -⟩ := response
    refine ⟨answers_of_encoded encodes qr ((congrArg Fin.val id).trans ?_), limit⟩
    rw [(DnsResponderQuery.decoded_header _ _ _ read).2]
    exact Nat.mod_eq_of_lt (DnsMessage.be16_lt _ _)

/-- What comes of a message, whatever its octets and the buffer are. -/
theorem turn (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} (good : StoreGood MI config s) {lacks : names.Name → Prop}
    (reported : ∀ {missing s' out'}, responder.resolve.Server.answer MI s .Tcp query out ask = ok (.Missing missing, s', out') → lacks missing)
    (isQuery : query.length + 65600 ≤ Usize.max) (isOut : out.length + 65600 ≤ Usize.max)
    (run : responder.resolve.Server.answer_or_fail MI s query out ask = ok (outcome, s', out')) :
    Turn lacks (wireOf query.val) out.length out' outcome := by
  have rowsShort := DnsResponderLookup.storeGood_rowsShort MI hlaw good
  cases (answer_or_fail_effect MI s query out ask _).mp run with
  | answered answer room =>
    obtain ⟨long, longer, enough, isLong⟩ := DnsResponderWrites.longer_buffer isOut
    obtain ⟨outcome, _, long', again, same⟩ := DnsResponderWrites.answer_elsewhere (other := long) room answer
    obtain ⟨rfl, rfl, sent⟩ := same longer
    obtain ⟨-, -, -, serves⟩ :=
      ((DnsResponderLookupMeets.contracts MI hlaw).answer hlaw config s .Tcp query long ask good enough isLong isQuery).of_run again
    have serves := serves (Slice.new _) 0
    let client : Dns.Endpoint := ⟨[], 0⟩
    cases outcome with
    | Dropped =>
      refine .dropped fun wanted => ?_
      have replied := (serves client client).1 ⟨fun _ _ => rfl, nofun⟩ (.inr ⟨wanted.1, Nat.div_eq_of_lt wanted.2⟩)
      cases replied
    | Reply length =>
      obtain ⟨inLong, serves⟩ := serves
      obtain ⟨answers, few⟩ := answers_of_served (serves client client client client nofun fun _ _ => ⟨rfl, rfl⟩)
      have same : wireOf (long'.val.take length.val) = wireOf (out'.val.take length.val) := by
        rw [wireOf_take, wireOf_take]; exact sent length rfl
      have writes := (DnsResponderWrites.answer_writes hlaw rowsShort answer).length
      have sizes := congrArg List.length same
      rw [same] at answers few
      simp only [wireOf_length, List.length_take, Slice.length] at sizes few inLong writes
      exact .reply (answered_query answer nofun) answers (by simp only [Slice.length]; omega) (by omega)
    | NoRoom length => exact absurd rfl (room length)
    | Missing => exact .missing (reported answer)
  | @failed _ _ _ q _ answer read error =>
    have writes := DnsResponderWrites.answer_writes hlaw rowsShort answer
    obtain ⟨_, _, _, full, again, failure⟩ := DnsResponderWrites.error_short hlaw (DnsResponderUndecoded.store_ready MI _ _ (writes.frame.good good)) q .Tcp
      (query := query) (by omega) (rcode := responder.write.SERVFAIL) (by rw [DnsEffect.Responder.Write.SERVFAIL_val]; decide) (writes.length ▸ isOut)
    rw [error, ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at again
    obtain ⟨rfl, rfl, rfl⟩ := again
    have wanted := answered_query answer nofun
    obtain ⟨_, _, reads⟩ := DnsResponderRead.read_events query isQuery (by simpa [wireOf] using wanted.1)
    have same := reads.ok_eq
    rw [read, ok.injEq] at same
    subst same
    cases failure.sent with
    | whole wrote =>
      have octets := DnsResponderLookupDone.wrote_eq wrote
      have few := failure.few
      have sizes := congrArg List.length octets
      simp only [wireOf_length, List.length_take, ← wrote.1] at sizes few
      have length := (DnsResponderWrites.error_writes hlaw error).length.trans writes.length
      simp only [Slice.length] at length
      refine .reply wanted (octets ▸ answers_of_decoded (Dns.Wire.decode_message false failure.fits) ?_ ?_)
        (by simp only [Slice.length]; omega) (by unfold longestMessage; omega)
      · rw [failure.header]
        exact (DnsResponderError.header_of _ _ (by scalar_tac) (DnsResponderFinish.flagsAT_lt _ _ _ _)).qr.trans
          (by rw [DnsResponderFinish.fa_qr]; rfl)
      · rw [failure.header]
        exact (DnsResponderError.header_of _ _ (by scalar_tac) (DnsResponderFinish.flagsAT_lt _ _ _ _)).id_val.trans reads.id_val
    | noRoom isLength over => exact .noRoom (writes.length ▸ over) (isLength ▸ failure.few)

end DnsLoaded
