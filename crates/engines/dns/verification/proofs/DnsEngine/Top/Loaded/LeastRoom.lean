import DnsEngine.Lemmas.Responder.Writes.StandsIn
import DnsEngine.Top.Loaded.AnswerReturns
import DnsEngine.Top.Loaded.CutShort

/-! # How long a buffer `serve` needs

When `answer_or_fail` has no room for a server failure either, it says how long that is. No reply to the query is shorter (`least_reply`), nor is the
one that `answer` had no room for (`least_sent`). A buffer of just this length has room for a reply (`enough_room`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderBare DnsResponderStore DnsResponderFinish DnsResponderWrites DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s s1 s2 : responder.Server M Z R B O S X}
  {query out out1 out2 : Slice U8} {ask : responder.Ask} {q : responder.read.Query} {outcome : responder.Outcome} {size : Nat}

/-- How a reply of `size` octets ends, in a buffer of `room` octets. -/
inductive OfSize (size room : Nat) : responder.Outcome → Prop
  | reply {length : Usize} (is : length.val = size) : OfSize size room (.Reply length)
  | noRoom {length : Usize} (is : length.val = size) (over : room < size) : OfSize size room (.NoRoom length)

theorem servfail_size (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s1) (isQuery : query.length + 65600 ≤ Usize.max)
    (short : out1.length + 65600 ≤ Usize.max) (frame : Frame MI s s1) (is : ErrorSize MI s query q size)
    (error : responder.resolve.Server.error MI s1 q query responder.write.SERVFAIL .Tcp .AsNeeded out1 = ok (outcome, s2, out2)) :
    OfSize size out1.length outcome := by
  obtain ⟨_, _, _, _, sends, -, unblocked, -, size'⟩ := error_sends (q := q) (on := .Tcp) hlaw good (query := query) (by omega) servfail_small
  obtain ⟨_, _, _, finish, said⟩ := bare_finish hlaw (on := .Tcp) sends.sendable unblocked short
  cases DnsEffect.Lib.ok_inj ((sends.run finish).symm.trans error)
  have length := (bare_length sends.sendable unblocked).trans (is.unique frame size').symm
  cases said with
  | whole wrote => exact .reply (wrote.1.trans length)
  | noRoom isLength over => exact .noRoom (isLength.trans length) (isLength.trans length ▸ over)

/-- Every reply to a query that decodes has the header, the question if the query has just that one, and an OPT record if the query has one. An
error reply has no more. -/
theorem least_reply (good : StoreGood MI config s) (isQuery : query.length + 65600 ≤ Usize.max) (read : responder.read.read query = ok q)
    (is : ErrorSize MI s query q size) {m reply : Dns.Message} (decoded : Dns.decodeLenient (wireOf query.val) = .ok m)
    (to_ : Dns.ResponseTo m reply) {octets : Dns.Bytes} (encodes : Dns.Encodes reply octets) : size ≤ octets.length := by
  obtain ⟨⟨sent, isSent, same⟩, -⟩ := encodes
  obtain ⟨header, questions⟩ := Dns.decodeWith_length isSent
  have to_ := DnsResponderSpec.responseTo_iff.mp to_
  obtain ⟨_, _, reads⟩ := decoded_reads query isQuery m decoded to_.query
  cases DnsEffect.Lib.ok_inj (read.symm.trans reads.ok_eq)
  have opt : (if q.opt_present then 11 else 0) ≤ 11 * sent.additional.length := by
    split
    next has =>
      cases isOpt : m.opt? with
      | none => simp [(reads.opt_none isOpt).1] at has
      | some opt =>
        obtain ⟨_, echo, -⟩ := (to_.opt opt isOpt).echo
        rw [← canon_opt, ← same, canon_opt] at echo
        have := List.length_pos_of_mem (List.exists_of_findSome?_eq_some echo).choose_spec.1
        omega
    next => omega
  obtain ⟨st, len, view, echoed, rfl⟩ := is
  cases len with
  | none => simp only [Option.elim_none]; omega
  | some len =>
  cases echoed with | @expanded op asked _ _ _ opcode echo first isStage expand =>
  simp only [echoB, Bool.and_eq_true, decide_eq_true_eq] at echo
  obtain ⟨qn, one⟩ := List.length_eq_one_iff.mp (reads.qdcount_val.symm.trans (congrArg UScalar.val echo.1.2))
  obtain ⟨_, first'⟩ := DnsResponderEcho.first_asked query m decoded _ _ reads.kept reads.events qn [] one
  cases Option.some.inj (first.symm.trans first'.first_eq)
  obtain ⟨_, view', long, few⟩ := (DnsResponderUndecoded.store_ready MI config s good).stage
  cases DnsEffect.Lib.ok_inj (view.symm.trans view')
  obtain ⟨_, _, expand', isLength, -⟩ := DnsResponderLookup.asked_staged first' (isStage ▸ long) (isStage ▸ few) isQuery
  cases DnsEffect.Lib.ok_inj (expand.symm.trans expand')
  -- The reply has the question, and the client reads one with a name as long.
  have standard : m.header.opcode.val = 0 := by
    obtain ⟨_, opcode', isOpcode⟩ := DnsEffect.Responder.Read.opcode_answers q
    cases DnsEffect.Lib.ok_inj (opcode.symm.trans opcode')
    rw [← reads.opcode_val, ← isOpcode, echo.1.1]; rfl
  have asks : reply.question = [qn] := by
    rcases to_.questions with same | ⟨-, many, -⟩ | ⟨⟨other, -⟩, -⟩
    · exact same.trans one
    · simp [one] at many
    · exact absurd standard other
  have asked' := congrArg (·.question) same
  simp only [Dns.Message.canon, asks, List.map_cons, List.map_nil] at asked'
  obtain ⟨qn', isSent', canon⟩ := List.map_eq_singleton_iff.mp asked'
  have sameLength : qn'.qname.wireLength = qn.qname.wireLength := by
    simpa [DnsNameWire.wireLength_canon] using congrArg (·.qname.wireLength) canon
  have := questions qn' (by simp [isSent'])
  simp only [Option.elim_some, isLength, Dns.Wire.length_flat]
  omega

/-- `answer` had no room for its reply. That is no shorter than an error reply, and has the same length with any other buffer. -/
theorem least_sent (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (isQuery : query.length + 65600 ≤ Usize.max)
    (isOut : out.length + 65600 ≤ Usize.max) (read : responder.read.read query = ok q) (is : ErrorSize MI s query q size) {needed : Usize}
    (answer : responder.resolve.Server.answer MI s .Tcp query out ask = ok (.NoRoom needed, s1, out1)) :
    size ≤ needed.val ∧ ∀ {more : Slice U8}, more.length + 65600 ≤ Usize.max → ∃ outcome s1 more1,
      responder.resolve.Server.answer MI s .Tcp query more ask = ok (outcome, s1, more1) ∧ OfSize needed.val more.length outcome := by
  cases reply_ends hlaw (DnsResponderLookupMeets.doneContent MI hlaw) good isQuery (answered_query answer nofun) answer with
  | missing missing => cases DnsEffect.Lib.ok_inj (missing.symm.trans answer)
  | replies sends _ kind =>
  obtain ⟨_, _, -, enough, chosen, -, answers⟩ := sends.sendable.as_needed hlaw .Tcp
  obtain ⟨_, _, _, finish, said, -⟩ := answers isOut
  cases DnsEffect.Lib.ok_inj ((sends.run finish).symm.trans answer)
  cases said with | noRoom isLength =>
  refine ⟨?_, fun short => ?_⟩
  · cases kind with
    | form read' _ unblocked size' =>
      cases DnsEffect.Lib.ok_inj (read.symm.trans read')
      obtain rfl := chosen.eq_whole ((sends.sendable.question_few unblocked).trans (by omega))
      exact (((is.unique (Frame.refl MI s) size').trans (bare_length sends.sendable unblocked).symm).trans isLength.symm).le
    | asked asks =>
      obtain ⟨_, -, long, isLong⟩ := longer_buffer isOut
      obtain ⟨_, _, _, finish, said, whole⟩ := answers isLong
      obtain ⟨_, rfl⟩ := whole long
      cases said with | whole wrote =>
      obtain ⟨_, _, allowed⟩ := allowed_of_good hlaw good isQuery isLong (sends.run finish) asks.read
      obtain ⟨_, -, -, -, to_, encodes, -⟩ := allowed.cut
      rw [isLength, ← wrote.octets]
      exact least_reply good isQuery read is asks.read to_ encodes
  · obtain ⟨_, _, _, finish, said, -⟩ := answers short
    refine ⟨_, _, _, sends.run finish, ?_⟩
    cases said with
    | whole wrote => exact .reply (wrote.1.trans isLength.symm)
    | noRoom isLength' over => exact .noRoom (isLength'.trans isLength.symm) (isLength.trans isLength'.symm ▸ over)

/-- `answer_or_fail` has no room, and says that it needs `length` octets. An error reply has as many, and a buffer that is as long is filled. -/
theorem enough_room (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (isQuery : query.length + 65600 ≤ Usize.max)
    (isOut : out.length + 65600 ≤ Usize.max) {length : Usize}
    (run : responder.resolve.Server.answer_or_fail MI s query out ask = ok (.NoRoom length, s2, out2)) :
    (∃ q, responder.read.read query = ok q ∧ ErrorSize MI s query q length.val) ∧
    (∃ needed s1 out1, responder.resolve.Server.answer MI s .Tcp query out ask = ok (.NoRoom needed, s1, out1)) ∧
    ∀ {more : Slice U8}, more.length + 65600 ≤ Usize.max → more.length = length.val →
      ∃ s' more', responder.resolve.Server.answer_or_fail MI s query more ask = ok (.Reply length, s', more') := by
  have rowsShort := DnsResponderLookup.storeGood_rowsShort MI hlaw good
  cases (answer_or_fail_effect ..).mp run with
  | answered _ room => exact absurd rfl (room length)
  | @failed _ _ _ q _ answer read error =>
  obtain ⟨_, _, _, _, -, -, -, -, isSize⟩ := error_sends (q := q) (on := .Tcp) hlaw good (query := query) (by omega) servfail_small
  have writes := answer_writes hlaw rowsShort answer
  cases servfail_size hlaw (writes.frame.good good) isQuery (writes.length ▸ isOut) writes.frame isSize error with | noRoom is =>
  obtain ⟨atLeast, again⟩ := least_sent hlaw good isQuery isOut read isSize answer
  refine ⟨⟨q, read, is ▸ isSize⟩, ⟨_, _, _, answer⟩, fun {more} short isLength => ?_⟩
  obtain ⟨_, _, _, answer', came⟩ := again short
  cases came with
  | @reply sent isSent =>
    have run' := (answer_or_fail_effect ..).mpr (.answered answer' nofun)
    cases turn hlaw good (lacks := fun _ => True) (fun _ => trivial) isQuery short run' with | reply _ inBuffer =>
    obtain rfl : sent = length := UScalar.eq_of_val_eq (by omega)
    exact ⟨_, _, run'⟩
  | noRoom _ over =>
    have writes := answer_writes hlaw rowsShort answer'
    obtain ⟨_, _, _, _, error', -⟩ := error_short hlaw (writes.frame.good good) q .Tcp (query := query) (by omega) servfail_small
      (writes.length ▸ short)
    cases servfail_size hlaw (writes.frame.good good) isQuery (writes.length ▸ short) writes.frame isSize error' with
    | @reply sent isSent =>
      obtain rfl : sent = length := UScalar.eq_of_val_eq (isSent.trans is.symm)
      exact ⟨_, _, (answer_or_fail_effect ..).mpr (.failed answer' read error')⟩
    | noRoom _ over => have := writes.length; simp only [Slice.length] at *; omega

end DnsLoaded
