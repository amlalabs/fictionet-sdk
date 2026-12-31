import DnsEngine.Lemmas.Responder.Writes.Rcode
import DnsEngine.Lemmas.Responder.Writes.StandsIn
import DnsEngine.Top.Loaded.FromLoads
import DnsEngine.Top.Loaded.Keeps
import DnsEngine.Top.Loaded.LeastRoom
import DnsEngine.Top.Loaded.Stops

/-! # The `serve` that runs says what `answer` says

The walk of `serve` is the one of `KeepsEveryQuery` (`serves_keep`). Between two messages the server is one that the program could have
(`given_after`), and what comes of a message is what `answer` says, or a server failure for want of room (`turn_says`). When that has no room
either, `serve` names its length (`shortest`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderStore DnsEffect.Responder.Resolve DnsEffect.Responder.Stream

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {limits : responder.Limits} {udp : Nat} {loads : Loads}
  {s s1 : responder.Server M Z R B O S X} {stream buffer buffer1 : Slice U8} {ask : responder.Ask} {outcome : responder.Outcome}
  {message : fictionet_proto_dns.dns_framing.StreamMessage} {at_ taken : Usize}

/-- At each place in the stream is one message at most. -/
theorem framed_unique {message' : fictionet_proto_dns.dns_framing.StreamMessage} {taken' : Usize} (framed : Framed stream at_ message taken)
    (framed' : Framed stream at_ message' taken') : message = message' := by
  cases framed with | parse slice parsed =>
  cases framed' with | parse slice' parsed' =>
  cases DnsEffect.Lib.ok_inj (slice.symm.trans slice')
  cases DnsEffect.Lib.ok_inj (parsed.symm.trans parsed')
  rfl

/-- A message in the stream is the first one of the stream that begins with it. -/
theorem framed_first_of (framed : Framed stream at_ message taken) (inStream : at_.val ≤ stream.length) :
    ∃ rest : Slice U8, rest.length ≤ stream.length ∧ Framed rest 0#usize message taken := by
  obtain ⟨rest, index, isRest, -⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec (α := U8) { start := at_ } stream inStream)
  obtain ⟨all, whole, isAll, -⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec (α := U8) { start := 0#usize } rest (Nat.zero_le _))
  obtain rfl : all = rest := Slice.eq_iff _ _ |>.mpr isAll
  cases framed with | parse slice parsed size =>
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst, index] at slice
  cases DnsEffect.Lib.ok_inj slice
  exact ⟨all, by simp [Slice.length, isRest], .parse whole parsed size⟩

/-- The server after one message is one that the program could have: it calls `serve` with the stream from this message on, and with no room in
`out` for a reply. -/
theorem given_after (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) (isStream : RustSlice stream)
    (isBuffer : RustSlice buffer) (inStream : at_.val ≤ stream.length) (isQuery : RustSlice message.message)
    (framed : Framed stream at_ message taken)
    (run : responder.resolve.Server.answer_or_fail MI s message.message buffer ask = ok (outcome, s1, buffer1)) :
    Given (engine MI) limits udp loads s1 := by
  cases (answer_or_fail_effect ..).mp run with
  | answered answer => exact .answered given answer
  | failed answer =>
    obtain ⟨_, good, -⟩ := (tables hlaw given).good
    obtain ⟨rest, few, framed⟩ := framed_first_of framed inStream
    obtain ⟨_, _, _, _, serve⟩ := serve_returns hlaw good ask (stream := rest) (out := Slice.new U8) (by have := isStream.short; omega) isBuffer.short
    have called := Given.served (server := engine MI) given serve
    cases (serve_effect ..).mp serve with
    | run walk =>
    cases walk with
    | spent over => exact absurd over (Nat.not_lt_zero _)
    | incomplete _ slice parsed =>
      cases framed with
      | parse slice' parsed' =>
        cases DnsEffect.Lib.ok_inj (slice.symm.trans slice')
        cases DnsEffect.Lib.ok_inj (parsed.symm.trans parsed')
    | dropped _ framed' run' =>
      cases framed_unique framed framed'
      cases DnsEffect.Lib.ok_inj (run'.symm.trans run)
      cases turn hlaw good (lacks := fun _ => True) (fun _ => trivial) isQuery.short isBuffer.short run with
      | dropped silent => exact absurd (answered_query answer nofun) silent
    | replied _ _ _ _ view wrote =>
      have frame := frame_written (Nat.zero_le _) view wrote
      have := frame.room
      simp [start, frame.size] at this
    | unwritten _ framed' run' | crowded _ framed' run' | wanting _ framed' run' =>
      cases framed_unique framed framed'
      cases DnsEffect.Lib.ok_inj (run'.symm.trans run)
      exact called

/-- The reply to one message is that of `answer`, or a server failure. -/
theorem reply_says (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) {query : Slice U8}
    (isQuery : RustSlice query) (isBuffer : RustSlice buffer) {length : Usize}
    (run : responder.resolve.Server.answer_or_fail MI s query buffer ask = ok (.Reply length, s1, buffer1)) :
    SaysTo (engine MI) loads udp s buffer.length ask query (some (wireOf (buffer1.val.take length.val))) := by
  have held := tables hlaw given
  obtain ⟨config, good, isUdp⟩ := held.good
  cases (answer_or_fail_effect ..).mp run with
  | answered answer => exact .answer rfl answer
  | failed answer read error =>
    have writes := DnsResponderWrites.answer_writes hlaw (DnsResponderLookup.storeGood_rowsShort MI hlaw good) answer
    obtain ⟨_, _, asks⟩ :=
      DnsResponderWrites.stands_for_asked hlaw (DnsResponderLookupMeets.doneContent MI hlaw) good isQuery.short isBuffer.short answer read error
    obtain ⟨_, fits, isFailure, octets, replies⟩ := DnsResponderWrites.failure_replies hlaw (writes.frame.good good) isQuery.short
      (writes.length ▸ isBuffer.short) read error asks
    obtain ⟨_, _, allowed⟩ := allowed_of_replies (on := .Tcp) (replies _ (dataOf MI s) _) asks.read
    obtain ⟨_, -, -, -, -, encodes, -⟩ := allowed.cut
    exact .failure rfl answer asks.read held.serves (isUdp ▸ allowed) ((DnsResponderWrites.rcode_sent fits (octets ▸ encodes)).trans isFailure)

/-- Without room for a server failure, `serve` names the length of the shortest reply. -/
theorem shortest (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) {query : Slice U8}
    (isQuery : RustSlice query) (isBuffer : RustSlice buffer) {length : Usize} (few : length.val ≤ longestFailure)
    (run : responder.resolve.Server.answer_or_fail MI s query buffer ask = ok (.NoRoom length, s1, buffer1)) :
    Shortest (engine MI) loads udp s buffer.length ask query length.val := by
  obtain ⟨_, good, -⟩ := (tables hlaw given).good
  obtain ⟨⟨_, read, isSize⟩, ⟨_, _, _, answer⟩, enough⟩ := enough_room hlaw good isQuery.short isBuffer.short run
  constructor
  · let more : Slice U8 := Slice.from (List.replicate length.val 0#u8) (by simp; scalar_tac)
    have isLength : more.length = length.val := by simp [more]
    have isMore : RustSlice more := by rw [RustSlice, isLength]; unfold longestFailure at few; scalar_tac
    obtain ⟨_, more1, run⟩ := enough isMore.short isLength
    refine ⟨_, isLength ▸ reply_says hlaw given isQuery isMore run, ?_⟩
    cases turn hlaw good (lacks := fun _ => True) (fun _ => trivial) isQuery.short isMore.short run with | reply _ inBuffer =>
    have := (DnsResponderWrites.answer_or_fail_writes hlaw (DnsResponderLookup.storeGood_rowsShort MI hlaw good) run).length
    simp only [wireOf_length, List.length_take, Slice.length] at *
    omega
  · intro reply comes
    generalize isReply : some reply = said at comes
    cases comes with
    | silent => cases isReply
    | answer isRoom answer' =>
      obtain ⟨_, _, _, again, same⟩ := DnsResponderWrites.answer_elsewhere (other := buffer) (by simp) answer'
      obtain ⟨rfl, -⟩ := same isRoom.le
      cases DnsEffect.Lib.ok_inj (again.symm.trans answer)
    | failure _ _ decoded _ allowed =>
      cases isReply
      obtain ⟨_, -, -, -, to_, encodes, -⟩ := allowed.cut
      exact least_reply good isQuery.short read isSize decoded to_ encodes

/-- `holds` for the octets `message`, and a server that the program could have. -/
def Met (MI : responder.Memory M Z R B O S X) (limits : responder.Limits) (udp : Nat) (loads : Loads) (message : Dns.Bytes)
    (holds : responder.Server M Z R B O S X → Slice U8 → Prop) : Prop :=
  ∃ s query, Given (engine MI) limits udp loads s ∧ RustSlice query ∧ wireOf query.val = message ∧ holds s query

/-- What comes of one message. -/
theorem turn_says (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) {query : Slice U8}
    (isQuery : RustSlice query) (isBuffer : RustSlice buffer)
    (run : responder.resolve.Server.answer_or_fail MI s query buffer ask = ok (outcome, s1, buffer1)) :
    Turn (fun message reply => Met MI limits udp loads message fun s query => SaysTo (engine MI) loads udp s buffer.length ask query reply)
      (fun stop => Met MI limits udp loads (wireOf query.val) fun s query => NeedsRoom (engine MI) loads udp s buffer.length ask query stop)
      (wireOf query.val) buffer.length buffer1 outcome := by
  obtain ⟨_, good, -⟩ := (tables hlaw given).good
  cases turn hlaw good (lacks := fun _ => True) (fun _ => trivial) isQuery.short isBuffer.short run with
  | noRoom is => exact .noRoom ⟨s, query, given, isQuery, rfl, shortest hlaw given isQuery isBuffer is.2 run⟩
  | missing => exact .missing ⟨s, query, given, isQuery, rfl, trivial⟩
  | reply _ inBuffer most => exact .reply ⟨s, query, given, isQuery, rfl, reply_says hlaw given isQuery isBuffer run⟩ inBuffer most
  | dropped silent =>
    cases (answer_or_fail_effect ..).mp run with
    | answered answer => exact .dropped ⟨s, query, given, isQuery, rfl, .silent rfl answer⟩
    | failed answer => exact absurd (answered_query answer nofun) silent

/-- What `serve` took from the stream has the replies of `answer`, and where it stops it names the length that is needed. -/
theorem serve_says (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) (isStream : RustSlice stream)
    (isBuffer : RustSlice buffer) {st : ServeState M Z R B O S X} {stop : responder.stream.Stop} {out : Slice U8}
    (walk : DnsEffect.Responder.Stream.Serves MI stream ask (start s out buffer) 0#usize st stop) :
    let told message reply := Met MI limits udp loads message fun s query => SaysTo (engine MI) loads udp s buffer.length ask query reply
    ∃ messages replies, Kept told stream st messages replies ∧
      Halted told (fun message stop => Met MI limits udp loads message fun s query => NeedsRoom (engine MI) loads udp s buffer.length ask query stop)
        (wireOf (stream.val.drop st.consumed.val)) (out.length - st.written.val) buffer.length stop :=
  serves_keep (Inv := Given (engine MI) limits udp loads) isStream
    (fun {st} _ _ _ _ _ given isRoom isQuery framed inStream run => by
      have isBuffer : RustSlice st.buffer := by unfold RustSlice at isBuffer ⊢; rwa [isRoom]
      obtain ⟨_, good, -⟩ := (tables hlaw given).good
      exact ⟨isRoom ▸ turn_says hlaw given isQuery isBuffer run, given_after hlaw given isStream isBuffer inStream isQuery framed run,
        (DnsResponderWrites.answer_or_fail_writes hlaw (DnsResponderLookup.storeGood_rowsShort MI hlaw good) run).length.trans isRoom⟩)
    walk given rfl (Nat.le_refl _) kept_none

/-- Whatever a program loaded, `serve` says what `answer` says, or fails for want of room. -/
theorem engine_serves_what_it_answers (hlaw : DnsResponderArena.MemoryLawful MI) : ServesWhatItAnswers (engine MI) := by
  intro limits udp loads s given stream out buffer out' buffer' ask served s' isStream _ isBuffer run
  cases (serve_effect ..).mp run with
  | run walk consumed written _ =>
    obtain ⟨_, replies, kept, -⟩ := serve_says hlaw given isStream isBuffer walk
    rw [consumed, written, kept.taken]
    exact ⟨replies, kept.settled, kept.written⟩

/-- Whatever a program loaded, `serve` asks for no more room than the next message needs. -/
theorem engine_asks_for_what_it_needs (hlaw : DnsResponderArena.MemoryLawful MI) : AsksForWhatItNeeds (engine MI) := by
  intro limits udp loads s given stream out buffer out' buffer' ask served s' isStream _ isBuffer run message isFirst
  cases (serve_effect ..).mp run with
  | run walk consumed _ stopped =>
    obtain ⟨_, _, -, halted⟩ := serve_says hlaw given isStream isBuffer walk
    rw [consumed] at isFirst
    rw [stopped]
    cases halted with
    | incomplete none_ => simp [none_] at isFirst
    | outFull first sent isLength =>
      cases Option.some.inj (first.symm.trans isFirst)
      obtain ⟨s, query, given, isQuery, same, comes⟩ := sent
      exact ⟨s, query, given, isQuery, same, _, comes, isLength⟩
    | stopped first is => cases Option.some.inj (first.symm.trans isFirst); exact is

end DnsLoaded
