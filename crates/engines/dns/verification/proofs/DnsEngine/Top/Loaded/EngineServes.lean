import DnsEngine.Lemmas.Responder.Writes.Rcode
import DnsEngine.Lemmas.Responder.Writes.StandsIn
import DnsEngine.Top.Loaded.FromLoads
import DnsEngine.Top.Loaded.Keeps
import DnsEngine.Top.Loaded.ServesAnswers

/-! # The `serve` that runs says what `answer` says

The walk of `serve` is the one of `KeepsEveryQuery` (`serves_keep`). Between two messages the server is one that the program could have
(`given_after`), and what comes of a message is what `answer` says, or a server failure for want of room (`turn_says`). -/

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

/-- What comes of one message. -/
theorem turn_says (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) {query : Slice U8} (isQuery : RustSlice query)
    (isBuffer : RustSlice buffer) (run : responder.resolve.Server.answer_or_fail MI s query buffer ask = ok (outcome, s1, buffer1)) :
    Turn (fun message reply => ∃ s1 query, Given (engine MI) limits udp loads s1 ∧ RustSlice query ∧ wireOf query.val = message ∧
      SaysTo (engine MI) loads udp s1 buffer.length ask query reply) (fun _ => True) (wireOf query.val) buffer.length buffer1 outcome := by
  have held := tables hlaw given
  obtain ⟨config, good, isUdp⟩ := held.good
  have came := turn hlaw good (lacks := fun _ => True) (fun _ => trivial) isQuery.short isBuffer.short run
  have said {reply : Option Dns.Bytes} (comes : SaysTo (engine MI) loads udp s buffer.length ask query reply) :
      ∃ s1 query', Given (engine MI) limits udp loads s1 ∧ RustSlice query' ∧ wireOf query'.val = wireOf query.val ∧
        SaysTo (engine MI) loads udp s1 buffer.length ask query' reply := ⟨s, query, given, isQuery, rfl, comes⟩
  cases came with
  | noRoom over most => exact .noRoom over most
  | missing is => exact .missing is
  | dropped silent =>
    cases (answer_or_fail_effect ..).mp run with
    | answered answer => exact .dropped (said (.silent rfl answer))
    | failed answer => exact absurd (answered_query answer nofun) silent
  | reply _ inBuffer most =>
    refine .reply (said ?_) inBuffer most
    cases (answer_or_fail_effect ..).mp run with
    | answered answer => exact .answer rfl answer
    | failed answer read error =>
      have writes := DnsResponderWrites.answer_writes hlaw (DnsResponderLookup.storeGood_rowsShort MI hlaw good) answer
      obtain ⟨_, _, decoded, qr, one, standard, version⟩ :=
        DnsResponderWrites.stands_for_asked hlaw (DnsResponderLookupMeets.doneContent MI hlaw) good isQuery.short isBuffer.short answer read error
      obtain ⟨_, fits, isFailure, octets, replies⟩ := DnsResponderWrites.failure_replies hlaw (writes.frame.good good) isQuery.short
        (writes.length ▸ isBuffer.short) read error decoded qr one standard version
      obtain ⟨_, _, allowed⟩ := allowed_of_replies (on := .Tcp) (replies _ (dataOf MI s) _) decoded
      obtain ⟨_, -, -, -, -, encodes, -⟩ := allowed.cut
      exact .failure rfl answer decoded held.serves (isUdp ▸ allowed) ((DnsResponderWrites.rcode_sent fits (octets ▸ encodes)).trans isFailure)

/-- Whatever a program loaded, `serve` says what `answer` says, or fails for want of room. -/
theorem engine_serves_what_it_answers (hlaw : DnsResponderArena.MemoryLawful MI) : ServesWhatItAnswers (engine MI) := by
  intro limits udp loads s given stream out buffer out' buffer' ask served s' isStream _ isBuffer run
  cases (serve_effect ..).mp run with
  | run walk consumed written _ =>
    obtain ⟨_, replies, kept, -⟩ := serves_keep (Inv := Given (engine MI) limits udp loads) (lacks := fun _ _ => True) isStream
      (fun {st} _ _ _ _ _ given isRoom isQuery framed inStream run => by
        have isBuffer : RustSlice st.buffer := by unfold RustSlice at isBuffer ⊢; rwa [isRoom]
        obtain ⟨_, good, -⟩ := (tables hlaw given).good
        exact ⟨isRoom ▸ turn_says hlaw given isQuery isBuffer run, given_after hlaw given isStream isBuffer inStream isQuery framed run,
          (DnsResponderWrites.answer_or_fail_writes hlaw (DnsResponderLookup.storeGood_rowsShort MI hlaw good) run).length.trans isRoom⟩)
      walk given rfl (Nat.le_refl _) kept_none
    rw [consumed, written, kept.taken]
    exact ⟨replies, kept.settled, kept.written⟩

end DnsLoaded
