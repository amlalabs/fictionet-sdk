import DnsEngine.Top.Loaded.Missing
import DnsEngine.Top.Loaded.ServeReturns

/-! # The server that runs keeps every query

`serve` takes one message after another from the stream. `Kept` says what is true between two of them: the messages that were taken have their
replies in `out`. Each turn keeps it, and says why `serve` stops if it does (`engine_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsEffect.Responder.Stream

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

theorem empty_deframe : Dns.deframe [] = ([], []) := Dns.Liveness.deframe_neg (by simp)

/-- What was taken from the stream so far is `messages`, each whole, and each has the reply in `out` that it wants. -/
structure Kept (stream : Slice U8) (st : ServeState M Z R B O S X) (messages : List Dns.Bytes) (replies : List (Option Dns.Bytes)) : Prop where
  inStream : st.consumed.val ≤ stream.length
  inOut : st.written.val ≤ st.out.length
  taken : Dns.deframe (wireOf (stream.val.take st.consumed.val)) = (messages, [])
  settled : List.Forall₂ Settled messages replies
  written : wireOf (st.out.val.take st.written.val) = ((replies.filterMap id).map Dns.tcpFrame).flatten

variable {stream : Slice U8} {st : ServeState M Z R B O S X} {messages : List Dns.Bytes} {replies : List (Option Dns.Bytes)}
  {taken consumed : Usize} {message : fictionet_proto_dns.dns_framing.StreamMessage}

/-- One more message is taken. -/
theorem Kept.next (kept : Kept stream st messages replies) (framed : Framed stream st.consumed message taken)
    (moved : consumed.val = st.consumed.val + taken.val) :
    Dns.deframe (wireOf (stream.val.take consumed.val)) = (messages ++ [wireOf message.message.val], []) := by
  obtain ⟨-, -, deframed⟩ := framed_deframe framed kept.inStream
  have one := deframed 0
  simp only [Nat.add_zero, List.take_zero, show wireOf [] = [] from rfl, empty_deframe] at one
  rw [moved, List.take_add, wireOf_append, Dns.Liveness.deframe_append, kept.taken, List.nil_append, one]

/-- The message at the position is the first of the octets that are left. -/
theorem framed_first (framed : Framed stream consumed message taken) (inStream : consumed.val ≤ stream.length) :
    ∃ later, (Dns.deframe (wireOf (stream.val.drop consumed.val))).1 = wireOf message.message.val :: later := by
  obtain ⟨-, -, deframed⟩ := framed_deframe framed inStream
  have all := deframed stream.length
  rw [List.take_of_length_le (by simp only [Slice.length, List.length_drop]; omega)] at all
  exact ⟨_, congrArg Prod.fst all⟩

/-- The reply that is framed is the first `length` octets of the buffer. -/
theorem sent_octets {buffer reply : Slice U8} {length : Usize} (inBuffer : length.val ≤ buffer.length)
    (sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) buffer { «end» := length } = ok reply) :
    reply.val = buffer.val.take length.val ∧ reply.length = length.val := by
  obtain ⟨_, index, octets, size⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec (α := U8) { «end» := length } buffer inBuffer)
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst] at sliced
  rw [index, ok.injEq] at sliced
  subst sliced
  exact ⟨octets, size⟩

/-- `serve` from any point where it has kept every query. -/
theorem serves_keep (hlaw : DnsResponderArena.MemoryLawful MI) {most : Nat} {zone : responder.store.Zone} {handle : Usize}
    {loads : List records.Record} {ask : responder.Ask} (isStream : stream.length + 65600 ≤ Usize.max) {turns : Usize}
    {fin : ServeState M Z R B O S X} {stop : responder.stream.Stop} (walk : Serves MI stream ask st turns fin stop) :
    ∀ {messages replies}, Holds MI most zone handle loads st.server → st.buffer.length + 65600 ≤ Usize.max → turns.val ≤ st.consumed.val →
      Kept stream st messages replies → ∃ messages replies, Kept stream fin messages replies ∧
        Left zone loads (wireOf (stream.val.drop fin.consumed.val)) (st.out.length - fin.written.val) st.buffer.length ask stop := by
  -- One message is answered.
  have answered {st : ServeState M Z R B O S X} {taken : Usize} {message : fictionet_proto_dns.dns_framing.StreamMessage}
      {outcome : responder.Outcome} {s1 : responder.Server M Z R B O S X} {buffer1 : Slice U8} (held : Holds MI most zone handle loads st.server)
      (isBuffer : st.buffer.length + 65600 ≤ Usize.max) (inStream : st.consumed.val ≤ stream.length)
      (framed : Framed stream st.consumed message taken)
      (run : responder.resolve.Server.answer_or_fail MI st.server message.message st.buffer ask = ok (outcome, s1, buffer1)) :
      Turn (fun nm => ask = .Missing ∧ Lacks zone loads (wireOf message.message.val) (nameOf nm)) (wireOf message.message.val) st.buffer.length
        buffer1 outcome ∧ Holds MI most zone handle loads s1 ∧
        buffer1.length = st.buffer.length ∧ 2 ≤ taken.val ∧ st.consumed.val + taken.val ≤ stream.length := by
    obtain ⟨size, inside, -⟩ := framed_deframe framed inStream
    have writes := DnsResponderWrites.answer_or_fail_writes hlaw (held.rowsShort hlaw) run
    have isQuery : message.message.length + 65600 ≤ Usize.max := by simp only [Slice.length] at isStream inside ⊢; omega
    exact ⟨turn hlaw held.good.choose_spec (missing_lacks hlaw held isQuery) isQuery isBuffer run, held.frame writes.frame, writes.length,
      by omega, inside⟩
  induction walk with
  | spent over =>
    intro _ _ _ _ inTurn kept
    have := kept.inStream
    omega
  | @incomplete st _ _ _ slice parsed =>
    intro messages replies _ _ _ kept
    refine ⟨messages, replies, kept, ?_⟩
    obtain ⟨rest, index, isRest, -⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec (α := U8) { start := st.consumed } stream kept.inStream)
    simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst] at slice
    rw [index, ok.injEq] at slice
    subst slice
    obtain ⟨_, parse, -, deframed⟩ := DnsFraming.parse_deframe rest
    rw [parsed, ok.injEq] at parse
    subst parse
    show (Dns.deframe _).1 = []
    rw [← isRest]
    exact congrArg Prod.fst deframed
  | dropped _ framed run moved step _ ih =>
    intro messages replies held isBuffer inTurn kept
    obtain ⟨came, held, length, two, inside⟩ := answered held isBuffer kept.inStream framed run
    cases came with
    | dropped noQuery =>
      obtain ⟨messages, replies, kept, left⟩ := ih held (length ▸ isBuffer) (by simp only; omega) {
        inStream := by simp only; omega
        inOut := kept.inOut
        taken := kept.next framed moved
        settled := List.rel_append kept.settled (.cons (b := none) noQuery .nil)
        written := by simpa using kept.written }
      exact ⟨messages, replies, kept, length ▸ left⟩
  | @replied st _ _ _ _ _ _ length _ _ _ _ buffer1 _ _ _ _ _ framed run sliced view wrote advanced moved step _ ih =>
    intro messages replies held isBuffer inTurn kept
    obtain ⟨came, held, same, two, inside⟩ := answered held isBuffer kept.inStream framed run
    cases came with
    | reply isQuery answers inBuffer _ =>
      have frame := frame_written kept.inOut view wrote
      obtain ⟨messages, replies, kept, left⟩ := ih held (same ▸ isBuffer) (by simp only; omega) {
        inStream := by simp only; omega
        inOut := by simp only [frame.same_length, advanced]; exact frame.room
        taken := kept.next framed moved
        settled := List.rel_append kept.settled (.cons (b := some _) ⟨isQuery, answers⟩ .nil)
        written := by simp only [advanced, frame.octets_all, kept.written, (sent_octets (same ▸ inBuffer) sliced).1]; simp }
      simp only [frame.same_length, same] at left
      exact ⟨messages, replies, kept, left⟩
  | @unwritten st _ _ length _ _ _ _ buffer1 _ _ _ _ _ framed run sliced view wrote size =>
    intro messages replies held isBuffer _ kept
    obtain ⟨came, -, same, -⟩ := answered held isBuffer kept.inStream framed run
    cases came with
    | reply _ _ inBuffer few =>
      have isLength := (sent_octets (same ▸ inBuffer) sliced).2
      obtain ⟨unchanged, over⟩ := frame_refused kept.inOut view wrote
      obtain ⟨_, first⟩ := framed_first framed kept.inStream
      refine ⟨messages, replies, ⟨kept.inStream, unchanged ▸ kept.inOut, kept.taken, kept.settled, unchanged ▸ kept.written⟩, ?_, ?_, ?_⟩
      · simp [first]
      · have := over (by unfold longestMessage at few; omega)
        simp only
        omega
      · unfold longestMessage at few ⊢
        omega
  | crowded _ framed run =>
    intro messages replies held isBuffer _ kept
    obtain ⟨came, -⟩ := answered held isBuffer kept.inStream framed run
    obtain ⟨_, first⟩ := framed_first framed kept.inStream
    cases came with
    | noRoom over few => exact ⟨messages, replies, { kept with }, by simp [first], over, few⟩
  | wanting _ framed run =>
    intro messages replies held isBuffer _ kept
    obtain ⟨came, -⟩ := answered held isBuffer kept.inStream framed run
    obtain ⟨_, first⟩ := framed_first framed kept.inStream
    cases came with
    | missing is => exact ⟨messages, replies, { kept with }, is.1, _, by simp [first], is.2⟩

/-- The server that runs answers or keeps every query on a TCP connection, however short the buffers are. -/
theorem engine_keeps (hlaw : DnsResponderArena.MemoryLawful MI) : KeepsEveryQuery (engine MI) := by
  intro most zone handle loads s loaded stream out buffer ask isStream isOut isBuffer
  have held := holds_loaded hlaw loaded
  obtain ⟨served, s', out', buffer', run⟩ :=
    serve_returns hlaw held.good.choose_spec ask (RustSlice.short isStream) (RustSlice.short isBuffer) (out := out)
  refine ⟨served, s', out', buffer', run, ?_⟩
  cases (serve_effect MI s stream out buffer ask _).mp run with
  | run walk consumed written stopped =>
    obtain ⟨messages, replies, kept, left⟩ := serves_keep hlaw (RustSlice.short isStream) walk (messages := []) (replies := []) held
      (RustSlice.short isBuffer) (Nat.le_refl _) ⟨Nat.zero_le _, Nat.zero_le _, by simp [start, wireOf, empty_deframe], .nil, by simp [start, wireOf]⟩
    rw [consumed, written, stopped]
    exact ⟨by rw [kept.taken], ⟨replies, by rw [kept.taken]; exact kept.settled, kept.written⟩, left⟩

end DnsLoaded
