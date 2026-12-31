import DnsEngine.Top.Loaded.Missing
import DnsEngine.Top.Loaded.ServeReturns
import DnsEngine.Top.Loaded.Short

/-! # The server that runs keeps every query

`serve` takes one message after another from the stream. `Kept` says what is true between two of them: the messages that were taken have their
replies in `out`. Each turn keeps it, and says why `serve` stops if it does (`engine_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsEffect.Responder.Stream

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

theorem empty_deframe : Dns.deframe [] = ([], []) := Dns.Liveness.deframe_neg (by simp)

/-- What was taken from the stream so far is `messages`, each whole, and `rel` holds for each and its reply in `out`, if it has one. -/
structure Kept (rel : Dns.Bytes → Option Dns.Bytes → Prop) (stream : Slice U8) (st : ServeState M Z R B O S X) (messages : List Dns.Bytes) (replies : List (Option Dns.Bytes)) : Prop where
  inStream : st.consumed.val ≤ stream.length
  inOut : st.written.val ≤ st.out.length
  taken : Dns.deframe (wireOf (stream.val.take st.consumed.val)) = (messages, [])
  settled : List.Forall₂ rel messages replies
  written : wireOf (st.out.val.take st.written.val) = ((replies.filterMap id).map Dns.tcpFrame).flatten

variable {rel : Dns.Bytes → Option Dns.Bytes → Prop} {stream : Slice U8} {st : ServeState M Z R B O S X} {messages : List Dns.Bytes} {replies : List (Option Dns.Bytes)}
  {taken consumed : Usize} {message : fictionet_proto_dns.dns_framing.StreamMessage}

/-- One more message is taken. -/
theorem Kept.next (kept : Kept rel stream st messages replies) (framed : Framed stream st.consumed message taken)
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

/-- Why `serve` stopped where `rest` is left of the stream, with `left` octets of `out`. `rel` and `stops` are as in `Turn`. -/
inductive Halted (rel : Dns.Bytes → Option Dns.Bytes → Prop) (stops : Dns.Bytes → responder.stream.Stop → Prop) (rest : Dns.Bytes)
    (left room : Nat) : responder.stream.Stop → Prop
  | incomplete (none : (Dns.deframe rest).1 = []) : Halted rel stops rest left room .Incomplete
  | outFull {message reply : Dns.Bytes} {length : Usize} (first : (Dns.deframe rest).1.head? = some message) (sent : rel message (some reply))
      (isLength : length.val = reply.length + 2) (over : left < length.val) (most : reply.length ≤ min room longestMessage) :
      Halted rel stops rest left room (.OutFull length)
  | stopped {message : Dns.Bytes} {stop : responder.stream.Stop} (first : (Dns.deframe rest).1.head? = some message) (is : stops message stop) :
      Halted rel stops rest left room stop

/-- `serve` from any point where it has kept every query. `Inv` holds for the server between two messages, and `answered` says what comes of one
of them. -/
theorem serves_keep {Inv : responder.Server M Z R B O S X → Prop} {stops : Dns.Bytes → responder.stream.Stop → Prop}
    {ask : responder.Ask} {room : Nat} (isStream : RustSlice stream)
    (answered : ∀ {st : ServeState M Z R B O S X} {message} {taken : Usize} {outcome s1 buffer1}, Inv st.server → st.buffer.length = room →
      RustSlice message.message → Framed stream st.consumed message taken → st.consumed.val ≤ stream.length →
      responder.resolve.Server.answer_or_fail MI st.server message.message st.buffer ask = ok (outcome, s1, buffer1) →
      Turn rel (stops (wireOf message.message.val)) (wireOf message.message.val) room buffer1 outcome ∧ Inv s1 ∧ buffer1.length = room)
    {turns : Usize} {fin : ServeState M Z R B O S X} {stop : responder.stream.Stop}
    (walk : DnsEffect.Responder.Stream.Serves MI stream ask st turns fin stop) :
    ∀ {messages replies}, Inv st.server → st.buffer.length = room → turns.val ≤ st.consumed.val → Kept rel stream st messages replies →
      ∃ messages replies, Kept rel stream fin messages replies ∧
        Halted rel stops (wireOf (stream.val.drop fin.consumed.val)) (st.out.length - fin.written.val) room stop := by
  -- One message is answered.
  have answered {st : ServeState M Z R B O S X} {taken : Usize} {message : fictionet_proto_dns.dns_framing.StreamMessage}
      {outcome : responder.Outcome} {s1 : responder.Server M Z R B O S X} {buffer1 : Slice U8} (held : Inv st.server)
      (isRoom : st.buffer.length = room) (inStream : st.consumed.val ≤ stream.length) (framed : Framed stream st.consumed message taken)
      (run : responder.resolve.Server.answer_or_fail MI st.server message.message st.buffer ask = ok (outcome, s1, buffer1)) :
      (Turn rel (stops (wireOf message.message.val)) (wireOf message.message.val) room buffer1 outcome ∧ Inv s1 ∧ buffer1.length = room) ∧
        2 ≤ taken.val ∧ st.consumed.val + taken.val ≤ stream.length := by
    obtain ⟨size, inside, -⟩ := framed_deframe framed inStream
    refine ⟨answered held isRoom ?_ framed inStream run, by omega, inside⟩
    simp only [RustSlice, Slice.length] at isStream inside ⊢
    omega
  induction walk with
  | spent over =>
    intro _ _ _ _ inTurn kept
    have := kept.inStream
    omega
  | @incomplete st _ _ _ slice parsed =>
    intro messages replies _ _ _ kept
    refine ⟨messages, replies, kept, .incomplete ?_⟩
    obtain ⟨rest, index, isRest, -⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec (α := U8) { start := st.consumed } stream kept.inStream)
    simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst] at slice
    rw [index, ok.injEq] at slice
    subst slice
    obtain ⟨_, parse, -, deframed⟩ := DnsFraming.parse_deframe rest
    rw [parsed, ok.injEq] at parse
    subst parse
    rw [← isRest]
    exact congrArg Prod.fst deframed
  | dropped _ framed run moved step _ ih =>
    intro messages replies held isRoom inTurn kept
    obtain ⟨⟨came, held, length⟩, two, inside⟩ := answered held isRoom kept.inStream framed run
    cases came with
    | dropped silent =>
      exact ih held length (by simp only; omega) {
        inStream := by simp only; omega
        inOut := kept.inOut
        taken := kept.next framed moved
        settled := List.rel_append kept.settled (.cons (b := none) silent .nil)
        written := by simpa using kept.written }
  | @replied st _ _ _ _ _ _ length _ _ _ _ buffer1 _ _ _ _ _ framed run sliced view wrote advanced moved step _ ih =>
    intro messages replies held isRoom inTurn kept
    obtain ⟨⟨came, held, same⟩, two, inside⟩ := answered held isRoom kept.inStream framed run
    cases came with
    | reply sent inBuffer _ =>
      have frame := frame_written kept.inOut view wrote
      obtain ⟨messages, replies, kept, left⟩ := ih held same (by simp only; omega) {
        inStream := by simp only; omega
        inOut := by simp only [frame.same_length, advanced]; exact frame.room
        taken := kept.next framed moved
        settled := List.rel_append kept.settled (.cons (b := some _) sent .nil)
        written := by simp only [advanced, frame.octets_all, kept.written, (sent_octets (by omega) sliced).1]; simp }
      simp only [frame.same_length] at left
      exact ⟨messages, replies, kept, left⟩
  | @unwritten st _ _ length _ _ _ _ buffer1 _ _ _ _ _ framed run sliced view wrote size =>
    intro messages replies held isRoom _ kept
    obtain ⟨⟨came, -, same⟩, -⟩ := answered held isRoom kept.inStream framed run
    cases came with
    | reply sent inBuffer few =>
      obtain ⟨octets, isLength⟩ := sent_octets (by omega) sliced
      obtain ⟨unchanged, over⟩ := frame_refused kept.inOut view wrote
      obtain ⟨_, first⟩ := framed_first framed kept.inStream
      have over := over (by unfold longestMessage at few; omega)
      have long : (wireOf (buffer1.val.take length.val)).length = length.val := by rw [← octets, wireOf_length]; exact isLength
      exact ⟨messages, replies, ⟨kept.inStream, unchanged ▸ kept.inOut, kept.taken, kept.settled, unchanged ▸ kept.written⟩,
        .outFull (by rw [first]; rfl) sent (by omega) (by simp only; omega) (by omega)⟩
  | crowded _ framed run | wanting _ framed run =>
    intro messages replies held isRoom _ kept
    obtain ⟨⟨came, -⟩, -⟩ := answered held isRoom kept.inStream framed run
    obtain ⟨_, first⟩ := framed_first framed kept.inStream
    cases came
    exact ⟨messages, replies, { kept with }, .stopped (by rw [first]; rfl) (by assumption)⟩

/-- `serve` with nothing taken yet. -/
theorem kept_none {server : responder.Server M Z R B O S X} {out buffer : Slice U8} : Kept rel stream (start server out buffer) [] [] :=
  ⟨Nat.zero_le _, Nat.zero_le _, by simp [start, wireOf, empty_deframe], .nil, by simp [start, wireOf]⟩

theorem Halted.left {loads : Loads} {udp left room : Nat} {rest : Dns.Bytes} {ask : responder.Ask} {stop : responder.stream.Stop}
    (halted : Halted rel (fun message => MayStop room fun missing => ask = .Missing ∧ Lacks loads udp message (nameOf missing)) rest left room stop) :
    Left loads udp rest left room ask stop := by
  have some_ {rest : List Dns.Bytes} {message : Dns.Bytes} (first : rest.head? = some message) : rest ≠ [] := by rintro rfl; cases first
  cases halted with
  | incomplete none_ => exact none_
  | outFull first _ isLength over most => exact ⟨some_ first, over, by omega⟩
  | stopped first is =>
    cases stop with
    | Incomplete | OutFull => exact is.elim
    | BufferFull => exact ⟨some_ first, is⟩
    | Missing => exact ⟨is.1, _, first, is.2⟩

/-- The server that runs answers or keeps every query on a TCP connection, however short the buffers are. -/
theorem engine_keeps (hlaw : DnsResponderArena.MemoryLawful MI) : KeepsEveryQuery (engine MI) := by
  intro limits udp loads s given stream out buffer ask isStream isOut isBuffer
  have held := tables hlaw given
  obtain ⟨_, good, -⟩ := held.good
  obtain ⟨served, s', out', buffer', run⟩ :=
    serve_returns hlaw good ask (RustSlice.short isStream) (RustSlice.short isBuffer) (out := out)
  refine ⟨served, s', out', buffer', run, ?_⟩
  cases (serve_effect MI s stream out buffer ask _).mp run with
  | run walk consumed written stopped =>
    obtain ⟨messages, replies, kept, halted⟩ := serves_keep (rel := Settled) (Inv := Tables MI udp loads)
      (stops := fun message => MayStop buffer.length fun missing => ask = .Missing ∧ Lacks loads udp message (nameOf missing)) isStream
      (fun held isRoom isQuery _ _ run => by
        have writes := DnsResponderWrites.answer_or_fail_writes hlaw (held.rowsShort hlaw) run
        obtain ⟨_, good, -⟩ := held.good
        exact ⟨isRoom ▸ turn hlaw good (held.lacks hlaw isQuery.short) isQuery.short (isRoom ▸ isBuffer.short) run,
          held.frame writes.frame, writes.length.trans isRoom⟩) walk held rfl (Nat.le_refl _) kept_none
    rw [consumed, written, stopped]
    exact ⟨by rw [kept.taken], ⟨replies, by rw [kept.taken]; exact kept.settled, kept.written⟩, halted.left⟩

end DnsLoaded
