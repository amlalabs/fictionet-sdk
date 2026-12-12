module
public import Http1Engine.Effect.Core.QueueFirst
public import Http1Engine.Effect.Http1.Advance
public import Http1Engine.Effect.Http1.Decoded
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Http1.ReadMessage
public import Http1Engine.Effect.Http1.Receive
public import Http1Engine.Effect.Rules.Full
@[expose] public section

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- A server with an unread initial segment and available capacity can
advance its request-head read. -/
theorem loaded_head_readable
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (held : Held B) (len : Usize)
    (room : rules.Http1.read_room aR aM cB hH kK cC s = ok true)
    (head : s.read = .Head) (started : s.reading.started = false) (server : s.server = true)
    (segment : s.segment = some held)
    (length : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
    (remaining : held.at < len) (pending : s.rules.pending < PENDING) :
    rules.Http1.readable aR aM cB hH kK cC s = ok true := by
  apply (readable_iff aR aM cB hH kK cC s true).2
  refine .head room head ((message_ready_iff aR aM cB hH kK cC s true).2 ?_)
  refine .unstartedServer held len false segment length (by simp [remaining]) started server ?_ ?_
  · rw [Http1EngineRules.rules_full_eq]
    simp [not_le_of_gt pending]
  · simp [messageReadyReadOk, head]

/-- Once a server starts reading, the decoder's request head is dispatched
through the same native read and advance calls that appear in a trace. -/
theorem advance_started_request_head
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (held : Held B) (len used : Usize) (bytes tail : Slice U8)
    (d₀ d₁ : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
    (step : fictionet_proto_http1.http1.decoder.Step)
    (live : s.connection.live = true) (below : s.below ≠ .Failed)
    (work : rules.Http1.own_work aR aM cB hH kK cC s = ok none)
    (readable : rules.Http1.readable aR aM cB hH kK cC s = ok true)
    (head : s.read = .Head) (server : s.server = true) (started : s.reading.started = false)
    (segment : s.segment = some held)
    (length : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
    (remaining : held.at < len)
    (readBytes : fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes = ok bytes)
    (readTail : fields.tail bytes held.at = ok tail)
    (beginHead : fictionet_proto_http1.http1.decoder.Decoder.impl.request s.decoder = ok d₀)
    (decode : fictionet_proto_http1.http1.decoder.Decoder.step d₀ tail = ok (step, d₁))
    (cursor : held.at + step.consumed = ok used)
    (event : step.event = some .RequestHead)
    (queueHead : rules.Http1.server_head aR aM cB hH kK cC
      { s with decoder := d₁, segment := some { held with «at» := used },
               reading := { s.reading with
                 started := core.option.Option.is_none step.stop
                 again := core.option.Option.is_some step.event && core.option.Option.is_none step.stop },
               head_at := held.at } = ok s') :
    rules.Http1.advance aR aM cB hH kK cC s = ok (true, s') := by
  apply (advance_iff aR aM cB hH kK cC s s' true).2
  refine .received live below s ((drive_iff aR aM cB hH kK cC s s false).2 (.none rfl rfl work)) ?_
  apply (receive_iff aR aM cB hH kK cC s (true, s')).2
  refine .readHead readable head ?_
  apply (read_message_iff aR aM cB hH kK cC s (true, s')).2
  refine .startedServer held len segment length (Or.inl (not_le_of_gt remaining))
    started server d₀ beginHead s' bytes tail step d₁ used
      (core.option.Option.is_none step.stop) ?_ rfl
  refine {
    seg_eq := segment
    bytes0 := readBytes
    tail := readTail
    dec_step := decode
    consumed_add := cursor
    b3_eq := rfl
    disp := .someEvent .RequestHead event ?_
  }
  exact (decoded_iff aR aM cB hH kK cC _ s' .RequestHead held.at).2 (.reqHead rfl queueHead)

/-- The first request-head notification enters the empty application queue.
The result carries both the exact native call and the trace-facing queue readback. -/
theorem emit_first_request_head
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64)
    (head : s.user.head = 0#usize) (len : s.user.len = 0#usize)
    (userBytes : s.user_octets = 0#usize) (parked : s.parked = 0#usize)
    (capacity : 0 < USER.val) :
    ∃ s', rules.Http1.emit aR aM cB hH kK cC s (.RequestHead number) = ok s' ∧
      Http1EngineLengthBody.Pushed s.user s'.user [.RequestHead number] ∧ s'.decoder = s.decoder := by
  let event : Event B := .RequestHead number
  obtain ⟨q, push, queued⟩ := Http1EngineLengthBody.push_first s.user event head len capacity
  let s' := { s with user := q, user_octets := 0#usize, parked := 1#usize }
  refine ⟨s', (emit_iff aR aM cB hH kK cC s s' event).2 ?_, queued, rfl⟩
  exact .parked 0#usize rfl q push 0#usize
    (by rw [userBytes]; exact Http1EngineLengthBody.usize_zero_add _)
    rfl 1#usize (by rw [parked]; exact Http1EngineLengthBody.usize_zero_add _) rfl

end Http1EngineRuns
