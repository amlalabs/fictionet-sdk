import EngineHttp1Acceptance.RequestValidation
import Http1Engine.Effect.Http1.ClientRequest
import Http1Engine.Effect.Http1.Insert
import Http1Engine.Effect.Http1.New
import Http1Engine.Effect.Http1.PortWrite
import Http1Engine.Effect.Http1.Send
import Http1Engine.Effect.Rules.New
import Table
import Queue

/-! Calls from the fresh client through its public intake and stream output. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_proto_http1 fictionet_core.byte_stream.octets
open Http1EngineAcceptance Http1OverPipeAcceptance

namespace Http1RequestFixture

open Http1EngineRuns
open fictionet_core

def requestLine : rules.RequestLine :=
  ⟨⟨0#usize, 2#usize⟩, ⟨2#usize, 3#usize⟩, http1.start.Version.HTTP_11⟩

def requestContext : RequestContext := ⟨⟨3#usize, 12#usize⟩, false, false, false⟩
def requestTraits : connection.RequestTraits := ⟨true, false, false⟩

private theorem fresh_records_request {r : connection.Rules 1#usize}
    (made : connection.Rules.new 1#usize cfg.failed_pipeline = ok r) :
    ∃ after, connection.Rules.send_request r
      { asked := .Other, close := false, received := true, work := .Waiting, upgrade := false,
        error := none, traits := requestTraits, expect := ⟨false, false, false⟩ } =
          ok (some 0#u64, after) ∧ after.pending = 1#usize := by
  simp only [connection.Rules.new, Result.ok.injEq] at made
  subst r
  simp [connection.Rules.send_request, connection.Rules.insert, connection.Rules.slot,
    usize_add_eq 0#usize 0#usize 0#usize (by simp),
    usize_add_eq 0#usize 1#usize 1#usize (by simp), Array.index_mut_usize, Array.index_usize,
    lift, Array.repeat, requestTraits, connection.Info.is_last]

theorem client_command_after_encode {client : E} {piece : fictionet_core.piece.Piece (Slice U8)}
    {encoded : http1.encoder.Encoder Unit 270#usize}
    (new : Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize
      sliceRef sliceMut sliceClone headApi kKU fixtureClock 0#u64 cfg false () () = ok (some client))
    (encode : rules.Http1.encode_request sliceRef sliceMut sliceClone headApi kKU fixtureClock
      client () requestLine room .None false requestContext =
      ok (some (piece, .Other, requestTraits), { client with encoder := encoded })) :
    ∃ sending : E,
      rules.Http1.room_above sliceRef sliceMut sliceClone headApi kKU fixtureClock client = ok true ∧
      client.connection.live = true ∧
      rules.Http1.command sliceRef sliceMut sliceClone headApi kKU fixtureClock client request =
        ok sending ∧
      sending.front = some (.Octets (.Range piece) false) ∧
      sending.wire.len = 0#usize ∧ sending.server = false ∧ sending.config = cfg := by
  have fresh := (http1_new_iff sliceRef sliceMut sliceClone headApi kKU fixtureClock 0#u64 cfg false () ()
    (some client)).mp new
  cases fresh with
  | unfit _ impossible | noDecoder _ _ impossible => cases impossible
  | created _ _ _ _ _ r made t tableNew _ wireNew _ userNew base same fields =>
    have chosen := Option.some.inj same
    subst base
    have initial := Http1EngineRules.rules_new_post made
    obtain ⟨_, userMade, userEmpty⟩ := QueueProofs.new_spec (Event (Slice U8)) 6#usize
    obtain ⟨_, wireMade, wireSlots⟩ := QueueProofs.new_spec (Wire (Slice U8)) 6#usize
    have wireLen : client.wire.len = 0#usize := by
      rw [fields.wire_eq, Library.ok_inj (wireNew.symm.trans wireMade)]
      exact UScalar.eq_of_val_eq wireSlots.1
    have userLen : client.user.len = 0#usize := by
      rw [fields.user_eq, Library.ok_inj (userNew.symm.trans userMade)]
      exact UScalar.eq_of_val_eq userEmpty.1
    have admits : rules.Http1.room_above sliceRef sliceMut sliceClone headApi kKU fixtureClock client =
        ok true := by
      simp [rules.Http1.room_above, rules.Http1.takes_command, rules.Http1.command_room, rules.Http1.room,
        fields.live_eq, fields.wire_octets_eq,
        fields.config_eq, fields.server_eq, fields.rules_eq, initial.pending, connection.Rules.full,
        userLen, wireLen, cfg, rules.RULE_WRITES, rules.READ_WRITES, rules.HEAD_EVENTS,
        fictionet_core.queue.Queue.impl.len, usize_add_eq 4#usize 2#usize 6#usize (by simp),
        usize_sub_eq 6#usize 0#usize 6#usize (by simp) (by simp),
        usize_sub_eq 128#usize 0#usize 128#usize (by simp) (by simp)]
    have allowed : connection.Rules.request_allowed client.rules = ok true := by
      simp [fields.rules_eq, connection.Rules.request_allowed, initial.stop_requests,
        initial.pending, initial.last]
    let s₁ := { client with encoder := encoded }
    let info : connection.Info := {
      asked := .Other, close := false, received := true, work := .Waiting, upgrade := false,
      error := none, traits := requestTraits, expect := ⟨false, false, false⟩ }
    obtain ⟨r₂, recorded, pending⟩ := fresh_records_request made
    let ex : Exchange Unit := {
      head := none, request := {
        method := alloc.vec.Vec.new U8, version := http1.start.Version.HTTP_11,
        te := none, upgrade := none } }
    obtain ⟨_, madeTableCall, freshRows⟩ := TableProofs.new_spec U64 (Exchange Unit) 1#usize
    have vacant : t.rows.val.findIdx? Option.isNone = some 0 := by
      rw [Library.ok_inj (tableNew.symm.trans madeTableCall), freshRows]
      rfl
    obtain ⟨result, exchanges, stored, resultPost⟩ := TableProofs.insert_spec t 0#u64 ex
    rw [vacant] at resultPost
    obtain ⟨row, _, rfl, _⟩ := resultPost
    let withRules := { s₁ with rules := r₂ }
    let s₂ := { withRules with exchanges, oldest := row }
    have inserted : rules.Http1.insert sliceRef sliceMut sliceClone headApi kKU fixtureClock withRules
        0#u64 none = ok (some row, s₂) := by
      apply (http1_insert_iff sliceRef sliceMut sliceClone headApi kKU fixtureClock ..).2
      refine .inserted ex ⟨rfl, rfl, rfl, rfl, rfl⟩ row exchanges ?_ rfl ?_
      · change fictionet_core.table.Table.insert client.exchanges 0#u64 ex = ok (.Ok row, exchanges)
        rw [fields.exchanges_eq]
        exact stored
      · change _ = { withRules with exchanges, oldest := if r₂.pending = 1#usize then row else withRules.oldest }
        rw [pending, ite_eq_left rfl]
    let active := { s₂ with history := { s₂.history with pipelined :=
      s₂.history.pipelined || ((0#usize != 0#usize) ||
        (match s₁.read with | .Body _ => true | _ => false)) } }
    let s₃ := { active with last_activity := active.now }
    let sending := { s₃ with front := some (.Octets (.Range piece) false) }
    have send : rules.Http1.send sliceRef sliceMut sliceClone headApi kKU fixtureClock s₃
        (.Octets (.Range piece) false) = ok sending := by
      apply (send_iff sliceRef sliceMut sliceClone headApi kKU fixtureClock ..).2
      refine .front fields.front_eq ?_ rfl
      change fictionet_core.queue.Queue.is_empty client.wire = ok true
      simp [fictionet_core.queue.Queue.is_empty, wireLen]
    have built : rules.Http1.client_request sliceRef sliceMut sliceClone headApi kKU fixtureClock
        client () requestLine room .None false requestContext = ok (true, sending) := by
      apply (client_request_iff sliceRef sliceMut sliceClone headApi kKU fixtureClock ..).2
      refine .sent fields.server_eq fields.write_eq ?_ allowed rfl fictionet_engine_http1.fields.Facts.NONE true piece
        .Other requestTraits s₁ s₂ s₃ s₃ sending 0#usize row 0#u64 info r₂ facts_read rfl ?_
        encode ?_ ?_ ?_ ?_ rfl rfl send rfl
      · simp [clientRequestReadOk, fields.read_eq]
      · simp [clientRequestCanSend, fictionet_engine_http1.fields.Facts.NONE]
      · change ok client.rules.pending = ok 0#usize
        rw [fields.rules_eq, initial.pending]
      · constructor <;> simp [info, fictionet_engine_http1.fields.Facts.NONE]
      · change connection.Rules.send_request client.rules info = ok (some 0#u64, r₂)
        rw [fields.rules_eq]
        exact recorded
      · simpa [fictionet_engine_http1.fields.Facts.NONE] using inserted
    refine ⟨sending, admits, fields.live_eq, ?_, rfl, wireLen, fields.server_eq, fields.config_eq⟩
    change rules.Http1.client_request sliceRef sliceMut sliceClone headApi kKU fixtureClock
      client () ⟨⟨0#usize, 2#usize⟩, ⟨2#usize, 3#usize⟩, http1.start.Version.HTTP_11⟩ room
      .None false ⟨⟨3#usize, 12#usize⟩, false, false, false⟩ = ok (true, sending) at built
    simp [rules.Http1.command, fields.live_eq, request, built]

private theorem take_request_of_command {client sending : E}
    (admitted : rules.Http1.room_above sliceRef sliceMut sliceClone headApi kKU fixtureClock client =
      ok true)
    (fits : rules.Http1.short_room sliceRef sliceMut sliceClone headApi kKU fixtureClock client request =
      ok none)
    (command : rules.Http1.command sliceRef sliceMut sliceClone headApi kKU fixtureClock client request =
      ok sending) :
    take client 0#u64 request = ok (.Ok (), sending) := by
  have time : rules.Http1.time sliceRef sliceMut sliceClone headApi kKU fixtureClock client 0#u64 =
      ok client := by
    have nonneg : ¬ 0#u64 > client.now := by scalar_tac
    simp [rules.Http1.time, nonneg]
  simp [take, Http1.take_above, admitted, fits, time, command]

private theorem give_request_of_front {sending : E} {out : Octets (Slice U8)} {length : Usize}
    (front : sending.front = some (.Octets out false))
    (empty : sending.wire.len = 0#usize) (client : sending.server = false)
    (size : Octets.len sliceRef out = ok length)
    (fits : length.val ≤ sending.config.stream_segment.val) :
    ∃ sent, give sending = ok (some (.Write out), sent) := by
  refine ⟨{sending with front := none}, ?_⟩
  simp [give, Http1.give_below, rules.Http1.give_down, core.option.Option.take, front, size,
    Nat.not_lt.mpr fits, lift, fictionet_core.queue.Queue.pop, empty, client]

private theorem array_width {n : Usize} (bytes : Array U8 n) : bytes.to_slice.len = n := by
  apply UScalar.eq_of_val_eq
  simp [Array.to_slice]

private theorem small_sat_add (left right sum : Usize)
    (sumVal : sum.val = left.val + right.val) :
    core.num.Usize.saturating_add left right = sum := by
  apply UScalar.eq_of_val_eq
  rw [Library.usize_sat_add_val, ← sumVal, Nat.min_eq_right]
  scalar_tac

private theorem count_head_fields : rules.fields_room headApi () 270#usize = ok (some 11#usize) := by
  unfold rules.fields_room
  simp [headApi, lift]
  rw [rules.fields_room_loop.eq_1]
  simp [name_read, value_read, lift, usize_add_eq 0#usize 1#usize 1#usize (by simp)]
  rw [rules.fields_room_loop.eq_1]
  simp [core.option.Option.is_some]
  obtain ⟨size, added, count⟩ := CodecMeaning.checked_add_ok 7#usize 4#usize (by scalar_tac)
  have sizeEq : size = 11#usize := UScalar.eq_of_val_eq count
  subst size
  have nameWidth : nameView.len = 4#usize := rfl
  have valueWidth : valueView.len = 1#usize := rfl
  rw [array_width, array_width, nameWidth, valueWidth,
    small_sat_add 2#usize 4#usize 6#usize rfl, small_sat_add 6#usize 1#usize 7#usize rfl]
  exact added

private theorem request_has_room {client : E} (live : client.connection.live = true) :
    rules.Http1.short_room sliceRef sliceMut sliceClone headApi kKU fixtureClock client request =
      ok none := by
  unfold rules.Http1.short_room
  simp [request, live, show headApi.octets () = ok requestBytes from rfl, method_read, target_read,
    count_head_fields, sliceRef, lift]
  obtain ⟨size, added, count⟩ := CodecMeaning.checked_add_ok 15#usize 11#usize (by scalar_tac)
  have sizeEq : size = 26#usize := UScalar.eq_of_val_eq count
  subst size
  have wide : ¬ room.val.length < (26#usize).val := by simp [room]
  have methodWidth : methodView.len = 2#usize := rfl
  have targetWidth : targetView.len = 1#usize := rfl
  simp only [array_width, methodWidth, targetWidth,
    small_sat_add 12#usize 2#usize 14#usize rfl, small_sat_add 14#usize 1#usize 15#usize rfl,
    added, wide, ↓reduceIte]

/-- A fresh client emits the whole encoded request through its public ports. -/
theorem client_request_ports_after_encode {client : E} {piece : fictionet_core.piece.Piece (Slice U8)}
    {encoded : http1.encoder.Encoder Unit 270#usize} {length : Usize}
    (new : Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize
      sliceRef sliceMut sliceClone headApi kKU fixtureClock 0#u64 cfg false () () = ok (some client))
    (encode : rules.Http1.encode_request sliceRef sliceMut sliceClone headApi kKU fixtureClock
      client () requestLine room .None false requestContext =
      ok (some (piece, .Other, requestTraits), { client with encoder := encoded }))
    (size : Octets.len sliceRef (.Range piece) = ok length)
    (fits : length.val ≤ cfg.stream_segment.val) :
    ∃ sending sent, take client 0#u64 request = ok (.Ok (), sending) ∧
      give sending = ok (some (.Write (.Range piece)), sent) := by
  obtain ⟨sending, admits, live, command, front, empty, clientSide, config⟩ :=
    client_command_after_encode new encode
  have accepted := take_request_of_command admits (request_has_room live) command
  obtain ⟨sent, offered⟩ := give_request_of_front front empty clientSide size (by rw [config]; exact fits)
  exact ⟨sending, sent, accepted, offered⟩

private theorem fixture_method : rules.method_facts methodView =
    ok (http1.head.Asked.Other, false, false) := by
  simp [rules.method_facts, http1.head.asked, fields.exact, http1.class.exact,
    methodView, Array.to_slice, Slice.len, Usize.ofNatCore, lift]

private theorem fixture_write_fields {before after : http1.encoder.Encoder Unit 270#usize}
    (field : http1.encoder.Encoder.field kKU before (padded (firstLine ++ crlf.val)) nameView valueView =
      ok (.Ok (), after, padded headWithoutEmptyLine)) :
    rules.write_fields headApi kKU before (padded (firstLine ++ crlf.val)) () =
      ok (true, after, padded headWithoutEmptyLine) := by
  unfold rules.write_fields
  simp only [headApi, bind_ok]
  rw [rules.write_fields_loop.eq_1]
  simp [name_read, value_read, field, core.result.Result.is_ok,
    usize_add_eq 0#usize 1#usize 1#usize (by simp)]
  rw [rules.write_fields_loop.eq_1]
  simp

private def clientWire : List U8 := headWithoutEmptyLine ++ crlf.val
private abbrev wireBuffer : Slice U8 := padded clientWire
private def writtenPiece : fictionet_core.piece.Piece (Slice U8) :=
  { bytes := wireBuffer, start := 0#usize, «end» := 26#usize }

private def wholeWire : fictionet_core.piece.Piece (Slice U8) :=
  { writtenPiece with «end» := 32#usize }

private theorem make_wire : fictionet_core.piece.Piece.new sliceRef wireBuffer = ok wholeWire := by
  have bufferLength : wireBuffer.len = 32#usize := by decide +kernel
  simp [fictionet_core.piece.Piece.new, sliceRef, bufferLength, wholeWire, writtenPiece]

private theorem truncate_wire :
    fictionet_core.piece.Piece.truncate sliceRef wholeWire 26#usize = ok writtenPiece := by
  have whole : core.num.Usize.saturating_sub 32#usize 0#usize = 32#usize := by
    apply UScalar.eq_of_val_eq
    rw [Http1EngineLengthBody.usize_saturating_sub_val]
    decide +kernel
  simp [fictionet_core.piece.Piece.truncate, fictionet_core.piece.Piece.len, wholeWire,
    whole, lift, writtenPiece, small_sat_add 0#usize 26#usize 26#usize rfl]

private theorem read_wire :
    ∃ view : Slice U8, Octets.bytes sliceRef (.Range writtenPiece) = ok view ∧
      Octets.len sliceRef (.Range writtenPiece) = ok 26#usize ∧
      3 ≤ view.length ∧ view.val.take 2 = [71#u8, 71#u8] := by
  let view : Slice U8 := Slice.from clientWire (by
    have width : clientWire.length = 26 := by decide +kernel
    rw [width]
    scalar_tac)
  have wireWidth : (26#usize).val ≤ wireBuffer.length := by decide +kernel
  have count : core.num.Usize.saturating_sub 26#usize 0#usize = 26#usize := by
    apply UScalar.eq_of_val_eq
    rw [Http1EngineLengthBody.usize_saturating_sub_val]; decide +kernel
  refine ⟨view, ?_, ?_, ?_, ?_⟩
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
        wireBuffer { start := 0#usize, «end» := 26#usize } = ok (some view) := by
      have fits : (0#usize : Usize) ≤ 26#usize ∧ (26#usize).val ≤ wireBuffer.length :=
        ⟨by decide, wireWidth⟩
      change core.slice.index.SliceIndexRangeUsizeSlice.get
        { start := 0#usize, «end» := 26#usize } wireBuffer = ok (some view)
      unfold core.slice.index.SliceIndexRangeUsizeSlice.get
      rw [ite_eq_left fits]
      rfl
    simp [Octets.bytes, fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref,
      writtenPiece, sliceRef, get]
  · simp [Octets.len, fictionet_core.piece.Piece.len, writtenPiece, count]
  · decide +kernel
  · decide +kernel

theorem fixture_encoded {client : E} {encoded started fieldsWritten : http1.encoder.Encoder Unit 270#usize}
    {length : Usize} (clientConfig : client.config = cfg)
    (line : http1.encoder.Encoder.request_line kKU client.encoder room methodView targetView
      http1.start.Version.HTTP_11 = ok (.Ok (), started, padded (firstLine ++ crlf.val)))
    (field : http1.encoder.Encoder.field kKU started (padded (firstLine ++ crlf.val)) nameView valueView =
      ok (.Ok (), fieldsWritten, padded headWithoutEmptyLine))
    (head : http1.encoder.Encoder.head kKU fieldsWritten (padded headWithoutEmptyLine)
      (.Request clientSendContext) .None = ok (.Ok length, encoded, wireBuffer)) :
    ∃ piece view,
      rules.Http1.encode_request sliceRef sliceMut sliceClone headApi kKU fixtureClock
        client () requestLine room .None false requestContext =
        ok (some (piece, .Other, requestTraits), { client with encoder := encoded }) ∧
      Octets.bytes sliceRef (.Range piece) = ok view ∧
      Octets.len sliceRef (.Range piece) = ok 26#usize ∧
      3 ≤ view.length ∧ view.val.take 2 = [71#u8, 71#u8] := by
  obtain ⟨view, read, count, long, starts⟩ := read_wire
  refine ⟨writtenPiece, view, ?_, read, count, long, starts⟩
  have fields := fixture_write_fields field
  have width : length = 26#usize := UScalar.eq_of_val_eq
    (Http1EnginePortWrite.request_length headApi kKU () count_head_fields line fields head)
  subst length
  have headCall : http1.encoder.Encoder.head kKU fieldsWritten (padded headWithoutEmptyLine)
      (.Request {
        target_uri := uriView
        peer_is_11 := client.config.peer_known_11 || client.connection.peer11
        to_proxy := false
        server_wide := false
        persistent := true
        waits_for_100 := false
        server_rejected_higher_version := false
      }) .None = ok (.Ok 26#usize, encoded, wireBuffer) := by
    simpa [clientConfig, cfg, clientSendContext] using head
  have modern : http1.start.Version.at_least_11 http1.start.Version.HTTP_11 = ok true := by
    simp [http1.start.Version.at_least_11, http1.start.Version.HTTP_11]
  unfold rules.Http1.encode_request
  simp only [show headApi.octets () = ok requestBytes from rfl, requestLine, requestContext,
    method_read, target_read, uri_read, fixture_method, bind_ok, uncurry_apply_pair, sliceMut,
    modern, line, fields, ↓reduceIte]
  simp only [headCall, bind_ok, uncurry_apply_pair, id_eq, make_wire, truncate_wire, requestTraits]

theorem fixture_client_write
    (finish : ∀ {before next : http1.encoder.Encoder Unit 270#usize},
      WrittenHost before next → next.limits = cfg.decoder.limits → next.start_end.val = 13 →
      ∃ encoded, http1.encoder.Encoder.head kKU next (padded headWithoutEmptyLine)
        (.Request clientSendContext) .None = ok (.Ok 26#usize, encoded, wireBuffer)) :
    ∃ (client sending sent : E) (out : Octets (Slice U8)) (bytes : Slice U8),
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize
        sliceRef sliceMut sliceClone headApi kKU fixtureClock 0#u64 cfg false () () = ok (some client) ∧
      take client 0#u64 request = ok (.Ok (), sending) ∧
      give sending = ok (some (.Write out), sent) ∧
      Octets.bytes sliceRef out = ok bytes ∧ 3 ≤ bytes.length ∧
      bytes.val.take 2 = [71#u8, 71#u8] := by
  obtain ⟨client, created, fresh⟩ := client_fresh
  obtain ⟨started, lineCall, line⟩ := request_line_written client.encoder fresh.idle
  obtain ⟨written, fieldCall, field⟩ := host_written line (line.limits.trans fresh.limits)
  have start : written.start_end.val = 13 := by
    rw [field.start, line.start, Http1Bridge.wsub_val _ _ (by decide)]
    decide
  obtain ⟨encoded, headCall⟩ := finish field (field.limits.trans (line.limits.trans fresh.limits)) start
  obtain ⟨piece, bytes, encode, readable, count, longer, starts⟩ :=
    fixture_encoded fresh.config lineCall fieldCall headCall
  have fits : (26#usize).val ≤ cfg.stream_segment.val := by decide
  obtain ⟨sending, sent, taken, given⟩ := client_request_ports_after_encode created encode count fits
  exact ⟨client, sending, sent, .Range piece, bytes, created, taken, given, readable, longer, starts⟩

theorem actual_client_write :
    ∃ (client sending sent : E) (out : Octets (Slice U8)) (bytes : Slice U8),
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize
        sliceRef sliceMut sliceClone headApi kKU fixtureClock 0#u64 cfg false () () = ok (some client) ∧
      take client 0#u64 request = ok (.Ok (), sending) ∧
      give sending = ok (some (.Write out), sent) ∧
      Octets.bytes sliceRef out = ok bytes ∧ 3 ≤ bytes.length ∧
      bytes.val.take 2 = [71#u8, 71#u8] :=
  fixture_client_write fixture_head_written


end Http1RequestFixture
