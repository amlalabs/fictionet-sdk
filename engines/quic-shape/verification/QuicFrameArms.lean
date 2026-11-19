module
public import QuicStreamControl
public import QuicShapeProofs
public import QuicStreamSend
public import Timers
import Table
@[expose] public section

/-! # The frame arms of the 1-RTT walk

Each frame type `read_frame` reads after the ACK and STREAM frames, stated
against its arm of the stream engine spec (`QuicStreamSpec.receiveFrame`,
`QuicStreamsEngineSpec.lean`) or the connection spec's `FrameStep` and
`FrameFail` (`QuicConnEngineSpec.lean`), over the Aeneas translation of
`engines/quic-shape/src/lib.rs`.

* MAX_DATA, MAX_STREAMS, DATA_BLOCKED and STREAMS_BLOCKED are Control's
  receive steps, already proved to be `MachineStep`s of the stream spec
  (`QuicStreamControl`); the walk reports their outcome.
* Frames that name a stream (RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA,
  STREAM_DATA_BLOCKED) are admitted by `Control.admit`, which is the
  spec's `prepare` (`admit_spec`), and a refused admission changes nothing.
* RESET_STREAM fixes and charges the final size (`receive_reset_spec`),
  STOP_SENDING owes a reset (`stop_sending_spec`), MAX_STREAM_DATA only
  raises the limit (`raise_max_stream_data_spec`).
* NEW_TOKEN, RETIRE_CONNECTION_ID, PATH_CHALLENGE, PATH_RESPONSE,
  CONNECTION_CLOSE, HANDSHAKE_DONE, CRYPTO and unknown types follow the
  connection spec's `FrameStep` and `FrameFail` arms. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open fictionet_engine_quic_shape.stream
open fictionet_engine_quic_shape.stream.control

namespace QuicFrameArms

/-- The stream rows the stream spec's machine holds besides Control's state. -/
abbrev Rows := QuicStreamControl.Streams

theorem control_outcome_total (received : Receive) (pos : Usize) :
    control_outcome received pos ⦃ _ => True ⦄ := by
  cases received <;> simp [control_outcome, WP.spec_ok]

/-- RFC 9000 sections 4.1 and 19.9 (`receiveFrame`, `.maxData`): a MAX_DATA
frame is Control's receive step; the walk reports its outcome and changes
nothing else. -/
theorem read_max_data_step (streams : Streams) (rows : Rows) (payload : Slice U8)
    (pos next : Usize) (maximum : U64)
    (decoded : read_varint payload pos = ok (some (maximum, next))) :
    read_max_data streams payload pos ⦃ (out, after) => ∃ received,
      QuicStreamSpec.MachineStep (QuicStreamControl.view streams.control rows)
        (.receive (.maxData maximum.val))
        (QuicStreamControl.received (.maxData maximum.val) received)
        (QuicStreamControl.view after.control rows) ∧
      control_outcome received next = ok out ∧ after = { streams with control := after.control } ⦄ := by
  obtain ⟨⟨received, control⟩, run, step⟩ := TableProofs.ok_of_spec
    (QuicStreamControl.receive_max_data_step streams.control rows maximum)
  obtain ⟨out, outcome, _⟩ := TableProofs.ok_of_spec (control_outcome_total received next)
  unfold read_max_data
  simp (config := { autoUnfold := true }) only [decoded, run, outcome, bind_ok, WP.spec_ok]
  refine ⟨received, ?_, ?_, ?_⟩
  all_goals simp_all

/-- RFC 9000 sections 4.6 and 19.11 (`receiveFrame`, `.maxStreams`): a
MAX_STREAMS frame of `dir` is Control's receive step, which raises the limit
on the streams this endpoint opens and refuses a count above 2^60. -/
theorem read_max_streams_step (streams : Streams) (rows : Rows) (payload : Slice U8)
    (pos next : Usize) (maximum : U64) (dir : Direction)
    (decoded : read_varint payload pos = ok (some (maximum, next))) :
    read_max_streams streams payload pos dir ⦃ (out, after) => ∃ received,
      QuicStreamSpec.MachineStep (QuicStreamControl.view streams.control rows)
        (.receive (.maxStreams (QuicStreamAdmission.direction dir) maximum.val))
        (QuicStreamControl.received (.maxStreams (QuicStreamAdmission.direction dir) maximum.val)
          received)
        (QuicStreamControl.view after.control rows) ∧
      control_outcome received next = ok out ∧ after = { streams with control := after.control } ⦄ := by
  obtain ⟨⟨received, control⟩, run, step⟩ := TableProofs.ok_of_spec
    (QuicStreamControl.receive_max_streams_step streams.control rows dir maximum)
  obtain ⟨out, outcome, _⟩ := TableProofs.ok_of_spec (control_outcome_total received next)
  unfold read_max_streams
  simp (config := { autoUnfold := true }) only [decoded, run, outcome, bind_ok, WP.spec_ok]
  refine ⟨received, ?_, ?_, ?_⟩
  all_goals simp_all

/-- RFC 9000 section 19.12 (`receiveFrame`, `.dataBlocked`): DATA_BLOCKED is
Control's receive step, which grants no credit. -/
theorem read_data_blocked_step (streams : Streams) (rows : Rows) (payload : Slice U8)
    (pos next : Usize) (maximum : U64)
    (decoded : read_varint payload pos = ok (some (maximum, next))) :
    read_data_blocked streams payload pos ⦃ (out, after) => ∃ received,
      QuicStreamSpec.MachineStep (QuicStreamControl.view streams.control rows)
        (.receive (.dataBlocked maximum.val))
        (QuicStreamControl.received (.dataBlocked maximum.val) received)
        (QuicStreamControl.view after.control rows) ∧
      control_outcome received next = ok out ∧ after = { streams with control := after.control } ⦄ := by
  obtain ⟨⟨received, control⟩, run, step⟩ := TableProofs.ok_of_spec
    (QuicStreamControl.receive_data_blocked_step streams.control rows maximum)
  obtain ⟨out, outcome, _⟩ := TableProofs.ok_of_spec (control_outcome_total received next)
  unfold read_data_blocked
  simp (config := { autoUnfold := true }) only [decoded, run, outcome, bind_ok, WP.spec_ok]
  refine ⟨received, ?_, ?_, ?_⟩
  all_goals simp_all

/-- RFC 9000 section 19.14 (`receiveFrame`, `.streamsBlocked`): STREAMS_BLOCKED
of either type is Control's receive step, which grants no credit and
refuses a count above 2^60. -/
theorem read_streams_blocked_step (streams : Streams) (rows : Rows) (payload : Slice U8)
    (pos next : Usize) (maximum : U64) (dir : Direction)
    (decoded : read_varint payload pos = ok (some (maximum, next))) :
    read_streams_blocked streams payload pos ⦃ (out, after) => ∃ received,
      QuicStreamSpec.MachineStep (QuicStreamControl.view streams.control rows)
        (.receive (.streamsBlocked (QuicStreamAdmission.direction dir) maximum.val))
        (QuicStreamControl.received
          (.streamsBlocked (QuicStreamAdmission.direction dir) maximum.val) received)
        (QuicStreamControl.view after.control rows) ∧
      control_outcome received next = ok out ∧ after = { streams with control := after.control } ⦄ := by
  obtain ⟨⟨received, control⟩, run, step⟩ := TableProofs.ok_of_spec
    (QuicStreamControl.receive_streams_blocked_step streams.control rows dir maximum)
  obtain ⟨out, outcome, _⟩ := TableProofs.ok_of_spec (control_outcome_total received next)
  unfold read_streams_blocked
  simp (config := { autoUnfold := true }) only [decoded, run, outcome, bind_ok, WP.spec_ok]
  refine ⟨received, ?_, ?_, ?_⟩
  all_goals simp_all

/-- RFC 9000 sections 2.1, 3.2, 4.6, 19.4, 19.5, 19.8, 19.10 and 19.13
(`QuicStreamSpec.prepare`): every frame that names a stream is admitted on
the Control lane of its type exactly as the spec's `prepare` admits it,
when that lane holds the machine's names. -/
theorem admit_spec (c : Control) (m : QuicStreamSpec.Machine) (id : U64) (sending : Bool)
    (server : m.server = c.server) (names : QuicStreamSpec.Names m)
    (rep : QuicStreamAdmission.NamesRep (QuicStreamControl.lane c (id.val % 4)).names m
      (id.val % 4)) :
    c.admit id sending ⦃ result => QuicStreamAdmission.Prepared m id sending result ⦄ := by
  unfold Control.admit
  step as ⟨k, hk⟩
  simp only [lift, bind_ok]
  have cast : (UScalar.cast .Usize k).val = k.val := by
    have small : k.val < 4 := by omega
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp only [h] <;> omega
  generalize UScalar.cast .Usize k = kind at cast
  have inside : kind.val < 4 := by omega
  have same : kind.val = id.val % 4 := by omega
  have read : Array.index_usize c.lanes kind = ok (QuicStreamControl.lane c (id.val % 4)) := by
    have length : kind.val < c.lanes.val.length := by
      rw [c.lanes.property]
      exact inside
    simp [QuicStreamControl.lane, Array.index_usize, List.getElem?_eq_getElem length,
      ← same, Nat.mod_eq_of_lt inside]
  rw [read, bind_ok, ← server]
  exact QuicStreamAdmission.prepare_spec _ m id sending names rep

/-- RFC 9000 sections 3.5, 19.4, 19.5, 19.10 and 19.13: a frame whose stream
name the spec's `prepare` refuses (FRAME_ENCODING_ERROR, STREAM_STATE_ERROR
or STREAM_LIMIT_ERROR) is refused with that error, and the table is
unchanged. -/
theorem row_for_refusal (streams : Streams) (id : U64) (sending : Bool)
    (refused : streams.control.admit id sending = ok .StreamState ∨
      streams.control.admit id sending = ok .StreamLimit ∨
      streams.control.admit id sending = ok .Encoding) :
    ∃ e, streams.row_for id sending = ok (.Err e, streams) ∧
      ((streams.control.admit id sending = ok .StreamState ∧ e = .StreamState) ∨
       (streams.control.admit id sending = ok .StreamLimit ∧ e = .StreamLimit) ∨
       (streams.control.admit id sending = ok .Encoding ∧ e = .FrameEncoding)) := by
  unfold Streams.row_for
  rcases refused with h | h | h <;> simp [h]

/-- RFC 9000 sections 4.5 and 19.4: `final_size_ok` for a frame that states
the final size: it agrees with a known final size and does not end below the
received data. -/
theorem final_size_ok_fin (st : Streams) (row : Usize) (e : U64) (inside : row.val < 16) :
    st.final_size_ok row e true ⦃ ok =>
      ok = true → (st.fin_known.val[row.val]! = true →
          e = st.final_size.val[row.val]!) ∧
        (st.fin_known.val[row.val]! = false → st.recv_high.val[row.val]!.val ≤ e.val) ⦄ := by
  unfold Streams.final_size_ok
  step*
  all_goals simp_all


/-- RFC 9000 sections 4.1, 4.5 and 19.4: `receive_at` for a frame that states
the final size `size` and carries no data (how RESET_STREAM is charged).
When it is accepted, the final size is known and equals `size`, and the
received offset is `size`, given the table's invariant that a known final
size is the received offset (the stream spec's `finalHigh`). -/
theorem receive_at_fin_spec (st : Streams) (row : Usize) (size : U64)
    (inside : row.val < 16) (small : size.val < 2 ^ 62)
    (ok_ : QuicShapeProofs.FlowOk st row.val)
    (finalHigh : st.fin_known.val[row.val]! = true →
      st.recv_high.val[row.val]! = st.final_size.val[row.val]!) :
    st.receive_at row size 0#u64 true ⦃ r =>
      QuicShapeProofs.FlowOk r.2 row.val ∧ r.2.control = st.control ∧
      r.2.recv_reset = st.recv_reset ∧
      (∀ e, r.1 = .Err e → r.2 = st) ∧
      (∀ fresh, r.1 = .Ok fresh →
        r.2.fin_known.val[row.val]! = true ∧ r.2.final_size.val[row.val]! = size ∧
        r.2.recv_high.val[row.val]! = size) ⦄ := by
  obtain ⟨hd, hh⟩ := ok_
  unfold Streams.receive_at
  simp only [stream.control.Control.local_max_data]
  step as ⟨e, he⟩
  step as ⟨m, hm⟩
  split
  · simp_all [QuicShapeProofs.FlowOk]
  · rename_i hle
    step with final_size_ok_fin st row e inside as ⟨b, hb⟩
    split
    · rename_i good
      obtain ⟨known, unknown⟩ := hb good
      step as ⟨high, hhigh⟩
      by_cases hgt : e > high
      · simp only [hgt, ↓reduceIte]
        step*
        all_goals simp_all [QuicShapeProofs.FlowOk]
        exact ⟨by omega, UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩
      · simp only [hgt, ↓reduceIte, bind_ok]
        step*
        all_goals simp_all [QuicShapeProofs.FlowOk]
        refine ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq ?_⟩
        by_cases hk : st.fin_known.val[row.val]! = true
        all_goals simp_all
        all_goals omega
    · simp_all [QuicShapeProofs.FlowOk]

/-- RFC 9000 sections 3.2, 4.1, 4.5 and 19.4 (`receiveReset` and `commit`):
an accepted RESET_STREAM fixes the final size at its value, raises the
received offset to it and marks the reset, within the stream's and the
connection's advertised limits (FLOW_CONTROL_ERROR otherwise); a size that
differs from a known one or ends below received data is refused
(FINAL_SIZE_ERROR, `final_size_ok_fin`), and a refusal changes nothing. -/
theorem receive_reset_spec (st : Streams) (row : Usize) (size : U64)
    (inside : row.val < 16) (small : size.val < 2 ^ 62)
    (ok_ : QuicShapeProofs.FlowOk st row.val)
    (finalHigh : st.fin_known.val[row.val]! = true →
      st.recv_high.val[row.val]! = st.final_size.val[row.val]!) :
    st.receive_reset row size ⦃ r =>
      QuicShapeProofs.FlowOk r.2 row.val ∧ r.2.control = st.control ∧
      (∀ e, r.1 = .Err e → r.2 = st) ∧
      (r.1 = .Ok () →
        r.2.recv_reset.val[row.val]! = true ∧ r.2.fin_known.val[row.val]! = true ∧
        r.2.final_size.val[row.val]! = size ∧ r.2.recv_high.val[row.val]! = size) ⦄ := by
  obtain ⟨⟨outcome, after⟩, run, flow, control, _, refused, accepted⟩ :=
    TableProofs.ok_of_spec (receive_at_fin_spec st row size inside small ok_ finalHigh)
  unfold Streams.receive_reset
  simp (config := { autoUnfold := true }) only [run, bind_ok]
  cases outcome with
  | Err e =>
    have same := refused e rfl
    subst same
    simp_all [WP.spec_ok]
  | Ok fresh =>
    obtain ⟨known, final, high⟩ := accepted fresh rfl
    have length : row.val < after.recv_reset.length := by
      rw [Array.length]
      scalar_tac
    step with Array.update_spec after.recv_reset row true length as ⟨a, ha⟩
    simp_all [QuicShapeProofs.FlowOk]

/-- RFC 9000 sections 3.5 and 19.5: a STOP_SENDING for an admitted sending
part owes a RESET_STREAM carrying the frame's code, unless the peer
acknowledged the FIN already (Data Sent may defer the reset, Data Recvd
needs none) or a reset is already owed. Nothing else changes. -/
theorem stop_sending_spec (st : Streams) (row : Usize) (code : U64) (inside : row.val < 16) :
    st.stop_sending row code ⦃ after =>
      (st.send_fin_acknowledged.val[row.val]! = false →
        after.reset_owed.val[row.val]! = true) ∧
      (st.send_fin_acknowledged.val[row.val]! = false → st.reset_owed.val[row.val]! = false →
        after.reset_code.val[row.val]! = code) ∧
      after.control = st.control ∧ after.send_max = st.send_max ∧
      after.recv_high = st.recv_high ⦄ := by
  unfold Streams.stop_sending
  step*
  all_goals simp_all

/-- RFC 9000 sections 4.1 and 19.10 (`receiveFrame`, `.maxStreamData`):
MAX_STREAM_DATA only raises the sending limit of the admitted stream; a
value that does not increase it is ignored. -/
theorem raise_max_stream_data_spec (st : Streams) (row : Usize) (maximum : U64)
    (inside : row.val < 16) :
    st.raise_max_stream_data row maximum ⦃ after =>
      after.send_max.val[row.val]!.val = max st.send_max.val[row.val]!.val maximum.val ∧
      after.control = st.control ∧ after.recv_high = st.recv_high ⦄ := by
  unfold Streams.raise_max_stream_data
  step*
  all_goals simp_all
  all_goals omega

/-- RFC 9000 section 19.7 (`FrameStep.newToken`, `FrameFail.emptyToken`,
`FrameAllowed`): a server that receives NEW_TOKEN has a PROTOCOL_VIOLATION;
a client refuses an empty token with FRAME_ENCODING_ERROR and accepts any
other that fits the packet. -/
theorem read_new_token_spec (payload : Slice U8) (pos next : Usize) (length : U64)
    (role : fictionet_core.rtt.quic.Role)
    (decoded : read_varint payload pos = ok (some (length, next)))
    (within : next.val ≤ payload.length) (fits : length.val ≤ payload.length - next.val) :
    read_new_token payload pos role ⦃ out =>
      (role = .Server → out = .Err .ProtocolViolation) ∧
      (role = .Client → length = 0#u64 → out = .Err .FrameEncoding) ∧
      (role = .Client → length ≠ 0#u64 → ∃ fin, out = .Ok fin ∧ fin.val = next.val + length.val) ⦄ := by
  have bound : payload.length ≤ Usize.max := payload.property
  unfold read_new_token
  simp (config := { autoUnfold := true }) only [decoded, bind_ok]
  step as ⟨room, hroom⟩
  simp only [lift, bind_ok]
  have castRoom : (UScalar.cast .U64 room).val = room.val := QuicStreamSend.usize_u64 room
  have fitsRoom : ¬ (UScalar.cast .U64 room) < length := by scalar_tac
  simp only [gt_iff_lt, fitsRoom, ↓reduceIte]
  cases role with
  | Server => simp [WP.spec_ok]
  | Client =>
    simp only
    split
    · simp_all [WP.spec_ok]
    · rename_i nonzero
      have castLength : (UScalar.cast .Usize length).val = length.val := by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        rw [Usize.max_def] at bound
        simp only [UScalarTy.Usize_numBits_eq, Usize.numBits] at bound ⊢
        have := Nat.two_pow_pos System.Platform.numBits
        omega
      step*
      simp_all

/-- RFC 9000 section 19.16 (`FrameFail.retireZero`, `retireUnsent`,
`retireCurrent`): RETIRE_CONNECTION_ID is PROTOCOL_VIOLATION when this
endpoint uses a zero-length connection ID, for a sequence number it never
issued, and for the connection ID the packet arrived with; any other is
accepted. -/
theorem read_retire_connection_id_spec (link : Link) (payload : Slice U8) (pos next : Usize)
    (sequence : U64) (decoded : read_varint payload pos = ok (some (sequence, next))) :
    read_retire_connection_id link payload pos =
      ok (if link.local_cid_len = 0#usize then .Err .ProtocolViolation
        else if link.local_issued ≤ sequence then .Err .ProtocolViolation
        else if sequence = link.local_sequence then .Err .ProtocolViolation
        else .Ok next) := by
  unfold read_retire_connection_id
  simp (config := { autoUnfold := true }) only [decoded, bind_ok]
  split_ifs <;> rfl

/-- RFC 9000 sections 8.2.2 and 19.17 (`FrameStep.pathChallenge`): a
PATH_CHALLENGE owes one PATH_RESPONSE with its data, written at the end of
the ring of owed responses; when the ring is full the packet is marked for
discarding (`ReceiveFull`) and the ring is unchanged. -/
theorem owe_response_spec (link : Link) (data : U64)
    (ring : link.response_head.val < 8) (count : link.responding.val ≤ 8) :
    link.owe_response data ⦃ (room, after) =>
      (link.responding.val < 8 → ∃ row : Usize,
        row.val = (link.response_head.val + link.responding.val) % 8 ∧
        room = .Fit ∧ after.responses = link.responses.set row data ∧
        after.responding.val = link.responding.val + 1 ∧
        after.response_head = link.response_head) ∧
      (8 ≤ link.responding.val → room = .Overflow ∧ after = link) ⦄ := by
  unfold Link.owe_response
  simp only [PATH_RESPONSES]
  split
  · simp only [WP.spec_ok]
    constructor
    · intro below
      scalar_tac
    · intro _
      exact ⟨rfl, rfl⟩
  · step as ⟨i, hi⟩
    step as ⟨row, hrow⟩
    have length : row.val < link.responses.length := by
      rw [Array.length]
      scalar_tac
    step with Array.update_spec link.responses row data length as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    refine ⟨fun _ => ⟨row, ?_⟩, fun full => ?_⟩
    · simp_all
    · scalar_tac

/-- RFC 9000 section 19.18: a PATH_RESPONSE shorter than its eight data
octets is FRAME_ENCODING_ERROR. -/
theorem read_path_response_short (payload : Slice U8) (pos : Usize)
    (within : pos.val ≤ payload.length) (short : payload.length < pos.val + 8) :
    read_path_response payload pos = ok (.Err .FrameEncoding) := by
  unfold read_path_response read_path_data
  obtain ⟨room, sub, roomVal⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := Slice.len payload) (y := pos) (by scalar_tac))
  have few : room.val < 8 := by scalar_tac
  simp [sub, few]

/-- RFC 9000 sections 10.2.2 and 19.19 (`FrameStep.applicationClose`,
`Frames.stop`): an application CONNECTION_CLOSE whose reason fits the
packet records the peer's close, ends stream activity (section 3.4: Control
is closed), and ends the walk at the end of the payload, so no frame after
it is processed. -/
theorem read_application_close_spec (streams : Streams) (link : Link) (payload : Slice U8)
    (pos codeEnd reasonAt : Usize) (code length : U64)
    (first : read_varint payload pos = ok (some (code, codeEnd)))
    (second : read_varint payload codeEnd = ok (some (length, reasonAt)))
    (within : reasonAt.val ≤ payload.length) (fits : length.val ≤ payload.length - reasonAt.val) :
    read_connection_close streams link payload pos 29#u8 =
      ok (.Ok (Slice.len payload),
        { streams with control := { streams.control with closed := true } },
        { link with peer_close := some ⟨code, .Application⟩ }) := by
  unfold read_connection_close
  simp (config := { autoUnfold := true, decide := true }) only [first, second, bind_ok,
    stream.control.Control.close, lift, ↓reduceIte]
  have castRoom (room : Usize) : (UScalar.cast .U64 room).val = room.val :=
    QuicStreamSend.usize_u64 room
  obtain ⟨room, sub, roomVal⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := Slice.len payload) (y := reasonAt) (by scalar_tac))
  have keep : ¬ (UScalar.cast .U64 room) < length := by
    have := castRoom room
    scalar_tac
  simp [sub]
  scalar_tac

/-- RFC 9000 sections 10.2.2 and 19.19 (`FrameStep.transportClose`,
`Frames.stop`): a QUIC-layer CONNECTION_CLOSE whose reason fits the packet
records the peer's close with the triggering frame type, ends stream
activity, and ends the walk at the end of the payload. -/
theorem read_transport_close_spec (streams : Streams) (link : Link) (payload : Slice U8)
    (pos codeEnd typeEnd reasonAt : Usize) (code frame length : U64)
    (first : read_varint payload pos = ok (some (code, codeEnd)))
    (second : read_varint payload codeEnd = ok (some (frame, typeEnd)))
    (third : read_varint payload typeEnd = ok (some (length, reasonAt)))
    (within : reasonAt.val ≤ payload.length) (fits : length.val ≤ payload.length - reasonAt.val) :
    read_connection_close streams link payload pos 28#u8 =
      ok (.Ok (Slice.len payload),
        { streams with control := { streams.control with closed := true } },
        { link with peer_close := some ⟨code, .Transport frame⟩ }) := by
  unfold read_connection_close
  simp (config := { autoUnfold := true, decide := true }) only [first, second, third, bind_ok,
    stream.control.Control.close, lift, ↓reduceIte]
  have castRoom (room : Usize) : (UScalar.cast .U64 room).val = room.val :=
    QuicStreamSend.usize_u64 room
  obtain ⟨room, sub, roomVal⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := Slice.len payload) (y := reasonAt) (by scalar_tac))
  have keep : ¬ (UScalar.cast .U64 room) < length := by
    have := castRoom room
    scalar_tac
  simp [sub]
  scalar_tac

/-- RFC 9000 section 10.2.2 (`draining`): after the peer's close the
connection drains; its stream table and connection state are kept. -/
theorem drain_spec {A : Type} (crypto : Aead A) (s : Connection A) (now : fictionet_core.Time)
    (heap : TimersProofs.HeapInv s.timers) (pto : Connection.pto crypto s ⦃ _ => True ⦄) :
    Connection.drain crypto s now ⦃ after =>
      after.phase = .Draining ∧ after.streams = s.streams ∧ after.link = s.link ∧
      after.application = s.application ⦄ := by
  obtain ⟨period, ran, _⟩ := TableProofs.ok_of_spec pto
  obtain ⟨t1, c1, heap1, _⟩ := TimersProofs.cancel_spec s.timers heap ACK_TIMER
  obtain ⟨t2, c2, heap2, _⟩ := TimersProofs.cancel_spec t1 heap1 LOSS_TIMER
  unfold Connection.drain
  simp only [ran, c1, c2, lift, bind_ok]
  generalize core.num.U64.saturating_add now
    (core.num.U64.saturating_add (core.num.U64.saturating_add period period) period) = deadline
  have arm := TimersProofs.arm_spec t2 heap2 IDLE_TIMER deadline
  have row : IDLE_TIMER.val < (3#usize : Usize).val := by simp [IDLE_TIMER]
  simp only [row, ↓reduceIte] at arm
  have total : ∃ out t3, t2.arm IDLE_TIMER deadline = ok (out, t3) := by
    split_ifs at arm
    all_goals first
      | exact ⟨_, _, arm⟩
      | (obtain ⟨t3, armed, _⟩ := arm; exact ⟨_, t3, armed⟩)
  obtain ⟨out, t3, armed⟩ := total
  simp [armed, WP.spec_ok]

/-- RFC 9000 section 19.20 (`FrameStep.handshakeDone`, `FrameAllowed`): a
server that receives HANDSHAKE_DONE has a PROTOCOL_VIOLATION; at a client,
which this confirmed connection already is, it changes nothing. -/
theorem read_handshake_done_spec (pos : Usize) (role : fictionet_core.rtt.quic.Role) :
    read_handshake_done pos role =
      ok (match role with
        | .Server => .Err .ProtocolViolation
        | .Client => .Ok pos) := by
  cases role <;> rfl

/-- RFC 9000 section 19.6 (`WellFormedFrame`, `FrameFail.cryptoLimit`): a
CRYPTO frame whose end reaches 2^62 is FRAME_ENCODING_ERROR, and nothing
changes. -/
theorem read_crypto_extent (link : Link) (data : Array U8 4096#usize) (payload : Slice U8)
    (pos next fin : Usize) (offset length : U64)
    (first : read_varint payload pos = ok (some (offset, next)))
    (second : read_varint payload next = ok (some (length, fin)))
    (within : fin.val ≤ payload.length) (fits : length.val ≤ payload.length - fin.val)
    (large : 2 ^ 62 ≤ offset.val + length.val) (bounded : offset.val + length.val ≤ U64.max) :
    read_crypto link data payload pos = ok (.Err .FrameEncoding, link, data) := by
  unfold read_crypto
  simp (config := { autoUnfold := true }) only [first, second, bind_ok, lift]
  obtain ⟨room, sub, roomVal⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := Slice.len payload) (y := fin) (by scalar_tac))
  have castRoom : (UScalar.cast .U64 room).val = room.val := QuicStreamSend.usize_u64 room
  have keep : ¬ (UScalar.cast .U64 room) < length := by scalar_tac
  obtain ⟨sum, added, sumVal⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := offset) (y := length) bounded)
  have beyond : PN_LIMIT ≤ sum := by
    simp only [PN_LIMIT]
    scalar_tac
  simp [sub, added]
  intro _ below
  exfalso
  scalar_tac

/-- RFC 9000 section 7.5 (`FrameStep.cryptoDiscard`): once CRYPTO frames are
discarded after the handshake, every later one is discarded too, and the
buffer is unchanged. -/
theorem insert_discarding (crypto : CryptoReceive) (data : Array U8 4096#usize) (offset : U64)
    (bytes : Slice U8) (discarding : crypto.mode = .Discard) :
    crypto.insert data offset bytes = ok (crypto, data) := by
  unfold CryptoReceive.insert
  rw [discarding]

/-- RFC 9000 section 12.4: "An endpoint MUST treat the receipt of a frame of
unknown type as a connection error of type FRAME_ENCODING_ERROR." A type
above 0x1e is FRAME_ENCODING_ERROR; a defined type in a longer encoding is
PROTOCOL_VIOLATION, which section 12.4 permits. -/
theorem read_unknown_type_spec (payload : Slice U8) (pos next : Usize) (kind : U64)
    (decoded : read_varint payload pos = ok (some (kind, next))) :
    read_unknown_type payload pos =
      ok (if kind ≤ 30#u64 then .Err .ProtocolViolation else .Err .FrameEncoding) := by
  unfold read_unknown_type
  simp (config := { autoUnfold := true }) only [decoded, bind_ok]
  split <;> rfl

/-- The walk reads PATH_CHALLENGE with `read_path_challenge`, after marking
the packet ack-eliciting (RFC 9000 section 13.2.1). -/
theorem read_frame_path_challenge (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize) (walk : Walk) (payload : Slice U8)
    (pos after : Usize) (context : AckContext)
    (tag : payload.index_usize pos = ok 26#u8) (next : pos + 1#usize = ok after) :
    read_frame space streams peer link crypto walk payload pos context = (do
      let (out, link, walk) ← read_path_challenge link
        { walk with summary := { walk.summary with eliciting := true } } payload after
      ok (out, space, streams, peer, link, crypto, walk)) := by
  unfold read_frame
  rw [tag, bind_ok, next, bind_ok]
  simp (config := { decide := true })

/-- The walk reads PATH_RESPONSE with `read_path_response`, which changes no
state (RFC 9000 section 19.18, `FrameStep.pathResponse`). -/
theorem read_frame_path_response (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize) (walk : Walk) (payload : Slice U8)
    (pos after : Usize) (context : AckContext)
    (tag : payload.index_usize pos = ok 27#u8) (next : pos + 1#usize = ok after) :
    read_frame space streams peer link crypto walk payload pos context = (do
      let out ← read_path_response payload after
      ok (out, space, streams, peer, link, crypto,
        { walk with summary := { walk.summary with eliciting := true } })) := by
  unfold read_frame
  rw [tag, bind_ok, next, bind_ok]
  simp (config := { decide := true })

/-- The walk reads CONNECTION_CLOSE of either type without marking the packet
ack-eliciting (RFC 9000 section 13.2.1). -/
theorem read_frame_connection_close (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize) (walk : Walk) (payload : Slice U8)
    (pos after : Usize) (context : AckContext) (kind : U8) (closing : kind = 28#u8 ∨ kind = 29#u8)
    (tag : payload.index_usize pos = ok kind) (next : pos + 1#usize = ok after) :
    read_frame space streams peer link crypto walk payload pos context = (do
      let (out, streams, link) ← read_connection_close streams link payload after kind
      ok (out, space, streams, peer, link, crypto, walk)) := by
  unfold read_frame
  rw [tag, bind_ok, next, bind_ok]
  rcases closing with rfl | rfl <;> simp (config := { decide := true })

/-- The walk reads RESET_STREAM with `read_reset_stream`. -/
theorem read_frame_reset_stream (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize) (walk : Walk) (payload : Slice U8)
    (pos after : Usize) (context : AckContext)
    (tag : payload.index_usize pos = ok 4#u8) (next : pos + 1#usize = ok after) :
    read_frame space streams peer link crypto walk payload pos context = (do
      let (out, streams) ← read_reset_stream streams payload after
      ok (out, space, streams, peer, link, crypto,
        { walk with summary := { walk.summary with eliciting := true } })) := by
  unfold read_frame
  rw [tag, bind_ok, next, bind_ok]
  simp (config := { decide := true })

/-- The walk reads STOP_SENDING with `read_stop_sending`. -/
theorem read_frame_stop_sending (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize) (walk : Walk) (payload : Slice U8)
    (pos after : Usize) (context : AckContext)
    (tag : payload.index_usize pos = ok 5#u8) (next : pos + 1#usize = ok after) :
    read_frame space streams peer link crypto walk payload pos context = (do
      let (out, streams) ← read_stop_sending streams payload after
      ok (out, space, streams, peer, link, crypto,
        { walk with summary := { walk.summary with eliciting := true } })) := by
  unfold read_frame
  rw [tag, bind_ok, next, bind_ok]
  simp (config := { decide := true })

/-- The walk reads CRYPTO with `read_crypto`. -/
theorem read_frame_crypto (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize) (walk : Walk) (payload : Slice U8)
    (pos after : Usize) (context : AckContext)
    (tag : payload.index_usize pos = ok 6#u8) (next : pos + 1#usize = ok after) :
    read_frame space streams peer link crypto walk payload pos context = (do
      let (out, link, crypto) ← read_crypto link crypto payload after
      ok (out, space, streams, peer, link, crypto,
        { walk with summary := { walk.summary with eliciting := true } })) := by
  unfold read_frame
  rw [tag, bind_ok, next, bind_ok]
  simp (config := { decide := true })

/-- The walk reads MAX_STREAMS of each type with `read_max_streams`. -/
theorem read_frame_max_streams (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize) (walk : Walk) (payload : Slice U8)
    (pos after : Usize) (context : AckContext) (kind : U8) (dir : Direction)
    (typed : (kind = 18#u8 ∧ dir = .Bidi) ∨ (kind = 19#u8 ∧ dir = .Uni))
    (tag : payload.index_usize pos = ok kind) (next : pos + 1#usize = ok after) :
    read_frame space streams peer link crypto walk payload pos context = (do
      let (out, streams) ← read_max_streams streams payload after dir
      ok (out, space, streams, peer, link, crypto,
        { walk with summary := { walk.summary with eliciting := true } })) := by
  unfold read_frame
  rw [tag, bind_ok, next, bind_ok]
  rcases typed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp (config := { decide := true })

#print axioms read_max_data_step
#print axioms read_max_streams_step
#print axioms read_data_blocked_step
#print axioms read_streams_blocked_step
#print axioms admit_spec
#print axioms row_for_refusal
#print axioms final_size_ok_fin
#print axioms receive_at_fin_spec
#print axioms receive_reset_spec
#print axioms stop_sending_spec
#print axioms raise_max_stream_data_spec
#print axioms read_new_token_spec
#print axioms read_retire_connection_id_spec
#print axioms owe_response_spec
#print axioms read_path_response_short
#print axioms read_application_close_spec
#print axioms read_transport_close_spec
#print axioms drain_spec
#print axioms read_handshake_done_spec
#print axioms read_crypto_extent
#print axioms insert_discarding
#print axioms read_unknown_type_spec
#print axioms read_frame_path_challenge
#print axioms read_frame_path_response
#print axioms read_frame_connection_close
#print axioms read_frame_reset_stream
#print axioms read_frame_stop_sending
#print axioms read_frame_crypto
#print axioms read_frame_max_streams

end QuicFrameArms
