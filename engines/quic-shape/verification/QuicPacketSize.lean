module

public import QuicShapeProofs
import QuicStreamSend

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape

namespace QuicPacketSize

def varintBytes (value : Nat) : Nat :=
  if value < 2 ^ 6 then 1 else if value < 2 ^ 14 then 2 else if value < 2 ^ 30 then 4 else 8

theorem varint_bytes_bounds (value : Nat) : 1 ≤ varintBytes value ∧ varintBytes value ≤ 8 := by
  unfold varintBytes
  split <;> try omega
  split <;> try omega
  split <;> omega

def offsetBytes (offset : Nat) : Nat :=
  if offset = 0 then 0 else varintBytes offset

def frameBytes (id offset length : Nat) : Nat :=
  1 + varintBytes id + offsetBytes offset + varintBytes length + length

@[step] theorem varint_len_spec (value : U64) :
    varint_len value ⦃ n => n.val = varintBytes value.val ⦄ := by
  unfold varint_len varintBytes
  simp only [UScalar.lt_equiv, show (64#u64 : U64).val = 64 from rfl,
    show (16384#u64 : U64).val = 16384 from rfl,
    show (1073741824#u64 : U64).val = 1073741824 from rfl, Nat.reducePow]
  split
  · simp
  · split
    · simp
    · split <;> simp

private theorem usize_of_u64 (value : U64) (fits : value.val ≤ Usize.max) :
    (UScalar.cast .Usize value).val = value.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  scalar_tac

private theorem offset_len_spec (offset : U64) :
    (if offset = 0#u64 then ok 0#usize else varint_len offset) ⦃ n =>
      n.val = offsetBytes offset.val ⦄ := by
  by_cases zero : offset = 0#u64
  · subst offset
    simp [offsetBytes]
  · have nonzero : offset.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    simpa [offsetBytes, zero, nonzero] using varint_len_spec offset

/-- The translated charge includes exactly the STREAM bytes and any
padding needed to supply the header protection sample. -/
theorem stream_payload_bytes_spec (id offset length : U64) (numberBytes : Usize)
    (numberFits : numberBytes.val ≤ 4)
    (fits : frameBytes id.val offset.val length.val ≤ Usize.max) :
    stream_payload_bytes id offset length numberBytes ⦃ n =>
      n.val = max (frameBytes id.val offset.val length.val) (4 - numberBytes.val) ⦄ := by
  unfold stream_payload_bytes
  step with offset_len_spec offset as ⟨off, hOff⟩
  unfold frameBytes at fits ⊢
  have castLength : (UScalar.cast .Usize length).val = length.val :=
    usize_of_u64 _ (by omega)
  step*

/-- At offset zero the translated writer clears OFF. LEN is set in every
case and FIN follows the caller's final-offset indication. -/
theorem stream_frame_type_spec (offset : U64) (fin : Bool) :
    stream_frame_type offset fin = ok
      (if offset.val = 0 then if fin then 11#u8 else 10#u8
       else if fin then 15#u8 else 14#u8) := by
  by_cases zero : offset = 0#u64
  · subst offset
    cases fin <;> simp [stream_frame_type]
  · have nonzero : offset.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    cases fin <;> simp [stream_frame_type, zero, nonzero] <;> decide

private theorem varint_loop_extent (value : U64) (start length : Usize) (short : length.val ≤ 8)
    (packet : Slice U8) (i : Usize) (room : start.val + length.val ≤ packet.length) :
    write_varint_loop packet start value length i ⦃ out => out.length = packet.length ⦄ := by
  generalize h : length.val - i.val = fuel
  induction fuel using Nat.strong_induction_on generalizing packet i with
  | h fuel ih =>
    rw [write_varint_loop.eq_1]
    split
    · rename_i more
      have left : i.val < length.val := by scalar_tac
      step as ⟨oneLess, hOneLess, _⟩
      step as ⟨remaining, hRemaining, _⟩
      step as ⟨shift, hShift⟩
      step as ⟨shifted, _⟩
      step as ⟨pos, hPos⟩
      simp only [lift, bind_ok]
      step as ⟨out, hOut⟩
      step as ⟨next, hNext⟩
      have same : out.length = packet.length := by simp [hOut]
      apply WP.spec_mono (ih _ (by omega) out next (by omega) rfl)
      intro final lengthEq
      exact lengthEq.trans same
    · simp

/-- With the exact shortest-encoding reserve, the translated varint writer
returns the first octet after that encoding and retains the packet capacity. -/
@[step] theorem write_varint_extent (packet : Slice U8) (start : Usize) (value : U64)
    (room : start.val + varintBytes value.val ≤ packet.length) :
    write_varint packet start value ⦃ out =>
      out.1.val = start.val + varintBytes value.val ∧ out.2.length = packet.length ⦄ := by
  unfold write_varint
  step as ⟨bytes, hBytes⟩
  obtain ⟨positive, short⟩ := varint_bytes_bounds value.val
  have tag : (if bytes = 1#usize then ok 0#u8 else
      if bytes = 2#usize then ok 64#u8 else if bytes = 4#usize then ok 128#u8 else ok 192#u8)
      ⦃ _ => True ⦄ := by
    split <;> try simp
    split <;> try simp
    split <;> simp
  step with tag as ⟨tagByte⟩
  step with varint_loop_extent value start bytes (by omega) packet 0#usize (by omega)
    as ⟨first, hFirst⟩
  step as ⟨current, _⟩
  simp only [lift, bind_ok]
  step as ⟨final, hFinal⟩
  step as ⟨endPosition, hEnd⟩
  exact ⟨by omega, by simpa [hFinal] using hFirst⟩

@[step] theorem write_stream_offset_extent (packet : Slice U8) (start : Usize) (offset : U64)
    (room : start.val + offsetBytes offset.val ≤ packet.length) :
    write_stream_offset packet start offset ⦃ out =>
      out.1.val = start.val + offsetBytes offset.val ∧ out.2.length = packet.length ⦄ := by
  by_cases zero : offset = 0#u64
  · subst offset
    simp [write_stream_offset, offsetBytes]
  · have nonzero : offset.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    simpa [write_stream_offset, offsetBytes, zero, nonzero] using
      write_varint_extent packet start offset (by simpa [offsetBytes, nonzero] using room)

/-- The translated writer advances by the encoded frame size and copies the exact offered prefix. -/
theorem write_stream_frame_bytes {A : Type} (crypto : Aead A) (conn : Connection A)
    (packet data : Slice U8) (start : Usize) (stream : SentStream) (row : Usize)
    (index : UScalar.cast .Usize stream.row = row) (inside : row.val < 16)
    (dataRoom : stream.length_bytes.val ≤ data.length)
    (room : start.val + frameBytes (conn.streams.id.val[row.val]'(by simpa using inside)).val
      stream.offset.val stream.length_bytes.val ≤ packet.length) :
    conn.write_stream_frame crypto packet start stream data ⦃ out =>
      out.1.val = start.val + frameBytes (conn.streams.id.val[row.val]'(by simpa using inside)).val
        stream.offset.val stream.length_bytes.val ∧ out.2.length = packet.length ∧
      ∀ i, i < stream.length_bytes.val →
        out.2.val.getD (out.1.val - stream.length_bytes.val + i) 0#u8 = data.val.getD i 0#u8 ⦄ := by
  unfold Connection.write_stream_frame
  rw [stream_frame_type_spec]
  simp only [index, bind_ok, lift]
  unfold frameBytes at room ⊢
  step as ⟨first, hFirst⟩
  have firstSize : first.length = packet.length := by simp [hFirst]
  step as ⟨field, hField⟩
  step as ⟨id, hId⟩
  subst id
  step as ⟨afterId, second, hAfterId, hSecond⟩
  step as ⟨afterOffset, third, hAfterOffset, hThird⟩
  step as ⟨afterLength, fourth, hAfterLength, hFourth⟩
  have castLength : (UScalar.cast .Usize stream.length_bytes).val = stream.length_bytes.val :=
    usize_of_u64 _ (by scalar_tac)
  step as ⟨endPosition, hEnd⟩
  have destinationFits : endPosition.val ≤ fourth.length := by omega
  have prefixFits : (UScalar.cast .Usize stream.length_bytes).val ≤ data.length := by omega
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := afterLength, «end» := endPosition } fourth (by scalar_tac) destinationFits
    as ⟨destination, replace, _, destinationLength, replacement⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := UScalar.cast .Usize stream.length_bytes } data prefixFits
    as ⟨source, sourceBytes, sourceLength⟩
  have sameLength : destination.length = source.length := by
    omega
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 destination source sameLength
    as ⟨copied, copyBytes⟩
  have fourthSize : fourth.length = packet.length := by omega
  refine ⟨by omega, by rw [replacement, Slice.setSlice!_length, fourthSize], ?_⟩
  intro i hi
  have position : endPosition.val - stream.length_bytes.val = afterLength.val := by omega
  rw [position, replacement, Slice.setSlice!_val, List.getD, List.setSlice!_getElem?_middle]
  · rw [copyBytes, sourceBytes, List.getElem?_slice]
    · simp [List.getD]
    · change (UScalar.cast .Usize stream.length_bytes).val ≤ data.length ∧
        0 + (afterLength.val + i - afterLength.val) < (UScalar.cast .Usize stream.length_bytes).val
      omega
  · have copiedLength : copied.val.length = stream.length_bytes.val := by rw [copyBytes]; exact sourceLength.trans castLength
    rw [copiedLength]
    change afterLength.val ≤ afterLength.val + i ∧
      afterLength.val + i - afterLength.val < stream.length_bytes.val ∧
      afterLength.val + i < fourth.length
    omega

/-- The writer uses the connection specification's STREAM geometry at zero and nonzero offsets. -/
theorem write_stream_frame_extent {A : Type} (crypto : Aead A) (conn : Connection A)
    (packet data : Slice U8) (start : Usize) (stream : SentStream) (row : Usize)
    (index : UScalar.cast .Usize stream.row = row) (inside : row.val < 16)
    (dataRoom : stream.length_bytes.val ≤ data.length)
    (room : start.val + frameBytes (conn.streams.id.val[row.val]'(by simpa using inside)).val
      stream.offset.val stream.length_bytes.val ≤ packet.length) :
    conn.write_stream_frame crypto packet start stream data ⦃ out =>
      out.1.val = start.val + frameBytes (conn.streams.id.val[row.val]'(by simpa using inside)).val
        stream.offset.val stream.length_bytes.val ∧ out.2.length = packet.length ⦄ := by
  apply WP.spec_mono (write_stream_frame_bytes crypto conn packet data start stream row index inside dataRoom room)
  exact fun _ h => ⟨h.1, h.2.1⟩

private theorem padding_loop_extent (packet : Slice U8) (header numberBytes payload : Usize)
    (headerContainsNumber : numberBytes.val ≤ header.val)
    (room : header.val + max payload.val (4 - numberBytes.val) ≤ packet.length) :
    padded_payload_loop packet header numberBytes payload ⦃ out =>
      out.1.val = max payload.val (4 - numberBytes.val) ∧ out.2.length = packet.length ⦄ := by
  generalize measure : 4 - (numberBytes.val + payload.val) = fuel
  induction fuel using Nat.strong_induction_on generalizing packet payload with
  | h fuel ih =>
    rw [padded_payload_loop.eq_1]
    have packetSize := packet.length_ineq
    have unpadded := Nat.le_max_left payload.val (4 - numberBytes.val)
    step as ⟨combined, hCombined⟩
    split
    · rename_i more
      have needsPadding : payload.val < 4 - numberBytes.val := by scalar_tac
      step as ⟨pos, hPos⟩
      have finalSize := Nat.le_max_right payload.val (4 - numberBytes.val)
      have inside : pos.val < packet.length := by omega
      step with Slice.update_spec packet pos 0#u8 inside as ⟨updated, hUpdated⟩
      have same : updated.length = packet.length := by simp [hUpdated]
      step as ⟨next, hNext⟩
      have target : max next.val (4 - numberBytes.val) = 4 - numberBytes.val :=
        Nat.max_eq_right (by omega)
      apply WP.spec_mono (ih _ (by omega) updated next (by omega) rfl)
      intro out post
      simpa [Nat.max_eq_right (Nat.le_of_lt needsPadding), target, same] using post
    · rename_i full
      have enough : 4 - numberBytes.val ≤ payload.val := by scalar_tac
      simp [Nat.max_eq_left enough]

/-- The translated padding routine consumes precisely the sample reserve
when the STREAM frame itself is too short. -/
theorem padded_payload_extent (packet : Slice U8) (header endPosition numberBytes : Usize)
    (headerContainsNumber : numberBytes.val ≤ header.val)
    (order : header.val ≤ endPosition.val)
    (room : header.val + max (endPosition.val - header.val) (4 - numberBytes.val) ≤ packet.length) :
    padded_payload packet header endPosition numberBytes ⦃ out =>
      out.1.val = max (endPosition.val - header.val) (4 - numberBytes.val) ∧
        out.2.length = packet.length ⦄ := by
  unfold padded_payload
  step as ⟨payload, hPayload, _⟩
  have payloadValue : payload.val = endPosition.val - header.val := by omega
  rw [← payloadValue] at room ⊢
  exact padding_loop_extent packet header numberBytes payload headerContainsNumber room

/-- A full-capacity fast check and the exact fallback make the same
decision as charging the actual short packet, provided it fits the slice. -/
theorem stream_flight_charge {A : Type} (crypto : Aead A) (conn : Connection A)
    (plan : ShortPacket) (stream : SentStream) (row capacity : Usize)
    (index : UScalar.cast .Usize stream.row = row) (inside : row.val < 16)
    (width : plan.pn_bytes.val ≤ 4) :
    let id := (conn.streams.id.val[row.val]'(by simpa using inside)).val
    let payload := max (frameBytes id stream.offset.val stream.length_bytes.val) (4 - plan.pn_bytes.val)
    let charge := plan.header_bytes.val + payload + 16
    charge ≤ capacity.val →
    conn.stream_fits_flight crypto plan stream capacity ⦃ b =>
      b = true ↔ conn.application.in_flight.val + charge ≤ U64.max ⦄ := by
  dsimp only
  intro room
  unfold Connection.stream_fits_flight
  simp only [lift, bind_ok, index]
  step as ⟨capacityFits, fits⟩
  rw [QuicStreamSend.usize_u64] at fits
  cases capacityFits
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨id, idRead⟩
    subst id
    let id := conn.streams.id.val[row.val]'(by simpa using inside)
    have frameFits : frameBytes id.val stream.offset.val stream.length_bytes.val ≤ Usize.max := by
      have unpadded := Nat.le_max_left (frameBytes id.val stream.offset.val stream.length_bytes.val)
        (4 - plan.pn_bytes.val)
      dsimp only [id] at unpadded ⊢
      scalar_tac
    step with stream_payload_bytes_spec id stream.offset stream.length_bytes plan.pn_bytes
      width frameFits
      as ⟨payload, hPayload⟩
    step as ⟨withHeader, hHeader⟩
    rw [TAG]
    step as ⟨charged, hCharge⟩
    step as ⟨allowed, hAllowed⟩
    rw [QuicStreamSend.usize_u64] at hAllowed
    simpa only [hCharge, hHeader, hPayload] using hAllowed
  · simp only [↓reduceIte, WP.spec_ok, true_iff] at fits ⊢
    omega

#print axioms varint_len_spec
#print axioms stream_payload_bytes_spec
#print axioms stream_frame_type_spec
#print axioms write_stream_frame_extent
#print axioms write_stream_frame_bytes
#print axioms padded_payload_extent
#print axioms stream_flight_charge

end QuicPacketSize
