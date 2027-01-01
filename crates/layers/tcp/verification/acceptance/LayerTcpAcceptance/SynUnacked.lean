import LayerTcpAcceptance.Segments
import TcpLayer.Lemmas.Arrive.PawsRejectsFieldsTotal
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Data.Take.Predicted.Row.TakeWindowReports
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec

/-! # Why `arrive_rfc` asks that an ESTABLISHED row has its SYN acknowledged

A row written by hand, ESTABLISHED with SND.UNA = ISS, takes the text of a segment that acknowledges
only the number of our SYN: the fast path compares SEG.ACK with SND.UNA alone. The check of `rfc/tcp`
answers that segment with an ACK. No call makes such a row
(`TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerArrive (cast_usize_u64 uscalar_le_iff)

namespace TcpLayerAcceptance

/-- One octet of text with SEG.SEQ = 1 and SEG.ACK = 0, between 0.0.0.0 and 0.0.0.0. -/
def textBytes : List U8 := [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8,
  80#u8, 16#u8, 0#u8, 1#u8, 168#u8, 210#u8, 0#u8, 0#u8, 7#u8]

/-- What `rfc/tcp` decodes `textBytes` to. -/
def textRead : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 0, dstPort := 0, seq := 1, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 16, window := 1, checksum := 0xA8D2, urgent := 0 },
    options := [], data := [7] }

/-- What the code reads `textBytes` as. -/
def textSeg : arrive.Seg :=
  { seq := 1#u32, ack := 0#u32, flags := 16#u8, window := 1#u16, urgent := 0#u16, text := 1#usize,
    «at» := 20#usize, stamps := none }

/-- `row` with its SYN not acknowledged and room for one octet. -/
def unackedRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation := { row.incarnation with
      last_keep_alive := seq.FAR
      send := { row.incarnation.send with una := 4294967296#u64, window := 1#u64 }
      recv := { row.incarnation.recv with edge := 4294967298#u64 } }
    recv_buffer := { storage := sl [0#u8], size := 1#usize, start := 0#usize, len := 0#usize } }

private theorem text_reads : TcpProtoSpec.decode (.ipv4 (UScalar.bv (0#u32)) (UScalar.bv (0#u32)))
    ((sl textBytes).val.map (fun b : U8 => UInt8.ofNat (UScalar.val b))) = .ok textRead := by
  rw [sl_val]; decide +kernel

private theorem text_decodes : ∃ d, fictionet_proto_tcp.segment.decode v4 (sl textBytes) = ok (.Ok d) ∧
    arrive.seg_of d (Slice.len (sl textBytes)) = ok textSeg := by
  obtain ⟨r, run, same⟩ := TcpSegmentRfc.decode_rfc v4 (sl textBytes)
  simp only [v4] at same run
  rw [text_reads] at same
  rcases r with d | e
  · obtain ⟨header, -, -, -, -, -, stamps, -⟩ := same
    simp only [textRead, TcpProtoSpec.Header.mk.injEq] at header
    obtain ⟨-, -, seq, ack, offset, -, flags, window, -, urgent⟩ := header
    have flags : d.fields.flags = 16#u8 := UScalar.eq_of_val_eq
      ((by decide +kernel : ∀ n < 256, TcpProtoSpec.Flags.ofNat 16 = .ofNat n → n = 16) _ d.fields.flags.hBounds flags)
    have offset : d.fields.data_offset = 5#u8 := UScalar.eq_of_val_eq offset.symm
    have stamps : d.options.timestamps = none := Option.map_eq_none_iff.mp stamps
    have seq : d.fields.sequence = 1#u32 := UScalar.eq_of_val_eq (by
      have := congrArg UInt32.toNat seq; have := d.fields.sequence.hBounds; simp at *; omega)
    have ack : d.fields.acknowledgment = 0#u32 := UScalar.eq_of_val_eq (by
      have := congrArg UInt32.toNat ack; have := d.fields.acknowledgment.hBounds; simp at *; omega)
    have window : d.fields.window = 1#u16 := UScalar.eq_of_val_eq (by
      have := congrArg UInt16.toNat window; have := d.fields.window.hBounds; simp at *; omega)
    have urgent : d.fields.urgent = 0#u16 := UScalar.eq_of_val_eq (by
      have := congrArg UInt16.toNat urgent; have := d.fields.urgent.hBounds; simp at *; omega)
    refine ⟨d, run, ?_⟩
    obtain ⟨start, runs, is⟩ := ok_of_spec (UScalar.mul_spec (x := 4#usize) (y := UScalar.cast .Usize 5#u8) (by simp; scalar_tac))
    obtain rfl : start = 20#usize := UScalar.eq_of_val_eq (by rw [is]; simp)
    obtain ⟨rest, left, is, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len (sl textBytes)) (y := 20#usize) (by simp [sl, textBytes]))
    obtain rfl : rest = 1#usize := UScalar.eq_of_val_eq (by simp [sl, textBytes] at is ⊢; omega)
    unfold arrive.seg_of
    simp only [flags, offset, stamps, seq, ack, window, urgent, lift, bind_ok, textSeg, runs, left]
  · exact same.elim

private def buffer : PoolProofs.Lawful asRef asMut where
  view := id
  as_ref := fun _ => rfl
  as_mut := fun _ => ⟨id, rfl, fun _ _ => rfl⟩

private theorem andThen {α β : Type} {P : α → Prop} {Q : β → Prop} {m : Result α} {k : α → Result β}
    (first : ∃ a, m = ok a ∧ P a) (rest : ∀ a, P a → ∃ b, k a = ok b ∧ Q b) : ∃ b, (do let a ← m; k a) = ok b ∧ Q b := by
  obtain ⟨a, run, p⟩ := first
  rw [run, bind_ok]
  exact rest a p

private theorem unacked_row_takes : ∃ out,
    arrive.Conn.arrive_open asRef asMut asRefRuns asMutRuns unackedRow textSeg (sl textBytes) = ok out ∧
      out.1 = .None ∧ out.2.incarnation.recv.next.val = unackedRow.incarnation.recv.next.val + 1 := by
  unfold arrive.Conn.arrive_open
  have paws := TcpLayerPaws.paws_rejects_fields_off asRef asMut asRefRuns asMutRuns unackedRow 16#u8 none rfl
  simp only [unackedRow, row, textSeg, lift, bind_ok, uncurry_apply_pair, TcpEffect.wire_eq] at paws ⊢
  rw [paws, bind_ok, ite_eq_left (by decide +kernel), ite_eq_left (by decide)]
  clear paws
  simp only [conn.Conn.receive_window_eq, TcpEffect.sub0_eq, bind_ok]
  have one : UScalar.cast .U64 1#usize = 1#u64 := UScalar.eq_of_val_eq (cast_usize_u64 1#usize)
  have ring : TcpLayerTopInv.RingWf buffer { storage := sl [0#u8], size := 1#usize, start := 0#usize, len := 0#usize } := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [buffer, sl]
    scalar_tac
  refine andThen (P := (·.val = 1)) (by
    obtain ⟨r, run, is⟩ := TcpLayerTopDataUser.conn_room_spec asRefRuns asMutRuns unackedRow ring.sized
    exact ⟨r, run, by rw [is]; rfl⟩) fun room is => ?_
  obtain rfl : room = 1#u64 := UScalar.eq_of_val_eq is
  rw [one, ite_eq_left (by decide +kernel)]
  refine andThen (TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec _ _ (Nat.zero_le _)) fun offered _ => ?_
  refine andThen (P := fun _ => True) ⟨_, TcpLayerTopDataTakePredictedRow.ite_ok _ _, trivial⟩ fun most _ => ?_
  refine andThen (TcpLayerTopDataArriveCore.arrive_update_window_spec _ _ _ _ _ _ _ _ (Nat.zero_le _)) fun waited is => ?_
  rw [is.1]
  clear is
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  refine andThen (ok_of_spec (UScalar.add_spec (by scalar_tac))) fun stop stopAt => ?_
  refine andThen (ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := 20#usize, «end» := stop } (sl textBytes) (by simp [stopAt]) (by simp [stopAt, sl, textBytes]))) fun text textIs => ?_
  refine andThen (P := (·.1.val = 1)) (by
    obtain ⟨n, r, run, -, -, is, -⟩ := TcpLayerTopDataRing.ring_write_spec buffer _ text ring
    exact ⟨(n, r), run, by rw [is, textIs.2]; simp [stopAt]⟩) fun ⟨taken, wrote⟩ all => ?_
  dsimp only at all
  simp only [uncurry_apply_pair]
  refine andThen (ok_of_spec (UScalar.add_spec (by rw [cast_usize_u64, all]; scalar_tac))) fun next nextIs => ?_
  rw [cast_usize_u64, all] at nextIs
  refine andThen (TcpLayerTopDataArriveCore.arrive_text_taken_spec _ _ _ _ _) fun after is => ?_
  have moved : after.incarnation.recv.next.val = 4294967297#u64.val + 1 :=
    (congrArg (·.incarnation.recv.next.val) is.1).trans nextIs
  rw [ite_eq_right (by rw [ge_iff_le, uscalar_le_iff, moved, seq.LIMIT_val]; decide)]
  refine andThen (P := fun _ => True) ⟨_, conn.Conn.unsent_eq _ _ _ _ _, trivial⟩ fun _ _ => ?_
  cases after.incarnation.resend <;> cases after.incarnation.keep_alive_owed <;>
    simp only [bind_ok, uncurry_apply_pair] <;> split <;> exact ⟨_, rfl, rfl, moved⟩

open TcpLayerArrive in
/-- **Without `ISS < SND.UNA` in ESTABLISHED, `arrive_rfc` is false.** `unackedRow` and `textBytes`
meet its other premises, which stand here in its order but for the storage, the last of the third part. The ACK check answers the segment with an ACK,
which leaves RCV.NXT where it is, but the row takes the octet. -/
theorem established_unacked_takes_text :
    let c := unackedRow
    let send := c.incarnation.send
    let recv := c.incarnation.recv
    TcpProtoSpec.decode (.ipv4 (UScalar.bv (0#u32)) (UScalar.bv (0#u32)))
      ((sl textBytes).val.map (fun b : U8 => UInt8.ofNat (UScalar.val b))) = .ok textRead ∧
    (∃ d, fictionet_proto_tcp.segment.decode v4 (sl textBytes) = ok (.Ok d) ∧
      arrive.seg_of d (Slice.len (sl textBytes)) = ok textSeg) ∧
    (4294967296 ≤ recv.next.val ∧ recv.next.val < 2 ^ 62 ∧ recv.edge.val - recv.next.val ≤ 1073741824 ∧
      4294967296 ≤ send.una.val ∧ send.una.val < 2 ^ 62 ∧
      send.una.val ≤ send.max.val ∧ send.max.val ≤ send.una.val + 1073741824 ∧
      send.max_window.val < 1073741824 ∧ (c.incarnation.state = .SynReceived → send.max ≠ send.iss) ∧
      send.iss.val ≤ send.una.val ∧
      ∃ octets, asRef.as_ref c.recv_buffer.storage = ok octets ∧ octets.length = c.recv_buffer.size.val) ∧
    (c.incarnation.state = .Established ∧ ¬ send.iss.val < send.una.val) ∧
    TcpProtoSpec.ackAction true false checkUna⟦c, false⟧ (UInt32.ofNat send.max.val) reachOf⟦c, false⟧
      textRead.header.ack = .replyAck ∧
    ∃ out, arrive.Conn.arrive_open asRef asMut asRefRuns asMutRuns c textSeg (sl textBytes) = ok out ∧
      out.1 = .None ∧ out.2.incarnation.recv.next.val = recv.next.val + 1 :=
  ⟨text_reads, text_decodes, by simp [unackedRow, row, asRef, sl], ⟨rfl, by decide +kernel⟩, by decide +kernel, unacked_row_takes⟩

end TcpLayerAcceptance
