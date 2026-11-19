import TcpEngineRefines.Events.Acknowledgment
import TcpEngineRefines.Events.Paws
import TcpEngineRefines.Receive.Accept
import ReceiveBufferProofs

/-! # The reset that answers a segment (RFC 9293 section 3.10.7.1)

`reset_reply_spec`: the translated `reset_reply p` is the spec's
`resetReply` of the segment's view, for a segment of any length. An RST is
never answered. An ACK-bearing segment draws `<SEQ=SEG.ACK><CTL=RST>`; any
other draws `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`. With a timestamp
option the reset carries TSval 0 and echoes the segment's TSval (RFC 7323
section 3.2). SEG.LEN is counted by `segment_length` as `longText` of the
text; its residue modulo 2^32 is the exact length's (`longText_mod`), so the
ACK field is the spec's for every length. `reject` (a refused SYN in
PENDING) and the CLOSED and LISTEN replies send it.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type}

/-- `Options::absent`. -/
def absentOptions : types.Options :=
  { mss := none, window_scale := none, timestamps := none, sack_permitted := false,
    sack := Array.repeat 4#usize { left := 0#u32, right := 0#u32 }, sack_len := 0#u8 }

/-- The empty short octets. -/
def emptyShort : byte_stream.octets.Short :=
  { len := 0#usize, octets := Array.repeat 64#usize 0#u8 }

/-- `Payload::empty`. -/
def emptyPayload : types.Payload B :=
  { first := .Short emptyShort, second := .Short emptyShort }

theorem absent_eq : types.Options.absent = ok absentOptions := rfl

theorem empty_eq (W : World B S) : types.Payload.empty W.asRef = ok (emptyPayload (B := B)) := by
  unfold types.Payload.empty byte_stream.octets.Short.new
  simp only [bind_ok, emptyPayload, emptyShort]

/-- A reset's options: TSval 0 and the echo of the segment's TSval, if it
carried one. -/
def resetOptions (x : Option types.Timestamps) : types.Options :=
  { absentOptions with timestamps := x.map fun ts => { value := 0#u32, echo := ts.value } }

theorem flags_rst : flags fictionet_proto_tcp.tcp.flags.RST =
    { syn := false, fin := false, rst := true, psh := false, ack := false, urg := false } := by
  unfold fictionet_proto_tcp.tcp.flags.RST
  decide

theorem flags_rst_ack :
    flags (fictionet_proto_tcp.tcp.flags.RST ||| fictionet_proto_tcp.tcp.flags.ACK) =
      { syn := false, fin := false, rst := true, psh := false, ack := true, urg := false } := by
  unfold fictionet_proto_tcp.tcp.flags.RST fictionet_proto_tcp.tcp.flags.ACK
  decide

theorem half_zero : half (UScalar.cast .U16 (0#u64 &&& 65535#u64)) = UInt16.ofNat 0 := by
  rw [cast16 _ (by decide)]
  rfl

/-- `message` of a text-free segment with no urgent pointer and window 0. -/
theorem message_rst (W : World B S) (i : U32) (ack : Option U32) (opts : types.Options) :
    rules.message W.asRef i ack fictionet_proto_tcp.tcp.flags.RST none 0#u64 opts emptyPayload =
      ok { seq := i, ack := ack.getD 0#u32,
           flags := if ack.isSome then fictionet_proto_tcp.tcp.flags.RST ||| fictionet_proto_tcp.tcp.flags.ACK
             else fictionet_proto_tcp.tcp.flags.RST,
           window := UScalar.cast .U16 (0#u64 &&& 65535#u64), urgent := 0#u16,
           options := opts, payload := emptyPayload } := by
  unfold rules.message
  cases ack <;> simp [lift]

/-- The view of an empty payload is empty. -/
theorem payload_empty_view (view : B → Slice U8) : payload view (emptyPayload (B := B)) = [] := by
  simp [payload, octets, emptyPayload, emptyShort]

theorem absent_options : options absentOptions = [] := by
  simp [options, absentOptions]

/-- The options of a reset: TSval 0 and the echo of `x`, or none. -/
theorem reset_options (x : Option types.Timestamps) :
    options (resetOptions x) =
      (x.map fun ts => (seq ts.value, seq ts.echo)).toList.map
        (fun ts => TcpSpec.TcpOption.timestamps 0 ts.1) := by
  cases x <;> simp [options, seq, resetOptions, absentOptions]

/-- `reset_reply` with its options chosen as one value. -/
theorem reset_reply_eq (W : World B S) (p : types.Segment B) :
    rules.reset_reply W.asRef p = (do
      let b ← rules.has p.flags fictionet_proto_tcp.tcp.flags.RST
      if b then ok none
      else
        let b1 ← rules.has p.flags fictionet_proto_tcp.tcp.flags.ACK
        if b1 then do
          let s ← rules.message W.asRef p.ack none fictionet_proto_tcp.tcp.flags.RST none 0#u64
            (resetOptions p.options.timestamps) emptyPayload
          ok (some s)
        else do
          let i ← lift (UScalar.cast .U64 p.seq)
          let i1 ← rules.segment_length W.asRef
            { p with options := { p.options with timestamps := p.options.timestamps } }
          let i2 ← i + i1
          let ack ← control.wire i2
          let s ← rules.message W.asRef 0#u32 (some ack) fictionet_proto_tcp.tcp.flags.RST none 0#u64
            (resetOptions p.options.timestamps) emptyPayload
          ok (some s)) := by
  unfold rules.reset_reply
  simp only [absent_eq, empty_eq, bind_ok]
  cases p.options.timestamps <;> dsimp only <;> simp only [bind_ok, resetOptions, Option.map_none, Option.map_some] <;> rfl

theorem reset_reply_built (W : World B S) (p g : types.Segment B)
    (h : rules.reset_reply W.asRef p = ok (some g)) : Built W.view g := by
  rw [reset_reply_eq] at h
  simp only [has_rst, has_ack, bind_ok] at h
  split at h
  · have hs := Result.ok_injective h
    cases hs
  · split at h
    · simp only [message_rst, bind_ok] at h
      have hs := Option.some.inj (Result.ok_injective h)
      cases hs
      simp [Built, Raw, PayloadExact, resetOptions, absentOptions, emptyPayload,
        emptyShort, OctetsProofs.length, payload, octets]
    · simp only [lift, bind_ok] at h
      obtain ⟨n, _, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨i, _, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨a, _, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      simp only [message_rst, bind_ok] at h
      have hs := Option.some.inj (Result.ok_injective h)
      cases hs
      simp [Built, Raw, PayloadExact, resetOptions, absentOptions, emptyPayload,
        emptyShort, OctetsProofs.length, payload, octets]

/-- RFC 9293 section 3.10.7.1: the reset reply, for a segment of any length. -/
theorem reset_reply_spec (W : World B S) (p : types.Segment B)
    (exact : PayloadExact W.view p.payload) :
    ∃ o, rules.reset_reply W.asRef p = ok o ∧
      (o.map fun x => effect W.view (.Segment x)).toList =
        TcpSpec.resetReply (segment W.view p) := by
  have hts := segment_timestamps_eq W.view p
  rw [reset_reply_eq]
  unfold TcpSpec.resetReply
  simp only [has_rst, bind_ok, segment_rst]
  by_cases hrst : p.flags.val.testBit 2 = true
  · simp only [hrst, ↓reduceIte]
    exact ⟨none, rfl, rfl⟩
  simp only [hrst, Bool.false_eq_true, ↓reduceIte, has_ack, bind_ok]
  have hp : ({ p with options := { p.options with timestamps := p.options.timestamps } } :
      types.Segment B) = p := rfl
  simp only [hp]
  by_cases hack : p.flags.val.testBit 4 = true
  · simp only [hack, ↓reduceIte, bind_ok, message_rst, Option.getD_none, Option.isSome_none, Bool.false_eq_true]
    refine ⟨_, rfl, ?_⟩
    have ha : (segment W.view p).ack = some (seq p.ack) := by
      simp [TcpSpec.Segment.ack, segment, flags, hack]
    rw [ha, hts]
    simp only [Option.map_some, Option.toList_some, effect, segment,
      flags_rst, half_zero, payload_empty_view, reset_options, TcpSpec.message]
    simp [seq, half]
  · have hn : p.flags.val.testBit 4 = false := by simpa using hack
    obtain ⟨n, hn', hnv⟩ := segment_length_spec W p exact
    have nb : n.val < 2 ^ 33 + 2 ^ 32 + 2 := by
      rw [hnv]; have := longText_lt (segment W.view p).data.length; split <;> split <;> omega
    have sb := p.seq.hBounds
    simp only [UScalarTy.numBits] at sb
    have hc : (UScalar.cast .U64 p.seq).val = p.seq.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := UScalar.cast .U64 p.seq) (y := n) (by scalar_tac))
    obtain ⟨w, hw, hwv⟩ := wire_spec i2
    simp only [hn, Bool.false_eq_true, ↓reduceIte, lift, hn', hi2, hw, bind_ok, message_rst, Option.getD_some, Option.isSome_some, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have ha : (segment W.view p).ack = none := by
      simp [TcpSpec.Segment.ack, segment, flags, hn]
    have hwseq : seq w = TcpSpec.wireSeq
        ((segment W.view p).seq.toNat + TcpSpec.segmentLength (segment W.view p)) := by
      apply seq_wireSeq
      rw [hwv, hi2v, hc, hnv]
      have hs : (segment W.view p).seq.toNat = p.seq.val := by
        simp [segment, seq, TcpSpec.Segment.seq, UInt32.toNat_ofNat']
      rw [hs]
      unfold TcpSpec.segmentLength
      have hm := longText_mod (segment W.view p).data.length
      push_cast
      omega
    rw [ha, hts, ← hwseq]
    simp only [effect, segment, TcpSpec.message]
    simp [seq, half]
    exact ⟨rfl, flags_rst_ack, by rw [reset_options]; rfl, payload_empty_view _⟩

#print axioms reset_reply_spec

end TcpEngineRefines
