import QuicShapeProofs
import QuicConnEngineSpec
import QuicPacketSize
import Table

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open QuicConnSpec
open SerialArithmetic.Quic (EncodingAllowed FieldLength quicLimit window)

namespace QuicPacketNumber

/-- The three cursor fields of a packet space agree with the connection
specification's sending and acknowledgement histories. -/
structure CursorView (r : PacketSpace) (s : Machine) (space : Space) : Prop where
  next : r.next.val = s.next space
  noneSeen : r.acked_any = false → ∀ n, s.peerAcked space n = false
  seen : r.acked_any = true → s.peerAcked space r.largest_acked.val = true
  greatest : r.acked_any = true → ∀ n, s.peerAcked space n = true → n ≤ r.largest_acked.val
  sent : ∀ n, s.peerAcked space n = true → n < s.next space

def latest (r : PacketSpace) : Option Nat :=
  if r.acked_any then some r.largest_acked.val else none

private theorem width (n : Nat) (allowed : FieldLength n) : 8 * n ∈ [8, 16, 24, 32] := by
  obtain ⟨lo, hi⟩ := allowed
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  obtain rfl | rfl | rfl | rfl := cases <;> decide

private theorem width_back (n : Nat) (member : 8 * n ∈ [8, 16, 24, 32]) :
    FieldLength n := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  obtain h | h | h | h := member <;> exact ⟨by omega, by omega⟩

private theorem width_agrees {r : PacketSpace} {s : Machine} {space : Space}
    (rel : CursorView r s space) (bounded : r.next.val < 2^62) (n : Nat) :
    EncodingAllowed (latest r) r.next.val n ↔
      NumberEncoding s space r.next.val (8 * n) (r.next.val % 2^(8*n)) := by
  unfold EncodingAllowed NumberEncoding quicLimit window latest
  cases seen : r.acked_any
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨_, len, value⟩
      refine ⟨width _ len, trivial, fun _ => value, fun largest acked _ => ?_⟩
      rw [rel.noneSeen seen largest] at acked
      contradiction
    · rintro ⟨len, _, value, _⟩
      exact ⟨bounded, width_back _ len, value (rel.noneSeen seen)⟩
  · simp only [↓reduceIte]
    have acknowledged := rel.seen seen
    have ordered : r.largest_acked.val < r.next.val := by
      rw [rel.next]
      exact rel.sent _ acknowledged
    constructor
    · rintro ⟨_, len, _, distance⟩
      refine ⟨width _ len, trivial, ?_, fun largest acked top => ?_⟩
      · intro absent
        have absentMax := absent r.largest_acked.val
        rw [acknowledged] at absentMax
        contradiction
      · have same := Nat.le_antisymm (top _ acknowledged) (rel.greatest seen largest acked)
        rwa [same] at distance
    · rintro ⟨len, _, _, distance⟩
      exact ⟨bounded, width_back _ len, ordered, distance _ acknowledged (rel.greatest seen)⟩

private theorem four_octets {r : PacketSpace} {s : Machine} {space : Space}
    (rel : CursorView r s space) (bounded : r.next.val < 2^62) :
    EncodingAllowed (latest r) r.next.val 4 ↔ Encodable s space r.next.val := by
  rw [width_agrees rel bounded]
  constructor
  · intro encoding
    exact encodable_iff.mpr ⟨_, _, encoding⟩
  · intro encodable
    refine ⟨by decide, rfl, encodable.1, fun largest acked greatest => ?_⟩
    have gap := encodable.2 largest acked greatest
    change r.next.val < largest + 2147483648 at gap
    change 2 * (r.next.val - largest) < 4294967296
    omega

/-- The translated sender's width selection succeeds exactly when the
connection specification allows an encoding. A nonzero result chooses
the shortest legal field, with the corresponding low bits. -/
theorem next_width_spec {r : PacketSpace} {s : Machine} {space : Space}
    (rel : CursorView r s space) (ring : QuicShapeProofs.Ring r) :
    packet_number_octets r.acked_any r.largest_acked r.next ⦃ n =>
      (n.val = 0 ↔ ¬ Encodable s space r.next.val) ∧
      (n.val ≠ 0 → NumberEncoding s space r.next.val (8 * n.val)
          (r.next.val % 2^(8*n.val)) ∧
        ∀ shorter, 1 ≤ shorter → shorter < n.val →
          ¬ NumberEncoding s space r.next.val (8 * shorter)
            (r.next.val % 2^(8*shorter))) ⦄ := by
  have bound := ring.2.2.2
  apply WP.spec_mono (QuicShapeProofs.packet_number_octets_spec r.acked_any r.largest_acked r.next bound)
  intro n result
  change (_ ∧ ∀ _, _ → _ → ¬ EncodingAllowed (latest r) _ _) ∨
    (_ ∧ _ ∧ EncodingAllowed (latest r) _ _ ∧ ∀ _, _ → _ → ¬ EncodingAllowed (latest r) _ _)
    at result
  rcases result with ⟨zero, impossible⟩ | ⟨positive, _, allowed, shortest⟩
  · have noEncoding := (four_octets rel bound).not.mp (impossible 4 (by decide) (by decide))
    simp [zero, noEncoding]
  · have encoding := (width_agrees rel bound _).mp allowed
    have possible : Encodable s space r.next.val := encodable_iff.mpr ⟨_, _, encoding⟩
    have nonzero : n.val ≠ 0 := by omega
    exact ⟨by simp [possible, nonzero],
      fun _ => ⟨encoding, fun shorter hlo hhi e =>
        shortest shorter hlo hhi ((width_agrees rel bound _).mpr e)⟩⟩

/-- The spike sends consecutive numbers. Its reservation consumes precisely
the next number and satisfies the connection's at-most-one skip premise. -/
theorem reserve_consecutive {r : PacketSpace} {s : Machine} {space : Space}
    (rel : CursorView r s space) (room : r.next.val + 1 < 2^62) :
    Reserve (s.next space) r.next.val (r.next.val + 1) ∧ r.next.val ≤ s.next space + 1 := by
  rw [← rel.next]
  exact ⟨.next (Nat.le_refl _) room id, Nat.le_succ _⟩

/-- Once the ordinary send checks pass, an unencodable next number refuses
the translated public STREAM send before any state or packet bytes change. -/
theorem fresh_send_refuses_unencodable {A : Type} (crypto : Aead A) (conn : Connection A)
    (packet data : Slice U8) (row : Usize) (fin : Bool) (now : fictionet_core.Time)
    {s : Machine} (rel : CursorView conn.application s .application)
    (ring : QuicShapeProofs.Ring conn.application)
    (admitted : conn.send_check crypto row = ok none)
    (outside : ¬ Encodable s .application conn.application.next.val) :
    Connection.send_stream crypto conn packet row data fin now =
      ok (.Err .Unencodable, conn, packet) := by
  obtain ⟨n, used, width⟩ := TableProofs.ok_of_spec (next_width_spec rel ring)
  have zero : n = 0#usize := UScalar.eq_of_val_eq (width.1.mpr outside)
  have planned : Connection.short_packet crypto conn row packet.len = ok (.Err .Unencodable) := by
    simp [Connection.short_packet, admitted, used, zero]
  simp [Connection.send_stream, planned]

/-- An unencodable send has no reference step while the number space has
room and the connection has usable keys. The two silent close transitions
have their own exhaustion premises. -/
theorem unencodable_disables_send {s : Machine} {space : Space} {number bytes : Nat}
    {header : Header} {frames : List Frame} (outside : ¬ Encodable s space number)
    (room : s.next space + 1 < 2^62) (usable : ¬ Unusable s) :
    ¬ ∃ out t, Step s (.send space number bytes header frames) out t := by
  rintro ⟨out, t, step⟩
  cases step with
  | send _ _ _ _ _ _ _ _ _ _ _ _ _ headerOk =>
      exact outside (encodable_iff.mpr ⟨_, _, headerOk.2.2.2.2⟩)
  | exhaust _ spent => omega
  | keysExhausted _ spent => exact usable spent

#print axioms next_width_spec
#print axioms reserve_consecutive
#print axioms fresh_send_refuses_unencodable
#print axioms unencodable_disables_send

private theorem four_at_boundary (any : Bool) (largest number : U64)
    (inside : number.val < 2^62)
    (fits : EncodingAllowed (if any then some largest.val else none) number.val 4)
    (short : ∀ n, 1 ≤ n → n < 4 →
      ¬ EncodingAllowed (if any then some largest.val else none) number.val n) :
    packet_number_octets any largest number = ok 4#usize := by
  obtain ⟨n, ran, choice⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.packet_number_octets_spec any largest number inside)
  have value : n.val = 4 := by
    rcases choice with ⟨_, impossible⟩ | ⟨lo, hi, allowed, _⟩
    · exact False.elim (impossible 4 (by decide) (by decide) fits)
    · by_contra tooShort
      exact short _ lo (by omega) allowed
  rw [ran, UScalar.eq_of_val_eq (show n.val = (4#usize : Usize).val from value)]

private theorem refuses_width (any : Bool) (largest number : U64) (inside : number.val < 2^62)
    (outside : ∀ n, 1 ≤ n → n ≤ 4 →
      ¬ EncodingAllowed (if any then some largest.val else none) number.val n) :
    packet_number_octets any largest number = ok 0#usize := by
  obtain ⟨n, ran, choice⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.packet_number_octets_spec any largest number inside)
  have value : n.val = 0 := by
    rcases choice with ⟨zero, _⟩ | ⟨lo, hi, allowed, _⟩
    · exact zero
    · exact False.elim (outside _ lo hi allowed)
  rw [ran, UScalar.eq_of_val_eq (show n.val = (0#usize : Usize).val from value)]

/-- The translated selector takes the last legal four-octet width and
refuses the first unencodable number, both with and without a peer ACK. -/
theorem width_boundary_run :
    packet_number_octets false 0#u64 4294967295#u64 = ok 4#usize ∧
    packet_number_octets false 0#u64 4294967296#u64 = ok 0#usize ∧
    packet_number_octets true 1#u64 2147483648#u64 = ok 4#usize ∧
    packet_number_octets true 1#u64 2147483649#u64 = ok 0#usize := by
  refine ⟨four_at_boundary _ _ _ (by decide) (by decide) ?_,
    refuses_width _ _ _ (by decide) ?_, four_at_boundary _ _ _ (by decide) (by decide) ?_,
    refuses_width _ _ _ (by decide) ?_⟩
  all_goals
    intro n lo hi
    have widths : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases widths with rfl | rfl | rfl | rfl <;> first | omega | decide

#print axioms width_boundary_run

end QuicPacketNumber

namespace QuicPacketSize

theorem stream_frame_bytes (id offset : Nat) (data : List UInt8) (fin : Bool) :
    frameBytes id offset data.length = FrameBytes (.stream id offset data fin) := rfl

/-- A short header and a STREAM frame with the required PADDING give the
packet charge and sample room of the connection spec. -/
theorem short_stream_packet_size (destinationId : List UInt8) (numberBytes id offset : Nat)
    (data : List UInt8) (fin : Bool) :
    let frame := Frame.stream id offset data fin
    let bytes := frameBytes id offset data.length
    let payload := max bytes (4 - numberBytes)
    let frames := [frame] ++ List.replicate (4 - (numberBytes + bytes)) .padding
    1 + destinationId.length + numberBytes + payload + 16 =
      PacketBytes .application destinationId [] [] numberBytes (FramesBytes frames) ∧
      SampleRoom numberBytes (FramesBytes frames) := by
  dsimp only
  rw [frames_bytes_append, frames_bytes_padding]
  have one : FramesBytes [Frame.stream id offset data fin] = frameBytes id offset data.length := by
    simp only [FramesBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      stream_frame_bytes id offset data fin]
  rw [one]
  dsimp only [PacketBytes, SampleRoom, TagBytes]
  omega

#print axioms short_stream_packet_size

/-- The engine spec's `oneAck` (`Step.send`, `Coalescable`; engine choice
under RFC 9000 sections 13.2.3 and 19.3): the frames of a short STREAM
packet, one STREAM frame and its PADDING, hold no ACK frame. -/
theorem short_stream_no_ack (id offset : Nat) (data : List UInt8) (fin : Bool) (pad : Nat) :
    (([Frame.stream id offset data fin] ++ List.replicate pad Frame.padding).filter
      Frame.isAck).length = 0 := by
  induction pad with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc, List.filter_append, List.length_append, ih]
      rfl

#print axioms short_stream_no_ack

end QuicPacketSize
