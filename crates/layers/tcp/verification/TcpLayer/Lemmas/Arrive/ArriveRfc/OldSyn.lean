import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.ArriveOpenSyn
import TcpLayer.Effect.Arrive.SynAckEcn
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame

/-! # What `arrive_rfc` reads of a segment with SYN

* `syn_without_ack_flags`: the flag test of the retried opening SYN, from its two bits;
* `text_start`: where the text of a segment that may have SYN starts;
* `challenge_run`: the challenge ACK on a SYN that is not trimmed;
* `go_tail_text`: the row `arrive_text` starts from once the ACK is taken. An old SYN,ACK may turn
  ECN off on it; what the text reads is as the ACK left it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerArrive.ArriveRfcInternal

/-- SYN without ACK, as the row masks the flags for its opening SYN again. -/
theorem syn_without_ack_flags {flags : U8}
    (syn : (TcpProtoSpec.Flags.ofNat flags.val).syn = true)
    (noAck : (TcpProtoSpec.Flags.ofNat flags.val).ack = false) :
    flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN := by
  have octet : ∀ n < 256, n.testBit 1 = true → n.testBit 4 = false → n &&& 18 = 2 := by
    decide +kernel
  have small : flags.val < 256 := by have := flags.hBounds; simpa using this
  apply UScalar.eq_of_val_eq
  have masked := octet flags.val small syn noAck
  simpa [UScalar.val_and, UScalar.val_or, arrive.SYN_eq, arrive.ACK_eq] using masked

/-- The text of a segment at or before RCV.NXT starts there or before, one past its SYN; `rfc/tcp`
counts the octets before RCV.NXT from the same position. -/
theorem text_start {next : U64} {sg : arrive.Seg} {s : TcpProtoSpec.Segment}
    (large : 4294967296 ≤ next.val) (seqNat : s.header.seq.toNat = sg.seq.val)
    (upTo : TcpProtoSpec.le32 s.header.seq (UInt32.ofNat next.val) = true)
    (below : s.header.flags.syn = true →
      TcpProtoSpec.lt32 s.header.seq (UInt32.ofNat next.val) = true) :
    TcpLayerAcceptable.lifted next.val sg.seq.val + (if s.header.flags.syn then 1 else 0) ≤ next.val ∧
      (UInt32.ofNat next.val - s.firstDataSeq).toNat = next.val -
        (TcpLayerAcceptable.lifted next.val sg.seq.val + (if s.header.flags.syn then 1 else 0)) := by
  have small : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  rw [le32_nat, seqNat, ofNat32, decide_eq_true_eq] at upTo
  obtain ⟨atMost, distance⟩ := inorder_lift next.val sg.seq.val large small upTo
  cases syn : s.header.flags.syn with
  | false =>
    -- Stated for every `n`: the kernel would compute with the sequence number itself.
    have same : ∀ n : Nat, n + (if false = true then 1 else 0) = n := fun n => by simp
    rw [same]
    simp only [TcpProtoSpec.Segment.firstDataSeq, syn, Bool.false_eq_true, ↓reduceIte,
      UInt32.toNat_sub, ofNat32, seqNat]
    exact ⟨atMost, distance.symm⟩
  | true =>
    have before := below syn
    rw [lt32_nat, seqNat, ofNat32, decide_eq_true_eq] at before
    have more : ∀ n : Nat, n + (if true = true then 1 else 0) = n + 1 := fun n => by simp
    rw [more]
    simp only [TcpProtoSpec.Segment.firstDataSeq, syn, ↓reduceIte, UInt32.toNat_sub,
      UInt32.toNat_add, ofNat32, seqNat, show (1 : UInt32).toNat = 1 from rfl]
    revert atMost distance before
    generalize TcpLayerAcceptable.lifted next.val sg.seq.val = base
    intro atMost distance before
    omega

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A challenge ACK on a SYN: the ACK owed, and for a SYN,ACK the crossing one noted. -/
theorem challenge_run {row row' : conn.Conn B E} {sg : arrive.Seg}
    (run : TcpLayerArriveOpenSyn.Challenge iR iM eR eM row sg row') :
    ∃ owed, conn.Conn.owe_challenge_ack iR iM eR eM row = ok owed ∧
      (if owed.incarnation.ack_owed then
         (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
            (do let crossed ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM owed sg
                ok { crossed with owes := true })
          else ok { owed with owes := true })
       else ok owed) = ok row' := by
  cases run with
  | withheld owe notOwed => exact ⟨_, owe, by simp [notOwed]⟩
  | bare owe owed noAck =>
    rw [has_ack] at noAck
    exact ⟨_, owe, by simp [owed, Library.ok_inj noAck]⟩
  | acked owe owed ack crossing =>
    rw [has_ack] at ack
    exact ⟨_, owe, by simp [owed, Library.ok_inj ack, crossing]⟩

/-- After the ACK, the text is taken from a row with `row1`'s receive side and state, and the
last steps leave the receive side and the state of the text. -/
theorem go_tail_text {row1 row' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {ce acc : Bool}
    {length : U64} (tail : TcpEffect.GoTail iR iM eR eM row1 sg bytes ce acc length row') :
    ∃ entered taken, arrive.Conn.arrive_text iR iM eR eM entered sg bytes = ok taken ∧
      row'.incarnation.recv = taken.incarnation.recv ∧ row'.incarnation.state = taken.incarnation.state ∧
      entered.incarnation.recv = row1.incarnation.recv ∧
      entered.incarnation.state = row1.incarnation.state ∧
      entered.recv_buffer = row1.recv_buffer ∧ entered.early = row1.early ∧
      entered.incarnation.recv_cold.early_fin = row1.incarnation.recv_cold.early_fin := by
  match tail with
  | .run (row2 := row2) (row3 := row3) (row4 := row4) (entered := entered) (row5 := row5)
      (syn := syn) (heard := heard) (stamp := stamp) (mark := mark) (synAck := synAck) (text := text)
      (owes := owes) .. =>
  have after : row'.incarnation.recv = row5.incarnation.recv ∧ row'.incarnation.state = row5.incarnation.state := by
    obtain ⟨_, _, answered⟩ := TcpEffect.answerOutside_frame acc length row5
    rw [answered] at owes
    match owes with
    | .closed .. => exact ⟨rfl, rfl⟩
    | .live .. => split <;> exact ⟨rfl, rfl⟩
  refine ⟨entered, row5, text, after.1, after.2, ?_⟩
  obtain ⟨recv2, state2, -, -, ring2, early2⟩ := heard_frame iR iM eR eM _ _ _ heard
  have fin2 := heard_ef iR iM eR eM _ _ _ heard
  have third : row3.incarnation.recv = row2.incarnation.recv ∧
      row3.incarnation.state = row2.incarnation.state ∧ row3.recv_buffer = row2.recv_buffer ∧
      row3.early = row2.early ∧
      row3.incarnation.recv_cold.early_fin = row2.incarnation.recv_cold.early_fin := by
    match stamp with
    | .noted (note := note) .. =>
      cases (TcpEffect.note_timestamp_effect iR iM eR eM _ _ _).mp note <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | .kept .. => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have fourth : row4.incarnation.recv = row3.incarnation.recv ∧
      row4.incarnation.state = row3.incarnation.state ∧ row4.recv_buffer = row3.recv_buffer ∧
      row4.early = row3.early ∧
      row4.incarnation.recv_cold.early_fin = row3.incarnation.recv_cold.early_fin := by
    match mark with
    | .marked (refresh := refresh) .. =>
      obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM _ _ refresh
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | .unmarked .. => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have last : entered.incarnation.recv = row4.incarnation.recv ∧
      entered.incarnation.state = row4.incarnation.state ∧ entered.recv_buffer = row4.recv_buffer ∧
      entered.early = row4.early ∧
      entered.incarnation.recv_cold.early_fin = row4.incarnation.recv_cold.early_fin := by
    cases syn with
    | true =>
      obtain ⟨_, settle, refresh⟩ := synAck
      obtain ⟨_, _, _, _, rfl⟩ := (TcpEffect.syn_ack_ecn_effect iR iM eR eM _ _ _).mp settle
      obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM _ _ refresh
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      obtain rfl : entered = row4 := synAck
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨last.1.trans (fourth.1.trans (third.1.trans recv2)),
    last.2.1.trans (fourth.2.1.trans (third.2.1.trans state2)),
    last.2.2.1.trans (fourth.2.2.1.trans (third.2.2.1.trans ring2)),
    last.2.2.2.1.trans (fourth.2.2.2.1.trans (third.2.2.2.1.trans early2)),
    last.2.2.2.2.trans (fourth.2.2.2.2.trans (third.2.2.2.2.trans fin2))⟩

end TcpLayerArrive.ArriveRfcInternal
