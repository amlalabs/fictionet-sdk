import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # The crossing SYN,ACK of the log meets the native marking tests (`TcpLayerTopHandshakeSynRecvAwaitedAgree`)

`crossingSynAckTests` (`rfc/tcp`, RFC 9293 section 3.10.7.4, RFC 7323
section 3.2) compares a SYN,ACK with the log's first processed initial SYN of
the peer (its SEG.SEQ) and with our first initial SYN (SEG.ACK past its
sequence number and at most its SEG.LEN beyond it).
`crossing_syn_ack_arrived` (`crates/layers/tcp/src/arrive.rs`) compares it with the
row's IRS and with ISS < SEG.ACK <= SND.MAX.

`native_tests_of_crossingSynAck`: the two agree once the log's two SYNs are
the row's:

* `PeerSynIrs`: the peer's first processed initial SYN carries IRS;
* `OurSynIss`: our first initial SYN carries ISS, and the SYNs with that
  sequence number span at most SND.MAX - ISS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvAwaitedAgree

variable {Bf Rn : Type}

/-- The peer's first processed initial SYN carries the row's IRS. -/
def PeerSynIrs (row : conn.Conn Bf Rn) (p : List Event) : Prop :=
  ∀ theirs : Rx, (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = some theirs →
    theirs.seg.header.seq = UInt32.ofNat row.recv.irs.val

/-- Our first initial SYN carries the row's ISS, and the SYNs with that
sequence number span at most SND.MAX - ISS. -/
def OurSynIss (row : conn.Conn Bf Rn) (p : List Event) : Prop :=
  ∀ ours : Tx, (txs p).find? (·.seg.isInitialSyn) = some ours →
    ours.seg.header.seq = UInt32.ofNat row.send.iss.val ∧
    ((txs p).filter (fun t => t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq)).foldl
      (fun n t => max n t.seg.segLen) 0 ≤ row.send.max.val - row.send.iss.val

/-- A crossing SYN,ACK of the log `p` meets the native marking tests of
`crossing_syn_ack_arrived`: SEG.SEQ is the wire IRS, and SEG.ACK lifted from
ISS lies in (ISS, SND.MAX]. -/
theorem native_tests_of_crossingSynAck (row : conn.Conn Bf Rn) (p : List Event)
    (sg : arrive.Seg) (x : Rx) (hseg : SegRel sg x.seg) (hcs : crossingSynAck p x = true)
    (le : row.send.iss.val ≤ row.send.max.val) (lim : row.send.max.val < seq.LIMIT.val)
    (span : row.send.max.val - row.send.iss.val < 2147483648)
    (peer : PeerSynIrs row p) (ours : OurSynIss row p) :
    seq.wire row.recv.irs = ok sg.seq ∧
      ∃ ack, seq.lift_seq row.send.iss sg.ack = ok ack ∧ row.send.iss < ack ∧ ack ≤ row.send.max := by
  have ht := crossingSynAckTests_of hcs
  unfold crossingSynAckTests at ht
  cases ho : (txs p).find? (·.seg.isInitialSyn) with
  | none => simp [ho] at ht
  | some o =>
    cases hth : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
    | none => simp [ho, hth] at ht
    | some th =>
      simp only [ho, hth, Bool.and_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hseq⟩, hlt⟩, hle⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := ht
      obtain ⟨hiss, hlen⟩ := ours o ho
      have hirs := peer th hth
      have hS : sg.seq.val < 4294967296 := by scalar_tac
      have hA : sg.ack.val < 4294967296 := by scalar_tac
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      constructor
      · obtain ⟨w, hw, hwv⟩ := TcpLayerArrive.wire_val row.recv.irs
        have e : UInt32.ofNat sg.seq.val = UInt32.ofNat row.recv.irs.val := by
          rw [← hseg.seq, ← hirs]
          exact beq_iff_eq.mp hseq
        rw [TcpLayerArrive.ofNat32_eq] at e
        have hweq : w = sg.seq := UScalar.eq_of_val_eq (by omega)
        rw [hw, hweq]
      · have h62 : (2 : Nat) ^ 62 = 4611686018427387904 := by rfl
        obtain ⟨ack, hlift, hackv⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.lift_seq_spec row.send.iss sg.ack (by rw [h62]; omega))
        rw [hseg.ack, hiss] at hlt hle
        rw [hiss] at hlen
        rw [TcpLayerArrive.lt32_nat] at hlt
        rw [TcpLayerArrive.le32_nat, UInt32.toNat_add] at hle
        simp only [TcpLayerArrive.ofNat32, decide_eq_true_eq, Nat.reducePow] at hlt hle
        unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hackv
        refine ⟨ack, hlift, ?_, ?_⟩
        · rw [TcpLayerArrive.uscalar_lt_iff]
          split at hackv <;> omega
        · rw [TcpLayerArrive.uscalar_le_iff]
          split at hackv <;> omega

end TcpLayerTopHandshakeSynRecvAwaitedAgree

#print axioms TcpLayerTopHandshakeSynRecvAwaitedAgree.native_tests_of_crossingSynAck
