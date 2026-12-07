import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.RetransmissionAllowed

/-! # `Conn::retransmission_allowed`: the R1/R2 gate with the first SYN,ACK exempt

`plan_row` (lib.rs) asks `retransmission_allowed` before it builds a segment that starts below
SND.MAX with text, SYN or FIN. The first SYN,ACK after a crossing SYN taken in SYN-SENT
(`send_cold.first_syn_ack = Owed`) goes whatever R2 says (RFC 9293 section 3.10.7.3: R2 counts
transmissions of the same segment, section 3.8.3 (c)); any other resend is
`check_retrans_r1_r2`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerRetransAllowed

/-- The plan is the SYN,ACK owed for a crossing SYN: `first_syn_ack = Owed` and the plan
carries SYN. -/
def FirstSynAckExempt {B E : Type} (row : conn.Conn B E) (flags : U8) : Prop :=
  row.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed ∧
    (flags &&& arrive.SYN) ≠ 0#u8

instance : DecidableEq conn.FirstSynAck := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

instance {B E : Type} (row : conn.Conn B E) (flags : U8) :
    Decidable (FirstSynAckExempt row flags) := by
  unfold FirstSynAckExempt; infer_instance

theorem first_syn_ack_owed_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    arrive.Conn.first_syn_ack_owed bR bM eR eM row =
      ok (decide (row.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed)) := by
  unfold arrive.Conn.first_syn_ack_owed
  cases row.incarnation.send_cold.first_syn_ack <;> rfl

/-- The exempt plan carries SYN. -/
theorem syn_testBit_of_exempt {B E : Type} {row : conn.Conn B E} {flags : U8}
    (h : FirstSynAckExempt row flags) : flags.val.testBit 1 = true := by
  cases hb : flags.val.testBit 1 with
  | true => rfl
  | false =>
    exfalso
    apply h.2
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    have h2 : (arrive.SYN : U8).val = 2 ^ 1 := arrive.SYN_val
    rw [h2, Nat.and_two_pow, hb]
    simp

/-- A plan with SYN on a row that owes the first SYN,ACK is exempt. -/
theorem exempt_of_testBit {B E : Type} {row : conn.Conn B E} {flags : U8}
    (owed : row.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed)
    (h : flags.val.testBit 1 = true) : FirstSynAckExempt row flags := by
  refine ⟨owed, fun e => ?_⟩
  have hv := congrArg UScalar.val e
  rw [UScalar.val_and] at hv
  have h2 : (arrive.SYN : U8).val = 2 ^ 1 := arrive.SYN_val
  rw [h2, Nat.and_two_pow, h] at hv
  simp at hv

/-- The gate is `check_retrans_r1_r2` unless the plan is the exempt first SYN,ACK. -/
theorem retransmission_allowed_ite {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (flags : U8) (now : U64) :
    arrive.Conn.retransmission_allowed bR bM eR eM row flags now =
      if FirstSynAckExempt row flags then ok (true, row)
      else arrive.Conn.check_retrans_r1_r2 bR bM eR eM row now := by
  rw [TcpEffect.retransmission_allowed_eq_of_owed bR bM eR eM row flags now
    (first_syn_ack_owed_eq bR bM eR eM row)]
  unfold FirstSynAckExempt
  by_cases h1 : row.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed <;>
    by_cases h2 : (flags &&& arrive.SYN) = 0#u8 <;> simp [h1, h2]

/-- `check_retrans_r1_r2_spec` for the gate `plan_row` asks: a denied resend is blocked by R2 and
leaves the row with no resend owed; an allowed one leaves the row as it was and, unless it is the
exempt first SYN,ACK, is not blocked. -/
theorem retransmission_allowed_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (flags : U8) (now : U64) :
    let syn : Bool := decide (row.incarnation.send.una = row.incarnation.send.iss)
    let zwp : Bool := !syn && (row.incarnation.send.window == 0#u64)
    let zwpAnswered : Prop :=
      row.incarnation.send.una ≠ row.incarnation.send.iss ∧ row.incarnation.send.window = 0#u64 ∧
        row.incarnation.probe_answered = conn.Answered.Yes
    let since : U64 :=
      if zwp then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since
    let r2 : U64 := if syn then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms
    let blocked := ¬ zwpAnswered ∧ ¬ (zwp = true ∧ since = seq.FAR) ∧
      r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
      conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val
    ∃ allow row',
      arrive.Conn.retransmission_allowed bR bM eR eM row flags now = ok (allow, row') ∧
      (allow = false → blocked ∧ row' = { row with incarnation.resend := conn.Resend.No }) ∧
      (allow = true → row' = row ∧ (¬ FirstSynAckExempt row flags → ¬ blocked)) := by
  rw [retransmission_allowed_ite]
  by_cases hx : FirstSynAckExempt row flags
  · exact ⟨true, row, by simp [hx], fun h => Bool.noConfusion h, fun _ => ⟨rfl, fun h => absurd hx h⟩⟩
  · obtain ⟨allow, row', hcr, hden, hal⟩ :=
      TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec bR bM eR eM row now
    refine ⟨allow, row', by simp [hx, hcr], hden, fun h => ?_⟩
    obtain ⟨hr, hnb⟩ := hal h
    exact ⟨hr, fun _ => hnb⟩

/-- The exempt first SYN,ACK always goes. -/
theorem retransmission_allowed_exempt {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (flags : U8) (now : U64) (hx : FirstSynAckExempt row flags) :
    arrive.Conn.retransmission_allowed bR bM eR eM row flags now = ok (true, row) := by
  rw [retransmission_allowed_ite]
  simp [hx]

end TcpLayerRetransAllowed
