import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Arm
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Lemmas.Arrive.PawsRejectsFieldsTotal
import TcpLayer.Effect.Arrive.PawsRejectsFields
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.TextTaken
import TcpLayer.Effect.Arrive.TextTakenDelayed
import Library
import TcpLayer.Effect.Arrive.PawsRejects
import TcpLayer.Effect.Seq.Arm
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.SetAck

/-! # Native timestamp checks and ACK scheduling on receive -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopHandshakeConnSpecs
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvSpecs

/-! ## Local helpers -/

private theorem sat_add_u64_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

private theorem sat_add_u8_val (a b : U8) :
    (core.num.U8.saturating_add a b).val = min (a.val + b.val) U8.max := by
  unfold core.num.U8.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U8 = U8.max := by scalar_tac
  rw [hmax]
  change min U8.max (a.val + b.val) % 2 ^ UScalarTy.U8.numBits = min (a.val + b.val) U8.max
  have hlt : min U8.max (a.val + b.val) < 2 ^ UScalarTy.U8.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

private theorem sub0_spec (a b : U64) :
    ∃ r : U64, seq.sub0 a b = ok r ∧ r.val = a.val - b.val := by
  simp only [TcpEffect.sub0_eq]
  exact ⟨core.num.U64.saturating_sub a b, rfl, TcpLayerScoreboard.sat_val a b⟩

theorem paws_rejects_fields_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (stamps : Option (U32 × U32)) :
    ∃ b : Bool,
      arrive.Conn.paws_rejects_fields bR bM eR eM c flags stamps = ok b ∧
      (b = true ↔
        (flags &&& arrive.RST) = 0#u8 ∧
        c.incarnation.agreed.stamps = .On ∧
        ∃ v e, stamps = some (v, e) ∧
          seq.lt32 v c.incarnation.ts_recent = ok true ∧
          c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs) := by
  obtain ⟨b, run⟩ := TcpLayerPaws.paws_rejects_fields_run c flags stamps
  refine ⟨b, (TcpEffect.paws_rejects_fields_effect bR bM eR eM c flags stamps b).mpr run, ?_⟩
  have hts_eq : TcpProtoSpec.tsIdleLimitMs = 2073600000 := rfl
  match run with
  | .reset (readRst := readRst) .. =>
    rw [TcpLayerHas.has_eq] at readRst
    have hne : (flags &&& arrive.RST) ≠ 0#u8 := bne_iff_ne.mp (Library.ok_inj readRst)
    exact ⟨(fun h => by cases h), (fun ⟨h0, _⟩ => absurd h0 hne)⟩
  | .off (agreed := agreed) .. =>
    exact ⟨(fun h => by cases h), (fun ⟨_, hs, _⟩ => by rw [agreed] at hs; cases hs)⟩
  | .noStamp (absent := absent) .. =>
    exact ⟨(fun h => by cases h), (fun ⟨_, _, v, e, hs, _⟩ => by rw [absent] at hs; cases hs)⟩
  | .notOlder (stamp := stamp) (lt32 := lt32) .. =>
    refine ⟨(fun h => by cases h), ?_⟩
    rintro ⟨_, _, v', e', hpeq, hlt', _⟩
    rw [stamp] at hpeq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
    rw [lt32] at hlt'; cases Library.ok_inj hlt'
  | .older (value := v) (echo := e) (elapsed := el) (bound := lim) (readRst := readRst)
      (agreed := agreed) (stamp := stamp) (lt32 := lt32) (sub0 := sub0) (limit := limit) .. =>
    rw [TcpLayerHas.has_eq] at readRst
    have hr0 : (flags &&& arrive.RST) = 0#u8 := by
      have := Library.ok_inj readRst; simpa using this
    obtain ⟨el', hel, helv⟩ := sub0_spec c.now c.incarnation.recv_cold.ts_recent_at
    rw [sub0] at hel; obtain rfl := Library.ok_inj hel
    have hlim := arrive.TS_IDLE_LIMIT_MS_val lim limit
    constructor
    · intro hle
      have hle_v : el.val ≤ lim.val := of_decide_eq_true hle
      exact ⟨hr0, agreed, v, e, stamp, lt32, by rw [hts_eq, ← helv, ← hlim]; exact hle_v⟩
    · rintro ⟨_, _, v', e', hpeq, _, hle_v⟩
      exact decide_eq_true (by change el.val ≤ lim.val; rw [helv, hlim, ← hts_eq]; exact hle_v)

theorem paws_rejects_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) :
    ∃ b : Bool,
      arrive.Conn.paws_rejects bR bM eR eM c seg = ok b ∧
      (b = true ↔
        (seg.flags &&& arrive.RST) = 0#u8 ∧
        c.incarnation.agreed.stamps = .On ∧
        ∃ v e, seg.stamps = some (v, e) ∧
          seq.lt32 v c.incarnation.ts_recent = ok true ∧
          c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs) := by
  rw [TcpEffect.paws_rejects_eq]
  exact paws_rejects_fields_spec bR bM eR eM c seg.flags seg.stamps

theorem seq_arm_spec (base delay : U64) :
    ∃ r : U64, seq.arm base delay = ok r ∧
      r ≠ seq.FAR ∧
      r.val = min (base.val + delay.val) (seq.FAR.val - 1) :=
  TcpEffect.arm_exists base delay

theorem set_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∃ w : U64,
      conn.Conn.set_ack bR bM eR eM c at_ =
        ok { c with incarnation.timers := { c.incarnation.timers with ack := at_, wake := w } } ∧
      w.val = min c.incarnation.timers.retransmit.val (min c.incarnation.timers.persist.val
        (min c.incarnation.timers.time_wait.val (min at_.val c.incarnation.timers.idle.val))) := by
  rewrite [conn.Conn.set_ack_eq]
  obtain ⟨w, hw, hw_v⟩ := TcpEffect.settle_exists { c.incarnation.timers with ack := at_ }
  rw [hw, bind_ok]
  exact ⟨w, rfl, by have h := hw_v; dsimp only at h; omega⟩

theorem text_taken_delayed_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ (ao : Bool) (ackT w : U64),
      arrive.Conn.text_taken_delayed bR bM eR eM c =
        ok { c with incarnation.ack_owed := ao, incarnation.timers := { c.incarnation.timers with ack := ackT, wake := w } } ∧
      (c.incarnation.ack_owed = true → ao = true) ∧
      (ao = true ∨ ackT ≠ seq.FAR) ∧
      (c.incarnation.timers.wake.val = min c.incarnation.timers.retransmit.val (min c.incarnation.timers.persist.val
          (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.ack.val c.incarnation.timers.idle.val))) →
        w.val = min c.incarnation.timers.retransmit.val (min c.incarnation.timers.persist.val
          (min c.incarnation.timers.time_wait.val (min ackT.val c.incarnation.timers.idle.val)))) ∧
      (ackT ≠ c.incarnation.timers.ack → c.incarnation.timers.ack = seq.FAR ∧ ackT ≠ seq.FAR ∧
        ackT.val = min (c.now.val + c.settings.ack_delay_ms.val) (seq.FAR.val - 1)) := by
  have hfar := seq.FAR_val_max
  by_cases hnow : seq.FAR.val - 1 ≤ c.now.val
  · exact ⟨true, c.incarnation.timers.ack, c.incarnation.timers.wake,
      (TcpEffect.text_taken_delayed_effect bR bM eR eM c _).mpr (.near_far hnow),
      fun _ => rfl, Or.inl rfl, id, fun h => absurd rfl h⟩
  · have hbelow : c.now.val < seq.FAR.val - 1 := Nat.lt_of_not_le hnow
    by_cases hack : c.incarnation.timers.ack = seq.FAR
    · obtain ⟨at_, hat_, hat_ne, hat_v⟩ := seq_arm_spec c.now c.settings.ack_delay_ms
      obtain ⟨w, hw, hw_v⟩ := set_ack_spec bR bM eR eM c at_
      exact ⟨c.incarnation.ack_owed, at_, w,
        (TcpEffect.text_taken_delayed_effect bR bM eR eM c _).mpr (.arm hbelow hack hat_ hw),
        id, Or.inr hat_ne, fun _ => hw_v, fun _ => ⟨hack, hat_ne, hat_v⟩⟩
    · exact ⟨c.incarnation.ack_owed, c.incarnation.timers.ack, c.incarnation.timers.wake,
        (TcpEffect.text_taken_delayed_effect bR bM eR eM c _).mpr (.already_armed hbelow hack),
        id, Or.inr hack, id, fun h => absurd rfl h⟩

theorem text_taken_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ (ao : Bool) (unack : U8) (ackT w : U64),
      arrive.Conn.text_taken bR bM eR eM c =
        ok { c with
          incarnation.ack_owed := ao,
          incarnation.timers := { c.incarnation.timers with ack := ackT, wake := w },
          incarnation.recv := { c.incarnation.recv with unacknowledged := unack } } ∧
      unack.val = min (c.incarnation.recv.unacknowledged.val + 1) U8.max ∧
      (c.incarnation.ack_owed = true → ao = true) ∧
      (ao = true ∨ ackT ≠ seq.FAR) ∧
      (c.incarnation.timers.wake.val = min c.incarnation.timers.retransmit.val (min c.incarnation.timers.persist.val
          (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.ack.val c.incarnation.timers.idle.val))) →
        w.val = min c.incarnation.timers.retransmit.val (min c.incarnation.timers.persist.val
          (min c.incarnation.timers.time_wait.val (min ackT.val c.incarnation.timers.idle.val)))) ∧
      (ackT ≠ c.incarnation.timers.ack → c.incarnation.timers.ack = seq.FAR ∧ ackT ≠ seq.FAR ∧
        ackT.val = min (c.now.val + c.settings.ack_delay_ms.val) (seq.FAR.val - 1)) := by
  let i := TcpEffect.textTakenUnacked c
  have hi_v : i.val = min (c.incarnation.recv.unacknowledged.val + 1) U8.max :=
    sat_add_u8_val c.incarnation.recv.unacknowledged 1#u8
  have hfar := seq.FAR_val_max
  by_cases himm : c.settings.ack_delay_ms = 0#u64 ∨ 2 ≤ i.val ∨ seq.FAR.val - 1 ≤ c.now.val
  · exact ⟨true, i, c.incarnation.timers.ack, c.incarnation.timers.wake,
      TcpEffect.text_taken_immediate_eq bR bM eR eM himm, hi_v, fun _ => rfl, Or.inl rfl, id,
      fun h => absurd rfl h⟩
  · push Not at himm
    obtain ⟨hdelay, hfirst, hbelow⟩ := himm
    by_cases hack : c.incarnation.timers.ack = seq.FAR
    · refine ⟨c.incarnation.ack_owed, i, TcpEffect.textTakenArm c.now c.settings.ack_delay_ms,
        TcpEffect.wakeOf { c.incarnation.timers with ack := TcpEffect.textTakenArm c.now c.settings.ack_delay_ms },
        TcpEffect.text_taken_arm_eq bR bM eR eM hdelay hfirst hbelow hack, hi_v, id,
        Or.inr (TcpEffect.armAt_ne_far _ _), fun _ => ?_, fun _ => ⟨hack,
          TcpEffect.armAt_ne_far _ _, TcpEffect.armAt_val _ _⟩⟩
      simp only [TcpEffect.wakeOf, TcpEffect.lesser_val, Nat.min_assoc]
    · exact ⟨c.incarnation.ack_owed, i, c.incarnation.timers.ack, c.incarnation.timers.wake,
        TcpEffect.text_taken_keep_timer_eq bR bM eR eM hdelay hfirst hbelow hack, hi_v, id,
        Or.inr hack, id, fun h => absurd rfl h⟩

end TcpLayerTopHandshakeSynRecvSpecs
