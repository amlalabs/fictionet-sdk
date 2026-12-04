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

private theorem far_val : seq.FAR.val = U64.max := by
  simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]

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
  unfold seq.sub0
  exact ⟨core.num.U64.saturating_sub a b, rfl, TcpLayerScoreboard.sat_val a b⟩

private theorem has_spec (flags bit : U8) :
    ∃ b : Bool, arrive.has flags bit = ok b ∧
      (b = true ↔ (flags &&& bit) ≠ 0#u8) ∧
      (b = false ↔ (flags &&& bit) = 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  refine ⟨(flags &&& bit) != 0#u8, rfl, ?_, ?_⟩
  · simp [bne_iff_ne]
  · simp [bne_eq_false_iff_eq]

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
  unfold arrive.Conn.paws_rejects_fields
  obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_spec flags arrive.RST
  rw [hbr, bind_ok]
  cases br with
  | true =>
    simp only [↓reduceIte]
    exact ⟨false, rfl, ⟨(fun h => by cases h), (fun ⟨h0, _⟩ => absurd h0 (hbr_t.mp rfl))⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hr0 : (flags &&& arrive.RST) = 0#u8 := hbr_f.mp rfl
    cases hst : c.incarnation.agreed.stamps with
    | Off =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact ⟨false, rfl, ⟨(fun h => by cases h), (fun ⟨_, hs, _⟩ => by cases hs)⟩⟩
    | On =>
      simp only [bind_ok, ↓reduceIte]
      cases stamps with
      | none =>
        exact ⟨false, rfl, ⟨(fun h => by cases h), (fun ⟨_, _, v, e, hs, _⟩ => by cases hs)⟩⟩
      | some p =>
        rcases p with ⟨v, e⟩
        obtain ⟨blt, hblt⟩ : ∃ blt : Bool, seq.lt32 v c.incarnation.ts_recent = ok blt := by
          unfold seq.lt32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
        change ∃ b : Bool,
          (do
            let b2 ← seq.lt32 v c.incarnation.ts_recent
            if b2 = true then do
              let i ← seq.sub0 c.now c.incarnation.recv_cold.ts_recent_at
              let i1 ← arrive.TS_IDLE_LIMIT_MS
              ok (decide (i ≤ i1))
            else ok false) = ok b ∧ _
        rw [hblt, bind_ok]
        cases blt with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨false, rfl, ⟨(fun h => by cases h), ?_⟩⟩
          rintro ⟨_, _, v', e', hpeq, hlt', _⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
          rw [hblt] at hlt'; cases ok_inj hlt'
        | true =>
          simp only [↓reduceIte]
          obtain ⟨el, hel, helv⟩ := sub0_spec c.now c.incarnation.recv_cold.ts_recent_at
          rw [hel, bind_ok]
          have hlim : arrive.TS_IDLE_LIMIT_MS = ok 2073600000#u64 := by
            unfold arrive.TS_IDLE_LIMIT_MS
            obtain ⟨i0, hi0, hi0v⟩ := ok_of_spec (UScalar.mul_spec (x := 24#u64) (y := 24#u64) (by scalar_tac))
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := i0) (y := 60#u64) (by scalar_tac))
            obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.mul_spec (x := i1) (y := 60#u64) (by scalar_tac))
            obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.mul_spec (x := i2) (y := 1000#u64) (by scalar_tac))
            rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3]
            congr 1; apply UScalar.eq_of_val_eq
            rw [hi3v, hi2v, hi1v, hi0v]
            decide
          rw [hlim, bind_ok]
          refine ⟨decide (el ≤ 2073600000#u64), rfl, ?_⟩
          have hts_eq : TcpProtoSpec.tsIdleLimitMs = 2073600000 := rfl
          constructor
          · intro hle
            have hle_v : el.val ≤ 2073600000 := of_decide_eq_true hle
            exact ⟨hr0, trivial, v, e, rfl, hblt, by rw [hts_eq, ← helv]; exact hle_v⟩
          · rintro ⟨_, _, v', e', hpeq, _, hle_v⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
            exact decide_eq_true (by change el.val ≤ 2073600000; rw [helv, ← hts_eq]; exact hle_v)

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
          c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs) :=
  paws_rejects_fields_spec bR bM eR eM c seg.flags seg.stamps

theorem seq_arm_spec (base delay : U64) :
    ∃ r : U64, seq.arm base delay = ok r ∧
      r ≠ seq.FAR ∧
      r.val = min (base.val + delay.val) (seq.FAR.val - 1) := by
  unfold seq.arm
  simp only [lift, bind_ok]
  have hfar := far_val
  have hsat := sat_add_u64_val base delay
  by_cases heq : core.num.U64.saturating_add base delay = seq.FAR
  · simp only [heq, ↓reduceIte]
    have hge : (1#u64).val ≤ seq.FAR.val := by rw [hfar]; scalar_tac
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64) hge)
    rw [hz]
    have h1 : (1#u64).val = 1 := rfl
    have heq_v : min (base.val + delay.val) U64.max = U64.max := by
      rw [← hsat, heq, hfar]
    refine ⟨z, rfl, (fun h => by have h0 := hzv.1; rw [h, h1] at h0; omega), by rw [hzv.1, h1, hfar]; omega⟩
  · simp only [heq, ↓reduceIte]
    have hne : (core.num.U64.saturating_add base delay).val ≠ U64.max := by
      intro hv; exact heq (UScalar.eq_of_val_eq (by rw [hv, hfar]))
    have hle : (core.num.U64.saturating_add base delay).val ≤ U64.max := by scalar_tac
    refine ⟨core.num.U64.saturating_add base delay, rfl, heq, by rw [hsat, hfar] at *; omega⟩

theorem set_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∃ w : U64,
      conn.Conn.set_ack bR bM eR eM c at_ =
        ok { c with incarnation.timers := { c.incarnation.timers with ack := at_, wake := w } } ∧
      w.val = min c.incarnation.timers.retransmit.val (min c.incarnation.timers.persist.val
        (min c.incarnation.timers.time_wait.val (min at_.val c.incarnation.timers.idle.val))) := by
  unfold conn.Conn.set_ack
  obtain ⟨w, hw, hw_v⟩ := timers_settle_spec { c.incarnation.timers with ack := at_ }
  rw [hw, bind_ok]
  exact ⟨w, rfl, hw_v⟩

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
  unfold arrive.Conn.text_taken_delayed
  have hfar := far_val
  have hge : (1#u64).val ≤ seq.FAR.val := by rw [hfar]; scalar_tac
  obtain ⟨f1, hf1, -⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64) hge)
  rw [hf1, bind_ok]
  by_cases hnow : c.now >= f1
  · simp only [hnow, ↓reduceIte]
    exact ⟨true, c.incarnation.timers.ack, c.incarnation.timers.wake, rfl, fun _ => rfl, Or.inl rfl, id, fun h => absurd rfl h⟩
  · simp only [hnow, ↓reduceIte]
    by_cases hack : c.incarnation.timers.ack = seq.FAR
    · simp only [hack, ↓reduceIte]
      obtain ⟨at_, hat_, hat_ne, hat_v⟩ := seq_arm_spec c.now c.settings.ack_delay_ms
      rw [hat_, bind_ok]
      obtain ⟨w, hw, hw_v⟩ := set_ack_spec bR bM eR eM c at_
      rw [hw]
      exact ⟨c.incarnation.ack_owed, at_, w, rfl, id, Or.inr hat_ne, fun _ => hw_v, fun _ => ⟨trivial, hat_ne, hat_v⟩⟩
    · simp only [hack, ↓reduceIte]
      exact ⟨c.incarnation.ack_owed, c.incarnation.timers.ack, c.incarnation.timers.wake, rfl, id, Or.inr hack, id, fun h => absurd rfl h⟩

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
  unfold arrive.Conn.text_taken
  simp only [lift, bind_ok]
  let i := core.num.U8.saturating_add c.incarnation.recv.unacknowledged 1#u8
  have hi_v : i.val = min (c.incarnation.recv.unacknowledged.val + 1) U8.max := sat_add_u8_val c.incarnation.recv.unacknowledged 1#u8
  by_cases himm : ((c.settings.ack_delay_ms = 0#u64) || (i >= 2#u8)) = true
  · dsimp only [i] at himm
    simp only [himm, ↓reduceIte]
    exact ⟨true, i, c.incarnation.timers.ack, c.incarnation.timers.wake, rfl, hi_v, fun _ => rfl, Or.inl rfl, id,
      fun h => absurd rfl h⟩
  · dsimp only [i] at himm
    simp only [himm, ↓reduceIte]
    obtain ⟨ao, ackT, w, hd, hao, hdue, hw, hack⟩ :=
      text_taken_delayed_spec bR bM eR eM { c with incarnation.recv := { c.incarnation.recv with unacknowledged := i } }
    exact ⟨ao, i, ackT, w, hd, hi_v, hao, hdue, hw, hack⟩

end TcpLayerTopHandshakeSynRecvSpecs
