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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Ring.Commit
import TcpLayer.Effect.User.Receive
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Effect.User.SendPastLimit
import TcpLayer.Effect.User.ConsumeCold
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.Room
import TcpLayer.Effect.Conn.SetAck
import TcpLayer.Effect.Conn.UpdateStep
import TcpLayer.Effect.Conn.WindowOffered
import TcpLayer.Effect.Conn.WindowOfferedNearLimit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUser

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)

/-! # Per-function `*_spec` lemmas for `user.Conn` and `Tcp.{host_send, host_receive}`

Total, invariant-independent per-function specifications for:
* `seq.min64`, `seq.max64`, `conn.Timers.settle`, `conn.Conn.set_ack`
* `conn.Conn.refresh_cold_mask`, `conn.Conn.receive_window`, `conn.Conn.room`,
  `conn.Conn.update_step`
* `user.Conn.receive`, `user.Conn.consume_cold`, `user.Conn.consume`
* `user.Conn.send_refusal`, `user.Conn.send_data`
* `Tcp.host_receive`, `Tcp.host_send`

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas.
-/

/-! ## Scalar and timer helpers -/

theorem set_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∃ c', conn.Conn.set_ack bR bM eR eM c at_ = ok c' ∧
      c' = { c with incarnation.timers := c'.incarnation.timers } ∧
      c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
      c'.incarnation.timers.ack = at_ ∧
      c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      c'.incarnation.timers.persist = c.incarnation.timers.persist ∧
      c'.incarnation.timers.idle = c.incarnation.timers.idle ∧
      c'.incarnation.timers.wake.val =
        min c.incarnation.timers.retransmit.val
          (min at_.val (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val))) := by
  rewrite [conn.Conn.set_ack_eq]
  obtain ⟨t', ht'⟩ : ∃ t', conn.Timers.settle { c.incarnation.timers with ack := at_ } = ok t' :=
    ⟨_, TcpEffect.settle_eq _⟩
  obtain ⟨ht'eq, ht'w⟩ := TcpEffect.settle_wake _ _ ht'
  rw [ht', bind_ok]
  refine ⟨{ c with incarnation.timers := t' }, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ht'w⟩
  · rw [ht'eq]
  · rw [ht'eq]
  · rw [ht'eq]
  · rw [ht'eq]
  · rw [ht'eq]

/-! ## `conn.Conn.refresh_cold_mask`, `receive_window`, `room`, `update_step` -/

theorem refresh_cold_mask_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', conn.Conn.refresh_cold_mask bR bM eR eM c = ok c' ∧
      c' = { c with incarnation.cold_mask := c'.incarnation.cold_mask } ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨i2, _, hev, hdef, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_eval bR bM eR eM c
  exact ⟨_, hev, rfl, hdef⟩

/-- `refresh_cold_mask` keeps the `COLD_LIMITED` bit. -/
theorem refresh_cold_mask_lim {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok c') :
    (c'.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) =
      (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM c _ h
  exact TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM c m h

/-- `refresh_cold_mask` keeps the `COLD_IW` bit. -/
theorem refresh_cold_mask_iw {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok c') :
    (c'.incarnation.cold_mask.val &&& conn.COLD_IW.val) =
      (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM c _ h
  exact TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of bR bM eR eM c m h

theorem receive_window_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ w : U64, conn.Conn.receive_window bR bM eR eM c = ok w ∧
      w.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
  rewrite [conn.Conn.receive_window_eq]
  exact ok_of_spec (sub0_spec c.incarnation.recv.edge c.incarnation.recv.next)

theorem conn_room_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (hwf : RingWf lw c.recv_buffer) :
    ∃ rm : U64, conn.Conn.room bR bM eR eM c = ok rm ∧
      rm.val = (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
  rewrite [conn.Conn.room_eq]
  obtain ⟨r, hr, hrv⟩ := ring_room_spec lw c.recv_buffer hwf
  rw [hr, bind_ok]
  exact ⟨UScalar.cast .U64 r, rfl, by rw [cast_usize_u64, hrv]⟩

theorem update_step_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) :
    ∃ step : U64, conn.Conn.update_step bR bM eR eM c = ok step ∧
      step.val = min ((lw.view c.recv_buffer.storage).length ⌈/⌉ 2) c.incarnation.agreed.send_mss.val := by
  rewrite [conn.Conn.update_step_eq]
  obtain ⟨half, hhalf, hhalfv⟩ := ok_of_spec
    (core.num.Usize.div_ceil.spec (Slice.len (lw.view c.recv_buffer.storage)) 2#usize (by decide))
  obtain ⟨st, hst, hstv⟩ := TcpEffect.min64_exists (UScalar.cast .U64 half) c.incarnation.agreed.send_mss
  simp only [TcpEffect.capacity_lawful lw, hhalf, lift, hst, bind_ok]
  refine ⟨st, rfl, ?_⟩
  rw [hstv, cast_usize_u64, hhalfv, Slice.len_val]
  rfl

/-- conn.rs `window_offered`, its value (`wndOffered`). -/
theorem window_offered_val {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E)
    (hwf : RingWf lw c.recv_buffer)
    (hkept : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hsh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hnxt : c.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ w : U64, conn.Conn.window_offered bR bM eR eM c = ok w ∧
      w.val = wndOf ((lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
        (c.incarnation.recv.edge.val - c.incarnation.recv.next.val) c.incarnation.recv.next.val
        c.incarnation.agreed.receive_shift.val
        (min (((lw.view c.recv_buffer.storage).length + 1) / 2) c.incarnation.agreed.send_mss.val) := by
  obtain ⟨kept, hk, hkv⟩ := receive_window_spec bR bM eR eM c
  obtain ⟨room, hr, hrv⟩ := conn_room_spec eR eM lw c hwf
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  rewrite [conn.Conn.window_offered_eq]
  unfold wndOf
  rw [hk, bind_ok, hr, bind_ok]
  by_cases heq : room = kept
  · simp only [heq, ↓reduceIte]
    have h1 : (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val =
        c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
      rw [← hrv, ← hkv, heq]
    exact ⟨kept, rfl, by rw [ite_eq_left h1, hkv]⟩
  · have hne : (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val ≠
        c.incarnation.recv.edge.val - c.incarnation.recv.next.val := fun h =>
      heq (UScalar.eq_of_val_eq (by rw [hrv, hkv]; exact h))
    simp only [heq, ↓reduceIte]
    rw [ite_eq_right hne]
    obtain ⟨step, hs, hsv⟩ := update_step_spec eR eM lw c
    rw [Nat.ceilDiv_eq_add_pred_div] at hsv
    have hstep : step.val = min (((lw.view c.recv_buffer.storage).length + 1) / 2)
        c.incarnation.agreed.send_mss.val := by
      rw [hsv]; congr 1
    have hs64 : step.val ≤ Usize.max / 4 + 1 := by
      have hc := hwf.1
      omega
    have hu64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
      simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
    have husize : Usize.max ≤ 2 ^ 64 - 1 := by
      simpa only [U64.max_def, U64.numBits, UScalarTy.numBits] using usize_max_le_u64_max
    obtain ⟨sum, hsum, hsumv⟩ := ok_of_spec
      (UScalar.add_spec (x := kept) (y := step) (by rw [hu64]; omega))
    rw [hs, bind_ok, hsum, bind_ok]
    split
    · rename_i hge
      have hge' : c.incarnation.recv.edge.val - c.incarnation.recv.next.val +
          min (((lw.view c.recv_buffer.storage).length + 1) / 2) c.incarnation.agreed.send_mss.val ≤
          (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
        have h := (TcpLayerTopTimersTickRow.uscalar_ge_iff room sum).mp hge
        omega
      rw [ite_eq_left hge']
      obtain ⟨cut, hcut, hcutv, -⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
      have hcut_eq : cut.val = 2147483648 := by
        rw [hcutv, Nat.shiftLeft_eq]
        have h1 : (1#u64 : U64).val = 1 := rfl
        have h31 : (31#i32 : I32).toNat = 31 := by decide
        have hsz : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
        rw [h1, h31, hsz]
        norm_num
      have hcut_le : cut.val ≤ seq.LIMIT.val := by omega
      obtain ⟨near, hnear, hnearv⟩ := ok_of_spec
        (UScalar.sub_spec (x := seq.LIMIT) (y := cut) hcut_le)
      rw [hcut, bind_ok, hnear, bind_ok]
      split
      · rename_i hnl
        have hnl' : 4611686018427387904 - 2 ^ 31 ≤ c.incarnation.recv.next.val := by
          have h := (TcpLayerTopTimersTickRow.uscalar_ge_iff c.incarnation.recv.next near).mp hnl
          omega
        rw [ite_eq_left hnl']
        rewrite [conn.Conn.window_offered_near_limit_eq]
        have hsh64 : c.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
          simp only [UScalarTy.numBits]; omega
        obtain ⟨ceiling, hceiling, hceilv, -⟩ := ok_of_spec
          (UScalar.ShiftLeft_spec 65535#u64 c.incarnation.agreed.receive_shift
            (UScalar.size .U64) hsh64 rfl)
        have hceil_eq : ceiling.val = 65535 * 2 ^ c.incarnation.agreed.receive_shift.val := by
          rw [hceilv, Nat.shiftLeft_eq]
          have h65 : (65535#u64 : U64).val = 65535 := rfl
          have hpow : 2 ^ c.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
            Nat.pow_le_pow_right (by decide) hsh
          have hlt64 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val < UScalar.size .U64 := by
            have h1 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 :=
              Nat.mul_le_mul_left _ hpow
            have h2 : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
            omega
          rw [h65]; exact Nat.mod_eq_of_lt hlt64
        obtain ⟨bounded, hbounded, hboundedv⟩ := TcpEffect.min64_exists room ceiling
        have hlim1 : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
        obtain ⟨limit, hlimit, hlimitv⟩ := ok_of_spec
          (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) hlim1)
        rw [hceiling, bind_ok, hbounded, bind_ok, lift, bind_ok, hlimit, bind_ok]
        have hsat := TcpLayerTopTimersTickRow.u64_sat_add_val c.incarnation.recv.next bounded
        have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
        have h1v : (1#u64 : U64).val = 1 := rfl
        split
        · rename_i hlt
          have hlt' : (core.num.U64.saturating_add c.incarnation.recv.next bounded).val < limit.val := hlt
          have hcond : c.incarnation.recv.next.val +
              min ((lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
                (65535 * 2 ^ c.incarnation.agreed.receive_shift.val) < 4611686018427387904 - 1 := by
            rw [hsat] at hlt'
            rw [← hrv, ← hceil_eq, ← hboundedv]
            omega
          rw [ite_eq_left hcond]
          exact ⟨room, rfl, hrv⟩
        · rename_i hlt
          have hlt' : ¬ (core.num.U64.saturating_add c.incarnation.recv.next bounded).val < limit.val := hlt
          have hcond : ¬ c.incarnation.recv.next.val +
              min ((lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
                (65535 * 2 ^ c.incarnation.agreed.receive_shift.val) < 4611686018427387904 - 1 := by
            rw [hsat] at hlt'
            rw [← hrv, ← hceil_eq, ← hboundedv]
            omega
          rw [ite_eq_right hcond]
          have hlim2 : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
          obtain ⟨l2, hl2, hl2v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 2#u64) hlim2)
          have h2v : (2#u64 : U64).val = 2 := rfl
          obtain ⟨l3, hl3, hl3v⟩ := ok_of_spec
            (UScalar.sub_spec (x := l2) (y := c.incarnation.recv.next) (by omega))
          rw [hl2, bind_ok]
          exact ⟨l3, hl3, by omega⟩
      · rename_i hnl
        have hnl' : ¬ 4611686018427387904 - 2 ^ 31 ≤ c.incarnation.recv.next.val := by
          have h : ¬ near.val ≤ c.incarnation.recv.next.val := fun h =>
            hnl ((TcpLayerTopTimersTickRow.uscalar_ge_iff c.incarnation.recv.next near).mpr h)
          omega
        rw [ite_eq_right hnl']
        exact ⟨room, rfl, hrv⟩
    · rename_i hge
      have hge' : ¬ c.incarnation.recv.edge.val - c.incarnation.recv.next.val +
          min (((lw.view c.recv_buffer.storage).length + 1) / 2) c.incarnation.agreed.send_mss.val ≤
          (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
        have h : ¬ sum.val ≤ room.val := fun h =>
          hge ((TcpLayerTopTimersTickRow.uscalar_ge_iff room sum).mpr h)
        omega
      rw [ite_eq_right hge']
      exact ⟨kept, rfl, hkv⟩

/-! ## `user.Conn.receive`, `consume_cold`, `consume` -/

theorem user_receive_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ r : user.Receive, user.Conn.receive bR bM eR eM c = ok r ∧
      (c.incarnation.state = .Closed → r = .DoesNotExist) ∧
      (c.incarnation.state ≠ .Closed → 0 < c.recv_buffer.len.val → r = .Ready) ∧
      (c.incarnation.state ≠ .Closed → c.recv_buffer.len.val = 0 →
        (c.incarnation.recv.fin = true ∨ c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck ∨ c.incarnation.state = .TimeWait) →
        r = .Closing) ∧
      (c.incarnation.state ≠ .Closed → c.recv_buffer.len.val = 0 → c.incarnation.recv.fin = false →
        c.incarnation.state ≠ .Closing → c.incarnation.state ≠ .LastAck → c.incarnation.state ≠ .TimeWait → r = .Ready) := by
  simp only [TcpEffect.receive_eq, TcpEffect.receiveAnswer]
  cases hst : c.incarnation.state with
  | Closed =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    exact ⟨.DoesNotExist, rfl, fun _ => rfl, fun h _ => absurd rfl h,
      fun h _ _ => absurd rfl h, fun h _ _ _ _ _ => absurd rfl h⟩
  | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : c.recv_buffer.len > 0#usize
    · have hp : 0 < c.recv_buffer.len.val := hpos
      simp only [hpos, ↓reduceIte]
      exact ⟨.Ready, rfl, (fun h => by cases h), fun _ _ => rfl, (fun _ h0 _ => by omega), fun _ _ _ _ _ _ => rfl⟩
    · have h0 : c.recv_buffer.len.val = 0 := by
        have : ¬ (0#usize).val < c.recv_buffer.len.val := hpos; simp at this; omega
      simp only [hpos, ↓reduceIte]
      cases hfin : c.incarnation.recv.fin
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact ⟨.Ready, rfl, (fun h => by cases h), fun _ _ => rfl,
          (fun _ _ hor => by
            rcases hor with hf | h | h | h
            · cases hf
            · cases h
            · cases h
            · cases h),
          fun _ _ _ _ _ _ => rfl⟩
      · simp only [↓reduceIte]
        exact ⟨.Closing, rfl, (fun h => by cases h), (fun _ hp => by omega),
          fun _ _ _ => rfl, (fun _ _ hf _ _ _ => by cases hf)⟩
  | Closing | LastAck | TimeWait =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : c.recv_buffer.len > 0#usize
    · have hp : 0 < c.recv_buffer.len.val := hpos
      simp only [hpos, ↓reduceIte]
      exact ⟨.Ready, rfl, (fun h => by cases h), fun _ _ => rfl, (fun _ h0 _ => by omega), fun _ _ _ _ _ _ => rfl⟩
    · have h0 : c.recv_buffer.len.val = 0 := by
        have : ¬ (0#usize).val < c.recv_buffer.len.val := hpos; simp at this; omega
      simp only [hpos, ↓reduceIte]
      cases hfin : c.incarnation.recv.fin
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact ⟨.Closing, rfl, (fun h => by cases h), (fun _ hp => by omega),
          fun _ _ _ => rfl, (fun _ _ _ h1 h2 h3 => by first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3)⟩
      · simp only [↓reduceIte]
        exact ⟨.Closing, rfl, (fun h => by cases h), (fun _ hp => by omega),
          fun _ _ _ => rfl, (fun _ _ hf _ _ _ => by cases hf)⟩

theorem user_consume_cold_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (hcap : c.recv_buffer.len.val ≤ Usize.max / 2) :
    ∃ c', user.Conn.consume_cold bR bM eR eM c = ok c' ∧
      c' = { c with incarnation.recv_cold := c'.incarnation.recv_cold, incarnation.cold_mask := c'.incarnation.cold_mask } ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.incarnation.recv_cold.consumed.val =
        c.incarnation.recv.next.val - (c.recv_buffer.len.val + if c.incarnation.recv.fin then 1 else 0) ∧
      c'.incarnation.recv_cold.early_last = c.incarnation.recv_cold.early_last ∧
      c'.incarnation.recv_cold.ts_recent_at = c.incarnation.recv_cold.ts_recent_at ∧
      c'.incarnation.recv_cold.urgent_signaled =
        (if c.incarnation.recv.urgent.val ≤ c'.incarnation.recv_cold.consumed.val then false else c.incarnation.recv_cold.urgent_signaled) ∧
      c'.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_IW.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) ∧
      c'.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at := by
  have hb_len : (UScalar.cast .U64 c.recv_buffer.len).val = c.recv_buffer.len.val := cast_usize_u64 _
  have hb_fin : (UScalar.cast_fromBool .U64 c.incarnation.recv.fin).val = if c.incarnation.recv.fin then 1 else 0 := by
    cases c.incarnation.recv.fin <;> rfl
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
  have husize_le : Usize.max ≤ 2 ^ 64 - 1 := by
    have h := usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h; exact h
  obtain ⟨held, hheld, hheldv⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 c.recv_buffer.len)
      (y := UScalar.cast_fromBool .U64 c.incarnation.recv.fin)
      (by
        rw [h64, hb_len, hb_fin]
        cases h : c.incarnation.recv.fin <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> omega))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (sub0_spec c.incarnation.recv.next held)
  have hi2_eq : i2.val = c.incarnation.recv.next.val - (c.recv_buffer.len.val + if c.incarnation.recv.fin then 1 else 0) := by
    rw [hi2v, hheldv, hb_len, hb_fin]
  by_cases hge : i2 >= c.incarnation.recv.urgent
  · have hgev : c.incarnation.recv.urgent.val ≤ i2.val := hge
    obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM
      { c with incarnation.recv_cold := { c.incarnation.recv_cold with consumed := i2, urgent_signaled := false } }
    refine ⟨c', (TcpEffect.consume_cold_effect bR bM eR eM c c').mpr (.past hheld hi2 hge hc'), ?_, hdef, ?_, ?_, ?_, ?_, ?_, (have h := refresh_cold_mask_lim bR bM eR eM _ c' hc'; h),
      (have h := refresh_cold_mask_iw bR bM eR eM _ c' hc'; h), ?_⟩
    · rw [hc'eq]
    · rw [hc'eq]; exact hi2_eq
    · rw [hc'eq]
    · rw [hc'eq]
    · rw [hc'eq]; simp [hgev]
    · rw [hc'eq]
    · rw [hc'eq]
  · have hlt : ¬ c.incarnation.recv.urgent.val ≤ i2.val := hge
    refine ⟨{ c with incarnation.recv_cold := { c.incarnation.recv_cold with consumed := i2 } },
      (TcpEffect.consume_cold_effect bR bM eR eM c _).mpr (.before hheld hi2 hge), rfl, rfl, hi2_eq, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    simp [hlt]

/-! ## `user.Conn.send_refusal` and `user.Conn.send_data` -/

theorem user_send_refusal_spec {B E : Type} (c : conn.Conn B E) :
    ∃ o : Option user.CallError, user.Conn.send_refusal c = ok o ∧
      (o = none ↔ c.incarnation.send.fin = .None ∧
        (c.incarnation.state = .SynSent ∨ c.incarnation.state = .SynReceived ∨
         c.incarnation.state = .Established ∨ c.incarnation.state = .CloseWait)) ∧
      (o = some .ConnectionDoesNotExist ↔ c.incarnation.send.fin = .None ∧ c.incarnation.state = .Closed) ∧
      (o = some .RemoteSocketUnspecified ↔ c.incarnation.send.fin = .None ∧ c.incarnation.state = .Listen) ∧
      (o = some .ConnectionClosing ↔
        c.incarnation.send.fin ≠ .None ∨
        c.incarnation.state = .FinWait1 ∨ c.incarnation.state = .FinWait2 ∨
        c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck ∨ c.incarnation.state = .TimeWait) := by
  simp only [TcpEffect.send_refusal_eq, TcpEffect.sendRefusal]
  cases hfin : c.incarnation.send.fin with
  | None =>
    simp only [bind_ok, ↓reduceIte]
    cases hst : c.incarnation.state <;> exact ⟨_, rfl, by simp, by simp, by simp, by simp⟩
  | Queued =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨some .ConnectionClosing, rfl, by simp, by simp, by simp, by simp⟩
  | Sent _ =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨some .ConnectionClosing, rfl, by simp, by simp, by simp, by simp⟩

/-- `Conn::send_past_limit` (user.rs): refuse SEND once SND.UNA + the send queue's capacity + 4 + one ISN
cycle reaches `LIMIT`. -/
theorem user_send_past_limit_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) :
    ∃ b, user.Conn.send_past_limit bR bM eR eM c = ok b ∧
      (b = false ↔ c.incarnation.send.una.val + (lw.view c.send_buffer.storage).length + 4 +
        seq.CYCLE.val < seq.LIMIT.val) := by
  have hcap : ring.Ring.capacity bR bM c.send_buffer = ok (Slice.len (lw.view c.send_buffer.storage)) := by
    exact TcpEffect.capacity_lawful lw c.send_buffer
  rw [TcpEffect.send_past_limit_eq bR bM eR eM hcap]
  refine ⟨_, rfl, ?_⟩
  unfold TcpEffect.pastLimit
  have hc := cast_usize_u64 (Slice.len (lw.view c.send_buffer.storage))
  rw [Slice.len_val] at hc
  have hmax : UScalar.max .U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hl : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hcy : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  rw [decide_eq_false_iff_not]
  show ¬ (seq.LIMIT.val ≤ _) ↔ _
  rw [core.num.U64.saturating_add_val_eq, core.num.U64.saturating_add_val_eq,
    core.num.U64.saturating_add_val_eq, hc, hmax]
  have h4 : (4#u64 : U64).val = 4 := rfl
  rw [h4]
  omega

/-- `Ring::commit` of at most the room: the octets held grow by `count`, the storage and
the start stay. -/
theorem ring_commit_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (count : Usize) (hwf : RingWf lw r)
    (hle : count.val ≤ (lw.view r.storage).length - r.len.val) :
    ∃ r', ring.Ring.commit bR bM r count = ok r' ∧
      r' = { r with len := r'.len } ∧ r'.len.val = r.len.val + count.val ∧ RingWf lw r' := by
  obtain ⟨hcap, hlen, hpos, hzero⟩ := hwf
  obtain ⟨rm, hrm, hrmv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len (lw.view r.storage)) (y := r.len)
      (by rw [Slice.len_val]; exact hlen))
  rw [Slice.len_val] at hrmv
  have hcnt : (if count < rm then ok count else ok rm : Result Usize) = ok count := by
    by_cases h : count < rm
    · simp [h]
    · have : rm.val ≤ count.val := Nat.le_of_not_lt h
      have heq : rm = count := UScalar.eq_of_val_eq (by omega)
      simp [h, heq]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.add_spec (x := r.len) (y := count) (by rw [usize_max_eq]; omega))
  refine ⟨{ r with len := i1 },
    (by rw [TcpEffect.commit_eq, lw.as_ref, bind_ok, hrm, bind_ok, TcpEffect.upTo_of hcnt, hi1, bind_ok]),
    rfl, by omega, hcap,
    by show i1.val ≤ (lw.view r.storage).length; omega,
    fun h => hpos h, fun h => ⟨(hzero h).1, by
      have h' : (lw.view r.storage).length = 0 := h
      have := (hzero h').2
      show i1.val = 0
      omega⟩⟩

/-- SEND in place (`Conn::send_written_urgent`): refused as `send_refusal`, `send_past_limit`
or a room smaller than `count` says, with the row unchanged; taken, it holds `count` more
octets of the same storage from the same start. A taken SEND keeps the row owing if it owed,
and marks it owing when it holds new octets. -/
theorem user_send_written_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (count : Usize) (urgent : Bool)
    (hwf : RingWf lw c.send_buffer) :
    ∃ res c', user.Conn.send_written_urgent bR bM eR eM c count urgent = ok (res, c') ∧
      RingWf lw c'.send_buffer ∧
      (lw.view c'.send_buffer.storage).length = (lw.view c.send_buffer.storage).length ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) ∧
      (∀ e, res = .Err e →
        c' = c ∧
        ((user.Conn.send_refusal c = ok (some e)) ∨
         (user.Conn.send_refusal c = ok none ∧
          e = .InsufficientResources ∧
          (seq.LIMIT.val ≤ c.incarnation.send.una.val + (lw.view c.send_buffer.storage).length + 4 +
              seq.CYCLE.val ∨
            (lw.view c.send_buffer.storage).length - c.send_buffer.len.val < count.val)))) ∧
      (res = .Ok () →
        user.Conn.send_refusal c = ok none ∧
        count.val ≤ (lw.view c.send_buffer.storage).length - c.send_buffer.len.val ∧
        c.incarnation.send.una.val + (lw.view c.send_buffer.storage).length + 4 + seq.CYCLE.val <
          seq.LIMIT.val ∧
        c' = { c with
          owes := c'.owes
          send_buffer := c'.send_buffer
          incarnation.send_cold := { c.incarnation.send_cold with
            urgent := c'.incarnation.send_cold.urgent
            urgent_active := c'.incarnation.send_cold.urgent_active }
          incarnation.cold_mask := c'.incarnation.cold_mask } ∧
        c'.send_buffer = { c.send_buffer with len := c'.send_buffer.len } ∧
        c'.send_buffer.len.val = c.send_buffer.len.val + count.val ∧
        (urgent = false → c'.incarnation.send_cold = c.incarnation.send_cold ∧ c'.incarnation.cold_mask = c.incarnation.cold_mask) ∧
        (urgent = true →
          c'.incarnation.send_cold.urgent_active = decide (0 < c'.send_buffer.len.val) ∧
          c'.incarnation.send_cold.urgent =
            core.num.U64.saturating_add
              (if c.incarnation.send.una >= core.num.U64.saturating_add c.incarnation.send.iss 1#u64
               then c.incarnation.send.una else core.num.U64.saturating_add c.incarnation.send.iss 1#u64)
              (UScalar.cast .U64 c'.send_buffer.len)) ∧
        (c.owes = true → c'.owes = true) ∧
        (0 < count.val → c'.owes = true)) := by
  have hrun := TcpEffect.send_written_urgent_effect bR bM eR eM c count urgent
  obtain ⟨o, ho, -, -, -, -⟩ := user_send_refusal_spec c
  cases o with
  | some e =>
    exact ⟨.Err e, c, (hrun _).mpr (.refused ho), hwf, rfl, rfl, rfl,
      fun e' he' => ⟨rfl, Or.inl (by cases he'; exact ho)⟩,
      fun hok => by cases hok⟩
  | none =>
    obtain ⟨pl, hpl, hplv⟩ := user_send_past_limit_spec eR eM lw c
    rcases Bool.eq_false_or_eq_true pl with rfl | rfl
    · have hpast : seq.LIMIT.val ≤ c.incarnation.send.una.val + (lw.view c.send_buffer.storage).length + 4 +
          seq.CYCLE.val := by
        have := hplv; simp only [Bool.true_eq_false, false_iff, not_lt] at this; exact this
      exact ⟨.Err .InsufficientResources, c, (hrun _).mpr (.pastLimit ho hpl), hwf, rfl, rfl, rfl,
        fun e' he' => ⟨rfl, Or.inr ⟨ho, by cases he'; rfl, Or.inl hpast⟩⟩,
        fun hok => by cases hok⟩
    have hlim : c.incarnation.send.una.val + (lw.view c.send_buffer.storage).length + 4 + seq.CYCLE.val <
        seq.LIMIT.val := hplv.mp rfl
    obtain ⟨rm, hrm, hrmv⟩ := ring_room_spec lw c.send_buffer hwf
    by_cases hgt : count > rm
    · have hgtv : (lw.view c.send_buffer.storage).length - c.send_buffer.len.val < count.val := by
        have : rm.val < count.val := hgt
        rw [hrmv] at this; exact this
      exact ⟨.Err .InsufficientResources, c, (hrun _).mpr (.noRoom ho hpl hrm hgt), hwf, rfl, rfl, rfl,
        fun e' he' => ⟨rfl, Or.inr ⟨ho, by cases he'; rfl, Or.inr hgtv⟩⟩,
        fun hok => by cases hok⟩
    have hle : count.val ≤ (lw.view c.send_buffer.storage).length - c.send_buffer.len.val := by
      have : ¬ rm.val < count.val := hgt
      rw [hrmv] at this; omega
    obtain ⟨r', hcm, hr'eq, hlen', hwf'⟩ := ring_commit_spec lw c.send_buffer count hwf hle
    have hcap' : (lw.view r'.storage).length = (lw.view c.send_buffer.storage).length := by
      rw [hr'eq]
    have hcount_owes : 0 < count.val → TcpEffect.sendOwes c count = true := by
      intro hpos
      have hgt : count > 0#usize := by show (0#usize).val < count.val; exact hpos
      show (c.owes || decide (count > 0#usize)) = true
      rw [decide_eq_true hgt, Bool.or_true]
    have hkept_owes : c.owes = true → TcpEffect.sendOwes c count = true := by
      intro h
      show (c.owes || decide (count > 0#usize)) = true
      rw [h, Bool.true_or]
    cases urgent with
    | false =>
      refine ⟨.Ok (), TcpEffect.plainRow c count r', (hrun _).mpr (.taken ho hpl hrm hgt hcm),
        hwf', hcap', rfl, rfl, (fun _ h => by cases h), fun _ => ?_⟩
      exact ⟨ho, hle, hlim, rfl, hr'eq, hlen', fun _ => ⟨rfl, rfl⟩, (fun h => by cases h),
        hkept_owes, hcount_owes⟩
    | true =>
      set i2 := core.num.U64.saturating_add c.incarnation.send.iss 1#u64
      obtain ⟨text_start, hts, htsv⟩ := TcpEffect.max64_exists c.incarnation.send.una i2
      have hts_val : text_start = if c.incarnation.send.una >= i2 then c.incarnation.send.una else i2 := by
        apply UScalar.eq_of_val_eq
        by_cases hge : c.incarnation.send.una >= i2
        · have : i2.val ≤ c.incarnation.send.una.val := hge; simp only [hge, ↓reduceIte]; omega
        · have : ¬ i2.val ≤ c.incarnation.send.una.val := hge; simp only [hge, ↓reduceIte]; omega
      obtain ⟨c1, hc1, hc1eq, hdef1⟩ := refresh_cold_mask_spec bR bM eR eM
        (TcpEffect.urgentRow c count text_start r')
      refine ⟨.Ok (), c1, (hrun _).mpr (.takenUrgent ho hpl hrm hgt hcm hts hc1),
        by rw [hc1eq]; exact hwf', by rw [hc1eq]; exact hcap', hdef1,
        (have h := refresh_cold_mask_lim bR bM eR eM _ c1 hc1; h), (fun _ h => by cases h), fun _ => ?_⟩
      refine ⟨ho, hle, hlim, ?_, ?_, ?_, (fun h => by cases h), fun _ => ?_, ?_, ?_⟩
      · rw [hc1eq]
      · rw [hc1eq]; exact hr'eq
      · rw [hc1eq]; exact hlen'
      · rw [hc1eq]; exact ⟨by show decide (r'.len > 0#usize) = decide (0 < r'.len.val); rfl, by rw [← hts_val]⟩
      · intro h
        rw [hc1eq]
        show (TcpEffect.sendOwes c count || _) = true
        rw [hkept_owes h, Bool.true_or]
      · intro h
        rw [hc1eq]
        show (TcpEffect.sendOwes c count || _) = true
        rw [hcount_owes h, Bool.true_or]
#print axioms set_ack_spec
#print axioms refresh_cold_mask_spec
#print axioms receive_window_spec
#print axioms conn_room_spec
#print axioms update_step_spec
#print axioms user_receive_spec
#print axioms user_consume_cold_spec
#print axioms user_send_refusal_spec
#print axioms ring_commit_spec
#print axioms user_send_written_spec
/-! ## Companion `ColdMaskSound`, `recv_cold`, and `Tcp.step_clock` specs -/

/-- Application SEND extends the buffered text or leaves the row intact. -/
theorem user_send_written_preserves_planning_flight {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {bufferLaw : PoolProofs.Lawful bR bM} {flightLaw : PoolProofs.Lawful eR eM}
    {before after : conn.Conn B E} {count : Usize} {urgent : Bool} {res : core.result.Result Unit user.CallError}
    (buffer : RingWf bufferLaw before.send_buffer) (flight : PlanningFlightWf flightLaw before)
    (native : user.Conn.send_written_urgent bR bM eR eM before count urgent = ok (res, after)) :
    PlanningFlightWf flightLaw after := by
  obtain ⟨_, _, observed, _, _, _, _, refused, committed⟩ :=
    user_send_written_spec eR eM bufferLaw before count urgent buffer
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (native.symm.trans observed))
  cases res with
  | Err reason =>
    obtain ⟨rfl, _⟩ := refused reason rfl
    exact flight
  | Ok written =>
    cases written
    obtain ⟨_, _, _, shape, _, length, _⟩ := committed rfl
    have tracked := congrArg conn.Conn.flight shape
    have send := congrArg conn.Conn.send shape
    exact flight.buffer_grows tracked send (by omega)

theorem refresh_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok c') :
    ColdMaskSound c' := by
  exact (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM c c' h).2

theorem user_consume_cold_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : user.Conn.consume_cold bR bM eR eM c = ok c')
    (hcm : ColdMaskSound c) :
    ColdMaskSound c' := by
  cases (TcpEffect.consume_cold_effect bR bM eR eM c c').mp h with
  | past _ _ _ refresh => exact refresh_cold_mask_sound bR bM eR eM _ c' refresh
  | before _ _ _ => exact hcm

theorem user_send_written_cold_sound {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E) (count : Usize) (urgent : Bool)
    (res : core.result.Result Unit user.CallError)
    (_hwf : RingWf lw c.send_buffer)
    (h : user.Conn.send_written_urgent bR bM eR eM c count urgent = ok (res, c'))
    (hcm : ColdMaskSound c) :
    ColdMaskSound c' := by
  cases (TcpEffect.send_written_urgent_effect bR bM eR eM c count urgent _).mp h with
  | refused => exact hcm
  | pastLimit => exact hcm
  | noRoom => exact hcm
  | taken => exact hcm
  | takenUrgent _ _ _ _ _ _ refreshColdMask =>
    exact refresh_cold_mask_sound bR bM eR eM _ _ refreshColdMask

#print axioms refresh_cold_mask_sound
#print axioms user_consume_cold_sound
#print axioms user_send_written_cold_sound

end TcpLayerTopDataUser
