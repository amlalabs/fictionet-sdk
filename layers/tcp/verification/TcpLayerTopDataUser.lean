import TcpLayerTopTimersTickCalmMask
import TcpLayerStepClock
import TcpLayerTopDataRing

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUser

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)

/-! ## Scalar and timer helpers -/

theorem min64_spec (a b : U64) :
    ∃ v : U64, seq.min64 a b = ok v ∧ v.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · have hv : a.val < b.val := h
    exact ⟨a, by simp [h], by omega⟩
  · have hv : ¬ a.val < b.val := h
    exact ⟨b, by simp [h], by omega⟩

theorem max64_spec (a b : U64) :
    ∃ v : U64, seq.max64 a b = ok v ∧ v.val = max a.val b.val := by
  unfold seq.max64
  by_cases h : a < b
  · have hv : a.val < b.val := h
    exact ⟨b, by simp [h], by omega⟩
  · have hv : ¬ a.val < b.val := h
    exact ⟨a, by simp [h], by omega⟩

theorem timers_settle_spec (t : conn.Timers) :
    ∃ t', conn.Timers.settle t = ok t' ∧
      t' = { t with wake := t'.wake } ∧
      t'.wake.val =
        min t.retransmit.val
          (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  unfold conn.Timers.settle
  obtain ⟨f, hf, hfv⟩ := min64_spec t.retransmit t.persist
  obtain ⟨s, hs, hsv⟩ := min64_spec t.time_wait t.ack
  obtain ⟨i, hi, hiv⟩ := min64_spec f s
  obtain ⟨w, hw, hwv⟩ := min64_spec i t.idle
  rw [hf, bind_ok, hs, bind_ok, hi, bind_ok, hw, bind_ok]
  refine ⟨{ t with wake := w }, rfl, rfl, ?_⟩
  simp only; omega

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
  unfold conn.Conn.set_ack
  obtain ⟨t', ht', ht'eq, ht'w⟩ := timers_settle_spec { c.incarnation.timers with ack := at_ }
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
  unfold conn.Conn.receive_window
  exact ok_of_spec (sub0_spec c.incarnation.recv.edge c.incarnation.recv.next)

theorem conn_room_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (hwf : RingWf lw c.recv_buffer) :
    ∃ rm : U64, conn.Conn.room bR bM eR eM c = ok rm ∧
      rm.val = (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
  unfold conn.Conn.room
  obtain ⟨r, hr, hrv⟩ := ring_room_spec lw c.recv_buffer hwf
  rw [hr, bind_ok]
  exact ⟨UScalar.cast .U64 r, rfl, by rw [cast_usize_u64, hrv]⟩

theorem update_step_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) :
    ∃ step : U64, conn.Conn.update_step bR bM eR eM c = ok step ∧
      step.val = min ((lw.view c.recv_buffer.storage).length ⌈/⌉ 2) c.incarnation.agreed.send_mss.val := by
  unfold conn.Conn.update_step ring.Ring.capacity
  obtain ⟨half, hhalf, hhalfv⟩ := ok_of_spec
    (core.num.Usize.div_ceil.spec (Slice.len (lw.view c.recv_buffer.storage)) 2#usize (by decide))
  obtain ⟨st, hst, hstv⟩ := min64_spec (UScalar.cast .U64 half) c.incarnation.agreed.send_mss
  simp only [lw.as_ref, hhalf, lift, hst, bind_ok]
  refine ⟨st, rfl, ?_⟩
  rw [hstv, cast_usize_u64, hhalfv, Slice.len_val]
  rfl

/-- Near the sequence limit the offer is the full room or the largest
window whose right edge stays strictly below the limit minus one. -/
theorem window_offered_near_limit_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (room : U64)
    (shift : c.agreed.receive_shift.val < 64)
    (nextLimit : c.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ offered : U64, conn.Conn.window_offered_near_limit bR bM eR eM c room = ok offered ∧
      (offered = room ∨
        (offered.val = seq.LIMIT.val - 2 - c.recv.next.val ∧ offered.val ≤ room.val)) := by
  unfold conn.Conn.window_offered_near_limit
  obtain ⟨ceiling, ceilingRun, _, _⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec 65535#u64 c.agreed.receive_shift
      (UScalar.size .U64) (by simpa only [UScalarTy.numBits] using shift) rfl)
  obtain ⟨bounded, boundedRun, boundedVal⟩ := min64_spec room ceiling
  have one : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
  obtain ⟨limit, limitRun, limitVal⟩ := ok_of_spec
    (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) one)
  rw [ceilingRun, bind_ok, boundedRun, bind_ok, lift, bind_ok, limitRun, bind_ok]
  split
  · exact ⟨room, rfl, Or.inl rfl⟩
  · rename_i capped
    have two : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
    obtain ⟨edge, edgeRun, edgeVal⟩ := ok_of_spec
      (UScalar.sub_spec (x := seq.LIMIT) (y := 2#u64) two)
    have nextLe : c.recv.next.val ≤ edge.val := by rw [edgeVal.1]; exact nextLimit
    obtain ⟨offered, offeredRun, offeredVal⟩ := ok_of_spec
      (UScalar.sub_spec (x := edge) (y := c.recv.next) nextLe)
    have value : offered.val = seq.LIMIT.val - 2 - c.recv.next.val := by
      simp only [offeredVal.1, edgeVal.1, show (2#u64 : U64).val = 2 from rfl]
    have cappedVal : ¬ (core.num.U64.saturating_add c.recv.next bounded).val < limit.val := capped
    rw [core.num.U64.saturating_add_val_eq, limitVal.1] at cappedVal
    have roomBound : bounded.val ≤ room.val := by rw [boundedVal]; exact Nat.min_le_left _ _
    have withinRoom : offered.val ≤ room.val := by
      rw [value]
      have threshold : (1#u64 : U64).val = 1 := rfl
      rw [threshold] at cappedVal
      omega
    simp only [edgeRun, bind_ok, offeredRun]
    exact ⟨offered, rfl, Or.inr ⟨value, withinRoom⟩⟩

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
  have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  unfold conn.Conn.window_offered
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
        unfold conn.Conn.window_offered_near_limit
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
        obtain ⟨bounded, hbounded, hboundedv⟩ := min64_spec room ceiling
        have hlim1 : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
        obtain ⟨limit, hlimit, hlimitv⟩ := ok_of_spec
          (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) hlim1)
        rw [hceiling, bind_ok, hbounded, bind_ok, lift, bind_ok, hlimit, bind_ok]
        have hsat := TcpLayerTopTimersTickRow.u64_sat_add_val c.incarnation.recv.next bounded
        have hfar : seq.FAR.val = 18446744073709551615 := TcpLayerTopTimersTickRow.seq_FAR_nat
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
          have hlim2 : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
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

/-- The receive offer keeps the old window, uses the available room, or caps it at the sequence limit. -/
private theorem window_offered_choice {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E)
    (hwf : RingWf lw c.recv_buffer)
    (hkept : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hsh : c.incarnation.agreed.receive_shift.val < 64)
    (nextLimit : c.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ w : U64, conn.Conn.window_offered bR bM eR eM c = ok w ∧
      (w.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val ∨
        w.val = (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∨
        (w.val = seq.LIMIT.val - 2 - c.recv.next.val ∧
          w.val ≤ (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) := by
  obtain ⟨kept, hk, hkv⟩ := receive_window_spec bR bM eR eM c
  obtain ⟨room, hr, hrv⟩ := conn_room_spec eR eM lw c hwf
  unfold conn.Conn.window_offered
  rw [hk, bind_ok, hr, bind_ok]
  by_cases heq : room = kept
  · simp only [heq, ↓reduceIte]
    exact ⟨kept, rfl, Or.inl hkv⟩
  · simp only [heq, ↓reduceIte]
    obtain ⟨step, hs, hsv⟩ := update_step_spec eR eM lw c
    have hs64 : step.val ≤ Usize.max / 4 + 1 := by
      have hc := hwf.1
      rw [Nat.ceilDiv_eq_add_pred_div] at hsv
      omega
    have hu64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
      simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
    have husize : Usize.max ≤ 2 ^ 64 - 1 := by
      simpa only [U64.max_def, U64.numBits, UScalarTy.numBits] using usize_max_le_u64_max
    obtain ⟨sum, hsum, _⟩ := ok_of_spec
      (UScalar.add_spec (x := kept) (y := step) (by rw [hu64]; omega))
    rw [hs, bind_ok, hsum, bind_ok]
    split
    · obtain ⟨cut, hcut, hcutv, -⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
      have hcut_le : cut.val ≤ seq.LIMIT.val := by
        rw [hcutv, Nat.shiftLeft_eq]
        have h1 : (1#u64 : U64).val = 1 := rfl
        have h31 : (31#i32 : I32).toNat = 31 := by decide
        have hsz : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
        rw [h1, h31, hsz]
        simp [seq.LIMIT]
      obtain ⟨near, hnear, _⟩ := ok_of_spec
        (UScalar.sub_spec (x := seq.LIMIT) (y := cut) hcut_le)
      rw [hcut, bind_ok, hnear, bind_ok]
      split
      · obtain ⟨offered, run, shape⟩ :=
          window_offered_near_limit_ok bR bM eR eM c room hsh nextLimit
        refine ⟨offered, run, ?_⟩
        rcases shape with rfl | ⟨value, bound⟩
        · exact Or.inr (Or.inl hrv)
        · exact Or.inr (Or.inr ⟨value, bound.trans_eq hrv⟩)
      · exact ⟨room, rfl, Or.inr (Or.inl hrv)⟩
    · exact ⟨kept, rfl, Or.inl hkv⟩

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
  unfold user.Conn.receive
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
        (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
  unfold user.Conn.consume_cold
  simp only [lift, bind_ok]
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
  rw [hheld, bind_ok, hi2, bind_ok]
  have hi2_eq : i2.val = c.incarnation.recv.next.val - (c.recv_buffer.len.val + if c.incarnation.recv.fin then 1 else 0) := by
    rw [hi2v, hheldv, hb_len, hb_fin]
  by_cases hge : i2 >= c.incarnation.recv.urgent
  · have hgev : c.incarnation.recv.urgent.val ≤ i2.val := hge
    simp only [hge, ↓reduceIte]
    obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM
      { c with incarnation.recv_cold := { c.incarnation.recv_cold with consumed := i2, urgent_signaled := false } }
    refine ⟨c', hc', ?_, hdef, ?_, ?_, ?_, ?_, ?_, (have h := refresh_cold_mask_lim bR bM eR eM _ c' hc'; h),
      (have h := refresh_cold_mask_iw bR bM eR eM _ c' hc'; h)⟩
    · rw [hc'eq]
    · rw [hc'eq]; exact hi2_eq
    · rw [hc'eq]
    · rw [hc'eq]
    · rw [hc'eq]; simp [hgev]
    · rw [hc'eq]
  · have hlt : ¬ c.incarnation.recv.urgent.val ≤ i2.val := hge
    simp only [hge, ↓reduceIte]
    refine ⟨{ c with incarnation.recv_cold := { c.incarnation.recv_cold with consumed := i2 } }, rfl, rfl, rfl, hi2_eq, rfl, rfl, ?_, rfl, rfl, rfl⟩
    simp [hlt]

theorem user_consume_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (count : Usize)
    (hwf : RingWf lw c.recv_buffer)
    (hw : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hsh : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨ c.incarnation.state = .FinWait2 →
      c.incarnation.agreed.receive_shift.val ≤ 14)
    (hlimit : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨ c.incarnation.state = .FinWait2 →
      c.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ c', user.Conn.consume bR bM eR eM c count = ok c' ∧
      c' = { c with
        recv_buffer := c'.recv_buffer
        incarnation.recv_cold := c'.incarnation.recv_cold
        incarnation.cold_mask := c'.incarnation.cold_mask
        owes := c'.owes
        incarnation.ack_owed := c'.incarnation.ack_owed } ∧
      RingWf lw c'.recv_buffer ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.len.val = c.recv_buffer.len.val - min count.val c.recv_buffer.len.val ∧
      ringBytes lw c'.recv_buffer =
        (ringBytes lw c.recv_buffer).drop (min count.val c.recv_buffer.len.val) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_IW.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) ∧
      (c.owes = true → c'.owes = true) ∧
      (c.incarnation.ack_owed = true → c'.incarnation.ack_owed = true) ∧
      (c.incarnation.ack_owed = false → c'.incarnation.ack_owed = true →
        0 < min count.val c.recv_buffer.len.val ∧
        c.incarnation.recv.edge.val - c.incarnation.recv.next.val <
          wndScaled
            (wndOf ((lw.view c.recv_buffer.storage).length - c'.recv_buffer.len.val)
              (c.incarnation.recv.edge.val - c.incarnation.recv.next.val) c.incarnation.recv.next.val
              c.incarnation.agreed.receive_shift.val
              (min (((lw.view c.recv_buffer.storage).length + 1) / 2) c.incarnation.agreed.send_mss.val))
            c.incarnation.agreed.receive_shift.val) := by
  unfold user.Conn.consume
  obtain ⟨freed, hfr, hfv⟩ : ∃ freed : Usize,
      (if count < c.recv_buffer.len then ok count else ok c.recv_buffer.len : Result Usize) =
        ok freed ∧ freed.val = min count.val c.recv_buffer.len.val := by
    by_cases hcl : count < c.recv_buffer.len
    · refine ⟨count, by simp [hcl], ?_⟩
      have : count.val < c.recv_buffer.len.val := hcl
      omega
    · refine ⟨c.recv_buffer.len, by simp [hcl], ?_⟩
      have : ¬ count.val < c.recv_buffer.len.val := hcl
      omega
  rw [hfr, bind_ok]
  have hbuf_step : ∃ r,
      (if (count >= c.recv_buffer.len) && (c.early.len = 0#usize) then
        ring.Ring.clear bR bM c.recv_buffer
       else ring.Ring.consume bR bM c.recv_buffer count) = ok r ∧
      RingWf lw r ∧
      r.storage = c.recv_buffer.storage ∧
      r.len.val = c.recv_buffer.len.val - min count.val c.recv_buffer.len.val ∧
      ringBytes lw r = (ringBytes lw c.recv_buffer).drop (min count.val c.recv_buffer.len.val) := by
    by_cases hclr : ((count >= c.recv_buffer.len) && (c.early.len = 0#usize)) = true
    · simp only [hclr, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hclr
      have hge : c.recv_buffer.len.val ≤ count.val := hclr.1
      obtain ⟨r, hr, hst, -, hlen0, hwf', hrb⟩ := ring_clear_spec lw c.recv_buffer hwf
      refine ⟨r, hr, hwf', hst, by rw [hlen0]; have h0 : (0#usize).val = 0 := rfl; omega, ?_⟩
      rw [hrb]
      by_cases hcap0 : (lw.view c.recv_buffer.storage).length = 0
      · simp [ringBytes, ringSlice, show (lw.view c.recv_buffer.storage).val.length = 0 from hcap0]
      · have hpos : 0 < (lw.view c.recv_buffer.storage).val.length := Nat.pos_of_ne_zero hcap0
        rw [List.drop_eq_nil_of_le (by rw [ringBytes, ringSlice_length _ _ _ hpos]; omega)]
    · simp only [hclr, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r, hr, hst, hwf', hlen', -, hrb⟩ := ring_consume_spec lw c.recv_buffer count hwf
      exact ⟨r, hr, hwf', hst, hlen', hrb⟩
  obtain ⟨r, hr, hwf_r, hst_r, hlen_r, hrb_r⟩ := hbuf_step
  rw [hr, bind_ok]
  simp only [lift, bind_ok]
  set c0 : conn.Conn B E := { c with recv_buffer := r }
  have hc1_step : ∃ c1,
      (if (c.incarnation.cold_mask &&& conn.COLD_RX) != 0#u8 then user.Conn.consume_cold bR bM eR eM c0 else ok c0) = ok c1 ∧
      c1 = { c0 with incarnation.recv_cold := c1.incarnation.recv_cold, incarnation.cold_mask := c1.incarnation.cold_mask } ∧
      (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c1.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) ∧
      (c1.incarnation.cold_mask.val &&& conn.COLD_IW.val) = (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
    by_cases hcold : ((c.incarnation.cold_mask &&& conn.COLD_RX) != 0#u8) = true
    · simp only [hcold, ↓reduceIte]
      obtain ⟨c1, hc1, hc1eq, hdef, -, -, -, -, -, hlim, hiw⟩ := user_consume_cold_spec bR bM eR eM c0
        (by show r.len.val ≤ Usize.max / 2; have := hwf_r.1; have := hwf_r.2.1; omega)
      exact ⟨c1, hc1, hc1eq, hdef, hlim, hiw⟩
    · simp only [hcold, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c0, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨c1, hc1, hc1eq, hdef1, hlim1, hiw1⟩ := hc1_step
  rw [hc1, bind_ok]
  have hc1_recv : c1.incarnation.recv = c0.incarnation.recv := by rw [hc1eq]
  have hc1_buffer : c1.recv_buffer = c0.recv_buffer := by rw [hc1eq]
  have hc1_st : c1.incarnation.state = c.incarnation.state := by rw [hc1eq]
  have hc1_owes : c1.owes = c.owes := by rw [hc1eq]
  have hc1_ack : c1.incarnation.ack_owed = c.incarnation.ack_owed := by rw [hc1eq]
  obtain ⟨off, hoff, hoffv⟩ := receive_window_spec bR bM eR eM c1
  rw [hoff, bind_ok]
  have hcap_eq : ring.Ring.capacity bR bM c1.recv_buffer = ok (Slice.len (lw.view c1.recv_buffer.storage)) := by
    unfold ring.Ring.capacity; rw [lw.as_ref, bind_ok]
  rw [hcap_eq, bind_ok]
  have hstep {α β : Type} {m : Result α} {a : α} {f : α → Result β} (hm : m = ok a) :
      Std.bind m f = f a := by rw [hm, bind_ok]
  rw [hstep (a := (c1.incarnation.state, match c1.incarnation.state with | .Established | .FinWait1 | .FinWait2 => true | _ => false))
    (by cases c1.incarnation.state <;> rfl)]
  simp only [uncurry_apply_pair]
  by_cases hsync : (match c1.incarnation.state with | .Established | .FinWait1 | .FinWait2 => true | _ => false) = true
  swap
  · have quiet : (match c1.incarnation.state with | .Established | .FinWait1 | .FinWait2 => true | _ => false) = false := by
      cases state : c1.incarnation.state <;> simp [state] at hsync ⊢
    simp only [quiet, Bool.false_eq_true, ↓reduceIte]
    refine ⟨c1, rfl, by rw [hc1eq], by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
      by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
      fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h,
      fun h0 h1 => by rw [hc1_ack] at h1; rw [h0] at h1; cases h1⟩
  simp only [hsync, ↓reduceIte]
  have receives : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 := by
    rw [← hc1_st]
    cases state : c1.incarnation.state <;> simp [state] at hsync ⊢
  by_cases hfz : freed > 0#usize
  swap
  · simp only [hfz, Bool.false_eq_true, ↓reduceIte]
    refine ⟨c1, rfl, by rw [hc1eq], by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
      by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
      fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h,
      fun h0 h1 => by rw [hc1_ack] at h1; rw [h0] at h1; cases h1⟩
  simp only [hfz, ↓reduceIte]
  have hfreed_pos : 0 < min count.val c.recv_buffer.len.val := by
    rw [← hfv]; exact hfz
  have hsh := hsh receives
  have hoff_le : off.val ≤ 1073741824 := by rw [hoffv, hc1_recv]; exact hw
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := off) (by
      have h2 : (2#u64).val = 2 := by decide
      rw [h64, h2]; omega))
  rw [hi2, bind_ok]
  set cap64 := UScalar.cast .U64 (Slice.len (lw.view c1.recv_buffer.storage))
  by_cases hle : i2 <= cap64
  · simp only [hle, ↓reduceIte]
    have hc1_sh : c1.incarnation.agreed.receive_shift = c.incarnation.agreed.receive_shift := by rw [hc1eq]
    have hc1_mss : c1.incarnation.agreed.send_mss = c.incarnation.agreed.send_mss := by rw [hc1eq]
    have hsh64 : c1.incarnation.agreed.receive_shift.val < 64 := by rw [hc1_sh]; omega
    obtain ⟨next, hnext, hnextv⟩ := window_offered_val eR eM lw c1
      (by rw [hc1_buffer]; exact hwf_r) (by rw [hc1_recv]; exact hw) (by rw [hc1_sh]; exact hsh)
      (by rw [hc1_recv]; exact hlimit receives)
    obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec
      (U64.ShiftRight_spec next c1.incarnation.agreed.receive_shift hsh64)
    obtain ⟨i4, hi4, hi4v⟩ := min64_spec i3 65535#u64
    obtain ⟨sc, hsc, hscv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec i4 c1.incarnation.agreed.receive_shift (UScalar.size .U64)
        (by simp only [UScalarTy.numBits]; exact hsh64) rfl)
    have hsc_val : sc.val =
        (min (next.val >>> c.incarnation.agreed.receive_shift.val) 65535) <<<
          c.incarnation.agreed.receive_shift.val := by
      have hsz64 : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
      have hi4_le : i4.val ≤ 65535 := by rw [hi4v]; exact Nat.min_le_right _ _
      have hpow_le : 2 ^ c1.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
        Nat.pow_le_pow_right (by decide) (by rw [hc1_sh]; exact hsh)
      have hlt64 : i4.val <<< c1.incarnation.agreed.receive_shift.val < 2 ^ 64 := by
        rw [Nat.shiftLeft_eq]
        calc i4.val * 2 ^ c1.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hi4_le hpow_le
          _ < 2 ^ 64 := by decide
      rw [hscv, hsz64, Nat.mod_eq_of_lt hlt64, hi4v, hi3v, hc1_sh]
      rfl
    erw [hnext, bind_ok, hi3, bind_ok, hi4, bind_ok, hsc, bind_ok]
    by_cases hgt : sc > off
    · simp only [hgt, ↓reduceIte]
      have hsc_gt : c.incarnation.recv.edge.val - c.incarnation.recv.next.val < sc.val := by
        have : off.val < sc.val := hgt
        rw [hoffv, hc1_recv] at this; exact this
      refine ⟨{ c1 with owes := true, incarnation.ack_owed := true }, rfl, by rw [hc1eq],
        by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
        by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
        fun _ => rfl, fun _ => rfl, fun _ _ => ⟨hfreed_pos, by
          dsimp only
          rw [hc1_buffer]
          have hsc_eq : sc.val = wndScaled next.val c.incarnation.agreed.receive_shift.val := hsc_val
          rw [hsc_eq, hnextv] at hsc_gt
          simpa only [hc1_buffer, hc1_recv, hc1_sh, hc1_mss, c0, hst_r] using hsc_gt⟩⟩
    · simp only [hgt, ↓reduceIte]
      refine ⟨c1, rfl, by rw [hc1eq], by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
        by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
        fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h,
        fun h0 h1 => by rw [hc1_ack] at h1; rw [h0] at h1; cases h1⟩
  · simp only [hle, ↓reduceIte]
    refine ⟨c1, rfl, by rw [hc1eq], by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
      by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
      fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h,
      fun h0 h1 => by rw [hc1_ack] at h1; rw [h0] at h1; cases h1⟩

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
  unfold user.Conn.send_refusal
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
  unfold user.Conn.send_past_limit ring.Ring.capacity
  rw [lw.as_ref, bind_ok]
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hc := cast_usize_u64 (Slice.len (lw.view c.send_buffer.storage))
  rw [Slice.len_val] at hc
  have hmax : UScalar.max .U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hl : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hcy : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  rw [decide_eq_false_iff_not]
  show ¬ (seq.LIMIT.val ≤ _) ↔ _
  rw [core.num.U64.saturating_add_val_eq, core.num.U64.saturating_add_val_eq,
    core.num.U64.saturating_add_val_eq, hc, hmax]
  have h4 : (4#u64 : U64).val = 4 := rfl
  rw [h4]
  omega

theorem user_send_data_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (data : Slice U8) (urgent : Bool)
    (hwf : RingWf lw c.send_buffer) :
    ∃ res c', user.Conn.send_data bR bM eR eM c data urgent = ok (res, c') ∧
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
            (lw.view c.send_buffer.storage).length - c.send_buffer.len.val < data.length)))) ∧
      (res = .Ok () →
        user.Conn.send_refusal c = ok none ∧
        data.length ≤ (lw.view c.send_buffer.storage).length - c.send_buffer.len.val ∧
        c.incarnation.send.una.val + (lw.view c.send_buffer.storage).length + 4 + seq.CYCLE.val <
          seq.LIMIT.val ∧
        c' = { c with
          owes := true
          send_buffer := c'.send_buffer
          incarnation.send_cold := { c.incarnation.send_cold with
            urgent := c'.incarnation.send_cold.urgent
            urgent_active := c'.incarnation.send_cold.urgent_active }
          incarnation.cold_mask := c'.incarnation.cold_mask } ∧
        c'.send_buffer.start = c.send_buffer.start ∧
        c'.send_buffer.len.val = c.send_buffer.len.val + data.length ∧
        ringBytes lw c'.send_buffer = ringBytes lw c.send_buffer ++ data.val ∧
        (urgent = false → c'.incarnation.send_cold = c.incarnation.send_cold ∧ c'.incarnation.cold_mask = c.incarnation.cold_mask) ∧
        (urgent = true →
          c'.incarnation.send_cold.urgent_active = decide (0 < c'.send_buffer.len.val) ∧
          c'.incarnation.send_cold.urgent =
            core.num.U64.saturating_add
              (if c.incarnation.send.una >= core.num.U64.saturating_add c.incarnation.send.iss 1#u64
               then c.incarnation.send.una else core.num.U64.saturating_add c.incarnation.send.iss 1#u64)
              (UScalar.cast .U64 c'.send_buffer.len))) := by
  unfold user.Conn.send_data
  obtain ⟨o, ho, -, -, -, -⟩ := user_send_refusal_spec c
  rw [ho, bind_ok]
  cases o with
  | some e =>
    refine ⟨.Err e, c, rfl, hwf, rfl, rfl, rfl,
      fun e' he' => ⟨rfl, Or.inl (by cases he'; rfl)⟩,
      fun hok => by cases hok⟩
  | none =>
    obtain ⟨pl, hpl, hplv⟩ := user_send_past_limit_spec eR eM lw c
    rw [hpl, bind_ok]
    rcases Bool.eq_false_or_eq_true pl with rfl | rfl
    · have hpast : seq.LIMIT.val ≤ c.incarnation.send.una.val + (lw.view c.send_buffer.storage).length + 4 +
          seq.CYCLE.val := by
        have := hplv; simp only [Bool.true_eq_false, false_iff, not_lt] at this; exact this
      simp only [↓reduceIte]
      exact ⟨.Err .InsufficientResources, c, rfl, hwf, rfl, rfl, rfl,
        fun e' he' => ⟨rfl, Or.inr ⟨trivial, by cases he'; rfl, Or.inl hpast⟩⟩,
        fun hok => by cases hok⟩
    have hlim : c.incarnation.send.una.val + (lw.view c.send_buffer.storage).length + 4 + seq.CYCLE.val <
        seq.LIMIT.val := hplv.mp rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨rm, hrm, hrmv⟩ := ring_room_spec lw c.send_buffer hwf
    rw [hrm, bind_ok]
    by_cases hgt : Slice.len data > rm
    · have hgtv : (lw.view c.send_buffer.storage).length - c.send_buffer.len.val < data.length := by
        have : rm.val < (Slice.len data).val := hgt
        rw [Slice.len_val, hrmv] at this; exact this
      simp only [hgt, ↓reduceIte]
      refine ⟨.Err .InsufficientResources, c, rfl, hwf, rfl, rfl, rfl,
        fun e' he' => ⟨rfl, Or.inr ⟨trivial, by cases he'; rfl, Or.inr hgtv⟩⟩,
        fun hok => by cases hok⟩
    · have hle : data.length ≤ (lw.view c.send_buffer.storage).length - c.send_buffer.len.val := by
        have : ¬ rm.val < (Slice.len data).val := hgt
        rw [Slice.len_val, hrmv] at this; omega
      simp only [hgt, ↓reduceIte]
      obtain ⟨taken, r', hwr, hwf', hcap', htakv, hst', hlen', hrb', -⟩ :=
        ring_write_spec lw c.send_buffer data hwf
      have htak_eq : taken.val = data.length := by omega
      have htake_all : data.val.take taken.val = data.val :=
        List.take_of_length_le (Nat.le_of_eq htak_eq.symm)
      simp only [hwr, bind_ok, uncurry_apply_pair]
      cases urgent with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨.Ok (), { c with owes := true, send_buffer := r' }, rfl,
          hwf', hcap', rfl, rfl, (fun _ h => by cases h), fun _ => ?_⟩
        refine ⟨trivial, hle, hlim, rfl, hst', by show r'.len.val = c.send_buffer.len.val + data.length; omega,
          by rw [hrb', htake_all], fun _ => ⟨rfl, rfl⟩, (fun h => by cases h)⟩
      | true =>
        simp only [↓reduceIte, lift, bind_ok]
        set i2 := core.num.U64.saturating_add c.incarnation.send.iss 1#u64
        obtain ⟨text_start, hts, htsv⟩ := max64_spec c.incarnation.send.una i2
        have hts_val : text_start = if c.incarnation.send.una >= i2 then c.incarnation.send.una else i2 := by
          apply UScalar.eq_of_val_eq
          by_cases hge : c.incarnation.send.una >= i2
          · have : i2.val ≤ c.incarnation.send.una.val := hge; simp only [hge, ↓reduceIte]; omega
          · have : ¬ i2.val ≤ c.incarnation.send.una.val := hge; simp only [hge, ↓reduceIte]; omega
        set endU := core.num.U64.saturating_add text_start (UScalar.cast .U64 r'.len)
        obtain ⟨c1, hc1, hc1eq, hdef1⟩ := refresh_cold_mask_spec bR bM eR eM
          { c with
            owes := true
            send_buffer := r'
            incarnation.send_cold := { c.incarnation.send_cold with urgent := endU, urgent_active := (r'.len > 0#usize) } }
        rw [hts, bind_ok, hc1, bind_ok]
        refine ⟨.Ok (), c1, rfl, by rw [hc1eq]; exact hwf', by rw [hc1eq]; exact hcap', hdef1,
          (have h := refresh_cold_mask_lim bR bM eR eM _ c1 hc1; h), (fun _ h => by cases h), fun _ => ?_⟩
        refine ⟨trivial, hle, hlim, ?_, ?_, ?_, ?_, (fun h => by cases h), fun _ => ?_⟩
        · rw [hc1eq]
        · rw [hc1eq]; exact hst'
        · rw [hc1eq]; show r'.len.val = c.send_buffer.len.val + data.length; omega
        · rw [hc1eq, hrb', htake_all]
        · rw [hc1eq]; exact ⟨by show decide ((0#usize).val < r'.len.val) = decide (0 < r'.len.val); rfl, by rw [← hts_val]⟩

/-! ## `Tcp.host_receive` and `Tcp.host_send` -/

theorem tcp_host_receive_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (out : Slice U8)
    (hwf : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.recv_buffer ∧
      (row.incarnation.state ≠ .Closed → row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824) ∧
      (row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 →
        row.incarnation.agreed.receive_shift.val ≤ 14 ∧ row.recv.next.val ≤ seq.LIMIT.val - 2)) :
    ∃ ans s' out', Tcp.host_receive mem s now nm out = ok (ans, s', out') ∧
      s'.clock = s.clock ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      out'.length = out.length ∧
      (∀ i, i ≠ nm.row →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
      (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none →
        ans = .Refused .ConnectionDoesNotExist ∧ s' = s ∧ out' = out) ∧
      (∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) →
        (row.generation ≠ nm.generation →
          ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some row)) ∧
        (row.generation = nm.generation →
          let now' := if now > row.now then now else row.now
          (row.incarnation.state = .Closed →
            ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
              ok (some { row with now := now' })) ∧
          (row.incarnation.state ≠ .Closed → row.recv_buffer.len.val = 0 →
            (row.incarnation.recv.fin = true ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck ∨ row.incarnation.state = .TimeWait) →
            ans = .Refused .ConnectionClosing ∧ out' = out ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
              ok (some { row with now := now' })) ∧
          (row.incarnation.state ≠ .Closed →
            (0 < row.recv_buffer.len.val ∨
              (row.incarnation.recv.fin = false ∧ row.incarnation.state ≠ .Closing ∧ row.incarnation.state ≠ .LastAck ∧ row.incarnation.state ≠ .TimeWait)) →
            ∃ n row', ans = .Received n ∧
              n.val = min out.length row.recv_buffer.len.val ∧
              out'.val.take n.val = (ringBytes (bufLaw laws) row.recv_buffer).take n.val ∧
              user.Conn.consume
                mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                { row with now := now' } n = ok row' ∧
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                ok (some row')))) := by
  unfold Tcp.host_receive
  obtain ⟨o, back, hrow, hmut⟩ := laws.rows.1 s.rows nm.row
  simp only [hmut, bind_ok, uncurry_apply_pair]
  cases o with
  | none =>
    have hback_id : back none = s.rows := laws.rows.2.2.2 s.rows nm.row back hmut
    have hs_eq : ({ s with rows := back none } : Tcp M Bf Rn Rw Ow) = s := by rw [hback_id]
    refine ⟨.Refused .ConnectionDoesNotExist, s, out, by rw [hs_eq],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ => ⟨rfl, rfl, rfl⟩,
      fun row hr => by rw [hrow] at hr; cases ok_inj hr⟩
  | some row =>
    have hrow_inj : ∀ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) → r = row := by
      intro r hr; rw [hrow] at hr; exact (Option.some.inj (ok_inj hr)).symm
    by_cases hgen : row.generation ≠ nm.generation
    · have hne_b : (row.generation != nm.generation) = true := by simp [hgen]
      simp only [hne_b, ↓reduceIte]
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row
      refine ⟨.Refused .ConnectionDoesNotExist, { s with rows := back (some row) }, out, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt, rfl,
        (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
        (fun hn => by rw [hrow] at hn; cases ok_inj hn),
        fun r hr => by
          obtain rfl := hrow_inj r hr
          exact ⟨fun _ => ⟨rfl, rfl, by rw [hread nm.row]; simp⟩, fun heq => absurd heq hgen⟩⟩
    · have hgen_eq : row.generation = nm.generation := Classical.not_not.mp hgen
      have hne_b : (row.generation != nm.generation) = false := by simp [hgen_eq]
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
      let now' : U64 := if now > row.now then now else row.now
      have hnow_eq : (if now > row.now then ok now else ok row.now) = ok now' := by
        by_cases h : now > row.now <;> simp [now', h]
      rw [hnow_eq, bind_ok]
      obtain ⟨rec, hrec, hrec_dne, hrec_pos, hrec_cl, hrec_ok⟩ := user_receive_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := now' }
      simp only [hrec, bind_ok]
      cases hrc : rec with
      | DoesNotExist =>
        have hst_cl : row.incarnation.state = .Closed := by
          by_contra hne
          by_cases hp : 0 < row.recv_buffer.len.val
          · have := hrec_pos hne hp; rw [hrc] at this; cases this
          · have h0 : row.recv_buffer.len.val = 0 := by omega
            by_cases hor : row.incarnation.recv.fin = true ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck ∨ row.incarnation.state = .TimeWait
            · have := hrec_cl hne h0 hor; rw [hrc] at this; cases this
            · push Not at hor
              have hf : row.incarnation.recv.fin = false := Bool.eq_false_iff.mpr hor.1
              have := hrec_ok hne h0 hf hor.2.1 hor.2.2.1 hor.2.2.2
              rw [hrc] at this; cases this
        obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut { row with now := now' }
        refine ⟨.Refused .ConnectionDoesNotExist, { s with rows := back (some { row with now := now' }) }, out,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt, rfl,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨fun _ => ⟨rfl, rfl, by rw [hread nm.row]; simp [now']⟩,
               fun hne _ _ => absurd hst_cl hne,
               fun hne _ => absurd hst_cl hne⟩⟩⟩
      | Closing =>
        have hne_cl : row.incarnation.state ≠ .Closed := fun hc => by
          have := hrec_dne hc; rw [hrc] at this; cases this
        have h0 : row.recv_buffer.len.val = 0 := by
          by_contra hp
          have := hrec_pos hne_cl (Nat.pos_of_ne_zero hp); rw [hrc] at this; cases this
        have hclosing_cond : row.incarnation.recv.fin = true ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck ∨ row.incarnation.state = .TimeWait := by
          by_contra hnot; push Not at hnot
          have hf : row.incarnation.recv.fin = false := Bool.eq_false_iff.mpr hnot.1
          have := hrec_ok hne_cl h0 hf hnot.2.1 hnot.2.2.1 hnot.2.2.2
          rw [hrc] at this; cases this
        obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut { row with now := now' }
        refine ⟨.Refused .ConnectionClosing, { s with rows := back (some { row with now := now' }) }, out,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt, rfl,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨fun hc => absurd hc hne_cl,
               fun _ _ _ => ⟨rfl, rfl, by rw [hread nm.row]; simp [now']⟩,
               fun _ hor => False.elim (hor.elim (fun hp => by omega) (fun ⟨hf, h1, h2, h3⟩ =>
                 by rcases hclosing_cond with h | h | h | h
                    · rw [hf] at h; cases h
                    · exact h1 h
                    · exact h2 h
                    · exact h3 h))⟩⟩⟩
      | Ready =>
        have hne_cl : row.incarnation.state ≠ .Closed := fun hc => by
          have := hrec_dne hc; rw [hrc] at this; cases this
        have hready_cond : 0 < row.recv_buffer.len.val ∨
            (row.incarnation.recv.fin = false ∧ row.incarnation.state ≠ .Closing ∧ row.incarnation.state ≠ .LastAck ∧ row.incarnation.state ≠ .TimeWait) := by
          by_cases hp : 0 < row.recv_buffer.len.val
          · exact Or.inl hp
          · right
            have h0 : row.recv_buffer.len.val = 0 := by omega
            refine ⟨?_, ?_, ?_, ?_⟩
            · cases hf : row.incarnation.recv.fin
              · rfl
              · have := hrec_cl hne_cl h0 (Or.inl hf); rw [hrc] at this; cases this
            · intro h; have := hrec_cl hne_cl h0 (Or.inr (Or.inl h)); rw [hrc] at this; cases this
            · intro h; have := hrec_cl hne_cl h0 (Or.inr (Or.inr (Or.inl h))); rw [hrc] at this; cases this
            · intro h; have := hrec_cl hne_cl h0 (Or.inr (Or.inr (Or.inr h))); rw [hrc] at this; cases this
        obtain ⟨hwf_rx, hwin_rx, hsh_rx⟩ := hwf row hrow
        let n : Usize := if Slice.len out < row.recv_buffer.len then Slice.len out else row.recv_buffer.len
        have hn_eq : (if Slice.len out < row.recv_buffer.len then ok (Slice.len out) else ok row.recv_buffer.len) = ok n := by
          by_cases h : Slice.len out < row.recv_buffer.len <;> simp [n, h]
        have hnv : n.val = min out.length row.recv_buffer.len.val := by
          have hol := Slice.len_val out
          by_cases h : Slice.len out < row.recv_buffer.len
          · have : (Slice.len out).val < row.recv_buffer.len.val := h
            simp only [n, h, ↓reduceIte]; omega
          · have : ¬ (Slice.len out).val < row.recv_buffer.len.val := h
            simp only [n, h, ↓reduceIte]; omega
        obtain ⟨⟨s0, back_out⟩, hs0, hs0v, hs0l, hback_out⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
            { «end» := n } out (by dsimp only; omega))
        dsimp only at hs0v hs0l hback_out
        obtain ⟨s1, hs1, hs1l, hs1v⟩ := ring_read_at_zero_spec (bufLaw laws) row.recv_buffer s0
          hwf_rx (by rw [hs0l]; omega)
        obtain ⟨row1, hcons, -, -, -, -, -, -, -, -, -, -, -⟩ := user_consume_spec
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) { row with now := now' } n hwf_rx (hwin_rx hne_cl)
          (fun state => (hsh_rx state).1) (fun state => (hsh_rx state).2)
        simp only [hn_eq, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs0, hs1, hcons,
          bind_ok, uncurry_apply_pair]
        obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row1
        have hout1_len : (back_out s1).length = out.length := by
          show (back_out s1).val.length = out.val.length; rw [hback_out, setSlice_length]
        have hout1_take : (back_out s1).val.take n.val =
            (ringBytes (bufLaw laws) row.recv_buffer).take n.val := by
          rw [hback_out, CodecMeaning.setSlice_eq out.val s1.val 0
            (by show 0 + s1.length ≤ out.length; rw [hs1l, hs0l]; omega)]
          simp only [List.append_assoc, List.take_zero, List.nil_append, Nat.zero_add]
          rw [List.take_append_of_le_length (by show n.val ≤ s1.length; rw [hs1l, hs0l]),
              List.take_of_length_le (by show s1.length ≤ n.val; rw [hs1l, hs0l]),
              hs1v, hs0l]
        refine ⟨.Received n, { s with rows := back (some row1) }, back_out s1, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt, hout1_len,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨fun hc => absurd hc hne_cl,
               fun _ h0 hor => False.elim (hready_cond.elim (fun hp => by omega) (fun ⟨hf, h1, h2, h3⟩ =>
                 by rcases hor with h | h | h | h
                    · rw [hf] at h; cases h
                    · exact h1 h
                    · exact h2 h
                    · exact h3 h)),
               fun _ _ => ⟨n, row1, rfl, hnv, hout1_take, hcons, by rw [hread nm.row]; simp⟩⟩⟩⟩

theorem tcp_host_send_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8) (urgent : Bool)
    (hwf : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer) :
    ∃ ans s', Tcp.host_send mem s now nm data urgent = ok (ans, s') ∧
      s'.clock = s.clock ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ i, i ≠ nm.row →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
      (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none →
        ans = .Refused .ConnectionDoesNotExist ∧ s' = s) ∧
      (∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) →
        (row.generation ≠ nm.generation →
          ans = .Refused .ConnectionDoesNotExist ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some row)) ∧
        (row.generation = nm.generation →
          let now' := if now > row.now then now else row.now
          ∃ res row',
            user.Conn.send_data
              mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              { row with now := now' } data urgent = ok (res, row') ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some row') ∧
            (res = .Ok () → ans = .Taken) ∧
            (∀ e, res = .Err e → ∃ te, tcp_error_of e = ok te ∧ ans = .Refused te))) := by
  unfold Tcp.host_send
  obtain ⟨o, back, hrow, hmut⟩ := laws.rows.1 s.rows nm.row
  simp only [hmut, bind_ok, uncurry_apply_pair]
  cases o with
  | none =>
    have hback_id : back none = s.rows := laws.rows.2.2.2 s.rows nm.row back hmut
    have hs_eq : ({ s with rows := back none } : Tcp M Bf Rn Rw Ow) = s := by rw [hback_id]
    refine ⟨.Refused .ConnectionDoesNotExist, s, by rw [hs_eq],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun row hr => by rw [hrow] at hr; cases ok_inj hr⟩
  | some row =>
    have hrow_inj : ∀ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) → r = row := by
      intro r hr; rw [hrow] at hr; exact (Option.some.inj (ok_inj hr)).symm
    by_cases hgen : row.generation ≠ nm.generation
    · have hne_b : (row.generation != nm.generation) = true := by simp [hgen]
      simp only [hne_b, ↓reduceIte]
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row
      refine ⟨.Refused .ConnectionDoesNotExist, { s with rows := back (some row) }, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
        (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
        (fun hn => by rw [hrow] at hn; cases ok_inj hn),
        fun r hr => by
          obtain rfl := hrow_inj r hr
          exact ⟨fun _ => ⟨rfl, by rw [hread nm.row]; simp⟩, fun heq => absurd heq hgen⟩⟩
    · have hgen_eq : row.generation = nm.generation := Classical.not_not.mp hgen
      have hne_b : (row.generation != nm.generation) = false := by simp [hgen_eq]
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
      let now' : U64 := if now > row.now then now else row.now
      have hnow_eq : (if now > row.now then ok now else ok row.now) = ok now' := by
        by_cases h : now > row.now <;> simp [now', h]
      rw [hnow_eq, bind_ok]
      obtain ⟨res, row', hsd, -, -, -, -, -, -⟩ := user_send_data_spec
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) { row with now := now' } data urgent (hwf row hrow)
      simp only [hsd, bind_ok, uncurry_apply_pair]
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row'
      cases res with
      | Ok u =>
        cases u
        refine ⟨.Taken, { s with rows := back (some row') }, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            exact ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨.Ok (), row', hsd, by rw [hread nm.row]; simp, fun _ => rfl, (fun _ h => by cases h)⟩⟩⟩
      | Err e =>
        have hte : ∃ te, tcp_error_of e = ok te := by cases e <;> exact ⟨_, rfl⟩
        obtain ⟨te, hte_eq⟩ := hte
        simp only [hte_eq, bind_ok]
        refine ⟨.Refused te, { s with rows := back (some row') }, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            exact ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨.Err e, row', hsd, by rw [hread nm.row]; simp,
               (fun h => by cases h),
               fun e' he' => by cases he'; exact ⟨te, hte_eq, rfl⟩⟩⟩⟩

#print axioms min64_spec
#print axioms max64_spec
#print axioms timers_settle_spec
#print axioms set_ack_spec
#print axioms refresh_cold_mask_spec
#print axioms receive_window_spec
#print axioms conn_room_spec
#print axioms update_step_spec
#print axioms user_receive_spec
#print axioms user_consume_cold_spec
#print axioms user_consume_spec
#print axioms user_send_refusal_spec
#print axioms user_send_data_spec
#print axioms tcp_host_receive_spec
#print axioms tcp_host_send_spec

/-! ## Companion `ColdMaskSound`, `recv_cold`, and `Tcp.step_clock` specs -/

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
  unfold user.Conn.consume_cold at h
  simp only [lift, bind_ok] at h
  obtain ⟨held, hheld, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  by_cases hge : i2 >= c.incarnation.recv.urgent
  · simp only [hge, ↓reduceIte] at h
    exact refresh_cold_mask_sound bR bM eR eM _ c' h
  · simp only [hge, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact hcm

theorem user_consume_urgent_and_cold {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E) (count : Usize)
    (hwf : RingWf lw c.recv_buffer)
    (h : user.Conn.consume bR bM eR eM c count = ok c')
    (hcm : ColdMaskSound c) :
    ColdMaskSound c' ∧
    (0 < c.early.len.val → 0 < (lw.view c.recv_buffer.storage).length →
      c'.recv_buffer.start.val =
        (c.recv_buffer.start.val + min count.val c.recv_buffer.len.val) %
          (lw.view c.recv_buffer.storage).length) ∧
    (c.incarnation.recv_cold.urgent_signaled = false → c'.incarnation.recv_cold.urgent_signaled = false) ∧
    (c.incarnation.recv_cold.urgent_signaled = true →
      c'.incarnation.recv_cold.consumed.val =
        c'.incarnation.recv.next.val - (c'.recv_buffer.len.val + if c'.incarnation.recv.fin then 1 else 0) ∧
      c'.incarnation.recv_cold.urgent_signaled =
        (if c.incarnation.recv.urgent.val ≤ c'.incarnation.recv_cold.consumed.val then false else true)) ∧
    c'.incarnation.recv_cold.ts_recent_at = c.incarnation.recv_cold.ts_recent_at ∧
    c'.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold user.Conn.consume at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hr_props : RingWf lw r ∧
      (0 < c.early.len.val → 0 < (lw.view c.recv_buffer.storage).length →
        r.start.val =
          (c.recv_buffer.start.val + min count.val c.recv_buffer.len.val) %
            (lw.view c.recv_buffer.storage).length) := by
    by_cases hclr : ((count >= c.recv_buffer.len) && (c.early.len = 0#usize)) = true
    · simp only [hclr, ↓reduceIte] at hr
      obtain ⟨r0, hr0, -, -, -, hwf0, -⟩ := ring_clear_spec lw c.recv_buffer hwf
      rw [hr0] at hr; obtain rfl := ok_inj hr
      refine ⟨hwf0, fun hearly _ => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hclr
      have h0 : c.early.len.val = 0 := by rw [hclr.2]; rfl
      omega
    · simp only [hclr, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨r0, hr0, -, hwf0, -, hstart0, -⟩ := ring_consume_spec lw c.recv_buffer count hwf
      rw [hr0] at hr; obtain rfl := ok_inj hr
      exact ⟨hwf0, fun _ hcap => hstart0 hcap⟩
  obtain ⟨hwf_r, hstart_r⟩ := hr_props
  set c0 : conn.Conn B E := { c with recv_buffer := r }
  have hcm0 : ColdMaskSound c0 := hcm
  simp only [lift, bind_ok] at h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have hc1_props :
      c1 = { c0 with incarnation.recv_cold := c1.incarnation.recv_cold, incarnation.cold_mask := c1.incarnation.cold_mask } ∧
      ColdMaskSound c1 ∧
      (c.incarnation.recv_cold.urgent_signaled = false → c1.incarnation.recv_cold.urgent_signaled = false) ∧
      (c.incarnation.recv_cold.urgent_signaled = true →
        c1.incarnation.recv_cold.consumed.val =
          c1.incarnation.recv.next.val - (c1.recv_buffer.len.val + if c1.incarnation.recv.fin then 1 else 0) ∧
        c1.incarnation.recv_cold.urgent_signaled =
          (if c.incarnation.recv.urgent.val ≤ c1.incarnation.recv_cold.consumed.val then false else true)) ∧
      c1.incarnation.recv_cold.ts_recent_at = c.incarnation.recv_cold.ts_recent_at ∧
      c1.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
    by_cases hcold : ((c.incarnation.cold_mask &&& conn.COLD_RX) != 0#u8) = true
    · simp only [hcold, ↓reduceIte] at hc1
      obtain ⟨c1', hc1', hc1'eq, -, hcons, -, htsra, hurg, marker, -, -⟩ := user_consume_cold_spec bR bM eR eM c0
        (by show r.len.val ≤ Usize.max / 2; have := hwf_r.1; have := hwf_r.2.1; omega)
      rw [hc1'] at hc1; obtain rfl := ok_inj hc1
      refine ⟨hc1'eq, user_consume_cold_sound bR bM eR eM c0 c1' hc1' hcm0,
        fun huf => by rw [hurg, huf]; split <;> rfl,
        fun hus => ⟨by rw [hc1'eq]; exact hcons, by rw [hurg, hus]⟩, htsra, marker⟩
    · simp only [hcold, Bool.false_eq_true, ↓reduceIte] at hc1
      obtain rfl := ok_inj hc1
      refine ⟨rfl, hcm0, fun huf => huf, fun hus => ?_, rfl, rfl⟩
      exfalso
      have hrx : coldRx c = true := by simp [coldRx, hus]
      have hne : (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) ≠ 0 := hcm.2 hrx
      have hne_u8 : (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
        intro heq; apply hne
        have hv := congrArg UScalar.val heq
        simpa [UScalar.val_and] using hv
      exact hcold (by simp [hne_u8])
  obtain ⟨hc1eq, hcm1, hurg0, hurg1, htsra1, marker⟩ := hc1_props
  obtain ⟨off, -, h⟩ := bind_ok_inv h
  obtain ⟨cap, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨state, sync⟩, hs, h⟩ := bind_ok_inv h
  have hs_eq : state = c1.incarnation.state := by
    cases hx : c1.incarnation.state <;> rw [hx] at hs <;>
      exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hs_eq
  simp only [uncurry_apply_pair] at h
  have hc'_eq : c' = { c1 with owes := c'.owes, incarnation.ack_owed := c'.incarnation.ack_owed } := by
    split at h
    · split at h
      · obtain ⟨i2, -, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          split at h <;> (obtain rfl := ok_inj h; rfl)
        · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  have hcm' : ColdMaskSound c' := by
    have htx : coldTx c' = coldTx c1 := by rw [hc'_eq]; rfl
    have hrx : coldRx c' = coldRx c1 := by rw [hc'_eq]; rfl
    have hmask : c'.cold_mask = c1.cold_mask := by rw [hc'_eq]
    exact ⟨fun h1 => by rw [hmask]; exact hcm1.1 (htx ▸ h1),
           fun h2 => by rw [hmask]; exact hcm1.2 (hrx ▸ h2)⟩
  refine ⟨hcm', ?_, fun huf => by rw [hc'_eq]; exact hurg0 huf, fun hus => ?_, by rw [hc'_eq]; exact htsra1, by rw [hc'_eq]; exact marker⟩
  · intro hearly hcap
    have buffer : c'.recv_buffer = c1.recv_buffer := by rw [hc'_eq]
    have consumed : c1.recv_buffer = c0.recv_buffer := by rw [hc1eq]
    rw [buffer, consumed]
    exact hstart_r hearly hcap
  · have hrc : c'.incarnation.recv_cold = c1.incarnation.recv_cold := by rw [hc'_eq]
    have hrv : c'.incarnation.recv = c1.incarnation.recv := by rw [hc'_eq]
    have buffer : c'.recv_buffer = c1.recv_buffer := by rw [hc'_eq]
    rw [hrc, hrv, buffer]
    exact hurg1 hus

theorem user_send_data_cold_sound {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E) (data : Slice U8) (urgent : Bool)
    (res : core.result.Result Unit user.CallError)
    (_hwf : RingWf lw c.send_buffer)
    (h : user.Conn.send_data bR bM eR eM c data urgent = ok (res, c'))
    (hcm : ColdMaskSound c) :
    ColdMaskSound c' := by
  unfold user.Conn.send_data at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some e =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact hcm
  | none =>
    obtain ⟨pl, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact hcm
    obtain ⟨rm, hrm, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact hcm
    · obtain ⟨⟨_, r'⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases urgent with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact hcm
      | true =>
        simp only [↓reduceIte, lift, bind_ok] at h
        obtain ⟨text_start, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact refresh_cold_mask_sound bR bM eR eM _ c1 hc1

theorem tcp_step_clock_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    let now1 : U64 := if now > s.clock then now else s.clock
    let s1 : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
    Tcp.step_clock mem s now = ok (now1, s1) ∧
    now1.val = max now.val s.clock.val ∧
    s1 = { s with clock := now1 } := by
  intro now1 s1
  rw [TcpLayerStepClock.step_clock_eq]
  by_cases h : now > s.clock
  · have hv : s.clock.val < now.val := h
    have hnow1 : now1 = now := by simp [now1, h]
    have hs1 : s1 = { s with clock := now } := by simp [s1, h]
    refine ⟨by simp [h, hnow1, hs1], ?_, by rw [hnow1, hs1]⟩
    rw [hnow1]; exact (Nat.max_eq_left (Nat.le_of_lt hv)).symm
  · have hv : ¬ s.clock.val < now.val := h
    have hnow1 : now1 = s.clock := by simp [now1, h]
    have hs1 : s1 = s := by simp [s1, h]
    refine ⟨by simp [h, hnow1, hs1], ?_, by rw [hnow1, hs1]⟩
    rw [hnow1]; exact (Nat.max_eq_right (by omega)).symm

#print axioms refresh_cold_mask_sound
#print axioms user_consume_cold_sound
#print axioms user_consume_urgent_and_cold
#print axioms user_send_data_cold_sound
#print axioms tcp_step_clock_spec

end TcpLayerTopDataUser
