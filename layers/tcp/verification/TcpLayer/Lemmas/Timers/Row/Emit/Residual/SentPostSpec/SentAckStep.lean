import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Lemmas.Timers.Min5Perm
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.Room
import TcpLayer.Effect.Conn.UpdateStep
import TcpLayer.Effect.Conn.WindowOffered
import TcpLayer.Effect.Conn.WindowOfferedNearLimit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (SentTup tupToConn sentTupChanged)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emit_open_local_addr emit_open_source_sel_of_no_wildcard
  emit_locAddr_of_consistent emit_isn_non_first_syn emit_isn_seated_at_clock
  reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs sentCore_four_not_tw
  reopenKept_of_emit rowPathCong_after_emit rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section SentPostSpec

/-! # TcpLayerTopTimersRowEmitResidual: SentPost, the extended post-state of output.Conn.sent, and sent_post_spec (one module: the spec restates SentPost's matches) -/

/-! ## Section 2: Extended `output.Conn.sent` Post-State Specification (`SentPostSpec`) -/

open Classical in
noncomputable def sentCwrAfter {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64) : Bool :=
  if row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
    (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
    prevMax.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
    0 < row.incarnation.send.window.val
  then false
  else row.incarnation.ecn.cwr_owed

/-- The Timestamps byte count of `sent` (RFC 7323 section 5.4): with Timestamps on, the text
of `pl` is counted in the millisecond `now`; otherwise the count is kept. -/
def TsSent {B E : Type} (pl : output.Plan) (now : U64) (x y : conn.Conn B E) : Prop :=
  (x.incarnation.agreed.stamps = conn.Stamps.On → 0 < pl.text.val →
    (x.incarnation.send_cold.ts_bytes_at.val < now.val →
      y.incarnation.send_cold.ts_bytes_at = now ∧
      y.incarnation.send_cold.ts_bytes = UScalar.cast .U32 pl.text) ∧
    (now.val ≤ x.incarnation.send_cold.ts_bytes_at.val →
      y.incarnation.send_cold.ts_bytes_at = x.incarnation.send_cold.ts_bytes_at ∧
      y.incarnation.send_cold.ts_bytes =
        core.num.U32.saturating_add x.incarnation.send_cold.ts_bytes (UScalar.cast .U32 pl.text))) ∧
  (x.incarnation.agreed.stamps = conn.Stamps.Off ∨ pl.text = 0#u64 →
    y.incarnation.send_cold.ts_bytes = x.incarnation.send_cold.ts_bytes ∧
    y.incarnation.send_cold.ts_bytes_at = x.incarnation.send_cold.ts_bytes_at)

/-- `TsSent` reads only the stamps and byte count of its first row and the byte count of its second. -/
theorem tsSent_congr {B E : Type} {pl : output.Plan} {now : U64} {x y x' y' : conn.Conn B E}
    (h : TsSent pl now x y) (hst : x'.incarnation.agreed.stamps = x.incarnation.agreed.stamps)
    (hb : x'.incarnation.send_cold.ts_bytes = x.incarnation.send_cold.ts_bytes)
    (ha : x'.incarnation.send_cold.ts_bytes_at = x.incarnation.send_cold.ts_bytes_at)
    (hb' : y'.incarnation.send_cold.ts_bytes = y.incarnation.send_cold.ts_bytes)
    (ha' : y'.incarnation.send_cold.ts_bytes_at = y.incarnation.send_cold.ts_bytes_at) :
    TsSent pl now x' y' := by
  unfold TsSent at h ⊢
  rw [hst, hb, ha, hb', ha']
  exact h

/-- With no text, `TsSent` keeps the count. -/
theorem tsSent_text0 {B E : Type} {pl : output.Plan} {now : U64} {x y : conn.Conn B E}
    (h0 : pl.text = 0#u64) (hb : y.incarnation.send_cold.ts_bytes = x.incarnation.send_cold.ts_bytes)
    (ha : y.incarnation.send_cold.ts_bytes_at = x.incarnation.send_cold.ts_bytes_at) :
    TsSent pl now x y :=
  ⟨fun _ hp => by rw [h0] at hp; exact absurd hp (by decide), fun _ => ⟨hb, ha⟩⟩

/-- The persist probe position across `sent` (`sent_zwp`): kept, or, for a one-octet non-SYN,
non-FIN send at SND.UNA with nothing outstanding (`prevMax` = SND.UNA) into a zero send window,
set to SND.UNA. -/
def ProbeAtSent {B E : Type} (pl : output.Plan) (prevMax : U64) (x y : conn.Conn B E) : Prop :=
  y.incarnation.retrans.probe_at = x.incarnation.retrans.probe_at ∨
  (x.incarnation.send.window = 0#u64 ∧ (pl.flags &&& arrive.SYN) = 0#u8 ∧
    prevMax = x.incarnation.send.una ∧ pl.seq = prevMax ∧ pl.text = 1#u64 ∧
    (pl.flags &&& arrive.FIN) = 0#u8 ∧ y.incarnation.retrans.probe_at = prevMax)

theorem probeAtSent_of_cold {B E : Type} {pl : output.Plan} {prevMax : U64} {x y : conn.Conn B E}
    (h : y.incarnation.retrans.probe_at = x.incarnation.retrans.probe_at ∨
      (x.incarnation.send.window = 0#u64 ∧ (pl.flags &&& arrive.SYN) = 0#u8 ∧
        y.incarnation.retrans.probe_at =
          TcpLayerTopTimersEmitSent.probeAtAfter x.incarnation pl prevMax)) :
    ProbeAtSent pl prevMax x y := by
  rcases h with h | ⟨hw, hs, h⟩
  · exact Or.inl h
  · unfold TcpLayerTopTimersEmitSent.probeAtAfter at h
    split at h
    · rename_i hc
      exact Or.inr ⟨hw, hs, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h⟩
    · exact Or.inl h

theorem probeAtSent_right {B E : Type} {pl : output.Plan} {prevMax : U64} {x y z : conn.Conn B E}
    (h : ProbeAtSent pl prevMax x y)
    (hz : z.incarnation.retrans.probe_at = y.incarnation.retrans.probe_at) :
    ProbeAtSent pl prevMax x z := by
  unfold ProbeAtSent at *
  rw [hz]; exact h

theorem probeAtSent_left {B E : Type} {pl : output.Plan} {prevMax : U64} {x x' y : conn.Conn B E}
    (h : ProbeAtSent pl prevMax x y)
    (hw : x'.incarnation.send.window = x.incarnation.send.window)
    (hu : x'.incarnation.send.una = x.incarnation.send.una)
    (hp : x'.incarnation.retrans.probe_at = x.incarnation.retrans.probe_at) :
    ProbeAtSent pl prevMax x' y := by
  unfold ProbeAtSent at *
  rw [hw, hu, hp]; exact h

/-- Bounds on `conn.Conn.window_offered`: the returned window never exceeds the buffer room
(given `edge - next ≤ room`) and its shifted 16-bit field stays strictly below `LIMIT - 1`. -/
theorem window_offered_bounds {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E)
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (hsh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1) :
    ∃ w : U64,
      conn.Conn.window_offered bR bM eR eM c = ok w ∧
      w.val ≤ (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∧
      c.incarnation.recv.next.val +
        min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 *
          2 ^ c.incarnation.agreed.receive_shift.val < seq.LIMIT.val - 1 ∧
      c.incarnation.recv.next.val + min w.val 65535 < seq.LIMIT.val - 1 := by
  have hsh_lt : c.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  have hpow : 2 ^ c.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by decide) hsh
  have hlim' : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have h65sh : 65535 ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val :=
    Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have hsh_le_self : ∀ n : Nat,
      min (n >>> c.incarnation.agreed.receive_shift.val) 65535 *
        2 ^ c.incarnation.agreed.receive_shift.val ≤ n := by
    intro n
    calc min (n >>> c.incarnation.agreed.receive_shift.val) 65535 *
          2 ^ c.incarnation.agreed.receive_shift.val
        ≤ (n >>> c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val :=
          Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      _ = (n / 2 ^ c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val := by rw [Nat.shiftRight_eq_div_pow]
      _ ≤ n := Nat.div_mul_le_self n _
  have hkept_val : (core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val =
      c.incarnation.recv.edge.val - c.incarnation.recv.next.val :=
    TcpLayerScoreboard.sat_val c.incarnation.recv.edge c.incarnation.recv.next
  have hkept_ok : c.incarnation.recv.next.val +
      min ((core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val >>>
        c.incarnation.agreed.receive_shift.val) 65535 *
        2 ^ c.incarnation.agreed.receive_shift.val < seq.LIMIT.val - 1 := by
    have h1 := hsh_le_self (core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val
    rw [hkept_val] at h1 ⊢
    omega
  rewrite [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq, conn.Conn.room_eq]
  simp only [TcpEffect.sub0_eq, lift, bind_ok, lw.as_ref, TcpEffect.room_lawful lw]
  obtain ⟨rm, hrm, hrmv⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len (lw.view c.recv_buffer.storage)) (y := c.recv_buffer.len)
      (by simpa [Slice.len_val] using hbuf_le))
  rw [hrm, bind_ok]
  simp only [lift, bind_ok]
  have hrm_le : (UScalar.cast .U64 rm).val ≤
      (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    rw [← Slice.len_val, ← hrmv.1, UScalar.cast_val_eq]
    exact Nat.mod_le _ _
  by_cases heq : UScalar.cast .U64 rm = core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next
  · simp only [heq, ↓reduceIte]
    exact ⟨_, rfl, by rw [hkept_val]; exact hedge_room, hkept_ok, by rw [hkept_val]; omega⟩
  · simp only [heq, ↓reduceIte]
    rewrite [conn.Conn.update_step_eq]
    simp only [lw.as_ref, TcpEffect.capacity_lawful lw, bind_ok]
    obtain ⟨half, hhalf, _, hhalf_hi⟩ := ok_of_spec
      (core.num.Usize.div_ceil.spec_bounds (Slice.len (lw.view c.recv_buffer.storage)) 2#usize (by decide))
    rw [hhalf, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨step, hstep, hstepv⟩ := TcpEffect.min64_exists
      (UScalar.cast .U64 half) c.incarnation.agreed.send_mss
    rw [hstep, bind_ok]
    have hhalf_le : (UScalar.cast .U64 half).val ≤ 9223372036854775808 := by
      rw [UScalar.cast_val_eq]
      have hlen_lt : (Slice.len (lw.view c.recv_buffer.storage)).val < 2 ^ 64 := by
        have hb := (Slice.len (lw.view c.recv_buffer.storage)).hBounds
        rcases System.Platform.numBits_eq with e | e
        · change (Slice.len (lw.view c.recv_buffer.storage)).val < 2 ^ System.Platform.numBits at hb
          rw [e] at hb; omega
        · change (Slice.len (lw.view c.recv_buffer.storage)).val < 2 ^ System.Platform.numBits at hb
          rw [e] at hb; omega
      have h2 : (2#usize : Usize).val = 2 := by scalar_tac
      rw [h2] at hhalf_hi
      have hmod_le : half.val % 2 ^ UScalarTy.U64.numBits ≤ half.val := Nat.mod_le _ _
      omega
    obtain ⟨sum, hsum, _⟩ := ok_of_spec
      (UScalar.add_spec (x := core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next)
        (y := step) (by
          have hst_le : step.val ≤ (UScalar.cast .U64 half).val := by omega
          have hu64 : UScalar.max .U64 = 18446744073709551615 := by
            simp only [UScalar.max, UScalarTy.numBits]; decide
          rw [hkept_val, hu64]
          omega))
    rw [hsum, bind_ok]
    by_cases hge : UScalar.cast .U64 rm >= sum
    · simp only [hge, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
      have hi2_eq : i2.val = 2147483648 := by
        rw [hi2v, Nat.shiftLeft_eq]
        have h1 : (1#u64 : U64).val = 1 := rfl
        have h31 : (31#i32 : I32).toNat = 31 := by decide
        have hsz : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
        rw [h1, h31, hsz]
        norm_num
      have hi2_le : i2.val ≤ seq.LIMIT.val := by
        have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
        omega
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := i2) hi2_le)
      rw [hi2, bind_ok, hi3, bind_ok]
      by_cases hnl : c.incarnation.recv.next >= i3
      · simp only [hnl, ↓reduceIte]
        rewrite [conn.Conn.window_offered_near_limit_eq]
        obtain ⟨j0, hj0, hj0v, -⟩ := ok_of_spec
          (UScalar.ShiftLeft_spec 65535#u64 c.incarnation.agreed.receive_shift (UScalar.size .U64) hsh_lt rfl)
        obtain ⟨j1, hj1, hj1v⟩ := TcpEffect.min64_exists (UScalar.cast .U64 rm) j0
        have hlim1 : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
        obtain ⟨j3, hj3, hj3v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) hlim1)
        rw [hj0, bind_ok, hj1, bind_ok, lift, bind_ok, hj3, bind_ok]
        have hj1_le_rm : j1.val ≤ (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by omega
        split
        · rename_i hlt_lim
          have hlt_v : (core.num.U64.saturating_add c.incarnation.recv.next j1).val < j3.val := hlt_lim
          rw [TcpLayerTopTimersTickRow.u64_sat_add_val] at hlt_v
          have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
          have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          have hj3_eq : j3.val = seq.LIMIT.val - 1 := by
            have : (1#u64 : U64).val = 1 := rfl; omega
          have hadd_lt : c.incarnation.recv.next.val + j1.val < seq.LIMIT.val - 1 := by omega
          have hj0_eq : j0.val = 65535 * 2 ^ c.incarnation.agreed.receive_shift.val := by
            rw [hj0v, Nat.shiftLeft_eq]
            have h65 : (65535#u64 : U64).val = 65535 := rfl
            have hlt64 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val < UScalar.size .U64 := by
              have h1 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 :=
                Nat.mul_le_mul_left _ hpow
              have h2 : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
              omega
            rw [h65]; exact Nat.mod_eq_of_lt hlt64
          have hsh_le_j1 : min ((UScalar.cast .U64 rm).val >>> c.incarnation.agreed.receive_shift.val) 65535 *
              2 ^ c.incarnation.agreed.receive_shift.val ≤ j1.val := by
            rw [hj1v, hj0_eq]
            exact Nat.le_min.mpr ⟨hsh_le_self (UScalar.cast .U64 rm).val,
              Nat.mul_le_mul_right _ (Nat.min_le_right _ _)⟩
          exact ⟨UScalar.cast .U64 rm, rfl, hrm_le, by omega, by rw [hj0_eq] at hj1v; omega⟩
        · rename_i hge_lim
          have hge_v : ¬ (core.num.U64.saturating_add c.incarnation.recv.next j1).val < j3.val := hge_lim
          rw [TcpLayerTopTimersTickRow.u64_sat_add_val] at hge_v
          have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
          have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          have hj3_eq : j3.val = seq.LIMIT.val - 1 := by
            have : (1#u64 : U64).val = 1 := rfl; omega
          have hlim2 : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
          obtain ⟨j4, hj4, hj4v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 2#u64) hlim2)
          have h2 : (2#u64 : U64).val = 2 := rfl
          obtain ⟨j5, hj5, hj5v⟩ := ok_of_spec (UScalar.sub_spec (x := j4) (y := c.incarnation.recv.next) (by
            omega))
          rw [hj4, bind_ok]
          have hj1_le : j1.val ≤ (UScalar.cast .U64 rm).val := by rw [hj1v]; exact Nat.min_le_left _ _
          have hj5_eq : j5.val = seq.LIMIT.val - 2 - c.incarnation.recv.next.val := by omega
          have hsh_w := hsh_le_self j5.val
          have hmin_w : min j5.val 65535 ≤ j5.val := Nat.min_le_left _ _
          exact ⟨j5, hj5, by omega, by omega, by omega⟩
      · simp only [hnl, ↓reduceIte]
        have hlt_i3 : c.incarnation.recv.next.val < i3.val := by
          have : ¬ (i3.val ≤ c.incarnation.recv.next.val) := by
            simpa [TcpLayerTopTimersTickRow.uscalar_ge_iff] using hnl
          omega
        have hmul_1g : min ((UScalar.cast .U64 rm).val >>> c.incarnation.agreed.receive_shift.val) 65535 *
            2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := by
          calc min ((UScalar.cast .U64 rm).val >>> c.incarnation.agreed.receive_shift.val) 65535 *
                2 ^ c.incarnation.agreed.receive_shift.val
              ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val :=
                Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
            _ ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul_left _ hpow
        exact ⟨UScalar.cast .U64 rm, rfl, hrm_le, by omega, by omega⟩
    · simp only [hge, ↓reduceIte]
      exact ⟨_, rfl, by rw [hkept_val]; exact hedge_room, hkept_ok, by rw [hkept_val]; omega⟩

/-- For any non-SYN built segment, `b.window * 2^shift` obeys all receive-window invariants. -/
private theorem build_nonSyn_window_bounds {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (hnosyn : (pl.flags &&& arrive.SYN) = 0#u8)
    (hwf_rb : RingWf lwB c.recv_buffer)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hb : output.Conn.build bR bM eR eM c pl = ok (some b)) :
    b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∧
    b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 1073741824 ∧
    b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
    c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val < seq.LIMIT.val - 1 := by
  have hwf_eq : output.Conn.window_field bR bM eR eM c pl.flags = ok b.window := by
    unfold output.Conn.build at hb
    obtain ⟨w, hw, hb⟩ := bind_ok_inv hb
    simp only [lift, bind_ok] at hb
    obtain ⟨nf, _, hb⟩ := bind_ok_inv hb
    cases nf with
    | true =>
      simp only [↓reduceIte] at hb
      obtain ⟨o_hl, _, hb⟩ := bind_ok_inv hb
      cases o_hl with
      | none => cases ok_inj hb
      | some _ => obtain rfl := Option.some.inj (ok_inj hb); exact hw
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨⟨_, _⟩, _, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      split at hb
      · obtain rfl := Option.some.inj (ok_inj hb); exact hw
      · obtain ⟨o_hl, _, hb⟩ := bind_ok_inv hb
        cases o_hl with
        | none => cases ok_inj hb
        | some _ => obtain rfl := Option.some.inj (ok_inj hb); exact hw
  unfold output.Conn.window_field at hwf_eq
  simp only [lift, bind_ok, hnosyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hwf_eq
  obtain ⟨w, hw, hw_room, hw_lim, -⟩ :=
    window_offered_bounds bR bM eR eM lwB c hwf_rb.2.1 hrx_sh hedge_1g hedge_room hnxt_le hedge_lt
  rw [hw, bind_ok] at hwf_eq
  have hsh_lt : c.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  obtain ⟨wsh, hwsh, hwshv, -⟩ := ok_of_spec
    (UScalar.ShiftRight_spec w c.incarnation.agreed.receive_shift hsh_lt)
  rw [hwsh, bind_ok] at hwf_eq
  obtain ⟨fld, hfld, hfldv⟩ := TcpEffect.min64_exists wsh 65535#u64
  rw [hfld, bind_ok] at hwf_eq
  have hbw_eq : b.window = UScalar.cast .U16 fld := (ok_inj hwf_eq).symm
  rw [hbw_eq]
  have h65 : (65535#u64 : U64).val = 65535 := rfl
  have hf_eq : (UScalar.cast .U16 fld).val = min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 := by
    rw [UScalar.cast_val_eq, hfldv, hwshv, h65]
    have hlt16 : min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 < 2 ^ UScalarTy.U16.numBits := by
      have : min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 ≤ 65535 := Nat.min_le_right _ _
      simp [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt hlt16
  have hpow : 2 ^ c.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by decide) hrx_sh
  have hle_w : (UScalar.cast .U16 fld).val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ w.val := by
    rw [hf_eq]
    calc min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 *
          2 ^ c.incarnation.agreed.receive_shift.val
        ≤ (w.val >>> c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val :=
          Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      _ = (w.val / 2 ^ c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val := by rw [Nat.shiftRight_eq_div_pow]
      _ ≤ w.val := Nat.div_mul_le_self _ _
  have hle_sh : (UScalar.cast .U16 fld).val * 2 ^ c.incarnation.agreed.receive_shift.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val := by
    rw [hf_eq]; exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  have hle_1g : (UScalar.cast .U16 fld).val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 1073741824 := by
    have h1 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 :=
      Nat.mul_le_mul_left _ hpow
    omega
  exact ⟨le_trans hle_w hw_room, hle_1g, hle_sh, by rw [hf_eq]; exact hw_lim⟩

/-- For a built segment with SYN, the window field (`window_offered`, at most 65535,
unscaled: output.rs `window_field`) obeys every receive-window invariant. -/
private theorem build_syn_window_bounds {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (hsyn : (pl.flags &&& arrive.SYN) ≠ 0#u8)
    (hwf_rb : RingWf lwB c.recv_buffer)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hb : output.Conn.build bR bM eR eM c pl = ok (some b)) :
    b.window.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∧
    b.window.val ≤ 1073741824 ∧
    b.window.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
    c.incarnation.recv.next.val + b.window.val < seq.LIMIT.val - 1 := by
  have hwf_eq := TcpLayerTopTimersRowEmitInputs.build_window bR bM eR eM c pl b hb
  unfold output.Conn.window_field at hwf_eq
  have hsb : ((pl.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
  simp only [lift, bind_ok, hsb, ↓reduceIte] at hwf_eq
  obtain ⟨w, hw, hw_room, -, hw_syn⟩ :=
    window_offered_bounds bR bM eR eM lwB c hwf_rb.2.1 hrx_sh hedge_1g hedge_room hnxt_le hedge_lt
  rw [hw, bind_ok] at hwf_eq
  obtain ⟨fld, hfld, hfldv⟩ := TcpEffect.min64_exists w 65535#u64
  rw [hfld, bind_ok] at hwf_eq
  have hbw_eq : b.window = UScalar.cast .U16 fld := (ok_inj hwf_eq).symm
  rw [hbw_eq]
  have h65 : (65535#u64 : U64).val = 65535 := rfl
  have hf_eq : (UScalar.cast .U16 fld).val = min w.val 65535 := by
    rw [UScalar.cast_val_eq, hfldv, h65]
    exact Nat.mod_eq_of_lt (by
      show min w.val 65535 < 2 ^ 16
      have : (2 : Nat) ^ 16 = 65536 := by norm_num
      omega)
  have h65sh : 65535 ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val :=
    Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  rw [hf_eq]
  exact ⟨by omega, by omega, by omega, hw_syn⟩

theorem syn_fin_syn_eq (flags : U8) :
    (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8) ↔
    ((flags &&& arrive.SYN) = 0#u8) := by
  have heq : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = (flags &&& arrive.SYN) := by
    apply UScalar.eq_of_val_eq
    have hs : arrive.SYN.val = 2 := arrive.SYN_val
    have hf : arrive.FIN.val = 1 := arrive.FIN_val
    simp only [UScalar.val_and, UScalar.val_or, hs, hf]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases flags.val.testBit k <;> cases (2 : Nat).testBit k <;> cases (1 : Nat).testBit k <;> rfl
  rw [heq]

theorem syn_fin_fin_eq (flags : U8) :
    (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) = 0#u8) ↔
    ((flags &&& arrive.FIN) = 0#u8) := by
  have heq : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) = (flags &&& arrive.FIN) := by
    apply UScalar.eq_of_val_eq
    have hs : arrive.SYN.val = 2 := arrive.SYN_val
    have hf : arrive.FIN.val = 1 := arrive.FIN_val
    simp only [UScalar.val_and, UScalar.val_or, hs, hf]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases flags.val.testBit k <;> cases (2 : Nat).testBit k <;> cases (1 : Nat).testBit k <;> rfl
  rw [heq]

/-- Predicate preserved across `output.Conn.sent_cold`. -/
def SentColdPres {B E : Type} (now : U64) (x y : conn.Conn B E) : Prop :=
  ColdMaskSound y ∧
  y.incarnation.state = x.incarnation.state ∧ y.reopen = x.reopen ∧
  y.incarnation.send = x.incarnation.send ∧ y.incarnation.recv = x.incarnation.recv ∧
  y.incarnation.agreed = x.incarnation.agreed ∧ y.incarnation.congestion = x.incarnation.congestion ∧
  y.incarnation.cc = x.incarnation.cc ∧ y.incarnation.rtt = x.incarnation.rtt ∧
  y.incarnation.ecn.ece_owed = x.incarnation.ecn.ece_owed ∧
  y.incarnation.ecn.reduced_until = x.incarnation.ecn.reduced_until ∧
  y.incarnation.ecn.timer_hold = x.incarnation.ecn.timer_hold ∧
  y.incarnation.timers = x.incarnation.timers ∧
  y.incarnation.retrans.r2_syn_ms = x.incarnation.retrans.r2_syn_ms ∧
  y.incarnation.retrans.una_since = x.incarnation.retrans.una_since ∧
  y.incarnation.idle = x.incarnation.idle ∧
  y.incarnation.ack_owed = x.incarnation.ack_owed ∧
  y.incarnation.last_ack_sent = x.incarnation.last_ack_sent ∧
  y.incarnation.keep_alive_owed = x.incarnation.keep_alive_owed ∧
  y.incarnation.probes_unanswered = x.incarnation.probes_unanswered ∧
  y.incarnation.keep_alive_from = x.incarnation.keep_alive_from ∧
  y.incarnation.outstanding_since = x.incarnation.outstanding_since ∧
  y.incarnation.keep_alive_at = x.incarnation.keep_alive_at ∧
  y.incarnation.user_timeout_at = x.incarnation.user_timeout_at ∧
  y.incarnation.send_cold.ts_offset = x.incarnation.send_cold.ts_offset ∧
  (y.incarnation.send_cold.path_mss, y.incarnation.send_cold.first_syn_ack) = (x.incarnation.send_cold.path_mss, x.incarnation.send_cold.first_syn_ack) ∧
  y.settings = x.settings ∧ y.owes = x.owes ∧ y.reset = x.reset ∧
  y.send_buffer = x.send_buffer ∧ y.recv_buffer = x.recv_buffer ∧
  ((x.incarnation.retrans.probe_since = seq.FAR ∨ x.incarnation.retrans.probe_since.val ≤ now.val) →
    (y.incarnation.retrans.probe_since = seq.FAR ∨ y.incarnation.retrans.probe_since.val ≤ now.val)) ∧
  (y.incarnation.probe_answered = conn.Answered.Yes → x.incarnation.probe_answered = conn.Answered.Yes) ∧
  y.incarnation.retrans.first_handoff = x.incarnation.retrans.first_handoff

structure PreparedSendRowKept {B E : Type} (x a : conn.Conn B E) : Prop where
  state : a.incarnation.state = x.incarnation.state
  reopen : a.reopen = x.reopen
  send : a.incarnation.send = x.incarnation.send
  recv : a.incarnation.recv = x.incarnation.recv
  agreed : a.incarnation.agreed = x.incarnation.agreed
  congestion : a.incarnation.congestion = x.incarnation.congestion
  cc : a.incarnation.cc = x.incarnation.cc
  rtt : a.incarnation.rtt = x.incarnation.rtt
  ecn : a.incarnation.ecn = x.incarnation.ecn
  timers : a.incarnation.timers = x.incarnation.timers
  retrans : a.incarnation.retrans = x.incarnation.retrans
  idle : a.incarnation.idle = x.incarnation.idle
  ack_owed : a.incarnation.ack_owed = x.incarnation.ack_owed
  last_ack_sent : a.incarnation.last_ack_sent = x.incarnation.last_ack_sent
  keep_alive_owed : a.incarnation.keep_alive_owed = x.incarnation.keep_alive_owed
  probes_unanswered : a.incarnation.probes_unanswered = x.incarnation.probes_unanswered
  keep_alive_from : a.incarnation.keep_alive_from = x.incarnation.keep_alive_from
  outstanding_since : a.incarnation.outstanding_since = x.incarnation.outstanding_since
  keep_alive_at : a.incarnation.keep_alive_at = x.incarnation.keep_alive_at
  user_timeout_at : a.incarnation.user_timeout_at = x.incarnation.user_timeout_at
  probe_answered : a.incarnation.probe_answered = x.incarnation.probe_answered
  settings : a.settings = x.settings
  owes : a.owes = x.owes
  reset : a.reset = x.reset
  send_buffer : a.send_buffer = x.send_buffer
  recv_buffer : a.recv_buffer = x.recv_buffer

/-- Step 5 of `output.Conn.sent`: SND.NXT and SND.MAX become `next1` and `max1`; with ACK the
owed ACK and the delayed-ACK timer clear and the offered window is recorded (`offered`, or
`offered_syn` on a <SYN,ACK>, which also clears the owed first <SYN,ACK>). -/
theorem sent_ack_step {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM)
    (c self4 self5 : conn.Conn B E) (b : output.Built) (len : Usize) (syn_fin : U8)
    (next1 max1 : U64) (idle tc0 : Bool)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hsyn_fin : syn_fin = b.plan.flags &&& (arrive.SYN ||| arrive.FIN))
    (hcms4 : ColdMaskSound self4)
    (hrcv : self4.incarnation.recv = c.incarnation.recv)
    (hag : self4.incarnation.agreed = c.incarnation.agreed)
    (hao : self4.incarnation.ack_owed = c.incarnation.ack_owed)
    (hlas : self4.incarnation.last_ack_sent = c.incarnation.last_ack_sent)
    (htm : self4.incarnation.timers = c.incarnation.timers)
    (hwf_rb : RingWf lwB c.recv_buffer)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_sh : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hs5 : (if (b.plan.flags &&& arrive.ACK) != 0#u8 then do
          let (i4, tc1) ←
            if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true)
            else ok (self4.incarnation.timers.ack, idle)
          let c0 ←
            if (syn_fin &&& arrive.SYN) != 0#u8 then
              arrive.Conn.offered_syn bR bM eR eM
                { self4 with
                  incarnation := { self4.incarnation with
                    ack_owed := false,
                    last_ack_sent := self4.incarnation.recv.next,
                    timers := { self4.incarnation.timers with ack := i4 },
                    send := { self4.incarnation.send with next := next1, max := max1 },
                    recv := { self4.incarnation.recv with unacknowledged := 0#u8 },
                    send_cold := { self4.incarnation.send_cold with
                      first_syn_ack := conn.FirstSynAck.Gone } } } b.window
            else
              arrive.Conn.offered bR bM eR eM
                { self4 with
                  incarnation := { self4.incarnation with
                    ack_owed := false,
                    last_ack_sent := self4.incarnation.recv.next,
                    timers := { self4.incarnation.timers with ack := i4 },
                    send := { self4.incarnation.send with next := next1, max := max1 },
                    recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window
          ok (c0, tc1)
        else
          ok ({ self4 with
              incarnation := { self4.incarnation with
                send := { self4.incarnation.send with next := next1, max := max1 } } }, idle)) =
        ok (self5, tc0)) :
    ColdMaskSound self5 ∧
    self5.incarnation.state = self4.incarnation.state ∧
    self5.reopen = self4.reopen ∧
    self5.incarnation.send.fin = self4.incarnation.send.fin ∧
    self5.incarnation.send.iss = self4.incarnation.send.iss ∧
    self5.incarnation.send.una = self4.incarnation.send.una ∧
    self5.incarnation.send.next = next1 ∧
    self5.incarnation.send.max = max1 ∧
    self5.incarnation.send.window = self4.incarnation.send.window ∧
    self5.incarnation.agreed = self4.incarnation.agreed ∧
    self5.incarnation.congestion = self4.incarnation.congestion ∧
    self5.incarnation.cc = self4.incarnation.cc ∧
    self5.incarnation.ecn = self4.incarnation.ecn ∧
    self5.incarnation.rtt = self4.incarnation.rtt ∧
    self5.incarnation.timers.retransmit = self4.incarnation.timers.retransmit ∧
    self5.incarnation.timers.persist = self4.incarnation.timers.persist ∧
    self5.incarnation.timers.time_wait = self4.incarnation.timers.time_wait ∧
    self5.incarnation.timers.idle = self4.incarnation.timers.idle ∧
    self5.incarnation.timers.wake = self4.incarnation.timers.wake ∧
    self5.incarnation.retrans = self4.incarnation.retrans ∧
    self5.incarnation.idle = self4.incarnation.idle ∧
    self5.incarnation.probe_answered = self4.incarnation.probe_answered ∧
    self5.incarnation.keep_alive_owed = self4.incarnation.keep_alive_owed ∧
    self5.incarnation.probes_unanswered = self4.incarnation.probes_unanswered ∧
    self5.incarnation.keep_alive_from = self4.incarnation.keep_alive_from ∧
    self5.incarnation.outstanding_since = self4.incarnation.outstanding_since ∧
    self5.incarnation.keep_alive_at = self4.incarnation.keep_alive_at ∧
    self5.incarnation.user_timeout_at = self4.incarnation.user_timeout_at ∧
    self5.incarnation.send_cold = { self4.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } ∧
    self5.settings = self4.settings ∧
    self5.owes = self4.owes ∧
    self5.reset = self4.reset ∧
    self5.send_buffer = self4.send_buffer ∧
    self5.recv_buffer = self4.recv_buffer ∧
    (tc0 = false → self5.incarnation.timers = self4.incarnation.timers ∧ idle = false) ∧
    ((b.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self5.incarnation.ack_owed = false ∧
      self5.incarnation.last_ack_sent = c.incarnation.recv.next ∧
      self5.incarnation.timers.ack = seq.FAR ∧
      self5.incarnation.recv.unacknowledged = 0#u8 ∧
      c.incarnation.recv.edge.val ≤ self5.incarnation.recv.edge.val ∧
      self5.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ∧
      self5.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824 ∧
      self5.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
      self5.incarnation.recv.edge.val < seq.LIMIT.val - 1 ∧
      ((syn_fin &&& arrive.SYN) = 0#u8 →
        self5.incarnation.recv.edge.val =
          max c.incarnation.recv.edge.val
            (c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val)) ∧
      ((syn_fin &&& arrive.SYN) ≠ 0#u8 →
        self5.incarnation.recv.edge.val =
          max c.incarnation.recv.edge.val (c.incarnation.recv.next.val + b.window.val))) ∧
    ((b.plan.flags &&& arrive.ACK) = 0#u8 →
      self5.incarnation.ack_owed = c.incarnation.ack_owed ∧
      self5.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
      self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
      self5.incarnation.recv.unacknowledged = c.incarnation.recv.unacknowledged ∧
      self5.incarnation.recv.edge = c.incarnation.recv.edge) ∧
    self5.incarnation.send_cold.first_syn_ack =
      if (b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (syn_fin &&& arrive.SYN) ≠ 0#u8 then
        conn.FirstSynAck.Gone
      else self4.incarnation.send_cold.first_syn_ack := by
  by_cases hack : (b.plan.flags &&& arrive.ACK) ≠ 0#u8
  · have hkb : ((b.plan.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr hack
    simp only [hkb, ↓reduceIte] at hs5
    obtain ⟨⟨i4, tc1⟩, hi4, hs5⟩ := bind_ok_inv hs5; simp only [uncurry_apply_pair, lift, bind_ok] at hs5
    have hi4_f : i4 = seq.FAR ∧ (tc1 = false → self4.incarnation.timers.ack = seq.FAR ∧ idle = false) := by
      split at hi4
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi4); exact ⟨rfl, fun h => by cases h⟩
      · rename_i hfar_a
        have hfa : self4.incarnation.timers.ack = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hfar_a)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi4); exact ⟨hfa, fun hi => ⟨hfa, hi⟩⟩
    obtain ⟨c0, hc0, hs5⟩ := bind_ok_inv hs5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs5)
    let base5 : conn.Conn B E :=
      { self4 with incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := next1, max := max1 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
    by_cases hsyn : (syn_fin &&& arrive.SYN) ≠ 0#u8
    · have hsb : ((syn_fin &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
      simp only [hsb, ↓reduceIte] at hc0
      let base5syn : conn.Conn B E :=
        { base5 with
          incarnation.send_cold := { self4.incarnation.send_cold with
            first_syn_ack := conn.FirstSynAck.Gone } }
      obtain ⟨edge', how, hedge'⟩ :=
        TcpLayerTopTimersEmitSent.offered_syn_spec bR bM eR eM base5syn b.window
        (by change self4.incarnation.recv.next.val < _; rw [hrcv]; omega)
      obtain rfl := ok_inj (how.symm.trans hc0)
      have hsyn_pl : (b.plan.flags &&& arrive.SYN) ≠ 0#u8 := fun h =>
        hsyn (by rw [hsyn_fin]; exact (syn_fin_syn_eq b.plan.flags).mpr h)
      obtain ⟨hbw_rm, hbw_1g, hbw_sh, hbw_lim⟩ := build_syn_window_bounds lwB c b.plan b hsyn_pl
        hwf_rb hrx_sh hedge_1g hedge_room hnxt_le hedge_lt ready.built_ok
      have hedge'_v : edge'.val = max c.incarnation.recv.edge.val
          (c.incarnation.recv.next.val + b.window.val) := by
        simpa [base5syn, base5, hrcv] using hedge'
      refine ⟨hcms4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun htc => ⟨by
          have ⟨ha, _⟩ := hi4_f.2 htc
          change { self4.incarnation.timers with ack := i4 } = self4.incarnation.timers
          rw [hi4_f.1, ← ha], (hi4_f.2 htc).2⟩,
        fun _ => ⟨rfl, by change self4.incarnation.recv.next = _; rw [hrcv], hi4_f.1, rfl,
          by rw [hedge'_v]; exact Nat.le_max_left _ _,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          fun h0 => absurd h0 hsyn,
          fun _ => hedge'_v⟩,
        fun h0 => absurd h0 hack, (ite_eq_left ⟨hack, hsyn⟩).symm⟩
    · have hsf : (syn_fin &&& arrive.SYN) = 0#u8 := Classical.not_not.mp hsyn
      have hsb : ((syn_fin &&& arrive.SYN) != 0#u8) = false := by rw [hsf]; decide
      simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hc0
      obtain ⟨edge', hof, hedge'⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM base5 b.window
        (by change self4.incarnation.agreed.receive_shift.val ≤ 14; rw [hag]; exact hrx_sh)
        (by change self4.incarnation.recv.next.val < _; rw [hrcv]; omega)
      obtain rfl := ok_inj (hof.symm.trans hc0)
      have hnosyn_pl : (b.plan.flags &&& arrive.SYN) = 0#u8 := (syn_fin_syn_eq b.plan.flags).mp (by rw [← hsyn_fin]; exact hsf)
      obtain ⟨hbw_rm, hbw_1g, hbw_sh, hbw_lim⟩ := build_nonSyn_window_bounds lwB c b.plan b hnosyn_pl
        hwf_rb hrx_sh hedge_1g hedge_room hnxt_le hedge_lt ready.built_ok
      have hedge'_v : edge'.val = max c.incarnation.recv.edge.val
          (c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val) := by
        simpa [base5, hrcv, hag] using hedge'
      refine ⟨hcms4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun htc => ⟨by
          have ⟨ha, _⟩ := hi4_f.2 htc
          change { self4.incarnation.timers with ack := i4 } = self4.incarnation.timers
          rw [hi4_f.1, ← ha], (hi4_f.2 htc).2⟩,
        fun _ => ⟨rfl, by change self4.incarnation.recv.next = _; rw [hrcv], hi4_f.1, rfl,
          by rw [hedge'_v]; exact Nat.le_max_left _ _,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          fun _ => hedge'_v,
          fun h0 => absurd hsf h0⟩,
        fun h0 => absurd h0 hack, (ite_eq_right (fun h => h.2 hsf)).symm⟩
  · have ha0 : (b.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp hack
    have hkb : ((b.plan.flags &&& arrive.ACK) != 0#u8) = false := by rw [ha0]; decide
    simp only [hkb, Bool.false_eq_true, ↓reduceIte] at hs5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs5)
    exact ⟨hcms4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun htc => ⟨rfl, htc⟩,
      fun hne => absurd ha0 hne,
      fun _ => ⟨hao, hlas, by rw [htm],
        by rw [hrcv], by rw [hrcv]⟩, (ite_eq_right (fun h => h.1 ha0)).symm⟩

end SentPostSpec
end TcpLayerTopTimersRowEmitResidual
