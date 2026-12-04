import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSpec

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `seq.lt32`, `arrive.has`, and general `alive.Conn.arm_idle` -/

theorem arrive_has_spec (flags bit : U8) :
    arrive.has flags bit = ok ((flags &&& bit) != 0#u8) := by
  unfold arrive.has
  simp [lift]

theorem seq_lt32_spec (a b : U32) :
    seq.lt32 a b = ok (TcpProtoSpec.lt32 (UInt32.ofNat a.val) (UInt32.ofNat b.val)) := by
  unfold seq.lt32
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp only [lift, bind_ok]
  have hsub : (core.num.U32.wrapping_sub b a).val =
      (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat := by
    change (b.bv - a.bv).toNat = (BitVec.ofNat 32 b.val - BitVec.ofNat 32 a.val).toNat
    have ha : BitVec.ofNat 32 a.val = a.bv := by apply BitVec.eq_of_toNat_eq; simp [a.hBounds]
    have hb : BitVec.ofNat 32 b.val = b.bv := by apply BitVec.eq_of_toNat_eq; simp [b.hBounds]
    rw [ha, hb]
  congr 1
  have h1 : (0#u32 < core.num.U32.wrapping_sub b a) ↔
      0 < (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat := by
    change 0 < (core.num.U32.wrapping_sub b a).val ↔ _; rw [hsub]
  have h2 : (core.num.U32.wrapping_sub b a < 2147483648#u32) ↔
      (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat < 2 ^ 31 := by
    change (core.num.U32.wrapping_sub b a).val < 2147483648 ↔ _; rw [hsub]; rfl
  by_cases hc1 : 0 < (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat <;>
    by_cases hc2 : (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat < 2 ^ 31
  · have ha1 : 0#u32 < core.num.U32.wrapping_sub b a := h1.mpr hc1
    have ha2 : core.num.U32.wrapping_sub b a < 2147483648#u32 := h2.mpr hc2
    simp only [ha1, ha2, hc1, hc2, decide_true, Bool.and_self]
  · have ha2 : ¬ (core.num.U32.wrapping_sub b a < 2147483648#u32) := mt h2.mp hc2
    simp only [ha2, hc2, decide_false, Bool.and_false]
  · have ha1 : ¬ (0#u32 < core.num.U32.wrapping_sub b a) := mt h1.mp hc1
    simp only [ha1, hc1, decide_false, Bool.false_and]
  · have ha1 : ¬ (0#u32 < core.num.U32.wrapping_sub b a) := mt h1.mp hc1
    simp only [ha1, hc1, decide_false, Bool.false_and]

theorem connRtoU64_val_far (c : conn.Conn B E) :
    (connRtoU64 c).val = min c.rtt.rto.val seq.FAR.val := by
  unfold connRtoU64
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hcast_far : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits, hfar]
  by_cases hgt : c.rtt.rto > UScalar.cast .U128 seq.FAR
  · have hgtv : seq.FAR.val < c.rtt.rto.val := by
      have : (UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val := hgt; omega
    simp only [hgt, ↓reduceIte]; omega
  · have hlev : c.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ ((UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val) := hgt; omega
    simp only [hgt, ↓reduceIte]
    rw [UScalar.cast_val_eq]
    have h64 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by simp [UScalarTy.numBits]
    rw [h64, Nat.mod_eq_of_lt (by omega)]; omega

/-! ## `enter_time_wait_spec` -/

theorem enter_time_wait_spec (c : conn.Conn B E) (now : U64) :
    ∃ tm : conn.Timers,
      conn.Conn.enter_time_wait iR iM eR eM c now =
        ok { c with
          incarnation.state := conn.State.TimeWait,
          changed := true,
          incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR,
          incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
      tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
      tm.time_wait.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      tm.wake = tm.time_wait := by
  unfold conn.Conn.enter_time_wait
  have h2msl : (2#u64 * conn.MSL_MS) = ok 240000#u64 := by unfold conn.MSL_MS; rfl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hsub : seq.FAR - 240000#u64 = ok 18446744073709311615#u64 := by
    have : seq.FAR = 18446744073709551615#u64 := UScalar.eq_of_val_eq hfar
    rw [this]; rfl
  let i1 := core.num.U64.saturating_add now 240000#u64
  have hi1v : i1.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val := by
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hsat : i1.val = min 18446744073709551615 (now.val + 240000) := by
      dsimp only [i1]; rw [core.num.U64.saturating_add_val_eq, hmax]; rfl
    have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
    rw [hsat, hmsl, hfar]; omega
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { conn.Timers.NONE with time_wait := i1 }
  have hw_eq : w = i1 := by
    apply UScalar.eq_of_val_eq
    have hi1_le : i1.val ≤ seq.FAR.val := by
      have hb := i1.hBounds; change i1.val < 2 ^ 64 at hb; omega
    simp only [conn.Timers.NONE] at hwv
    omega
  subst hw_eq
  have htw_far : decide (now = 18446744073709311615#u64) =
      decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
    simp only [decide_eq_decide]
    constructor
    · intro h; subst h; rw [hmsl, hfar]; rfl
    · intro h; apply UScalar.eq_of_val_eq; rw [hmsl, hfar] at h; change now.val = 18446744073709311615; omega
  refine ⟨{ conn.Timers.NONE with time_wait := i1, wake := i1 }, ?_,
    by simp [conn.Timers.NONE], by simp [conn.Timers.NONE], by simp [conn.Timers.NONE],
    by simp [conn.Timers.NONE], hi1v, rfl⟩
  simp only [h2msl, bind_ok, lift, hsub, hw, htw_far, i1]

/-! ## `can_reopen_time_wait_spec` -/

/-- Structural eligibility for a bare SYN to replace a TIME-WAIT row. -/
def reopenTwScope (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  TcpLayerTier1.timeWaitSynScope c seg

/-- An eligible TIME-WAIT row reopens only for a fresh bare SYN. -/
def canReopenTw (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  reopenTwScope c seg && TcpLayerTier1.timeWaitSynFresh c seg

theorem reopenTwScope_eq (c : conn.Conn B E) (seg : arrive.Seg) :
    reopenTwScope c seg = TcpLayerTier1.timeWaitSynScope c seg := rfl

theorem canReopenTw_recv_empty (c : conn.Conn B E) (seg : arrive.Seg)
    (h : canReopenTw c seg = true) : c.recv_buffer.len = 0#usize := by
  have scope := (Bool.and_eq_true_iff.mp h).1
  simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
    decide_eq_true_eq] at scope
  exact scope.1.1.1.1.1.2

theorem time_wait_syn_freshness_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.time_wait_syn_freshness iR iM eR eM c seg =
      ok (if reopenTwScope c seg then some (TcpLayerTier1.timeWaitSynFresh c seg) else none) := by
  rw [reopenTwScope_eq]
  exact TcpLayerTier1.time_wait_syn_freshness_rfc iR iM eR eM c seg

theorem reopenTwScope_false_of_state (c : conn.Conn B E) (seg : arrive.Seg)
    (h : c.state ≠ .TimeWait) : reopenTwScope c seg = false := by
  cases hState : c.incarnation.state <;> simp [reopenTwScope, TcpLayerTier1.timeWaitSynScope, hState] at h ⊢

theorem arrive_open_with_reopen_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (h : canReopenTw c seg = true) :
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now = (do
      let reopened ← arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now
      if reopened.incarnation.agreed.send_mss = 0#u64 then
        let cleared ← arrive.Conn.reset iR iM eR eM reopened
        let reply ← arrive.reset_for seg
        ok (reply, cleared)
      else ok (arrive.Reply.None, reopened)) := by
  obtain ⟨hScope, hFresh⟩ := Bool.and_eq_true_iff.mp h
  unfold arrive.Conn.arrive_open_with
  simp only [time_wait_syn_freshness_spec, hScope, hFresh, ↓reduceIte, bind_ok]

theorem arrive_open_with_stale_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hScope : reopenTwScope c seg = true) (hStale : canReopenTw c seg = false) :
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (arrive.Reply.None, c) := by
  have hFresh : TcpLayerTier1.timeWaitSynFresh c seg = false := by
    simpa only [canReopenTw, hScope, Bool.true_and] using hStale
  exact TcpLayerTier1.time_wait_syn_stale_silent iR iM eR eM c decoded seg bytes ends ce now
    ((reopenTwScope_eq c seg).symm.trans hScope) hFresh

/-! ## `time_wait_again_spec` -/

theorem time_wait_again_spec (c : conn.Conn B E) (flags : U8) (sequence : U32) (text : Usize)
    (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) (htext : text.val ≤ 65535) :
    ∃ c', arrive.Conn.time_wait_again iR iM eR eM c flags sequence text = ok c' ∧
      let fires := c.incarnation.state = conn.State.TimeWait ∧
        ((flags &&& arrive.FIN) != 0#u8) = true ∧
        ((flags &&& arrive.SYN) != 0#u8) = false ∧
        c.incarnation.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq c.incarnation.recv.next sequence = ok lifted ∧
          lifted.val + text.val + 1 = c.incarnation.recv.next.val
      (fires → ∃ tm : conn.Timers,
        c' = { c with
          incarnation.state := conn.State.TimeWait, changed := true, incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
        tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm.wake = tm.time_wait) ∧
      (¬ fires → c' = c) := by
  unfold arrive.Conn.time_wait_again
  simp only [arrive_has_spec, bind_ok]
  cases hst : c.incarnation.state with
  | TimeWait =>
    have heta : { c with incarnation.state := conn.State.TimeWait } = c := by rw [← hst]
    simp only [hst, Bool.true_and, bind_ok]
    cases hf : ((flags &&& arrive.FIN) != 0#u8) <;> cases hs : ((flags &&& arrive.SYN) != 0#u8) <;>
      cases hrf : c.incarnation.recv.fin
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · -- Only firing-eligible case: `TimeWait`, `FIN = true`, `SYN = false`, `recv.fin = true`
      simp only [hf, hs, hrf, Bool.not_false, Bool.and_self, ↓reduceIte, lift]
      have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      have h64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
        rw [UScalar.size_def]; simp [UScalarTy.numBits]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      obtain ⟨lifted, hlift, hlv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sequence (by omega))
      have hlift_le : lifted.val ≤ c.incarnation.recv.next.val + 2 ^ 31 := by
        rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
        have : (sequence.val + 2 ^ 32 - c.incarnation.recv.next.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        split_ifs <;> omega
      have hcast_v : (UScalar.cast .U64 text).val = text.val := by
        rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
      have h1v : (1#u64).val = 1 := rfl
      obtain ⟨fin_at, hfa, hfav⟩ := ok_of_spec
        (UScalar.add_spec (x := lifted) (y := UScalar.cast .U64 text) (by rw [hmax, hcast_v]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
        (UScalar.add_spec (x := fin_at) (y := 1#u64) (by rw [hmax, hfav, h1v]; omega))
      by_cases heq : i2 = c.incarnation.recv.next
      · obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ := enter_time_wait_spec iR iM eR eM c c.now
        refine ⟨_, ?_, (fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), fun hnot => ?_⟩
        · simp only [uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
            ↓reduceIte, hlift, bind_ok, hfa, hi2, heq]
          rw [heta, htw]
        · exfalso; apply hnot
          exact ⟨trivial, trivial, trivial, trivial, lifted, hlift, by have := congrArg UScalar.val heq; omega⟩
      · refine ⟨c, ?_, fun hfires => ?_, fun _ => rfl⟩
        · simp only [uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
            ↓reduceIte, hlift, bind_ok, hfa, hi2, heq]
          rw [heta]
        · exfalso
          obtain ⟨_, _, _, _, l', hl', hsum⟩ := hfires
          rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
          exact heq (UScalar.eq_of_val_eq (by omega))
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    refine ⟨c, ?_, (fun h => by cases h.1), (fun _ => rfl)⟩
    simp [hst]; rw [← hst]

/-! ## `refresh_cold_mask_spec` and `arrive_fin_spec` -/

theorem refresh_cold_mask_spec (c : conn.Conn B E) :
    ∃ cm : U8, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with incarnation.cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with incarnation.cold_mask := cm } := by
  obtain ⟨mask, run, deferred⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM c
  exact ⟨mask, run, deferred,
    (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM c _ run).2⟩

/-! ## Native TIME-WAIT reopen -/

private theorem reopen_seat_iss_settings (c d : conn.Conn B E) (iss : U32)
    (h : user.Conn.seat_iss iR iM eR eM c iss = ok d) : d.settings = c.settings := by
  unfold user.Conn.seat_iss at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain rfl := TcpLayerArrive.ok_inj h
    rfl
  · obtain rfl := TcpLayerArrive.ok_inj h
    rfl

private theorem reopen_settle_idle_settings (c d : conn.Conn B E)
    (h : alive.Conn.settle_idle iR iM eR eM c = ok d) : d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold alive.Conn.settle_idle at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h <;> (obtain rfl := TcpLayerArrive.ok_inj h; exact ⟨rfl, rfl⟩)

private theorem reopen_start_idle_settings (c d : conn.Conn B E)
    (h : alive.Conn.start_idle iR iM eR eM c = ok d) : d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold alive.Conn.start_idle alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain rfl := TcpLayerArrive.ok_inj h
  exact ⟨rfl, rfl⟩

private theorem reopen_start_sending_settings (c d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM c = ok d) : d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = seq.FAR := by
  unfold user.Conn.start_sending at h
  obtain ⟨seat, hseat, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨settled, hsettled, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨started, hstarted, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM started d h
  obtain ⟨hstartSettings, hstartFin⟩ := reopen_start_idle_settings iR iM eR eM settled started hstarted
  obtain ⟨hsettleSettings, hsettleFin⟩ := reopen_settle_idle_settings iR iM eR eM _ settled hsettled
  change started.settings = c.settings ∧ started.incarnation.recv_cold.early_fin = seq.FAR
  change settled.incarnation.recv_cold.early_fin = conn.RecvCold.EMPTY.early_fin at hsettleFin
  refine ⟨hstartSettings.trans (hsettleSettings.trans
    (reopen_seat_iss_settings iR iM eR eM c seat _ hseat)), hstartFin.trans ?_⟩
  simpa only [conn.RecvCold.EMPTY] using hsettleFin

theorem reopen_agree_settings (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (stamps : Option (U32 × U32))
    (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss scale stamps sack shift = ok d) :
    d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.agree at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨⟨_, _, _, recv, _⟩, hrecv, h⟩ := TcpLayerArrive.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d h
  refine ⟨rfl, ?_⟩
  change recv.early_fin = c.incarnation.recv_cold.early_fin
  split at hrecv
  · cases stamps with
    | none => exact congrArg (fun p => p.2.2.2.1.early_fin) (TcpLayerArrive.ok_inj hrecv).symm
    | some p =>
      cases p
      exact congrArg (fun p => p.2.2.2.1.early_fin) (TcpLayerArrive.ok_inj hrecv).symm
  · exact congrArg (fun p => p.2.2.2.1.early_fin) (TcpLayerArrive.ok_inj hrecv).symm

private theorem reopen_offer_window_settings (c d : conn.Conn B E)
    (h : arrive.Conn.offer_syn_window iR iM eR eM c = ok d) : d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result iR iM eR eM c d h
  exact ⟨rfl, rfl⟩

theorem reopen_accept_syn_settings (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM c mss scale sack seg ends now = ok d) :
    d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = seq.FAR := by
  unfold user.Conn.accept_syn at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨started, hstarted, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨agreed, hagreed, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨masked, hmasked, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨offered, hoffered, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain rfl := TcpLayerArrive.ok_inj h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ masked hmasked
  obtain ⟨hstartSettings, hstartFin⟩ := reopen_start_sending_settings iR iM eR eM _ started hstarted
  obtain ⟨hagreeSettings, hagreeFin⟩ := reopen_agree_settings iR iM eR eM _ agreed _ _ _ _ _ hagreed
  obtain ⟨hofferSettings, hofferFin⟩ := reopen_offer_window_settings iR iM eR eM _ offered hoffered
  exact ⟨hofferSettings.trans (hagreeSettings.trans hstartSettings),
    hofferFin.trans (hagreeFin.trans hstartFin)⟩

/-- Initializing the send and receive state clears the queued FIN marker. -/
theorem start_sending_no_early_fin (c d : conn.Conn B E)
    (run : user.Conn.start_sending iR iM eR eM c = ok d) :
    d.incarnation.recv_cold.early_fin = seq.FAR :=
  (reopen_start_sending_settings iR iM eR eM c d run).2

/-- A successful active OPEN starts with no queued receive FIN. -/
theorem open_active_no_early_fin (c d : conn.Conn B E) (ends : conn.Ends) (now : U64)
    (run : user.Conn.open_active iR iM eR eM c ends now = ok (.Ok (), d)) :
    d.incarnation.recv_cold.early_fin = seq.FAR := by
  unfold user.Conn.open_active at run
  obtain ⟨refusal, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  cases refusal with
  | some e => cases TcpLayerArrive.ok_inj run
  | none =>
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨started, hstarted, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨masked, hmasked, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ masked hmasked
    change started.incarnation.recv_cold.early_fin = seq.FAR
    exact start_sending_no_early_fin iR iM eR eM _ started hstarted

#print axioms open_active_no_early_fin
#print axioms start_sending_no_early_fin
/-- Reopening retains the application's settings and saves the precise previous incarnation. -/
theorem reopen_from_time_wait_settings_saved (c d : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok d) :
    d.settings = c.settings ∧ d.reopen.saved = some c.incarnation ∧
      d.reopen.from_tw = true ∧ d.reopen.prev_max = c.incarnation.send.max ∧
      d.incarnation.opened = .Active ∧
      d.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset := by
  unfold arrive.Conn.reopen_from_time_wait at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨accepted, haccepted, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d h
  have hs := reopen_accept_syn_settings iR iM eR eM _ accepted _ _ _ _ _ _ haccepted
  exact ⟨hs.1, rfl, rfl, rfl, rfl, rfl⟩

theorem pseudo_const_ok (net : fictionet_proto_tcp.segment.Network) :
    ∃ pc : U64, fictionet_proto_tcp.segment.pseudo_const net = ok pc ∧ pc.val < 2 ^ 36 := by
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcast32 : ∀ x : U32, (UScalar.cast .U64 x).val = x.val ∧ (UScalar.cast .U64 x).val < 2 ^ 32 := fun x => by
    have hb := x.hBounds; change x.val < 2 ^ 32 at hb
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  have hproto : (UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    unfold fictionet_proto_tcp.segment.PROTOCOL
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]
  unfold fictionet_proto_tcp.segment.pseudo_const
  cases net with
  | V4 s d =>
    simp only [lift, bind_ok]
    obtain ⟨_, hs⟩ := hcast32 s; obtain ⟨_, hd⟩ := hcast32 d
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .U64 s) (y := UScalar.cast .U64 d) (by rw [hmax]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := i2) (y := UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL) (by rw [hmax, hi2v, hproto]; omega))
    exact ⟨i4, by rw [hi2, bind_ok, hi4], by omega⟩
  | V6 s d =>
    have hquads : ∀ a : U128, ∃ q : U64, fictionet_proto_tcp.segment.quads a = ok q ∧ q.val < 4 * 2 ^ 32 := fun a => by
      unfold fictionet_proto_tcp.segment.quads
      have hsr : ∀ k : I32, 0 ≤ k.val → k.val < 128 → ∃ r : U128, (a >>> k) = ok r := fun k h0 h1 => by
        obtain ⟨r, hr, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec a k
          (by omega) (by simp [UScalarTy.numBits]; omega))
        exact ⟨r, hr⟩
      obtain ⟨i0, hi0⟩ := hsr 96#i32 (by decide) (by decide)
      obtain ⟨i3, hi3⟩ := hsr 64#i32 (by decide) (by decide)
      obtain ⟨i7, hi7⟩ := hsr 32#i32 (by decide) (by decide)
      have hc0 := (hcast32 (UScalar.cast .U32 i0)).2
      have hc3 := (hcast32 (UScalar.cast .U32 i3)).2
      have hc7 := (hcast32 (UScalar.cast .U32 i7)).2
      have hca := (hcast32 (UScalar.cast .U32 a)).2
      obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .U64 (UScalar.cast .U32 i0))
        (y := UScalar.cast .U64 (UScalar.cast .U32 i3)) (by rw [hmax]; omega))
      obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec (UScalar.add_spec (x := i6)
        (y := UScalar.cast .U64 (UScalar.cast .U32 i7)) (by rw [hmax, hi6v]; omega))
      obtain ⟨i12, hi12, hi12v⟩ := ok_of_spec (UScalar.add_spec (x := i10)
        (y := UScalar.cast .U64 (UScalar.cast .U32 a)) (by rw [hmax, hi10v]; omega))
      exact ⟨i12, by simp only [hi0, hi3, hi7, hi6, hi10, hi12, bind_ok, lift], by omega⟩
    obtain ⟨qs, hqs, hqsv⟩ := hquads s
    obtain ⟨qd, hqd, hqdv⟩ := hquads d
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := qs) (y := qd) (by rw [hmax]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := i2)
      (y := UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL) (by rw [hmax, hi2v, hproto]; omega))
    exact ⟨i4, by simp only [hqs, hqd, hi2, hi4, bind_ok, lift], by omega⟩

theorem shift_for_loop_ok (capacity : Usize) (shift : U8)
    (fuel : Nat) (hfuel : 14 - shift.val ≤ fuel) (hsh : shift.val ≤ 14) :
    ∃ s : U8, output.shift_for_loop capacity shift = ok s ∧ s.val ≤ 14 := by
  induction fuel generalizing shift with
  | zero =>
    have h14 : shift.val = 14 := by omega
    unfold output.shift_for_loop
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> [rw [e]; (rw [e]; decide)]
    obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.ShiftLeft_spec (x := 65535#usize) (y := shift)
      (UScalar.size .Usize) (by simp [UScalarTy.numBits]; omega) rfl)
    have hlt : ¬ (shift < 14#u8) := fun h => by have : shift.val < (14#u8).val := h; simp at this; omega
    exact ⟨shift, by simp [hi, hlt], hsh⟩
  | succ fuel ih =>
    unfold output.shift_for_loop
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> [rw [e]; (rw [e]; decide)]
    obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.ShiftLeft_spec (x := 65535#usize) (y := shift)
      (UScalar.size .Usize) (by simp [UScalarTy.numBits]; omega) rfl)
    rw [hi, bind_ok]
    by_cases hcond : (shift < 14#u8) && (i < capacity)
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hlt14 : shift.val < 14 := hcond.1
      have hmax8 : UScalar.max UScalarTy.U8 = 255 := by rw [UScalar.max_def]; simp [UScalarTy.numBits]
      obtain ⟨shift1, hsh1, hsh1v⟩ := ok_of_spec
        (UScalar.add_spec (x := shift) (y := 1#u8) (by rw [hmax8]; change shift.val + 1 ≤ 255; omega))
      have h1v : (1#u8).val = 1 := rfl
      rw [hsh1, bind_ok]
      exact ih shift1 (by omega) (by omega)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨shift, rfl, hsh⟩

theorem congestion_opened_ok (mss iss : U64) (repair : congestion.Repair)
    (hmss : mss.val ≤ 65535) (hiss_lo : seq.CYCLE.val ≤ iss.val) (hiss_hi : iss.val < seq.LIMIT.val) :
    ∃ cg : congestion.Congestion, congestion.Congestion.opened mss iss repair = ok cg ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mss ∧ cg.recover = iss ∧ cg.repair = repair ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if mss.val > 2190 then 2 * mss.val else if mss.val > 1095 then 3 * mss.val else 4 * mss.val) := by
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hlw : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
    unfold congestion.LARGEST_WINDOW; rfl
  have hiw : ∃ iw : U64, congestion.initial_window mss = ok iw ∧
      iw.val = (if mss.val > 2190 then 2 * mss.val else if mss.val > 1095 then 3 * mss.val else 4 * mss.val) := by
    unfold congestion.initial_window
    by_cases h1 : mss > 2190#u64
    · have h1v : mss.val > 2190 := h1
      obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [hmax]; change 2 * mss.val ≤ _; omega))
      exact ⟨iw, by simp [h1, hiw], by simp [h1v, hiwv]⟩
    · have h1v : ¬ (mss.val > 2190) := h1
      by_cases h2 : mss > 1095#u64
      · have h2v : mss.val > 1095 := h2
        obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := mss) (by rw [hmax]; change 3 * mss.val ≤ _; omega))
        exact ⟨iw, by simp [h1, h2, hiw], by simp [h1v, h2v, hiwv]⟩
      · have h2v : ¬ (mss.val > 1095) := h2
        obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 4#u64) (y := mss) (by rw [hmax]; change 4 * mss.val ≤ _; omega))
        exact ⟨iw, by simp [h1, h2, hiw], by simp [h1v, h2v, hiwv]⟩
  obtain ⟨iw, hiw, hiwv⟩ := hiw
  unfold congestion.Congestion.opened congestion.Congestion.new
  rw [hiw, bind_ok, hlw, bind_ok, bind_ok]
  exact ⟨{
      cwnd := iw, ssthresh := 1073725440#u64, mss := mss, duplicate_acks := 0#u64,
      recovery := congestion.Recovery.None, round_end := 0#u64, recover := iss, repair := repair },
    rfl, ⟨hmss, hiss_lo, hiss_hi⟩, rfl, rfl, rfl, rfl, rfl, rfl, hiwv⟩

theorem offer_window_fresh_ok (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hlen0 : c.recv_buffer.len = 0#usize)
    (hnext : c.incarnation.recv.next.val < 2 ^ 34) :
    ∃ edge : U64,
      arrive.Conn.offer_syn_window iR iM eR eM c = ok { c with incarnation.recv := { c.incarnation.recv with edge := edge } } ∧
      c.incarnation.recv.next.val ≤ edge.val ∧
      edge.val - c.incarnation.recv.next.val ≤ 1073725440 ∧
      edge.val < seq.LIMIT.val - 1 ∧
      edge.val - c.incarnation.recv.next.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
      edge.val - c.incarnation.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length := by
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  unfold arrive.Conn.offer_syn_window conn.Conn.room ring.Ring.room
  rw [lwB.as_ref, bind_ok, hlen0]
  set sl := lwB.view c.recv_buffer.storage
  obtain ⟨rm, hrm, hrmv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len sl) (y := 0#usize) (Nat.zero_le _))
  rw [hrm, bind_ok, bind_ok]
  obtain ⟨fld, hfld, hfldv⟩ := min64_spec (UScalar.cast .U64 rm) 65535#u64
  have hfld_le : fld.val ≤ 65535 := by have : (65535#u64).val = 65535 := rfl; omega
  have hfld_cap : fld.val ≤ sl.length := by
    have hc : (UScalar.cast .U64 rm : U64).val ≤ sl.length := by
      rw [UScalar.cast_val_eq]
      have hrm_le : rm.val ≤ sl.length := by have := Slice.len_val sl; omega
      exact Nat.le_trans (Nat.mod_le _ _) hrm_le
    omega
  obtain ⟨edge, hedge, hedgev⟩ := ok_of_spec (UScalar.add_spec (x := c.incarnation.recv.next) (y := fld)
    (by rw [hmax64]; omega))
  rw [hfld, bind_ok, hedge, bind_ok]
  have hpow : 1 ≤ 2 ^ c.incarnation.agreed.receive_shift.val := Nat.one_le_two_pow
  refine ⟨edge, rfl, by omega, by omega, by omega, ?_, by omega⟩
  have : edge.val - c.incarnation.recv.next.val ≤ 65535 := by omega
  exact Nat.le_trans this (Nat.le_mul_of_pos_right _ hpow)

def reopenIdle (settings : conn.Settings) : conn.Idle :=
  if (settings.keep_alive_ms &&& settings.user_timeout_ms) = seq.FAR then .Off else .On

def negotiatedStamp (offer : Bool) (stamps : Option (U32 × U32)) : Option U32 :=
  if offer then stamps.map Prod.fst else none

def stampMode (stamp : Option U32) : conn.Stamps :=
  if stamp.isSome then .On else .Off

theorem exactBind {α β : Type} {x : Result α} {k : α → Result β} {a : α}
    (h : x = ok a) : (do let v ← x; k v) = k a := by rw [h, bind_ok]

theorem empty_reopen_incarnation :
    ∃ fresh, conn.Incarnation.EMPTY = ok fresh ∧ fresh.state = .Closed ∧
      fresh.ts_recent = 0#u32 ∧ fresh.karn = conn.KarnRtt.OFF ∧
      fresh.challenge = conn.ChallengeLimit.DEFAULT ∧ fresh.retrans.r2_syn_ms = 180000#u64 ∧
      fresh.tw_at_far = false ∧ fresh.retrans.probe_at = seq.FAR := by
  unfold conn.Incarnation.EMPTY
  have hIw : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 := by
    unfold congestion.initial_window conn.DEFAULT_MSS_V4
    have hLarge : ¬ (536#u64 > 2190#u64) := by decide
    have hMedium : ¬ (536#u64 > 1095#u64) := by decide
    simp only [hLarge, hMedium, ↓reduceIte]
    rfl
  have hMax : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
    unfold congestion.LARGEST_WINDOW
    rfl
  unfold congestion.Congestion.new
  rw [hIw, bind_ok, hMax, bind_ok, bind_ok]
  have hRtt : ∃ rtt, fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT = ok rtt := by
    unfold fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT
    simp only [lift, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨rtt, hRtt⟩ := hRtt
  rw [hRtt, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl,
    by simp [conn.RetransLimits.DEFAULT, conn.MIN_R2_SYN_MS], rfl, (by unfold conn.RetransLimits.DEFAULT; rfl)⟩

/-- The accepted SYN publishes the tentative row only if its effective MSS is positive. -/
theorem arrive_open_with_reopen_accepts (c d : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (can : canReopenTw c seg = true)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok d)
    (room : d.incarnation.agreed.send_mss ≠ 0#u64) :
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (arrive.Reply.None, d) := by
  rw [arrive_open_with_reopen_spec iR iM eR eM c decoded seg bytes ends ce now can,
    run, bind_ok, ite_eq_right room]

/-- A zero effective MSS restores the saved row and takes the normal reset reply path. -/
theorem arrive_open_with_reopen_zero_mss (c d : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (can : canReopenTw c seg = true)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok d)
    (state : d.incarnation.state = .SynReceived)
    (live : TcpLayerTier1.restoredTimeWaitState c.incarnation d.now = .TimeWait)
    (empty : d.incarnation.agreed.send_mss = 0#u64) :
    ∃ mask, arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now = (do
      let reply ← arrive.reset_for seg
      ok (reply, { TcpLayerTopTimersTickRto.timeWaitRestoreRow d c.incarnation with
        incarnation.cold_mask := mask, changed := true })) ∧
      ColdMaskSound { TcpLayerTopTimersTickRto.timeWaitRestoreRow d c.incarnation with
        incarnation.cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (d.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (mask.val &&& conn.COLD_LIMITED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  obtain ⟨_, saved, reopened, _⟩ :=
    reopen_from_time_wait_settings_saved iR iM eR eM c d decoded seg ends now run
  obtain ⟨mask, restored, deferred, refreshed⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec iR iM eR eM d c.incarnation saved
  refine ⟨mask, ?_, (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ _ refreshed).2,
    deferred, TcpLayerTopTimersTickRto.timeWaitRestoreRow_lim iR iM eR eM d c.incarnation mask refreshed⟩
  rw [arrive_open_with_reopen_spec iR iM eR eM c decoded seg bytes ends ce now can,
    run, bind_ok, ite_eq_left empty]
  have reset : arrive.Conn.reset iR iM eR eM d =
      arrive.Conn.restore_time_wait_at iR iM eR eM d d.now := by
    unfold arrive.Conn.reset
    rw [state]
    simp only [bind_ok, uncurry_apply_pair, TcpLayerTier1.reopen_has_saved_eq, saved,
      Option.isSome_some, reopened, Bool.and_self, ↓reduceIte]
    have same : ({ d with incarnation.state := .SynReceived } : conn.Conn B E) = d := by
      rw [← state]
    rw [same]
  obtain ⟨after, checked, keeps⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_at_spec iR iM eR eM d _ d.now c.incarnation saved restored
  rw [keeps live] at checked
  rw [reset, checked, bind_ok]

end conn

section host
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `Tcp.row_would_owe_reset` on a Phase 3 or Phase 2 row (`IsClosingState` or
`IsOpenDataState`): always `ok false` in 2H (since `tick_row_for_take` runs
before `row_would_owe_reset`). -/
theorem row_would_owe_reset_phase3_spec (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (row : conn.Conn Bf Rn) (seg : arrive.Seg)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (hst : IsClosingState row.state ∨ IsOpenDataState row.state) :
    Tcp.row_would_owe_reset mem s at_ seg = ok false := by
  unfold Tcp.row_would_owe_reset
  rw [hrow, bind_ok]
  dsimp only
  rw [arrive_has_spec, bind_ok]
  cases ((seg.flags &&& arrive.RST) != 0#u8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hst with h | h <;> cases hs : row.incarnation.state <;> simp [IsClosingState, IsOpenDataState, hs] at h ⊢
  · rfl

end host

#print axioms TcpLayerTopCloseArriveSpec.arrive_open_with_reopen_accepts
#print axioms TcpLayerTopCloseArriveSpec.arrive_open_with_reopen_zero_mss
end TcpLayerTopCloseArriveSpec
