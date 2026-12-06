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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeConnSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! # Phase 1 (`Handshake`) connection-level `*_spec` lemmas and refusal `CallObl` helpers

Reusable thin per-function `*_spec` lemmas (named projections only) for:
* `min64_spec`, `timers_settle_spec` (exact 5-way `min`),
* `refresh_cold_mask_spec` (all non-`cold_mask` fields unchanged + `COLD_DEFERRED` bit preserved),
* `shift_for_spec` (matches `tcpShiftFor capacity.val` and `≤ 14`),
* `user_timeout_deadline_spec`, `arm_idle_spec`, `start_idle_spec`, `heard_spec`,
* `seat_iss_spec`, `quoted_ends_spec`, `listen_spec`, `flush_row_reset_spec`,
-/

/-! ## `seq.min64` and `conn.Timers.settle` -/

theorem min64_spec (a b : U64) :
    ∃ m, seq.min64 a b = ok m ∧ m.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · have hlt : a.val < b.val := h
    exact ⟨a, by simp [h], by omega⟩
  · have hge : b.val ≤ a.val := by have : ¬ a.val < b.val := h; omega
    exact ⟨b, by simp [h], by omega⟩

theorem timers_settle_spec (t : conn.Timers) :
    ∃ w : U64, conn.Timers.settle t = ok { t with wake := w } ∧
      w.val = min t.retransmit.val (min t.persist.val (min t.time_wait.val (min t.ack.val t.idle.val))) := by
  unfold conn.Timers.settle
  obtain ⟨m1, hm1, hm1v⟩ := min64_spec t.retransmit t.persist
  obtain ⟨m2, hm2, hm2v⟩ := min64_spec t.time_wait t.ack
  obtain ⟨m3, hm3, hm3v⟩ := min64_spec m1 m2
  obtain ⟨m4, hm4, hm4v⟩ := min64_spec m3 t.idle
  rw [hm1, bind_ok, hm2, bind_ok, hm3, bind_ok, hm4, bind_ok]
  exact ⟨m4, rfl, by omega⟩

theorem reopenState_none_full_spec :
    conn.ReopenState.NONE.from_tw = false ∧ conn.ReopenState.NONE.saved = none := by
  simp [conn.ReopenState.NONE]

theorem reopenState_none_spec :
    conn.ReopenState.NONE.from_tw = false :=
  reopenState_none_full_spec.1

structure PassiveOpenInitialized {B E : Type} (row row' : conn.Conn B E)
    (port : U16) (requestedBound : conn.Bound) (generation : U64)
    (r : core.result.Result Unit user.CallError) : Prop where
  result : r = .Ok ()
  state : row'.state = .Listen
  ends_local_port : row'.ends.local_port = port
  ends_remote_port : row'.ends.remote_port = 0#u16
  bound : row'.bound = requestedBound
  opened : row'.opened = .Passive
  generation : row'.generation = generation
  owes : row'.owes = row.owes
  now : row'.now = row.now
  nagle : row'.nagle = conn.Nagle.On
  idle : row'.idle = conn.Idle.Off
  ack_delay_ms : row'.ack_delay_ms = 0#u64
  keep_alive_ms : row'.keep_alive_ms = seq.FAR
  user_timeout_ms : row'.user_timeout_ms = seq.FAR
  keep_alive_at : row'.keep_alive_at = seq.FAR
  user_timeout_at : row'.user_timeout_at = seq.FAR
  retrans : row'.retrans = conn.RetransLimits.DEFAULT
  tos : row'.tos = 0#u8
  hop_limit : row'.hop_limit = none
  challenge : row'.challenge = conn.ChallengeLimit.DEFAULT
  ecn : row'.ecn = conn.EcnState.OFF
  cc : row'.cc = conn.Cc.DEFAULT
  offer_timestamps : row'.offer_timestamps = false
  reset : row'.reset = row.reset
  reports : row'.reports = row.reports
  timers : row'.timers = conn.Timers.NONE
  ack_owed : row'.ack_owed = false
  send_fin : row'.send.fin = conn.Fin.None
  recv_fin : row'.recv.fin = false
  send_buffer_storage : row'.send_buffer.storage = row.send_buffer.storage
  send_buffer_start : row'.send_buffer.start = 0#usize
  send_buffer_len : row'.send_buffer.len = 0#usize
  recv_buffer_storage : row'.recv_buffer.storage = row.recv_buffer.storage
  recv_buffer_start : row'.recv_buffer.start = 0#usize
  recv_buffer_len : row'.recv_buffer.len = 0#usize
  early_rows : row'.early.rows = row.early.rows
  early_len : row'.early.len = 0#usize
  sacked : row'.sacked = row.sacked
  cold_deferred_clear : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  keep_alive_owed : row'.keep_alive_owed = conn.KeepAlive.No
  reopen_from_tw : row'.reopen.from_tw = false
  rtt_config : row'.rtt_config = row.rtt_config

/-! ## `output.shift_for` -/

private theorem shift_for_loop_spec (capacity : Usize) :
    ∀ (k : Nat) (shift : U8), shift.val ≤ 14 → 14 - shift.val ≤ k →
      ∃ sh : U8, output.shift_for_loop capacity shift = ok sh ∧
        sh.val ≤ 14 ∧ sh.val = tcpShiftFor.go capacity.val shift.val
  | 0, shift, hle, hk => by
    unfold output.shift_for_loop
    have h14 : shift.val = 14 := by omega
    have hlt_bits : shift.val < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; omega)
    obtain ⟨i, hi, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec 65535#usize shift (UScalar.size .Usize) hlt_bits rfl)
    rw [hi, bind_ok]
    have hnot : ¬ (shift < 14#u8) := by intro h; have : shift.val < 14 := h; omega
    simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨shift, rfl, hle, ?_⟩
    unfold tcpShiftFor.go
    simp [h14]
  | k + 1, shift, hle, hk => by
    unfold output.shift_for_loop
    have hlt_bits : shift.val < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; omega)
    obtain ⟨i, hi, hiv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec 65535#usize shift (UScalar.size .Usize) hlt_bits rfl)
    rw [hi, bind_ok]
    have hi_val : i.val = 65535 <<< shift.val := by
      have hpow : 2 ^ shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hle
      have hsh : 65535 <<< shift.val = 65535 * 2 ^ shift.val := Nat.shiftLeft_eq 65535 shift.val
      have hsize : 65535 * 2 ^ 14 < UScalar.size .Usize := by
        rw [UScalar.size]
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      have hlt_sz : 65535 <<< shift.val < UScalar.size .Usize := by
        rw [hsh]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 65535 hpow) hsize
      have h65535 : (65535#usize : Usize).val = 65535 := by decide
      rw [hiv, h65535, Nat.mod_eq_of_lt hlt_sz]
    by_cases hc : ((shift < 14#u8) && (i < capacity)) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hs_lt : shift.val < 14 := hc.1
      have hi_lt : 65535 <<< shift.val < capacity.val := by
        have : i.val < capacity.val := hc.2; omega
      have hmax8 : UScalar.max .U8 = 255 := by scalar_tac
      obtain ⟨shift1, hs1, hs1v⟩ := ok_of_spec (UScalar.add_spec (x := shift) (y := 1#u8)
        (by rw [hmax8]; simp; omega))
      rw [hs1, bind_ok]
      have hs1_eq : shift1.val = shift.val + 1 := by simpa using hs1v
      obtain ⟨sh, hsh, hsh14, hshgo⟩ := shift_for_loop_spec capacity k shift1
        (by omega) (by omega)
      refine ⟨sh, hsh, hsh14, ?_⟩
      rw [hshgo, hs1_eq]
      conv_rhs => unfold tcpShiftFor.go
      have hnge14 : ¬ shift.val ≥ 14 := by omega
      have hnge_cap : ¬ (65535 <<< shift.val) ≥ capacity.val := by omega
      simp [hnge14, hnge_cap]
    · simp only [hc, ↓reduceIte]
      refine ⟨shift, rfl, hle, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      conv_rhs => unfold tcpShiftFor.go
      by_cases h14 : shift.val ≥ 14
      · simp [h14]; omega
      · have hs_lt : shift < 14#u8 := by change shift.val < 14; omega
        have hi_ge : (65535 <<< shift.val) ≥ capacity.val := by
          have := hc hs_lt; change ¬ i.val < capacity.val at this; omega
        simp [h14, hi_ge]

theorem shift_for_spec (capacity : Usize) :
    ∃ sh : U8, output.shift_for capacity = ok sh ∧
      sh.val ≤ 14 ∧ sh.val = tcpShiftFor capacity.val := by
  unfold output.shift_for tcpShiftFor
  exact shift_for_loop_spec capacity 14 0#u8 (by simp) (by simp)

/-! ## `alive.Conn` helpers (`user_timeout_deadline`, `arm_idle`, `start_idle`, `heard`) -/

theorem max64_spec (a b : U64) :
    ∃ m : U64, seq.max64 a b = ok m ∧ m.val = max a.val b.val := by
  unfold seq.max64
  by_cases h : a < b
  · simp only [h, ↓reduceIte]; exact ⟨b, rfl, by scalar_tac⟩
  · simp only [h, ↓reduceIte]; exact ⟨a, rfl, by scalar_tac⟩

theorem rto_ms_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ r : U64, conn.Conn.rto_ms bR bM eR eM c = ok r ∧ r.val = min c.incarnation.rtt.rto.val seq.FAR.val := by
  unfold conn.Conn.rto_ms fictionet_core.rtt.Tcp.impl.rto
  simp only [lift, bind_ok]
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hcast128 : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    have hlt : 18446744073709551615 < (2 : Nat) ^ 128 := by norm_num
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hgt : c.incarnation.rtt.rto > UScalar.cast .U128 seq.FAR
  · simp only [hgt, ↓reduceIte]
    have : seq.FAR.val < c.incarnation.rtt.rto.val := by rw [← hcast128]; exact hgt
    exact ⟨seq.FAR, rfl, by omega⟩
  · simp only [hgt, ↓reduceIte]
    have hle : c.incarnation.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ ((UScalar.cast .U128 seq.FAR).val < c.incarnation.rtt.rto.val) := hgt
      omega
    refine ⟨UScalar.cast .U64 c.incarnation.rtt.rto, rfl, ?_⟩
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sat_add_u64_val_far (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = seq.FAR.val := by
    have h1 : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
    have h2 : seq.FAR.val = U64.max := by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
    omega
  rw [hmax]
  change min seq.FAR.val (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) seq.FAR.val
  have hlt : min seq.FAR.val (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

private theorem ut_body_eq {B E : Type} (c : conn.Conn B E) (hfar : c.settings.user_timeout_ms ≠ seq.FAR)
    (hcl : c.incarnation.state ≠ .Closed) (hlis : c.incarnation.state ≠ .Listen) (htw : c.incarnation.state ≠ .TimeWait)
    (b2 : Bool)
    (hb2 : b2 = true ↔ c.incarnation.probe_answered = .Yes)
    (hiss : c.incarnation.probe_answered = .Yes → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) :
    userTimeoutDeadline c =
      if c.incarnation.send.window = 0#u64 ∧ b2 = true ∧ c.incarnation.send.iss.val < c.incarnation.send.una.val then seq.FAR.val
      else if c.incarnation.send.una.val < c.incarnation.send.max.val then
        min (c.incarnation.outstanding_since.val + c.settings.user_timeout_ms.val) seq.FAR.val
      else if c.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.incarnation.probes_unanswered.val then
        max (min (c.incarnation.last_heard.val + c.settings.user_timeout_ms.val) seq.FAR.val)
            (min (c.incarnation.keep_alive_from.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val := by
  have hb2_eq : b2 = (match c.incarnation.probe_answered with | .Yes => true | .No => false) := by
    cases hpa : c.incarnation.probe_answered <;> cases b2 <;> simp_all
  subst hb2_eq
  cases hst : c.incarnation.state <;> cases hpa : c.incarnation.probe_answered
  all_goals first
    | exact absurd hst hcl
    | exact absurd hst hlis
    | exact absurd hst htw
    | (simp [userTimeoutDeadline, hfar, hst, hpa]
       try (have hle := hiss hpa
            have hiff : c.incarnation.send.una.val ≠ c.incarnation.send.iss.val ↔ c.incarnation.send.iss.val < c.incarnation.send.una.val := by omega
            simp [hiff]))

theorem user_timeout_deadline_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ d : U64, alive.Conn.user_timeout_deadline bR bM eR eM c = ok d ∧
      (c.settings.user_timeout_ms = seq.FAR → d = seq.FAR) ∧
      (c.incarnation.state = .Closed ∨ c.incarnation.state = .Listen → d = seq.FAR) ∧
      ((c.incarnation.probe_answered = .Yes → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) → d.val = userTimeoutDeadline c) := by
  have hbody : ∀ (hfar : c.settings.user_timeout_ms ≠ seq.FAR) (hcl : c.incarnation.state ≠ .Closed) (hlis : c.incarnation.state ≠ .Listen)
      (htw : c.incarnation.state ≠ .TimeWait) (b2 : Bool) (hb2 : b2 = true ↔ c.incarnation.probe_answered = .Yes),
      ∃ d : U64,
        (if ((c.incarnation.send.window = 0#u64) && b2) && (c.incarnation.send.una > c.incarnation.send.iss)
         then ok seq.FAR
         else
           if c.incarnation.send.max > c.incarnation.send.una
           then ok (core.num.U64.saturating_add c.incarnation.outstanding_since c.settings.user_timeout_ms)
           else
             if (c.settings.keep_alive_ms != seq.FAR) && (c.incarnation.probes_unanswered >= 2#u8)
             then do
               let by_idle ← lift (core.num.U64.saturating_add c.incarnation.last_heard c.settings.user_timeout_ms)
               let i ← conn.Conn.rto_ms bR bM eR eM c
               let by_rto ← lift (core.num.U64.saturating_add c.incarnation.keep_alive_from i)
               seq.max64 by_idle by_rto
             else ok seq.FAR) = ok d ∧
        ((c.incarnation.probe_answered = .Yes → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) → d.val = userTimeoutDeadline c) := by
    intro hfar hcl hlis htw b2 hb2
    by_cases hzw : (((c.incarnation.send.window = 0#u64) && b2) && (c.incarnation.send.una > c.incarnation.send.iss)) = true
    · simp only [hzw, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzw
      have hgt : c.incarnation.send.iss.val < c.incarnation.send.una.val := hzw.2
      refine ⟨seq.FAR, rfl, fun hiss => ?_⟩
      rw [ut_body_eq c hfar hcl hlis htw b2 hb2 hiss]
      simp [hzw.1.1, hzw.1.2, hgt]
    · simp only [hzw, ↓reduceIte]
      have hzw_f : ¬ (c.incarnation.send.window = 0#u64 ∧ b2 = true ∧ c.incarnation.send.iss.val < c.incarnation.send.una.val) := by
        rintro ⟨h1, h2, h3⟩; apply hzw
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨h1, h2⟩, by scalar_tac⟩
      by_cases hgt : c.incarnation.send.max > c.incarnation.send.una
      · simp only [hgt, ↓reduceIte]
        have hlt : c.incarnation.send.una.val < c.incarnation.send.max.val := hgt
        refine ⟨_, rfl, fun hiss => ?_⟩
        rw [ut_body_eq c hfar hcl hlis htw b2 hb2 hiss]
        simp [hzw_f, hlt, sat_add_u64_val_far]
      · simp only [hgt, ↓reduceIte]
        have hle : ¬ (c.incarnation.send.una.val < c.incarnation.send.max.val) := hgt
        by_cases hka2 : ((c.settings.keep_alive_ms != seq.FAR) && (c.incarnation.probes_unanswered >= 2#u8)) = true
        · simp only [hka2, ↓reduceIte, lift, bind_ok]
          obtain ⟨rto, hrto, hrtov⟩ := rto_ms_spec bR bM eR eM c
          rw [hrto, bind_ok]
          obtain ⟨m, hm, hmv⟩ := max64_spec
            (core.num.U64.saturating_add c.incarnation.last_heard c.settings.user_timeout_ms)
            (core.num.U64.saturating_add c.incarnation.keep_alive_from rto)
          rw [hm]
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hka2
          have hp2 : 2 ≤ c.incarnation.probes_unanswered.val := hka2.2
          refine ⟨m, rfl, fun hiss => ?_⟩
          rw [ut_body_eq c hfar hcl hlis htw b2 hb2 hiss, hmv, sat_add_u64_val_far, sat_add_u64_val_far, hrtov]
          simp [hzw_f, hle, hka2.1, hp2]
        · simp only [hka2, ↓reduceIte]
          have hka2_f : ¬ (c.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.incarnation.probes_unanswered.val) := by
            rintro ⟨h1, h2⟩; apply hka2
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨h1, by scalar_tac⟩
          refine ⟨seq.FAR, rfl, fun hiss => ?_⟩
          rw [ut_body_eq c hfar hcl hlis htw b2 hb2 hiss]
          simp only [hzw_f, hle, hka2_f, ↓reduceIte]
  unfold alive.Conn.user_timeout_deadline
  by_cases hfar : c.settings.user_timeout_ms = seq.FAR
  · exact ⟨seq.FAR, by simp [hfar], fun _ => rfl, fun _ => rfl, fun _ => by simp [userTimeoutDeadline, hfar]⟩
  · simp only [hfar, ↓reduceIte]
    cases hst : c.incarnation.state with
    | Closed | Listen | TimeWait =>
      exact ⟨seq.FAR, by simp, (fun h => False.elim h), (fun _ => rfl),
        fun _ => by simp [userTimeoutDeadline, hst]⟩
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      cases hpa : c.incarnation.probe_answered with
      | No =>
        simp only [bind_ok]
        obtain ⟨d, hd, hdl⟩ := hbody hfar (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h)
          (by rw [hst]; intro h; cases h) false (by simp [hpa])
        exact ⟨d, by simpa using hd, (fun h => False.elim h), (by simp),
          fun _ => hdl (fun h => by rw [hpa] at h; cases h)⟩
      | Yes =>
        simp only [bind_ok]
        obtain ⟨d, hd, hdl⟩ := hbody hfar (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h)
          (by rw [hst]; intro h; cases h) true (by simp [hpa])
        exact ⟨d, by simpa using hd, (fun h => False.elim h), (by simp),
          fun h => hdl (fun _ => h trivial)⟩

theorem ka_body_eq {B E : Type} (c : conn.Conn B E) (eligible owed : Bool)
    (hel : eligible = true ↔ c.incarnation.state = .Established ∨ c.incarnation.state = .CloseWait ∨ c.incarnation.state = .FinWait2)
    (how : owed = true ↔ c.incarnation.keep_alive_owed = .Owed) :
    keepAliveDeadline c =
      if c.settings.keep_alive_ms = seq.FAR ∨ eligible = false ∨ c.incarnation.send.max ≠ c.incarnation.send.una ∨ owed = true
      then seq.FAR.val
      else
        let byIdle := min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val
        let byProbe := if 0 < c.incarnation.probes_unanswered.val then
          max byIdle (min (c.incarnation.keep_alive_from.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else byIdle
        if c.incarnation.last_keep_alive = seq.FAR then byProbe
        else max byProbe
          (min (c.incarnation.last_keep_alive.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val) := by
  have hel_eq : eligible = (match c.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) := by
    cases hst : c.incarnation.state <;> cases eligible <;> simp_all
  have how_eq : owed = (match c.incarnation.keep_alive_owed with | .Owed => true | .No => false) := by
    cases hkow : c.incarnation.keep_alive_owed <;> cases owed <;> simp_all
  subst hel_eq; subst how_eq
  cases hst : c.incarnation.state <;> cases hkow : c.incarnation.keep_alive_owed <;> simp [keepAliveDeadline, hst, hkow]

/-! ## `user.Conn.seat_iss` -/

theorem seat_iss_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (iss : U32) :
    ∃ (start urg : U64),
      user.Conn.seat_iss bR bM eR eM c iss =
        ok { c with
              incarnation.send := { c.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start },
              incarnation.congestion := { c.incarnation.congestion with recover := start },
              incarnation.isn := conn.Isn.Seated,
              incarnation.send_cold := { c.incarnation.send_cold with urgent := urg } } ∧
      start.val = seq.CYCLE.val + iss.val ∧
      (c.incarnation.send_cold.urgent_active = false → urg = c.incarnation.send_cold.urgent) := by
  unfold user.Conn.seat_iss
  simp only [lift, bind_ok]
  have hiss : (core.convert.num.FromU64U32.from iss).val = iss.val := by
    have hb : iss.val < 2 ^ 64 := by scalar_tac
    change (BitVec.setWidth 64 iss.bv).toNat = iss.val
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt hb
  have hsum : seq.CYCLE.val + (core.convert.num.FromU64U32.from iss).val ≤ UScalar.max .U64 := by
    have hcyc : seq.CYCLE.val = 2 ^ 32 := seq.CYCLE_val
    rw [hiss, hcyc]; scalar_tac
  obtain ⟨start, hstart, hstartv⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from iss) hsum)
  rw [hstart, bind_ok]
  have hsc : { c.incarnation.send_cold with urgent := c.incarnation.send_cold.urgent } = c.incarnation.send_cold := by
    cases c.incarnation.send_cold; rfl
  split
  · rename_i hu
    simp only [seq.sub0, lift, bind_ok]
    exact ⟨start, _, rfl, by rw [hstartv, hiss], fun h => Bool.noConfusion (h.symm.trans hu)⟩
  · refine ⟨start, c.incarnation.send_cold.urgent, ?_, by rw [hstartv, hiss], fun _ => rfl⟩
    exact congrArg ok (congrArg (fun sc =>
      { c with
        incarnation.send := { c.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { c.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated, incarnation.send_cold := sc }) hsc.symm)

/-! ## `quoted_ends`, `listen`, and `Tcp.flush_row_reset` -/

private theorem quoted_ends_loop_spec (orig : Slice U8) (h40 : 40 ≤ orig.length) :
    ∀ (k : Nat) (s d : Std.Array U8 16#usize) (at' : Usize), 16 - at'.val ≤ k →
      ∃ res, quoted_ends_loop orig s d at' = ok res
  | 0, s, d, at', hk => by
    unfold quoted_ends_loop
    have hge : ¬ at' < 16#usize := fun h => by have : at'.val < 16 := h; omega
    simp only [hge, ↓reduceIte]
    exact ⟨(s, d), rfl⟩
  | k + 1, s, d, at', hk => by
    unfold quoted_ends_loop
    have hm := usize_max_ge_40
    by_cases hlt : at' < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < 16 := hlt
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := at') (by rw [usize_max_eq]; simp; omega))
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (Slice.index_usize_spec orig i (by simp at hiv; omega))
      obtain ⟨a, ha, -⟩ := ok_of_spec (Std.Array.update_spec s at' i1 (by simpa using hat))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := 24#usize) (y := at') (by rw [usize_max_eq]; simp; omega))
      obtain ⟨i3, hi3, -⟩ := ok_of_spec (Slice.index_usize_spec orig i2 (by simp at hi2v; omega))
      obtain ⟨a1, ha1, -⟩ := ok_of_spec (Std.Array.update_spec d at' i3 (by simpa using hat))
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by rw [usize_max_eq]; simp; omega))
      simp only [hi, hi1, ha, hi2, hi3, ha1, hat1, bind_ok]
      exact quoted_ends_loop_spec orig h40 k a a1 at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]
      exact ⟨(s, d), rfl⟩

theorem quoted_ends_spec (orig : Slice U8) :
    ∃ o, quoted_ends orig = ok o ∧
      ∀ src dst, o = some (src, dst) → ∃ net, network_of src dst = ok (some net) := by
  unfold quoted_ends
  by_cases hemp : orig.length = 0
  · have hb : core.slice.Slice.is_empty orig = ok true := by
      unfold core.slice.Slice.is_empty
      simp [List.isEmpty_iff_length_eq_zero, Slice.length] at hemp ⊢
      exact hemp
    rw [hb, bind_ok]
    exact ⟨none, by simp, fun _ _ h => by cases h⟩
  · have hb : core.slice.Slice.is_empty orig = ok false := by
      unfold core.slice.Slice.is_empty
      simp only [ok.injEq, decide_eq_false_iff_not]
      intro hnil; apply hemp; simp [Slice.length, hnil]
    rw [hb, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i, hi, -⟩ := ok_of_spec (Slice.index_usize_spec orig 0#usize
      (by have : 0 < orig.length := Nat.pos_of_ne_zero hemp; simpa using this))
    obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i 4#i32 (by decide) (by decide))
    rw [hi, bind_ok, hi1, bind_ok]
    by_cases h6 : i1 = 6#u8
    · simp only [h6, ↓reduceIte]
      by_cases h40 : Slice.len orig < 40#usize
      · simp only [h40, ↓reduceIte]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · simp only [h40, ↓reduceIte]
        have hge : 40 ≤ orig.length := by
          have : ¬ (Slice.len orig).val < 40 := h40
          rw [Slice.len_val] at this; omega
        obtain ⟨⟨s1, d1⟩, hloop⟩ := quoted_ends_loop_spec orig hge 16 _ _ 0#usize (by simp)
        rw [hloop, bind_ok]
        exact ⟨some (.V6 s1, .V6 d1), rfl, fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V6 (core.num.U128.from_be_bytes s1) (core.num.U128.from_be_bytes d1),
            by simp [network_of, lift]⟩⟩
    · simp only [h6, ↓reduceIte]
      by_cases h20 : Slice.len orig < 20#usize
      · simp only [h20, ↓reduceIte]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · simp only [h20, ↓reduceIte]
        have hge : 20 ≤ orig.length := by
          have : ¬ (Slice.len orig).val < 20 := h20
          rw [Slice.len_val] at this; omega
        obtain ⟨i3, hi3, -⟩ := ok_of_spec (Slice.index_usize_spec orig 12#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i4, hi4, -⟩ := ok_of_spec (Slice.index_usize_spec orig 13#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i5, hi5, -⟩ := ok_of_spec (Slice.index_usize_spec orig 14#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i6, hi6, -⟩ := ok_of_spec (Slice.index_usize_spec orig 15#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i7, hi7, -⟩ := ok_of_spec (Slice.index_usize_spec orig 16#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i8, hi8, -⟩ := ok_of_spec (Slice.index_usize_spec orig 17#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i9, hi9, -⟩ := ok_of_spec (Slice.index_usize_spec orig 18#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i10, hi10, -⟩ := ok_of_spec (Slice.index_usize_spec orig 19#usize (by simp [Slice.length] at hge ⊢; omega))
        simp only [hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, bind_ok]
        let a4 : Std.Array U8 4#usize := Std.Array.make 4#usize [i3, i4, i5, i6]
        let b4 : Std.Array U8 4#usize := Std.Array.make 4#usize [i7, i8, i9, i10]
        exact ⟨some (.V4 a4, .V4 b4), rfl, fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V4 (core.num.U32.from_be_bytes a4) (core.num.U32.from_be_bytes b4),
            by simp [network_of, lift]⟩⟩

theorem listen_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize)
    (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    ((seg.flags &&& arrive.RST) != 0#u8 →
      listen bR bM eR eM row key mss window_scale sack_permitted seg ends now = ok (.None, row)) ∧
    ((seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) != 0#u8 →
      listen bR bM eR eM row key mss window_scale sack_permitted seg ends now = ok (.Reset seg.ack, row)) ∧
    ((seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) = 0#u8 → (seg.flags &&& arrive.SYN) != 0#u8 →
      listen bR bM eR eM row key mss window_scale sack_permitted seg ends now =
        (do let ts_off ← ts_offset key ends
            let accepted ← user.Conn.accept_syn bR bM eR eM row mss window_scale sack_permitted seg ends now
            let stamped := { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := ts_off } }
            if accepted.agreed.send_mss = 0#u64 then
              let closed ← arrive.Conn.reset bR bM eR eM stamped
              let reply ← arrive.reset_for seg
              ok (reply, closed)
            else ok (.None, stamped))) ∧
    ((seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) = 0#u8 → (seg.flags &&& arrive.SYN) = 0#u8 →
      listen bR bM eR eM row key mss window_scale sack_permitted seg ends now = ok (.None, row)) := by
  have hhas : ∀ f : U8, arrive.has seg.flags f = ok ((seg.flags &&& f) != 0#u8) := fun f =>
    TcpLayerHas.has_eq _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hrst; unfold fictionet_layer_tcp.listen; rw [hhas, bind_ok]; simp [hrst]
  · intro hrst hack; unfold fictionet_layer_tcp.listen; rw [hhas, bind_ok]; simp [hrst, hhas, hack]
  · intro hrst hack hsyn; unfold fictionet_layer_tcp.listen; rw [hhas, bind_ok]; simp [hrst, hhas, hack, hsyn]
  · intro hrst hack hsyn; unfold fictionet_layer_tcp.listen; rw [hhas, bind_ok]; simp [hrst, hhas, hack, hsyn]

variable {M Bf Rn Rw Ow : Type}

theorem flush_row_reset_none_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (hnone : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok none ∨
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) ∧
        row.reset = conn.Reset.None) :
    ∃ s', Tcp.flush_row_reset mem s at_ = ok s' ∧ TcpRowsEquiv mem s' s ∧
      s'.generation = s.generation := by
  unfold Tcp.flush_row_reset
  obtain ⟨o, back, ho, hmut⟩ := hRows.1 s.rows at_
  rw [hmut, bind_ok]
  simp only [uncurry_apply_pair]
  cases o with
  | none =>
    have hb := hRows.2.2.2 s.rows at_ back hmut
    rw [hb]
    exact ⟨s, rfl, tcpRowsEquiv_refl mem s, rfl⟩
  | some row =>
    rcases hnone with h | ⟨r', hr', hrst⟩
    · rw [ho] at h; cases ok_inj h
    · rw [ho] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
      simp only [hrst]
      obtain ⟨hcnt', hrow'⟩ := hRows.2.1 s.rows at_ row back hmut row
      refine ⟨{ s with rows := back (some row) }, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_, rfl⟩, rfl⟩
      rw [hrow' j]
      by_cases hja : j = at_
      · subst hja; simp [ho]
      · simp [hja]

end TcpLayerTopHandshakeConnSpecs
