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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs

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

/-- Pure `U64` value computed by `alive.Conn.user_timeout_deadline` in any state. -/
def userTimeoutVal (c : conn.Conn B E) : U64 :=
  if c.user_timeout_ms = seq.FAR then seq.FAR
  else if match c.state with | .Closed | .Listen | .TimeWait => true | _ => false then seq.FAR
  else if ((c.send.window = 0#u64) && (match c.probe_answered with | .Yes => true | .No => false)) &&
      (c.send.una > c.send.iss) then seq.FAR
  else if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
  else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
    TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
      (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.rtoMs c))
  else seq.FAR

/-- Pure `U64` keep-alive deadline computed by `alive.Conn.arm_idle` in any state. -/
def keepAliveVal (c : conn.Conn B E) : U64 :=
  match c.keep_alive_owed with
  | .Owed => seq.FAR
  | .No =>
    let eligible := match c.state with | .Established | .FinWait2 | .CloseWait => true | _ => false
    if (c.keep_alive_ms = seq.FAR) || !eligible || (c.send.max != c.send.una) then seq.FAR
    else
      let by_idle := core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms
      let by_probe := if c.probes_unanswered > 0#u8 then
        TcpEffect.greater by_idle (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.rtoMs c))
      else by_idle
      if c.last_keep_alive = seq.FAR then by_probe
      else TcpEffect.greater by_probe (core.num.U64.saturating_add c.last_keep_alive (TcpEffect.rtoMs c))

theorem user_timeout_deadline_general_spec (c : conn.Conn B E) :
    alive.Conn.user_timeout_deadline iR iM eR eM c = ok (userTimeoutVal c) := by
  unfold alive.Conn.user_timeout_deadline userTimeoutVal
  cases hst : c.state <;> cases hp : c.probe_answered <;>
    simp [hst, hp, lift, TcpEffect.rto_ms_eq, TcpEffect.max64_eq] <;> split_ifs <;> rfl

theorem keepAliveVal_val_eq_keepAliveDeadline (c : conn.Conn B E) :
    (keepAliveVal c).val = keepAliveDeadline c := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hsat : ∀ a b : U64, (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := fun a b => by
    rw [core.num.U64.saturating_add_val_eq, hmax, hfar]; omega
  have hmax64 : ∀ a b : U64, (TcpEffect.greater a b).val = max a.val b.val := fun a b => by
    unfold TcpEffect.greater
    by_cases h : a < b
    · have hv : a.val < b.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (a.val < b.val) := h; simp only [h, ↓reduceIte]; omega
  unfold keepAliveVal keepAliveDeadline
  have hbranch :
      (if (c.keep_alive_ms = seq.FAR) || (c.send.max != c.send.una) then seq.FAR
       else
         let by_idle := core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms
         let by_probe := if c.probes_unanswered > 0#u8 then
           TcpEffect.greater by_idle (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.rtoMs c))
         else by_idle
         if c.last_keep_alive = seq.FAR then by_probe
         else TcpEffect.greater by_probe (core.num.U64.saturating_add c.last_keep_alive (TcpEffect.rtoMs c))).val =
      if c.keep_alive_ms = seq.FAR ∨ c.send.max ≠ c.send.una then seq.FAR.val
      else
        let byIdle := min (c.keep_alive_from.val + c.keep_alive_ms.val) seq.FAR.val
        let byProbe := if 0 < c.probes_unanswered.val then
          max byIdle (min (c.keep_alive_from.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else byIdle
        if c.last_keep_alive = seq.FAR then byProbe
        else max byProbe (min (c.last_keep_alive.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val) := by
    by_cases hms : c.keep_alive_ms = seq.FAR
    · simp [hms]
    · by_cases hmx : c.send.max = c.send.una
      · simp only [hms, hmx, decide_false, Bool.false_or, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, ne_eq, not_true_eq_false, false_or, or_self]
        by_cases hpr : c.probes_unanswered > 0#u8
        · have hprv : 0 < c.probes_unanswered.val := hpr
          by_cases hl : c.last_keep_alive = seq.FAR
          · simp only [hpr, hprv, hl, ↓reduceIte, hmax64, hsat, TcpEffect.rtoMs_val]
          · simp only [hpr, hprv, hl, ↓reduceIte, hmax64, hsat, TcpEffect.rtoMs_val]
        · have hprv : ¬ (0 < c.probes_unanswered.val) := hpr
          by_cases hl : c.last_keep_alive = seq.FAR
          · simp only [hpr, hprv, hl, ↓reduceIte, hsat]
          · simp only [hpr, hprv, hl, ↓reduceIte, hmax64, hsat, TcpEffect.rtoMs_val]
      · simp [hms, hmx]
  cases hko : c.keep_alive_owed <;> cases hst : c.state <;>
    simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_or, or_true, false_or, or_false]
  all_goals first | rfl | exact hbranch

theorem userTimeoutVal_val_eq_userTimeoutDeadline (c : conn.Conn B E)
    (hiss_le : c.send.iss.val ≤ c.send.una.val) :
    (userTimeoutVal c).val = userTimeoutDeadline c := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hsat : ∀ a b : U64, (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := fun a b => by
    rw [core.num.U64.saturating_add_val_eq, hmax, hfar]; omega
  have hmax64 : ∀ a b : U64, (TcpEffect.greater a b).val = max a.val b.val := fun a b => by
    unfold TcpEffect.greater
    by_cases h : a < b
    · have hv : a.val < b.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (a.val < b.val) := h; simp only [h, ↓reduceIte]; omega
  unfold userTimeoutVal userTimeoutDeadline
  by_cases hms : c.user_timeout_ms = seq.FAR
  · simp [hms]
  · simp only [hms, ↓reduceIte, false_or]
    have hbranch :
        (if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
         else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
           TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
             (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.rtoMs c))
         else seq.FAR).val =
        if c.send.una.val < c.send.max.val then
          min (c.outstanding_since.val + c.user_timeout_ms.val) seq.FAR.val
        else if c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val then
          max (min (c.last_heard.val + c.user_timeout_ms.val) seq.FAR.val)
            (min (c.keep_alive_from.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else seq.FAR.val := by
      by_cases hgt : c.send.max > c.send.una
      · have hgtv : c.send.una.val < c.send.max.val := hgt
        simp only [hgt, hgtv, ↓reduceIte, hsat]
      · have hngtv : ¬ (c.send.una.val < c.send.max.val) := hgt
        simp only [hgt, hngtv, ↓reduceIte]
        by_cases hka : c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨hka.1, hka.2⟩
          simp only [hkab, ↓reduceIte]; split_ifs
          rw [hmax64, hsat, hsat, TcpEffect.rtoMs_val]
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = false := by
            cases hb : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8))
            · rfl
            · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hb
              exact absurd ⟨hb.1, hb.2⟩ hka
          simp only [hkab, Bool.false_eq_true, ↓reduceIte]; split_ifs; rfl
    cases hst : c.state <;> cases hp : c.probe_answered <;>
      simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false,
        ↓reduceIte, false_and, and_false, and_true]
    all_goals try exact hbranch
    all_goals (
      by_cases hw : c.send.window = 0#u64 <;> by_cases hsy : c.send.una = c.send.iss
      · have hgt : ¬ (c.send.una > c.send.iss) := by
          rw [hsy]; intro h; have : c.send.iss.val < c.send.iss.val := h; omega
        have hbeq : (c.send.una == c.send.iss) = true := beq_iff_eq.mpr hsy
        simp only [hw, hgt, hbeq, decide_true, decide_false, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hbranch
      · by_cases hgt : c.send.una > c.send.iss
        · have hbeq : (c.send.una == c.send.iss) = false := beq_false_of_ne hsy
          simp [hw, hgt, hbeq]
        · exfalso
          have h1 : ¬ (c.send.iss.val < c.send.una.val) := hgt
          have h2 : c.send.una.val ≠ c.send.iss.val := fun h => hsy (UScalar.eq_of_val_eq h)
          omega
      · simp only [hw, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hbranch
      · simp only [hw, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hbranch)

theorem arm_idle_general_spec (c : conn.Conn B E) :
    ∃ idl w : U64,
      alive.Conn.arm_idle iR iM eR eM c =
        ok { c with
          incarnation.timers := { c.incarnation.timers with idle := idl, wake := w },
          incarnation.keep_alive_at := keepAliveVal c,
          incarnation.user_timeout_at := userTimeoutVal c } ∧
      idl.val = min (keepAliveVal c).val (userTimeoutVal c).val ∧
      w.val = min c.incarnation.timers.retransmit.val
        (min c.incarnation.timers.ack.val
          (min c.incarnation.timers.time_wait.val
            (min c.incarnation.timers.persist.val idl.val))) := by
  obtain ⟨idl, hidl, hidlv⟩ := TcpEffect.min64_exists (keepAliveVal c) (userTimeoutVal c)
  obtain ⟨w, hw, hwv⟩ := TcpEffect.settle_exists { c.incarnation.timers with idle := idl }
  refine ⟨idl, w, ?_, hidlv, hwv⟩
  have hst_eta : ∀ st, c.incarnation.state = st → ({ c with incarnation.state := st } : conn.Conn B E) = c := fun _ h => by rw [← h]
  have hst_ka : ∀ st ka, c.incarnation.state = st →
      ({ c with incarnation.state := st, incarnation.keep_alive_at := ka } : conn.Conn B E) = { c with incarnation.keep_alive_at := ka } :=
    fun _ _ h => by rw [← h]
  have hst_end : ∀ st tm ka ut, c.incarnation.state = st →
      ({ c with incarnation.state := st, incarnation.timers := tm, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } : conn.Conn B E) =
      { c with incarnation.timers := tm, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } :=
    fun _ _ _ _ h => by rw [← h]
  have hut_any : ∀ ka, userTimeoutVal { c with incarnation.keep_alive_at := ka } = userTimeoutVal c := fun _ => by
    simp [userTimeoutVal, TcpEffect.rtoMs]
  have htail : ∀ (st : conn.State) (ka : U64), c.incarnation.state = st → ka = keepAliveVal c →
      (do
        let i ← alive.Conn.user_timeout_deadline iR iM eR eM { c with incarnation.state := st, incarnation.keep_alive_at := ka }
        let i1 ← seq.min64 ka i
        let t ← conn.Timers.settle { c.incarnation.timers with idle := i1 }
        ok { c with incarnation.state := st, incarnation.timers := t, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := i }) =
      ok { c with
        incarnation.timers := { c.incarnation.timers with idle := idl, wake := w },
        incarnation.keep_alive_at := keepAliveVal c,
        incarnation.user_timeout_at := userTimeoutVal c } := by
    intro st ka hst hka
    rw [hst_ka st ka hst, user_timeout_deadline_general_spec, hut_any, bind_ok,
      hka, hidl, bind_ok, hw, bind_ok, hst_end st _ _ _ hst]
  have hka_val : ∀ (st : conn.State) (inelig : Bool), c.incarnation.state = st →
      inelig = !(match c.incarnation.state with | .Established | .FinWait2 | .CloseWait => true | _ => false) →
      (if ((c.keep_alive_ms = seq.FAR) || inelig) || (c.incarnation.send.max != c.incarnation.send.una) then ok seq.FAR
       else do
         let by_idle ← lift (core.num.U64.saturating_add c.incarnation.keep_alive_from c.keep_alive_ms)
         let keep_alive1 ←
           if c.incarnation.probes_unanswered > 0#u8 then do
             let i ← conn.Conn.rto_ms iR iM eR eM { c with incarnation.state := st }
             let i1 ← lift (core.num.U64.saturating_add c.incarnation.keep_alive_from i)
             seq.max64 by_idle i1
           else ok by_idle
         if c.incarnation.last_keep_alive = seq.FAR then ok keep_alive1
         else
           let i ← conn.Conn.rto_ms iR iM eR eM { c with incarnation.state := st }
           let i1 ← lift (core.num.U64.saturating_add c.incarnation.last_keep_alive i)
           seq.max64 keep_alive1 i1) =
      ok (if (c.keep_alive_ms = seq.FAR) || inelig || (c.incarnation.send.max != c.incarnation.send.una) then seq.FAR
          else
            let by_idle := core.num.U64.saturating_add c.incarnation.keep_alive_from c.keep_alive_ms
            let by_probe := if c.incarnation.probes_unanswered > 0#u8 then
              TcpEffect.greater by_idle (core.num.U64.saturating_add c.incarnation.keep_alive_from (TcpEffect.rtoMs c))
            else by_idle
            if c.incarnation.last_keep_alive = seq.FAR then by_probe
            else TcpEffect.greater by_probe (core.num.U64.saturating_add c.incarnation.last_keep_alive (TcpEffect.rtoMs c))) := by
    intro st inelig hst _
    by_cases hcond : ((c.keep_alive_ms = seq.FAR) || inelig || (c.incarnation.send.max != c.incarnation.send.una)) = true
    · simp only [hcond, ↓reduceIte]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      by_cases hp : c.incarnation.probes_unanswered > 0#u8 <;>
        by_cases hl : c.incarnation.last_keep_alive = seq.FAR <;>
        simp only [hp, ↓reduceIte, hst_eta _ hst, TcpEffect.rto_ms_eq, bind_ok, lift, TcpEffect.max64_eq] <;>
        simp only [hl, ↓reduceIte, bind_ok, TcpEffect.max64_eq]
  unfold alive.Conn.arm_idle
  split <;> (
    rename_i hst
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, not_true_eq_false,
      not_false_eq_true, decide_true, decide_false]
    rw [hka_val _ _ hst (by simp [hst]), bind_ok]
    split <;> (
      rename_i hko
      simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
      apply htail _ _ hst
      unfold keepAliveVal
      simp only [hko, hst, Bool.not_true, Bool.not_false]))

theorem start_sending_reset_spec (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hclosed : c.incarnation.state = .Closed) :
    let sl := lwB.view c.recv_buffer.storage
    ∃ shU8 : U8, ∃ cm1 : U8, ∃ cg0 : congestion.Congestion,
      user.Conn.start_sending iR iM eR eM c =
        ok { c with
          incarnation.ack_owed := false,
          incarnation.cold_mask := cm1,
          incarnation.keep_alive_owed := conn.KeepAlive.No,
          incarnation.probes_unanswered := 0#u8,
          incarnation.probe_answered := conn.Answered.No,
          incarnation.last_heard := c.now,
          incarnation.keep_alive_from := c.now,
          incarnation.outstanding_since := c.now,
          incarnation.keep_alive_at := seq.FAR,
          incarnation.user_timeout_at := seq.FAR,
          incarnation.agreed := { c.incarnation.agreed with
            send_shift := 0#u8,
            receive_shift := shU8,
            stamps := conn.Stamps.Off,
            scaling := conn.Scaling.Off,
            sack := conn.Sack.Off,
            ecn := conn.Ecn.Off },
          incarnation.timers := conn.Timers.NONE,
          incarnation.send := { c.incarnation.send with
            iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
            window := 0#u64, max_window := 0#u64,
            fin := conn.Fin.None },
          incarnation.recv := { c.incarnation.recv with
            unacknowledged := 0#u8, fin := false },
          early := { c.early with len := 0#usize, dropped := 0#u64 },
          send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
          recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
          incarnation.congestion := cg0,
          incarnation.rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
          incarnation.rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
          incarnation.min_rtt_sample := none,
          incarnation.isn := conn.Isn.Due,
          incarnation.soft_error := none,
          incarnation.idle := TcpLayerSettleIdle.idleOf c.settings,
          incarnation.retrans := { c.incarnation.retrans with
            una_since := c.now, retry_since := c.now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
            r1_advised := false, probe_at := seq.FAR, negative_advice_owed := false },
          incarnation.karn := { c.incarnation.karn with active := false },
          incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
          incarnation.send_cold := conn.SendCold.EMPTY,
          incarnation.has_rx_ack_window := false,
          incarnation.last_rx_ack_window := 0#u16,
          sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
          incarnation.recv_cold := conn.RecvCold.EMPTY,
          incarnation.cc := { cubic := congestion.Cubic.INITIAL } } ∧
      shU8.val = TcpProtoSpec.HostCalls.tcpShiftFor sl.length ∧
      shU8.val ≤ 14 ∧
      (cm1.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      cg0.recovery = .None := by
  intro sl
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hseat0 : seq.CYCLE + core.convert.num.FromU64U32.from 0#u32 = ok seq.CYCLE := by
    have h0v : (core.convert.num.FromU64U32.from 0#u32).val = 0 := rfl
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE)
      (y := core.convert.num.FromU64U32.from 0#u32) (by rw [hmax64, hcyc, h0v]; omega))
    have : z = seq.CYCLE := UScalar.eq_of_val_eq (by omega)
    rwa [this] at hz
  obtain ⟨shU8, hsh_ok, hsh_le⟩ := shift_for_loop_ok (Slice.len sl) 0#u8 14 (by simp) (by simp)
  have hsh_eq : shU8.val = TcpProtoSpec.HostCalls.tcpShiftFor sl.length := by
    have h1 := TcpLayerTopStart.output_shift_for_spec (Slice.len sl) shU8 hsh_ok
    rw [Slice.len_val sl] at h1; exact h1
  have hrtt_def : fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default =
      ok { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := rfl
  have hrtt_new : fictionet_core.rtt.Tcp.new
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } =
      ok { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false } := by
    unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; rfl
  obtain ⟨cg0, hcg0, -, -, -, -, hcg0_ry, -⟩ := congestion_opened_ok conn.DEFAULT_MSS_V4 seq.CYCLE congestion.Repair.Partial
    (by rewrite [conn.DEFAULT_MSS_V4_eq]; decide) (Nat.le_refl _) (by omega)
  let c_pre_idle : conn.Conn B E := { c with
    incarnation.ack_owed := false,
    incarnation.cold_mask := c.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED,
    incarnation.keep_alive_owed := conn.KeepAlive.No,
    incarnation.probes_unanswered := 0#u8,
    incarnation.probe_answered := conn.Answered.No,
    incarnation.last_heard := c.now,
    incarnation.keep_alive_from := c.now,
    incarnation.outstanding_since := c.now,
    incarnation.agreed := { c.incarnation.agreed with
      send_shift := 0#u8,
      receive_shift := shU8,
      stamps := conn.Stamps.Off,
      scaling := conn.Scaling.Off,
      sack := conn.Sack.Off,
      ecn := conn.Ecn.Off },
    incarnation.timers := conn.Timers.NONE,
    incarnation.send := { c.incarnation.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := 0#u64, max_window := 0#u64,
      fin := conn.Fin.None },
    incarnation.recv := { c.incarnation.recv with
      unacknowledged := 0#u8, fin := false },
    early := { c.early with len := 0#usize, dropped := 0#u64 },
    send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
    incarnation.congestion := cg0,
    incarnation.rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
    incarnation.rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
    incarnation.min_rtt_sample := none,
    incarnation.isn := conn.Isn.Due,
    incarnation.soft_error := none,
    incarnation.idle := TcpLayerSettleIdle.idleOf c.settings,
    incarnation.retrans := { c.incarnation.retrans with
      una_since := c.now, retry_since := c.now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
      r1_advised := false, probe_at := seq.FAR, negative_advice_owed := false },
    incarnation.karn := { c.incarnation.karn with active := false },
    incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
    incarnation.send_cold := conn.SendCold.EMPTY,
    incarnation.has_rx_ack_window := false,
    incarnation.last_rx_ack_window := 0#u16,
    sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
    incarnation.recv_cold := conn.RecvCold.EMPTY,
    incarnation.cc := { cubic := congestion.Cubic.INITIAL } }
  obtain ⟨idl0, w0, harm0, hidl0v, hw0v⟩ := arm_idle_general_spec iR iM eR eM c_pre_idle
  have hka0 : keepAliveVal c_pre_idle = seq.FAR := by unfold keepAliveVal; simp [c_pre_idle, hclosed]
  have hut0 : userTimeoutVal c_pre_idle = seq.FAR := by unfold userTimeoutVal; simp [c_pre_idle, hclosed]
  rw [hka0, hut0] at harm0 hidl0v
  have hidl0_eq : idl0 = seq.FAR := UScalar.eq_of_val_eq (by simpa using hidl0v)
  have hw0_eq : w0 = seq.FAR := UScalar.eq_of_val_eq (by rw [hw0v, hidl0_eq]; simp [c_pre_idle, conn.Timers.NONE])
  rw [hidl0_eq, hw0_eq] at harm0
  have htim_none : ({ conn.Timers.NONE with idle := seq.FAR, wake := seq.FAR } : conn.Timers) = conn.Timers.NONE := by
    simp [conn.Timers.NONE]
  let c_idle := { c_pre_idle with incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR }
  have harm0' : alive.Conn.arm_idle iR iM eR eM c_pre_idle = ok c_idle := by
    rw [harm0]; congr 1; simp only [c_pre_idle, c_idle, htim_none]
  obtain ⟨cm1, hrcm1, hdef1, _⟩ := refresh_cold_mask_spec iR iM eR eM c_idle
  have hseat_ok : ∃ sc', user.Conn.seat_iss iR iM eR eM c 0#u32 =
      ok { c with
        incarnation.send := { c.incarnation.send with iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE },
        incarnation.congestion := { c.incarnation.congestion with recover := seq.CYCLE },
        incarnation.isn := conn.Isn.Seated,
        incarnation.send_cold := sc' } := by
    unfold user.Conn.seat_iss
    rw [lift, bind_ok, hseat0, bind_ok]
    cases hu : c.incarnation.send_cold.urgent_active
    · exact ⟨c.incarnation.send_cold, by simp [hu]⟩
    · let u_new : U64 := core.num.U64.saturating_add (core.num.U64.saturating_add seq.CYCLE 1#u64)
        (core.num.U64.saturating_sub c.incarnation.send_cold.urgent (core.num.U64.saturating_add c.incarnation.send.iss 1#u64))
      refine ⟨{ c.incarnation.send_cold with urgent := u_new }, ?_⟩
      simp only [hu, ↓reduceIte, lift, seq.sub0, bind_ok, u_new]
  obtain ⟨sc', hseat_run⟩ := hseat_ok
  have hrun : user.Conn.start_sending iR iM eR eM c = ok { c_idle with incarnation.cold_mask := cm1 } := by
    unfold user.Conn.start_sending assemble.Runs.clear ring.Ring.clear ring.Ring.capacity
    have hsl : lwB.view c.recv_buffer.storage = sl := rfl
    change Std.bind (user.Conn.seat_iss iR iM eR eM c 0#u32) _ = _
    rw [hseat_run, bind_ok, bind_ok, bind_ok, bind_ok, bind_ok, lwB.as_ref, bind_ok, hsl, bind_ok]
    unfold output.shift_for
    rw [hsh_ok, bind_ok, hrtt_def, bind_ok, hrtt_new, bind_ok, hcg0, bind_ok, lift, bind_ok, lift, bind_ok]
    simp only [TcpLayerSettleIdle.settle_idle_eq, TcpLayerSettleIdle.idleOf]
    by_cases hidle : (c.settings.keep_alive_ms &&& c.settings.user_timeout_ms) = seq.FAR <;>
      simp only [hidle, ↓reduceIte, bind_ok, TcpEffect.start_idle_arm] <;>
      simp only [c_pre_idle, TcpLayerSettleIdle.idleOf, hidle, ↓reduceIte] at harm0' <;>
      rw [harm0', bind_ok, hrcm1]
  have hdef_zero : (cm1.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef1]
    have h1 : (c.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED).val = c.incarnation.cold_mask.val &&& (~~~conn.COLD_DEFERRED).val :=
      BitVec.toNat_and c.incarnation.cold_mask.bv (~~~conn.COLD_DEFERRED).bv
    have h2 : (~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val = 0 := by
      rewrite [conn.COLD_DEFERRED_eq]; decide
    rw [h1, Nat.and_assoc, h2, Nat.and_zero]
  exact ⟨shU8, cm1, cg0, hrun, hsh_eq, hsh_le, hdef_zero, hcg0_ry⟩

def stampBytes (stamp : Option U32) : U64 :=
  if stamp.isSome then arrive.TIMESTAMPS_LEN else 0#u64

end conn
end TcpLayerTopCloseArriveSpec
