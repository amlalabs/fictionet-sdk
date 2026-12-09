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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Tw.Enter
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Arrive.AfterAck
import TcpLayer.Effect.Alive.FinWait2

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec TcpLayerTimeWait
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSpec

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # Per-function `*_spec` lemmas for Phase 3 arrival (`arrive_close_fin`)

Thin, total, named-projection specifications of the Phase-3-exclusive arrival
functions in `arrive.rs`, `conn.rs`, `alive.rs`, and `lib.rs`:

* `arm_idle_general_spec`: `alive.Conn.arm_idle` in every state.
* `enter_time_wait_spec`: `conn.Conn.enter_time_wait` (`timers.time_wait` + `tw_at_far` exact).
* `time_wait_again_spec`: `arrive.Conn.time_wait_again` (`restartsTimeWait` dup FIN).
* `after_ack_spec`: `arrive.Conn.after_ack` (`FinWait1 → FinWait2`, `Closing → TimeWait`, `LastAck → Closed + Normal`).
* `arrive_fin_spec`: `arrive.Conn.arrive_fin` (`Established → CloseWait`, `FinWait1 → TimeWait/Closing/CloseWait`, `FinWait2 → TimeWait`, dup FIN).
-/

private theorem idle_on_spec (x : conn.Conn B E) :
    alive.Conn.idle_on iR iM eR eM x =
      ok (match x.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) := by
  rw [TcpLayerIdleOn.idle_on_eq]; rfl

/-! ## `after_ack_spec` -/

/-- The row written when an ACK advances an active close into FIN-WAIT-2. -/
abbrev AfterAckFinWait1 (c : conn.Conn B E) (step : arrive.Step) (c' : conn.Conn B E) : Prop :=
  let armed := TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 c)
  step = .Go ∧
  (c.incarnation.idle = .Off → c' = { armed with changed := true }) ∧
  (c.incarnation.idle = .On → ∃ idl w : U64,
    c' = { armed with
      changed := true,
      incarnation.timers := { armed.incarnation.timers with idle := idl, wake := w },
      incarnation.keep_alive_at := keepAliveVal armed,
      incarnation.user_timeout_at := userTimeoutVal armed } ∧
    idl.val = min (keepAliveVal armed).val (userTimeoutVal armed).val ∧
    w.val = min armed.incarnation.timers.retransmit.val
      (min armed.incarnation.timers.ack.val
        (min armed.incarnation.timers.time_wait.val (min armed.incarnation.timers.persist.val idl.val))))

theorem after_ack_spec (c : conn.Conn B E) :
    ∃ step c', arrive.Conn.after_ack iR iM eR eM c = ok (step, c') ∧
      let finAcked := match c.incarnation.send.fin with | .Sent at' => c.incarnation.send.una.val > at'.val | _ => false
      (¬ finAcked → step = .Go ∧ c' = c) ∧
      (finAcked →
        (c.incarnation.state = .FinWait1 → AfterAckFinWait1 c step c') ∧
        (c.incarnation.state = .Closing → step = .Go ∧
          ∃ tm : conn.Timers,
            c' = { c with
              incarnation.state := .TimeWait, changed := true, incarnation.timers := tm,
              incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.incarnation.state = .LastAck → step = .Drop ∧
          c' = { c with
            incarnation.state := .Closed, owes := resetOwes c.reset, incarnation.ack_owed := false, changed := true,
            incarnation.cold_mask := c.incarnation.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW), incarnation.timers := conn.Timers.NONE,
            incarnation.send := { c.incarnation.send with fin := .None },
            incarnation.retrans.first_handoff := .None,
            incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
            incarnation.keep_alive_owed := conn.KeepAlive.No,
            reopen := reopenStateNoneVal, incarnation.tw_at_far := false,
            flight := TcpEffect.flightCleared c.flight,
            reports := { c.reports with close := .Normal, pending := true } }) ∧
        (c.incarnation.state ≠ .FinWait1 → c.incarnation.state ≠ .Closing → c.incarnation.state ≠ .LastAck → step = .Go ∧ c' = c)) := by
  cases hfin : c.incarnation.send.fin with
  | None =>
    have hna : ¬ TcpEffect.FinAcked c := by rintro ⟨_, h, _⟩; rw [hfin] at h; cases h
    exact ⟨.Go, c, TcpEffect.after_ack_not_acked_eq iR iM eR eM hna,
      fun _ => ⟨rfl, rfl⟩, fun h => by simp [hfin] at h⟩
  | Queued =>
    have hna : ¬ TcpEffect.FinAcked c := by rintro ⟨_, h, _⟩; rw [hfin] at h; cases h
    exact ⟨.Go, c, TcpEffect.after_ack_not_acked_eq iR iM eR eM hna,
      fun _ => ⟨rfl, rfl⟩, fun h => by simp [hfin] at h⟩
  | Sent at' =>
    by_cases hgt : c.incarnation.send.una > at'
    · have hgtv : c.incarnation.send.una.val > at'.val := hgt
      have hack : TcpEffect.FinAcked c := ⟨at', hfin, hgt⟩
      cases hst : c.incarnation.state with
      | Closed | Listen | SynSent | SynReceived | Established | FinWait2 | CloseWait | TimeWait =>
        exact ⟨.Go, c, TcpEffect.after_ack_other_state_eq iR iM eR eM
            (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
          (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      | FinWait1 =>
        let armed := TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 c)
        have fin_arm := TcpEffect.arm_fin_wait_2_eq iR iM eR eM (TcpEffect.afterAckFinWait2 c)
        have keep_idle : armed.incarnation.idle = c.incarnation.idle := by
          unfold armed TcpEffect.armedFinWait2
          split <;> rfl
        cases hid : c.incarnation.idle
        · have hidle : alive.Conn.idle_on iR iM eR eM armed = ok false := by
            rw [idle_on_spec]; exact congrArg ok (by rw [keep_idle, hid])
          exact ⟨.Go, { armed with changed := true },
            TcpEffect.after_ack_fin_wait_1_idle_off_eq iR iM eR eM hack hst fin_arm hidle,
            (fun h => absurd hgtv (by simpa [hfin] using h)),
            (fun _ => ⟨(fun _ => ⟨rfl, (fun _ => rfl), (fun h => by
                change c.incarnation.idle = .On at h
                rw [hid] at h
                cases h)⟩),
              (fun h => by cases h), (fun h => by cases h),
              (fun h _ _ => (h rfl).elim)⟩)⟩
        · have hidle : alive.Conn.idle_on iR iM eR eM armed = ok true := by
            rw [idle_on_spec]; exact congrArg ok (by rw [keep_idle, hid])
          obtain ⟨idl, w, harm, hidlv, hwv⟩ :=
            arm_idle_general_spec iR iM eR eM armed
          exact ⟨.Go, _,
            TcpEffect.after_ack_fin_wait_1_idle_on_eq iR iM eR eM hack hst fin_arm hidle harm,
            (fun h => absurd hgtv (by simpa [hfin] using h)),
            (fun _ => ⟨(fun _ => ⟨rfl, (fun h => by
                change c.incarnation.idle = .Off at h
                rw [hid] at h
                cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩),
              (fun h => by cases h), (fun h => by cases h),
              (fun h _ _ => (h rfl).elim)⟩)⟩
      | Closing =>
        obtain ⟨tm, htw, htm1, htm2, htm3, htm4, htm5, htm6⟩ := enter_time_wait_spec iR iM eR eM c c.now
        exact ⟨.Go, _, TcpEffect.after_ack_closing_eq iR iM eR eM hack hst htw,
          (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by cases h),
            (fun _ => ⟨rfl, tm, rfl, htm1, htm2, htm3, htm4, htm5, htm6⟩),
            (fun h => by cases h), (fun _ h _ => (h rfl).elim)⟩)⟩
      | LastAck =>
        exact ⟨.Drop, _, TcpEffect.after_ack_last_ack_eq iR iM eR eM hack hst (close_row_spec iR iM eR eM _),
          (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by cases h), (fun h => by cases h),
            (fun _ => ⟨rfl, rfl⟩), (fun _ _ h => (h rfl).elim)⟩)⟩
    · have hngtv : ¬ (c.incarnation.send.una.val > at'.val) := hgt
      have hna : ¬ TcpEffect.FinAcked c := by
        rintro ⟨_, h, hlt⟩; rw [hfin] at h; cases h; exact hngtv hlt
      exact ⟨.Go, c, TcpEffect.after_ack_not_acked_eq iR iM eR eM hna,
        fun _ => ⟨rfl, rfl⟩, fun h => absurd (by simpa [hfin] using h) hngtv⟩

/-- FIN acknowledgement preserves flight bounds, including when it closes the row. -/
theorem after_ack_preserves_planning_flight
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E} {step : arrive.Step}
    (flight : PlanningFlightWf law before)
    (native : arrive.Conn.after_ack iR iM eR eM before = ok (step, after)) :
    PlanningFlightWf law after := by
  obtain ⟨observedStep, observedRow, observed, untouched, accepted⟩ := after_ack_spec iR iM eR eM before
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (native.symm.trans observed))
  let finAcked := match before.incarnation.send.fin with
    | .Sent at_ => before.incarnation.send.una.val > at_.val
    | _ => false
  by_cases acknowledged : finAcked
  · obtain ⟨finWait, closing, lastAck, other⟩ := accepted acknowledged
    by_cases waiting : before.incarnation.state = .FinWait1
    · obtain ⟨_, idleOff, idleOn⟩ := finWait waiting
      obtain ⟨_, _, armed⟩ := TcpEffect.armedFinWait2_row_shape (TcpEffect.afterAckFinWait2 before)
      cases idle : before.incarnation.idle with
      | Off =>
        obtain rfl := idleOff idle
        rw [armed]
        exact flight.kept rfl rfl rfl
      | On =>
        obtain ⟨_, _, rfl, _⟩ := idleOn idle
        rw [armed]
        exact flight.kept rfl rfl rfl
    by_cases closes : before.incarnation.state = .Closing
    · obtain ⟨_, _, rfl, _⟩ := closing closes
      exact flight.kept rfl rfl rfl
    by_cases ended : before.incarnation.state = .LastAck
    · obtain ⟨_, rfl⟩ := lastAck ended
      exact ⟨FlightWf.of_clear law before.flight _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨_, rfl⟩ := other waiting closes ended
      exact flight
  · obtain ⟨_, rfl⟩ := untouched acknowledged
    exact flight

theorem arrive_fin_spec (c : conn.Conn B E) (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_fin iR iM eR eM c = ok c' ∧
      (c.incarnation.recv.fin = true →
        (c.incarnation.state = .TimeWait →
          ∃ tm : conn.Timers,
            c' = { c with
              incarnation.state := .TimeWait, changed := true, incarnation.ack_owed := true, incarnation.timers := tm,
              incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.incarnation.state ≠ .TimeWait → c' = { c with incarnation.ack_owed := true })) ∧
      (c.incarnation.recv.fin = false →
        ∃ next1 : U64, next1.val = c.incarnation.recv.next.val + 1 ∧
        ∃ cm : U8,
          (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          let c1 : conn.Conn B E :=
            { c with
              incarnation.cold_mask := cm,
              incarnation.recv := { c.incarnation.recv with next := next1, fin := true },
              early := { c.early with len := 0#usize, dropped := 0#u64 } }
          ColdMaskSound c1 ∧
          (c.incarnation.state = .Established →
            (c.incarnation.idle = .Off → c' = { c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }) ∧
            (c.incarnation.idle = .On → ∃ idl w : U64,
              let c2 := { c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }
              c' = { c2 with
                incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
                incarnation.keep_alive_at := keepAliveVal c2, incarnation.user_timeout_at := userTimeoutVal c2 } ∧
              idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
              w.val = min c1.incarnation.timers.retransmit.val
                (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val (min c1.incarnation.timers.persist.val idl.val))))) ∧
          (c.incarnation.state = .FinWait1 →
            ((c.incarnation.send.fin = .None ∨ c.incarnation.send.fin = .Queued) →
              (c.incarnation.idle = .Off → c' = { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }) ∧
              (c.incarnation.idle = .On → ∃ idl w : U64,
                let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
                c' = { c2 with
                  incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
                  incarnation.keep_alive_at := keepAliveVal c2, incarnation.user_timeout_at := userTimeoutVal c2 } ∧
                idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
                w.val = min c1.incarnation.timers.retransmit.val
                  (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val (min c1.incarnation.timers.persist.val idl.val))))) ∧
            (∀ at', c.incarnation.send.fin = .Sent at' →
              (c.incarnation.send.una.val > at'.val →
                ∃ tm : conn.Timers,
                  c' = { c1 with
                    incarnation.state := .TimeWait, incarnation.ack_owed := true, changed := true, incarnation.timers := tm,
                    incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
                    incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
                  tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
                  tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
                  tm.wake = tm.time_wait) ∧
              (¬ (c.incarnation.send.una.val > at'.val) →
                (c.incarnation.idle = .Off → c' = { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }) ∧
                (c.incarnation.idle = .On → ∃ idl w : U64,
                  let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
                  c' = { c2 with
                    incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
                    incarnation.keep_alive_at := keepAliveVal c2, incarnation.user_timeout_at := userTimeoutVal c2 } ∧
                  idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
                  w.val = min c1.incarnation.timers.retransmit.val
                    (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val (min c1.incarnation.timers.persist.val idl.val))))))) ∧
          (c.incarnation.state = .FinWait2 →
            ∃ tm : conn.Timers,
              c' = { c1 with
                incarnation.state := .TimeWait, incarnation.ack_owed := true, changed := true, incarnation.timers := tm,
                incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
                incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
              tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
              tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
              tm.wake = tm.time_wait) ∧
          ((c.incarnation.state = .CloseWait ∨ c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck ∨ c.incarnation.state = .TimeWait) →
            c' = { c1 with incarnation.ack_owed := true, changed := true })) := by
  unfold arrive.Conn.arrive_fin
  have hse_ack : ∀ st, c.incarnation.state = st →
      ({ c with incarnation.state := st, incarnation.ack_owed := true } : conn.Conn B E) = { c with incarnation.ack_owed := true } :=
    fun _ h => by rw [← h]
  have hse_id : ∀ st, c.incarnation.state = st → ({ c with incarnation.state := st } : conn.Conn B E) = c :=
    fun _ h => by rw [← h]
  cases hrf : c.incarnation.recv.fin with
  | true =>
    simp only [hrf, ↓reduceIte]
    split
    all_goals (
      rename_i hst
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true])
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ := enter_time_wait_spec iR iM eR eM c c.now
      refine ⟨_, ?_,
        (fun _ => ⟨(fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), (fun h => absurd hst h)⟩),
        (fun h => by cases h)⟩
      rw [hse_id _ hst, htw, bind_ok]
  | false =>
    have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have h1v : (1#u64).val = 1 := rfl
    obtain ⟨next1, hadd, haddv⟩ := ok_of_spec
      (UScalar.add_spec (x := c.incarnation.recv.next) (y := 1#u64) (by rw [hmax, h1v]; omega))
    let c0 : conn.Conn B E :=
      { c with
        incarnation.recv := { c.incarnation.recv with next := next1, fin := true }
        early := { c.early with len := 0#usize, dropped := 0#u64 } }
    obtain ⟨cm, hrcm, hdef, hcms⟩ := refresh_cold_mask_spec iR iM eR eM c0
    let c1 : conn.Conn B E :=
      { c with
        incarnation.cold_mask := cm,
        incarnation.recv := { c.incarnation.recv with next := next1, fin := true },
        early := { c.early with len := 0#usize, dropped := 0#u64 } }
    have hc1_eq : ({ c0 with incarnation.cold_mask := cm } : conn.Conn B E) = c1 := rfl
    have hc1_st : c1.incarnation.state = c.incarnation.state := rfl
    have hc1_fin : c1.incarnation.send.fin = c.incarnation.send.fin := rfl
    have hc1_una : c1.incarnation.send.una = c.incarnation.send.una := rfl
    have hc1_idle : c1.incarnation.idle = c.incarnation.idle := rfl
    have hc1_now : c1.now = c.now := rfl
    simp only [hrf, Bool.false_eq_true, ↓reduceIte]
    rw [hadd, bind_ok, TcpEffect.runs_clear_eq, bind_ok, hrcm, bind_ok, hc1_eq]
    split
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
      · refine ⟨{ c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
      · let c2 := { c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }
        obtain ⟨idl, w, harm, -, -⟩ := arm_idle_general_spec iR iM eR eM c2
        refine ⟨{ c2 with
            incarnation.timers := { c2.incarnation.timers with idle := idl, wake := w },
            incarnation.keep_alive_at := keepAliveVal c2,
            incarnation.user_timeout_at := userTimeoutVal c2 }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]
        have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
          rw [hc1_idle, hid]
        rw [hm_on, bind_ok]; simp only [↓reduceIte]
        exact harm
    · rename_i hst; rw [hc1_st] at hst
      rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
      · refine ⟨{ c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms,
            (fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
      · let c2 := { c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }
        obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
        refine ⟨_, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms,
            (fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]
        have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
          rw [hc1_idle, hid]
        rw [hm_on, bind_ok]; simp only [↓reduceIte]
        exact harm
    · rename_i hst; rw [hc1_st] at hst
      split
      · rename_i hfin; rw [hc1_fin] at hfin
        have hf_eta : ({ c1 with
            incarnation.state := .Closing, incarnation.ack_owed := true, changed := true,
            incarnation.send := { c1.incarnation.send with fin := conn.Fin.None } } : conn.Conn B E) =
            { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true } := by
          have : c1.incarnation.send.fin = conn.Fin.None := by rw [hc1_fin, hfin]
          rw [← this]
        rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
        · refine ⟨{ c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
          obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]
          have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hc1_idle, hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          exact harm
      · rename_i hfin; rw [hc1_fin] at hfin
        have hf_eta : ({ c1 with
            incarnation.state := .Closing, incarnation.ack_owed := true, changed := true,
            incarnation.send := { c1.incarnation.send with fin := conn.Fin.Queued } } : conn.Conn B E) =
            { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true } := by
          have : c1.incarnation.send.fin = conn.Fin.Queued := by rw [hc1_fin, hfin]
          rw [← this]
        rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
        · refine ⟨{ c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
          obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]
          have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hc1_idle, hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          exact harm
      · rename_i at' hfin; rw [hc1_fin] at hfin
        have hf_eta_tw : ({ c1 with
            incarnation.ack_owed := true, changed := true,
            incarnation.send := { c1.incarnation.send with fin := conn.Fin.Sent at' } } : conn.Conn B E) =
            { c1 with incarnation.ack_owed := true, changed := true } := by
          have : c1.incarnation.send.fin = conn.Fin.Sent at' := by rw [hc1_fin, hfin]
          rw [← this]
        have hf_eta_cl : ({ c1 with
            incarnation.state := .Closing, incarnation.ack_owed := true, changed := true,
            incarnation.send := { c1.incarnation.send with fin := conn.Fin.Sent at' } } : conn.Conn B E) =
            { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true } := by
          have : c1.incarnation.send.fin = conn.Fin.Sent at' := by rw [hc1_fin, hfin]
          rw [← this]
        by_cases hgt : c.incarnation.send.una > at'
        · have hgtv : c.incarnation.send.una.val > at'.val := hgt
          obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ :=
            enter_time_wait_spec iR iM eR eM { c1 with incarnation.ack_owed := true, changed := true } c.now
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                (fun at0 hat0 => by
                  rw [hfin] at hat0; cases hat0
                  exact ⟨(fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), (fun h => absurd hgtv h)⟩)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [hc1_una, hgt, decide_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hc1_now, hf_eta_tw]
          exact htw
        · have hngtv : ¬ (c.incarnation.send.una.val > at'.val) := hgt
          rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
          · refine ⟨{ c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
              (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
                (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                  (fun at0 hat0 => by
                    rw [hfin] at hat0; cases hat0
                    exact ⟨(fun h => absurd h hngtv), (fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩)⟩)⟩),
                (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
            simp only [hc1_una, hgt, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hf_eta_cl]
            rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl
          · let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
            obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
            refine ⟨_, ?_, (fun h => by cases h),
              (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
                (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                  (fun at0 hat0 => by
                    rw [hfin] at hat0; cases hat0
                    exact ⟨(fun h => absurd h hngtv), (fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩)⟩)⟩),
                (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
            simp only [hc1_una, hgt, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hf_eta_cl]
            rw [idle_on_spec]
            have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
              rw [hc1_idle, hid]
            rw [hm_on, bind_ok]; simp only [↓reduceIte]
            exact harm
    · rename_i hst; rw [hc1_st] at hst
      obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ :=
        enter_time_wait_spec iR iM eR eM { c1 with incarnation.ack_owed := true, changed := true } c.now
      refine ⟨_, ?_, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩),
          (fun h => by rw [hst] at h; rcases h with h | h | h | h <;> cases h)⟩)⟩
      rw [hc1_now]; exact htw
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩

end conn
end TcpLayerTopCloseArriveSpec
