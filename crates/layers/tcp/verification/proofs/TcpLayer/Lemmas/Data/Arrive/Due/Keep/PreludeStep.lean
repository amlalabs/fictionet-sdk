import TcpLayer.Lemmas.Timers.Waits
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataGeneralDefs
open TcpLayerTickRowForTake TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveClosingTick

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveDueKeep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section tick

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto (KaQuiet ite_cases not_reached_of_far not_reached_backoff keepAliveDeadline_owed waiting_settles)

variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- **What `idle_due` leaves when it keeps the row.** Either the row as it
was, with its keep-alive deadline not reached, or (a reached keep-alive
deadline) the row with the probe owed and its idle deadlines re-armed: the
tick premises carry over, `owes`, the clock and the state stay, the
keep-alive deadline is `FAR`, the user timeout is still not reached. -/
theorem idle_kept_cases (R X : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple R.state → R.send.iss.val ≤ R.send.una.val)
    (hidle_exact :
      R.timers.idle.val = min R.keep_alive_at.val R.user_timeout_at.val ∧
      (R.idle = conn.Idle.Off → R.keep_alive_at = seq.FAR ∧ R.user_timeout_at = seq.FAR) ∧
      (R.idle = conn.Idle.On →
        R.keep_alive_at.val = keepAliveDeadline R ∧ R.user_timeout_at.val = userTimeoutDeadline R))
    (hwake : R.timers.wake.val = min R.timers.retransmit.val
      (min R.timers.ack.val (min R.timers.time_wait.val
        (min R.timers.persist.val R.timers.idle.val))))
    (hidle : alive.Conn.idle_due bR bM eR eM R now = ok (false, X)) :
    (X = R ∧ KaQuiet R now) ∨
    ((TickPremises R → TickPremises X) ∧ X.owes = R.owes ∧ X.now = R.now ∧
      X.incarnation.state = R.incarnation.state ∧ KaQuiet X now ∧
      ¬ (X.user_timeout_at.val ≤ now.val ∧ X.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar X now ∧ TcpEffect.isFinWait2Due X now = TcpEffect.isFinWait2Due R now) := by
  obtain ⟨hkept, hut0, hfar0, hka0⟩ :=
    TcpLayerTopTimersTickCalmIdle.idle_due_kept bR bM eR eM R X now hiss hidle_exact hidle
  by_cases hka : R.keep_alive_at.val ≤ now.val ∧ R.keep_alive_at.val < seq.FAR.val
  · right
    have hon : R.idle = conn.Idle.On := by
      cases ho : R.idle with
      | On => rfl
      | Off =>
        have hf := (hidle_exact.2.1 ho).1
        rw [hf] at hka
        exact absurd hka.2 (Nat.lt_irrefl _)
    have hlt : keepAliveDeadline R < seq.FAR.val := by
      rw [← (hidle_exact.2.2 hon).1]; exact hka.2
    have ready := keepAlive_eligible R hlt
    obtain ⟨ackOwed, ackAt, ka, ut, it, wt, hrun, hka1, hut1, hit1, -⟩ :=
      idle_due_ka_owed bR bM eR eM R now hiss hidle_exact hka (fun h => h.elim hut0 hfar0) ready
        (fun hc => hka0 ⟨hka.1, hka.2, hc.1, hc.2⟩)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hidle.symm.trans hrun))
    have hkaF : ka.val = seq.FAR.val := hka1.trans (keepAliveDeadline_owed R)
    have hutR : ut.val = R.user_timeout_at.val := hut1.trans (hidle_exact.2.2 hon).2.symm
    refine ⟨?_, rfl, rfl, rfl, ?_, ?_, hfar0, rfl⟩
    · rintro ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, -⟩
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, hit1,
        fun h => absurd (hon.symm.trans h) (by intro h'; cases h'), fun _ => ⟨hka1, hut1⟩⟩
    · intro h
      change ka.val ≤ now.val ∧ ka.val < seq.FAR.val at h
      omega
    · intro h
      change ut.val ≤ now.val ∧ ut.val < seq.FAR.val at h
      apply hut0
      constructor <;> omega
  · left
    rcases hkept with rfl | ⟨r1, deadlines, rfl, rearmed⟩
    · exact ⟨rfl, hka⟩
    · rcases deadlines with ⟨ka, ut, it, wt⟩
      have hon := rearmed.idle_on
      have hr1 := rearmed.row_change
      have hkaV := rearmed.keep_alive_val
      have hutV := rearmed.user_timeout_val
      have hitV := rearmed.idle_val
      have hwtV := rearmed.wake_val
      have hr1' : r1 = R := by
        rcases hr1 with h | ⟨hle, hlt, -⟩
        · exact h
        · exact absurd ⟨hle, hlt⟩ hka
      subst r1
      have eka : ka = R.incarnation.keep_alive_at :=
        UScalar.eq_of_val_eq (hkaV.trans (hidle_exact.2.2 hon).1.symm)
      have eut : ut = R.incarnation.user_timeout_at :=
        UScalar.eq_of_val_eq (hutV.trans (hidle_exact.2.2 hon).2.symm)
      subst eka eut
      have eit : it = R.incarnation.timers.idle :=
        UScalar.eq_of_val_eq (hitV.trans hidle_exact.1.symm)
      subst eit
      have ewt : wt = R.incarnation.timers.wake := UScalar.eq_of_val_eq (hwtV.trans hwake.symm)
      subst ewt
      exact ⟨rfl, hka⟩

#print axioms idle_kept_cases

/-- **A retransmission timeout that keeps an open row's state** keeps `owes`
and the clock, does not bring the user timeout or the keep-alive deadline
due, and leaves the retransmission timer past `now`. -/
theorem rto_settles_open (X row2 : conn.Conn B E) (now : U64) (prem : TickPremises X)
    (hns : X.incarnation.state ≠ conn.State.SynReceived)
    (hcl : X.incarnation.state ≠ conn.State.Closed)
    (hrun : output.Conn.retransmit_timeout bR bM eR eM X now = ok row2)
    (kept : row2.state = X.state) :
    row2.owes = X.owes ∧ row2.now = X.now ∧
    ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
    (¬ (X.user_timeout_at.val ≤ now.val ∧ X.user_timeout_at.val < seq.FAR.val) →
      ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val)) ∧
    (idleUtAtFar row2 now → idleUtAtFar X now) ∧
    (KaQuiet X now → KaQuiet row2 now) ∧
    TcpEffect.isFinWait2Due row2 now = TcpEffect.isFinWait2Due X now ∧
    1000 ≤ row2.rtt.rto.val := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  have spec := TcpLayerTopTimersTickRto.retransmit_timeout_spec bR bM eR eM X now p2 p3 p4 p5 p6
    p7 p8 p9
  dsimp only at spec
  obtain ⟨row', hrun', hhit, hmiss⟩ := spec
  rw [hrun] at hrun'
  obtain rfl := TcpLayerArrive.ok_inj hrun'
  rcases Or.imp hhit hmiss (Classical.em _) with hit | miss
  · exfalso
    obtain ⟨-, hclose⟩ := hit
    obtain ⟨rs, -, hrow⟩ := hclose (fun h => hns h.1)
    have k : row2.incarnation.state = X.incarnation.state := kept
    rw [hrow] at k
    exact hcl k.symm
  · have p10' : X.idle = conn.Idle.On → X.user_timeout_at.val = userTimeoutDeadline X :=
      fun h => (p10.2.2 h).2
    rcases miss with ⟨-, hwait⟩ | ⟨-, c', cb', rtt', mask, cwr, red, pls, ple, next', resend',
        retrans', -, -, -, -, hlo, -, -, -, hret, -, -, -, -, hrow, -⟩
    · rcases ite_cases (fun m => TcpLayerTopTimersTickRto.WaitingBackoff bR bM eR eM m row2 now) hwait
        with hw | hw <;>
        exact waiting_settles bR bM eR eM _ X row2 now hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl p1 p9 p10' hns rfl
    · rcases ite_cases (fun R : conn.Conn B E => row2 = TcpLayerTopTimersTickRto.halfOpenArmed ({ R with
            incarnation.cold_mask := mask,
            incarnation.resend := resend',
            incarnation.timers := { R.timers with persist := seq.FAR, retransmit := retrans' },
            incarnation.send := { R.send with next := next' },
            incarnation.congestion := c',
            incarnation.rtt := rtt',
            incarnation.karn := { R.karn with active := false },
            incarnation.ecn := { R.ecn with cwr_owed := cwr, reduced_until := red, timer_hold := false },
            incarnation.send_cold := { R.send_cold with
              rxt := X.send.una, prev_loss_start := pls, prev_loss_end := ple,
              sack_resent := 0#u64, ep_seg_budget := 0#u64,
              ep_seg_sent := 0#u64, sack_dups := 0#u8 },
            sacked := { R.sacked with len := 0#usize, dropped := 0#u64 },
            incarnation.cc := { R.cc with cubic := cb' } } : conn.Conn B E)) hrow with hr | hr <;>
        (clear hrow
         have hho_id : ∀ r : conn.Conn B E, r.incarnation.state ≠ .SynReceived →
             TcpLayerTopTimersTickRto.halfOpenArmed r = r := fun r hr_st => by
           unfold TcpLayerTopTimersTickRto.halfOpenArmed
           cases h : TcpEffect.halfOpenPassive r
           · simp
           · exfalso; exact hr_st ((TcpEffect.halfOpenPassive_iff r).mp h).1
         replace hr := hr.trans (hho_id _ hns)
         subst row2
         refine ⟨rfl, rfl, not_reached_backoff hlo hret, fun h => h, fun h => ?_, fun h => h, rfl, hlo⟩
         obtain ⟨a1, a2, a3, a4, a5, _, a6, a7⟩ := h
         exact ⟨a1, a2, a3, a4, a5, fun ⟨hho', _⟩ => hns ((TcpEffect.halfOpenPassive_iff X).mp hho').1, a6, a7⟩)

#print axioms rto_settles_open

/-- **The rest of the tick after `idle_due` kept the row.** From the row `X`
`idle_due` left (settled up to the timers that follow), the retransmission,
delayed-ACK and persist branches of `Conn::tick` leave a settled row. -/
theorem settles_after_idle (X row1 : conn.Conn B E) (now : U64) (premX : TickPremises X)
    (hns : X.incarnation.state ≠ conn.State.SynReceived)
    (hcl : X.incarnation.state ≠ conn.State.Closed)
    (owesX : X.owes = true) (nowX : X.now = now)
    (hut0 : ¬ (X.incarnation.user_timeout_at.val ≤ now.val ∧
      X.incarnation.user_timeout_at.val < seq.FAR.val))
    (hfar0 : ¬ idleUtAtFar X now) (kaX : KaQuiet X now)
    (noOrphan : TcpEffect.isFinWait2Due X now ≠ true)
    (row2 : conn.Conn B E)
    (hrow2 : if X.incarnation.timers.retransmit.val ≤ now.val ∧
        X.incarnation.timers.retransmit.val < seq.FAR.val then
        if (decide (X.send.max = X.send.una) && X.incarnation.ecn.timer_hold) = true then
          TcpLayerTopTimersTickRto.tickEcnRelease bR bM eR eM X now = ok row2
        else output.Conn.retransmit_timeout bR bM eR eM X now = ok row2
      else row2 = X)
    (ack_owed' : Bool) (ack_t' persist_t' wake_t' : U64)
    (hack : if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val
      then ack_owed' = true ∧ ack_t' = seq.FAR
      else ack_owed' = row2.incarnation.ack_owed ∧ ack_t' = row2.incarnation.timers.ack)
    (hper : if (row2.incarnation.timers.persist.val ≤ now.val ∧
          row2.incarnation.timers.persist.val < seq.FAR.val) ∧
        (¬ TcpLayerTopTimersWaits.Waits row2 ∨
         row2.send.max ≠ row2.send.una ∨
         row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
      then persist_t' = seq.FAR
      else persist_t' = row2.incarnation.timers.persist)
    (hwt : wake_t'.val = min row2.incarnation.timers.retransmit.val
      (min ack_t'.val (min row2.incarnation.timers.time_wait.val
        (min persist_t'.val row2.incarnation.timers.idle.val))))
    (outcome :
      let main : conn.Conn B E := { row2 with
        incarnation.ack_owed := ack_owed'
        incarnation.timers := { row2.incarnation.timers with ack := ack_t' } }
      (row1 = { row2 with
          incarnation.ack_owed := ack_owed',
          incarnation.timers := { row2.incarnation.timers with
            ack := ack_t', persist := persist_t', wake := wake_t' } } ∧
        (row2.incarnation.timers.persist.val ≤ now.val ∧
          row2.incarnation.timers.persist.val < seq.FAR.val →
          TcpEffect.probing main = false)) ∨
      (TcpEffect.probing main = true ∧ TcpEffect.probeDue main now = false ∧
        row1 = TcpEffect.settledRow (TcpEffect.probeTimed main)) ∨
      row1 = TcpEffect.settledRow
        (TcpEffect.probeOwed (TcpEffect.timedOut main) now))
    (kept : row1.state = X.state) :
    row1.now = now ∧ Settled row1 now ∧
      (KaQuiet row1 now ∧ TcpEffect.isFinWait2Due row1 now ≠ true) := by
  have kept2 : row2.incarnation.state = X.incarnation.state := by
    have k : row1.incarnation.state = X.incarnation.state := kept
    rcases outcome with ⟨e, -⟩ | ⟨-, -, e⟩ | e <;> (rw [e] at k; exact k)
  have h2 : row2.owes = true ∧ row2.now = now ∧
      ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
      ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row2 now ∧ KaQuiet row2 now ∧
      TcpEffect.isFinWait2Due row2 now ≠ true ∧ 1000 ≤ row2.rtt.rto.val := by
    have rtoX : 1000 ≤ X.rtt.rto.val := premX.2.2.2.2.2.2.2.1
    split at hrow2
    · split at hrow2
      · cases hfh : X.incarnation.retrans.first_handoff with
        | None =>
          have h3 := (TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff bR bM eR eM X now hfh).symm.trans
            hrow2
          obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
            ({ X with
              incarnation.timers.retransmit := seq.FAR,
              incarnation.ecn := TcpLayerTier1.releasedEcn X } : conn.Conn B E)
          obtain rfl := TcpLayerArrive.ok_inj (hm.symm.trans h3)
          exact ⟨owesX, nowX, not_reached_of_far rfl, hut0, hfar0, kaX, noOrphan, rtoX⟩
        | Deferred =>
          obtain ⟨mask, deadline, -, hrun⟩ :=
            TcpLayerTopTimersTickRto.tickEcnRelease_deferred bR bM eR eM X now hfh
          have h3 := hrun.symm.trans hrow2
          split at h3
          · let X' : conn.Conn B E := { X with
                incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn X deadline now,
                incarnation.timers.retransmit := deadline,
                incarnation.cold_mask := mask }
            have premX' : TickPremises X' := by
              obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10a, p10b, p10c⟩ := premX
              have hho0 : ∀ y : conn.Conn B E, y.incarnation.state ≠ .SynReceived →
                  TcpEffect.halfOpenPassive y = false := fun y hy => by
                cases h : TcpEffect.halfOpenPassive y
                · rfl
                · exfalso; exact hy ((TcpEffect.halfOpenPassive_iff y).mp h).1
              have hhoX : TcpEffect.halfOpenPassive X = false := hho0 X hns
              have hhoX' : TcpEffect.halfOpenPassive X' = false := hho0 X' hns
              refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10a, p10b, fun hon => ⟨(p10c hon).1, ?_⟩⟩
              rw [(p10c hon).2]
              unfold userTimeoutDeadline
              simp only [hhoX, hhoX', Bool.false_eq_true, ↓reduceIte]
              rfl
            obtain ⟨o, n, r, u, f, k, timer, rto⟩ := rto_settles_open bR bM eR eM
              ({ X with
                incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn X deadline now,
                incarnation.timers.retransmit := deadline,
                incarnation.cold_mask := mask } : conn.Conn B E) row2 now premX' hns hcl h3 kept2
            exact ⟨o.trans owesX, n.trans nowX, r, u hut0, (fun h => hfar0 (f h)), k kaX, fun due => noOrphan (timer.symm.trans due), rto⟩
          · obtain rfl := TcpLayerArrive.ok_inj h3
            rename_i hnr
            exact ⟨owesX, nowX, hnr, hut0, hfar0, kaX, noOrphan, rtoX⟩
      · obtain ⟨o, n, r, u, f, k, timer, rto⟩ := rto_settles_open bR bM eR eM X row2 now premX hns hcl
          hrow2 kept2
        exact ⟨o.trans owesX, n.trans nowX, r, u hut0, (fun h => hfar0 (f h)), k kaX, fun due => noOrphan (timer.symm.trans due), rto⟩
    · subst hrow2
      rename_i hnr
      exact ⟨owesX, nowX, hnr, hut0, hfar0, kaX, noOrphan, rtoX⟩
  obtain ⟨o2, n2, r2, u2, f2, k2, noOrphan2, rto2⟩ := h2
  have acked : ¬ (ack_t'.val ≤ now.val ∧ ack_t'.val < seq.FAR.val) := by
    split at hack
    · exact not_reached_of_far hack.2
    · rename_i notDue
      rw [hack.2]
      exact notDue
  rcases outcome with ⟨rfl, quiet⟩ | ⟨probes, early, rfl⟩ | rfl
  · refine ⟨n2, ⟨o2, u2, f2, r2, acked, ?_, hwt⟩, k2, noOrphan2⟩
    split at hper
    · exact fun h => absurd h (not_reached_of_far hper)
    · subst hper
      rename_i hnr
      intro hr
      exact ⟨fun hcond => hnr ⟨hr, hcond⟩,
        (TcpEffect.probing_frame rfl rfl).trans (quiet hr)⟩
  · exact ⟨n2, ⟨o2, u2, f2, r2, acked, fun due => absurd due (TcpEffect.probeTimed_later probes early),
      TcpEffect.wakeOf_val _⟩, k2, noOrphan2⟩
  · exact ⟨n2, settled_of_probed _ now
      (by change row2.incarnation.state ≠ _; rw [kept2]; exact hns) rto2 o2 u2 f2 r2, k2, noOrphan2⟩

#print axioms settles_after_idle

/-- An open row's closing timer has no finite expiry when its orphan timeout is quiet. -/
theorem openClosingTimer_not_reached (row : conn.Conn B E) (now : U64)
    (notTw : row.state ≠ .TimeWait)
    (inactive : ClosingTimerInactive row → row.timers.time_wait = seq.FAR)
    (quiet : TcpEffect.isFinWait2Due row now ≠ true) :
    ¬ (row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) := by
  intro reached
  by_cases waiting : row.state = .FinWait2
  · cases released : row.orphaned
    · rw [inactive ⟨notTw, Or.inr released⟩] at reached
      exact Nat.lt_irrefl _ reached.2
    · exact quiet (TcpEffect.isFinWait2Due_iff.mpr ⟨released, waiting, Or.inl reached⟩)
  · rw [inactive ⟨notTw, Or.inl waiting⟩] at reached
    exact Nat.lt_irrefl _ reached.2

/-- **The due tick of an open row that keeps its state leaves it settled at
`now`, with its keep-alive deadline not reached.** -/
theorem tick_settles_open (row row1 : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (state : IsOpenDataState row.state) (hle : row.now.val ≤ now.val)
    (hwake : row.timers.wake.val = min row.timers.retransmit.val
      (min row.timers.ack.val (min row.timers.time_wait.val
        (min row.timers.persist.val row.timers.idle.val))))
    (due : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (htick : output.Conn.tick bR bM eR eM row now = ok row1)
    (kept : row1.state = row.state) :
    row1.now = now ∧ Settled row1 now ∧
      (KaQuiet row1 now ∧ TcpEffect.isFinWait2Due row1 now ≠ true) := by
  have premX := prem
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  have spec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now p1 p2 p3 p4 p5 p6 p7
    p8 p9 p10
  dsimp only at spec
  have hn' : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
  rw [hn'] at spec
  obtain ⟨row', htick', -, -, orphanCloses, hdue⟩ := spec
  obtain rfl := TcpLayerArrive.ok_inj (htick.symm.trans htick')
  obtain ⟨hcl, htw, hsr, -, -⟩ := open_ne state
  have hnotw : ¬ (row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧
        row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) := by
    rintro ⟨h, -⟩
    exact htw h
  have wake := TcpEffect.tickWakeDue_iff.mpr (Or.inl due)
  have noOrphan : TcpEffect.isFinWait2Due row now ≠ true := by
    intro orphan
    have run := orphanCloses ⟨wake, hnotw, orphan⟩
    obtain ⟨send, early, sack, _, _, _, close⟩ :=
      (TcpEffect.flush_and_close_effect bR bM eR eM (owed row now) row1).mp run
    obtain ⟨actual, result, shape, _, _⟩ := TcpLayerTopDataArriveText.arrive_close_row_spec
      bR bM eR eM (TcpEffect.discardedRow (owed row now) send early sack)
    obtain rfl := TcpLayerArrive.ok_inj (close.symm.trans result)
    exact hcl (kept.symm.trans (by rw [shape]))
  obtain ⟨closed, rowI, hidle, hc, hnc⟩ := hdue ⟨wake, hnotw, noOrphan⟩
  obtain ⟨closed', rowI', hidle', hct, hcf⟩ := idle_due_spec bR bM eR eM (owed row now) now p1 p10
  obtain ⟨e1, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hidle'.symm.trans hidle))
  subst closed' rowI'
  cases closed with
  | true =>
    exfalso
    obtain ⟨rs, -, hrow⟩ := (hct rfl).2
    have k : row1.incarnation.state = row.incarnation.state := kept
    rw [hc rfl, hrow] at k
    exact hcl k.symm
  | false =>
    obtain ⟨⟨hut0, hfar0, -⟩, -⟩ := hcf rfl
    obtain ⟨row2, hrow2, a', at', pt', wt', hack, hper, hwt, plain, probes⟩ := hnc rfl
    have k : row1.incarnation.state = row.incarnation.state := kept
    have hrow1 := TcpEffect.tail_outcome plain probes
      ⟨by rw [k]; exact hcl, by rw [k]; exact (open_ne state).2.2.2.1⟩
    rcases idle_kept_cases bR bM eR eM (owed row now) rowI now p1 p10 hwake hidle with
      ⟨rfl, kaq⟩ | ⟨hprem, howes, hnowI, hstI, kaq, hutI, hfarI, timerI⟩
    · exact settles_after_idle bR bM eR eM (owed row now) row1 now premX hsr hcl rfl rfl hut0 hfar0
        kaq noOrphan row2 hrow2 a' at' pt' wt' hack hper hwt hrow1 kept
    · exact settles_after_idle bR bM eR eM rowI row1 now (hprem premX)
        (fun h => hsr (hstI.symm.trans h)) (fun h => hcl (hstI.symm.trans h)) howes hnowI hutI hfarI
        kaq (fun due => noOrphan (timerI.symm.trans due))
        row2 hrow2 a' at' pt' wt' hack hper hwt hrow1 (kept.trans hstI.symm)

#print axioms tick_settles_open

/-- **A settled open row at its own clock, with its keep-alive deadline not
reached, is a fixed point of `Conn::tick`.** -/
theorem tick_settled_open (row : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (state : IsOpenDataState row.state) (hnow : row.now = now)
    (settled : Settled row now)
    (quiet : KaQuiet row now ∧ TcpEffect.isFinWait2Due row now ≠ true) :
    output.Conn.tick bR bM eR eM row now = ok row := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  obtain ⟨sOwes, sUt, sFar, sRet, sAck, sPer, sWake⟩ := settled
  have spec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now p1 p2 p3 p4 p5 p6 p7
    p8 p9 p10
  dsimp only at spec
  have hn' : (if row.now.val < now.val then now else row.now) = row.now := by
    subst hnow; simp
  rw [hn'] at spec
  obtain ⟨row', htick, hearly, -, _, hdue⟩ := spec
  rw [htick]
  obtain ⟨-, htw, -, -, -⟩ := open_ne state
  have hnotw : ¬ (row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧
        row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) := by
    rintro ⟨h, -⟩
    exact htw h
  by_cases hw : TcpEffect.tickWakeDue row now = true
  · obtain ⟨closed, rowI, hidle, hc, hnc⟩ := hdue ⟨hw, hnotw, quiet.2⟩
    have hX : owed row row.now = row := by
      obtain ⟨⟩ := row
      cases sOwes
      rfl
    have hidle2 : alive.Conn.idle_due bR bM eR eM row now = ok (closed, rowI) := by
      rw [← hX]; exact hidle
    obtain ⟨closed', rowI', hidle', hct, hcf⟩ := idle_due_spec bR bM eR eM row now p1 p10
    obtain ⟨e1, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hidle'.symm.trans hidle2))
    subst closed' rowI'
    cases closed with
    | true =>
      exfalso
      rcases (hct rfl).1 with ⟨⟨-, hle, hlt, -⟩ | hfar, -⟩ | ⟨hka_ab, -⟩
      · exact sUt ⟨hle, hlt⟩
      · exact sFar hfar
      · exact absurd ⟨hka_ab.1, hka_ab.2.1⟩ quiet.1
    | false =>
      obtain ⟨-, hshape⟩ := hcf rfl
      have hI : rowI = row := by
        rcases hshape with ⟨-, rfl⟩ | ⟨r1, ⟨ka, ut, it, wt⟩, rfl, rearmed⟩
        · rfl
        · have hr1' : r1 = row := by
            rcases rearmed.row_change with h | ⟨hle, hlt, -⟩
            · exact h
            · exact absurd ⟨hle, hlt⟩ quiet.1
          subst hr1'
          have eka : ka = r1.incarnation.keep_alive_at :=
            UScalar.eq_of_val_eq (rearmed.keep_alive_val.trans (p10.2.2 rearmed.idle_on).1.symm)
          have eut : ut = r1.incarnation.user_timeout_at :=
            UScalar.eq_of_val_eq (rearmed.user_timeout_val.trans (p10.2.2 rearmed.idle_on).2.symm)
          subst eka eut
          have eit : it = r1.incarnation.timers.idle :=
            UScalar.eq_of_val_eq (rearmed.idle_val.trans p10.1.symm)
          subst eit
          have ewt : wt = r1.incarnation.timers.wake := UScalar.eq_of_val_eq (rearmed.wake_val.trans sWake.symm)
          subst ewt
          rfl
      rw [hI] at hnc
      obtain ⟨row2, hrow2, a', at', pt', wt', hack, hper, hwt, plain, -⟩ := hnc rfl
      rw [ite_eq_right sRet] at hrow2
      subst row2
      rw [ite_eq_right sAck] at hack
      obtain ⟨ha, hat⟩ := hack
      subst a' at'
      rw [ite_eq_right (fun h => (sPer h.1).1 h.2)] at hper
      subst pt'
      have ewt : wt' = row.incarnation.timers.wake := UScalar.eq_of_val_eq (hwt.trans sWake.symm)
      subst wt'
      rw [plain (fun reached => (sPer reached).2)]
  · exact congrArg ok (hearly ⟨hw, hnotw⟩)

#print axioms tick_settled_open

/-- **The take's tick of a settled open row at its own clock is a no-op.** -/
theorem tick_fixed_open (row : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (state : IsOpenDataState row.state) (hnow : row.now = now)
    (settled : Settled row now)
    (quiet : KaQuiet row now ∧ TcpEffect.isFinWait2Due row now ≠ true) :
    TickRun bR bM eR eM row now row := by
  unfold TickRun
  have hng : ¬ (now > row.now) := by rw [hnow]; exact Nat.lt_irrefl _
  have h0 : ({ row with now := if now > row.now then now else row.now } : conn.Conn B E) = row := by
    simp only [hng, ↓reduceIte]
  dsimp only
  rw [h0]
  split
  · exact tick_settled_open bR bM eR eM row now prem state hnow settled quiet
  · rfl

#print axioms tick_fixed_open

end tick

section arm

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## The arm of `dataDue` whose tick keeps the row -/

/-- The arrival's clock event, when the take does not mark the segment CE:
the host keeps `TcpTopRel`, the event is at the clock and on time, and the
clock does not move. -/
theorem prelude_step {s : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s L h) {n : U64} (hc : s.clock = n) (ce : Bool)
    (P : List (CallsEv Msg))
    (hP : P = if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L n)]) :
    TcpTopRel mem laws config key cookieKey deviceMtu s (L ++ P) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L n) P ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) L P
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L n)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L n) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (L ++ P) n =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L n := by
  have hst : TcpLayerStepClock.stepped s n = s :=
    TcpLayerStepClock.stepped_of_le s n (by rw [hc]; exact TcpLayerStepClock.callTime_le n)
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte] at hP
    subst hP
    obtain ⟨c1, c2, c3⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core n []
      (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
    refine ⟨by simpa only [hst, List.append_nil] using c1, c2, c3, ?_⟩
    have hl : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest
        (L ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L n)]) =
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L n :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) L n) rfl
    unfold Machines.Rfc.clock at hl ⊢
    rw [hl]
    omega
  · simp only [↓reduceIte] at hP
    subst hP
    refine ⟨by simpa only [List.append_nil] using rel, ?_,
      fun hr => by simpa only [List.append_nil] using hr, by simp only [List.append_nil]⟩
    intro e he
    cases he

/-- A host related to its log is at the log's clock. -/
theorem clock_of_rel {s : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s L h) {n : U64} (hc : s.clock = n) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L n = n.val := by
  unfold Machines.Rfc.clock
  rw [← rel.clock_inv.clock_eq, hc]
  have := TcpLayerStepClock.callTime_le n
  omega

/-- The take's answer after the clock, tick and re-entered take, as one
step on the original host. -/
theorem keep_finish {base A A' : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {traffic : U8} {effective : U64} {i' : Usize}
    {L0 E1 P es' : List (CallsEv Msg)} {h : List LayerEv} {b : Bl} {t τ1 τ2 : Nat}
    (htake : TcpEffect.takeGeneral mem base net bytes sy traffic effective deviceMtu = ok (.Row i', A))
    (obs : TcpObsEq mem A A')
    (relA : TcpTopRel mem laws config key cookieKey deviceMtu A' (((L0 ++ E1) ++ P) ++ es') (h ++ [.below b]))
    (at1 : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At τ1 E1)
    (on1 : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) L0 E1 τ1 τ1)
    (atP : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At τ2 P)
    (onP : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (L0 ++ E1) P τ2 τ2)
    (atA : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At τ2 es')
    (onA : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) ((L0 ++ E1) ++ P) es' τ2 τ2)
    (h1 : τ1 = t) (h2 : τ2 = t) :
    ∃ i after es, TcpEffect.takeGeneral mem base net bytes sy traffic effective deviceMtu = ok (.Row i, after) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu after (L0 ++ es) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) L0 es t t := by
  subst h1 h2
  refine ⟨i', A, E1 ++ (P ++ es'), htake,
    tcpTopRel_of_obsEq obs (by simpa only [List.append_assoc] using relA), ?_, ?_⟩
  · intro e he t' ht'
    rcases List.mem_append.mp he with hm | hm
    · exact at1 e hm t' ht'
    · rcases List.mem_append.mp hm with hm' | hm'
      · exact atP e hm' t' ht'
      · exact atA e hm' t' ht'
  · intro hr
    have x := onA (onP (on1 hr))
    simpa only [List.append_assoc] using x

end arm
end TcpLayerTopDataArriveDueKeep
