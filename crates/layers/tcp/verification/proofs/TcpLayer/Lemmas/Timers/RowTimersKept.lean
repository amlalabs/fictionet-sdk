import TcpLayer.Effect.Alive.Rearmed
import TcpLayer.Lemmas.Timers.RowTimers

/-! # Two steps that keep `RowTimers`

* `RowTimers.kept`: a step that leaves every field the deadlines read.
* `RowTimers.rearmed`: arming the idle timer again makes both deadlines exact,
  whatever changed before it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow

set_option autoImplicit false

namespace TcpLayerRowTimers

variable {B E : Type}

/-- A step that leaves every field the deadlines read keeps `RowTimers`. -/
theorem RowTimers.kept {row row' : conn.Conn B E} (h : RowTimers row)
    (hstate : row'.state = row.state) (hsend : row'.send = row.send) (hsettings : row'.settings = row.settings)
    (hretrans : row'.retrans = row.retrans)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hut_at : row'.user_timeout_at = row.user_timeout_at)
    (hka_at : row'.keep_alive_at = row.keep_alive_at)
    (hka_owed : row'.keep_alive_owed = row.keep_alive_owed)
    (hidle : row'.idle = row.idle)
    (hprobes : row'.probes_unanswered = row.probes_unanswered)
    (hprobe_ans : row'.probe_answered = row.probe_answered)
    (hopened : row'.opened = row.opened)
    (htimers : row'.timers = row.timers)
    (hrtt : row'.rtt = row.rtt)
    (hka_from : row'.keep_alive_from = row.keep_alive_from)
    (hlast_ka : row'.last_keep_alive = row.last_keep_alive)
    (hout_since : row'.retrans.retry_since = row.retrans.retry_since)
    (hlast_heard : row'.last_heard = row.last_heard)
    (hut_clock : row'.incarnation.idle_timeout_from = row.incarnation.idle_timeout_from)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (hmark : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (howes : row.owes = true → row'.owes = true)
    (hlen : row'.send_buffer.len = row.send_buffer.len := by rfl) :
    RowTimers row' where
  user_timeout_valid := fun hut_ne => by
    have hund : TcpEffect.undelivered row' = TcpEffect.undelivered row := by
      have hsd : row'.incarnation.send = row.incarnation.send := hsend
      have hrt0 : row'.incarnation.retrans = row.incarnation.retrans := hretrans
      unfold TcpEffect.undelivered
      rw [hsd, hrt0]
    rw [hut_ms, hstate, hund, hka_ms, hprobes]
    exact h.user_timeout_valid (by rw [← hut_at]; exact hut_ne)
  idle_positive_and_eligible := fun hid_ne => by
    rw [htimers] at hid_ne ⊢
    obtain ⟨hel, ta, hta1, hta2⟩ := h.idle_positive_and_eligible hid_ne
    refine ⟨?_, ta, Nat.le_trans hta1 hnow_ge, hta2⟩
    have hund : TcpEffect.undelivered row' = TcpEffect.undelivered row := by
      have hsd : row'.incarnation.send = row.incarnation.send := hsend
      have hrt0 : row'.incarnation.retrans = row.incarnation.retrans := hretrans
      unfold TcpEffect.undelivered
      rw [hsd, hrt0]
    unfold IdleEligibleOrUserTimeoutActive at hel ⊢
    rw [hidle, hka_at, hka_ms, hka_owed, hstate, hsend, hut_at, hut_ms, hprobes, hund,
      TcpEffect.resendAnswered_frame hprobe_ans hsend]
    exact hel
  idle_deadlines_exact := by
    obtain ⟨h1, h1b, h2, h3, h4⟩ := h.idle_deadlines_exact
    have hprobing : TcpEffect.probing row' = TcpEffect.probing row := TcpEffect.probing_frame hsend hlen
    refine ⟨by rw [htimers, hka_at, hut_at]; exact h1,
      fun hka => by rw [hka_owed]; exact h1b (hka_ms ▸ hka),
      fun hoff => by rw [hka_at, hut_at, hka_owed]; exact h2 (hidle ▸ hoff),
      fun hon => ?_,
      KaOwedDue.frame h4 hka_owed (by rw [hsend]) (by rw [hsend]) hka_from hka_ms hlast_ka
        (by rw [hrtt]) hnow_ge hprobes
        (fun kept ready => (kept (ready.congr hstate hsend hprobing)).imp howes (by rw [hmark]; exact id))⟩
    obtain ⟨hka_eq, hut_eq⟩ := h3 (hidle ▸ hon)
    refine ⟨?_, ?_⟩
    · unfold keepAliveDeadline at hka_eq ⊢
      rw [hka_at, hstate, hka_owed, hka_ms, hsend, hka_from, hprobes, hrtt, hlast_ka,
        hsettings, hlast_heard, hprobing]
      exact hka_eq
    · have hho_eq : TcpEffect.halfOpenPassive row' = TcpEffect.halfOpenPassive row := by
        unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
          TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive
          TcpLayerReturnsToListen.noFin
        have hs_st : row'.incarnation.state = row.incarnation.state := hstate
        have hs_op : row'.incarnation.opened = row.incarnation.opened := hopened
        have hs_fn : row'.incarnation.send.fin = row.incarnation.send.fin := congrArg conn.Sending.fin hsend
        rw [hs_st, hs_op, hs_fn]
      have hrt_eq : row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions :=
        congrArg conn.RetransLimits.retransmissions hretrans
      have hleft_eq : TcpEffect.resendLeft row' = TcpEffect.resendLeft row :=
        TcpEffect.resendLeft_congr (congrArg conn.Sending.una hsend) (congrArg conn.Sending.next hsend) hmark
      have htm_eq : TcpEffect.resendUntil row' = TcpEffect.resendUntil row :=
        TcpEffect.resendUntil_congr (congrArg conn.Timers.retransmit htimers)
          (congrArg TcpEffect.resendLimits hretrans)
      have hund : TcpEffect.undelivered row' = TcpEffect.undelivered row := by
        have hsd : row'.incarnation.send = row.incarnation.send := hsend
        have hrt0 : row'.incarnation.retrans = row.incarnation.retrans := hretrans
        unfold TcpEffect.undelivered
        rw [hsd, hrt0]
      unfold userTimeoutDeadline at hut_eq ⊢
      rw [hut_at, hstate, TcpEffect.resendAnswered_frame hprobe_ans hsend, hut_ms, hsend, hout_since, hka_ms, hprobes,
        hut_clock, hka_from, hrtt, hho_eq, hrt_eq, htm_eq, hleft_eq, hund, TcpEffect.undeliveredSince_congr hsend hretrans, hprobing]
      exact hut_eq
  timers_wake_eq := by rw [htimers]; exact h.timers_wake_eq

/-- Arming the idle timer again gives `RowTimers`, whatever deadlines the row held. -/
theorem RowTimers.rearmed {row : conn.Conn B E} (inputs : TimerInputs row)
    (noKeepAlive : row.keep_alive_ms = seq.FAR → row.keep_alive_owed = conn.KeepAlive.No)
    (off : row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR ∧ row.keep_alive_owed = conn.KeepAlive.No)
    (idle : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val)
    (due : KaOwedDue row)
    (wake : row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))) :
    RowTimers (TcpEffect.rearmed row) := by
  cases state : row.incarnation.idle with
  | On =>
    have on : TcpLayerIdleOn.idleOn row = true := by simp only [TcpLayerIdleOn.idleOn, state]
    rw [TcpEffect.rearmed_on on]
    have iss := fun four => (inputs.clocks four).1
    obtain ⟨valid, positive⟩ := arm_idle_notBefore row _ _ _ _ _ rfl state
      (keepAliveAt_val_eq row) (userTimeoutAt_val_eq row iss)
      (TcpEffect.lesser_val _ _) inputs.keep_alive_ms inputs.user_timeout_ms inputs.clocks
    exact ⟨valid, positive,
      ⟨TcpEffect.lesser_val _ _, noKeepAlive, fun o => absurd (state.symm.trans o) nofun,
        fun _ => ⟨keepAliveAt_val_eq row, userTimeoutAt_val_eq row iss⟩, due⟩,
      TcpEffect.wakeOf_val _⟩
  | Off =>
    have none : TcpLayerIdleOn.idleOn row = false := by simp only [TcpLayerIdleOn.idleOn, state]
    rw [TcpEffect.rearmed_off none]
    obtain ⟨ka, ut, owed⟩ := off state
    refine ⟨fun some => absurd ut some, fun some => absurd ?_ some,
      ⟨idle, noKeepAlive, off, fun o => absurd (state.symm.trans o) nofun, due⟩, wake⟩
    apply UScalar.eq_of_val_eq
    rw [idle, ka, ut, min_self]

end TcpLayerRowTimers
