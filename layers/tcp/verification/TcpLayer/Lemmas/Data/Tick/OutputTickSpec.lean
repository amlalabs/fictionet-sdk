import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.ReopenStateHasSaved
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Output.BackoffWaitingFirst

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTick

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)
open TcpLayerSackInv (RunsInv)

/-- Every branch of `retransmit_timeout` apart from SYN-RECEIVED. When nothing
is outstanding (`send.max = send.una`) the timer only backs off: the send
cursor, the resend mark and the SACK table stay as they were. Otherwise the
SACK table is emptied. -/
theorem output_retransmit_timeout_guarded_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.incarnation.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ c', output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧
      RingWf lwB c'.send_buffer ∧
      RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      (c.incarnation.send.max ≠ c.incarnation.send.una → c'.sacked.len = 0#usize) ∧
      (c'.sacked.len = 0#usize ∨ c'.sacked = c.sacked) ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.incarnation.ends = c.incarnation.ends ∧
      c'.now = c.now ∧
      ((c'.incarnation.state = .Closed ∧ c'.reports.pending = true ∧ c'.sacked.len = 0#usize) ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.incarnation.send.max_window = c.incarnation.send.max_window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧
         c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧
         c'.owes = c.owes ∧
         TcpEffect.DelayedAck c c' ∧
         c'.reset = c.reset ∧
         (c.incarnation.send.max ≠ c.incarnation.send.una →
           (c'.incarnation.resend = .No ∨
           (c'.incarnation.resend = .First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
             c.incarnation.send.window = 0#u64))) ∧
         c'.incarnation.idle = c.incarnation.idle ∧
         (c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
           c.incarnation.send.max = c.incarnation.send.una) ∧
         (c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.keep_alive_at.val = keepAliveDeadline c')) ∧
         (c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             ((c.incarnation.probe_answered = .Yes →
                c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
               c'.incarnation.user_timeout_at.val = userTimeoutDeadline c'))) ∧
         c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
         c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧
         c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         ((c'.incarnation.congestion.recover = c.incarnation.congestion.recover ∨
           (c.incarnation.send.max ≠ c.incarnation.send.una ∧
             c'.incarnation.congestion.recover.val = c.incarnation.send.max.val - 1)) ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧
             c'.incarnation.congestion.recover = c.incarnation.send.una)) ∧
         (c'.incarnation.congestion.cwnd = c.incarnation.congestion.mss ∨
           c'.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd) ∧
         (0 < c.incarnation.congestion.mss.val → 0 < c.incarnation.congestion.cwnd.val →
           0 < c.incarnation.congestion.ssthresh.val →
           0 < c'.incarnation.congestion.cwnd.val ∧ 0 < c'.incarnation.congestion.ssthresh.val) ∧
         (c.incarnation.send.max ≠ c.incarnation.send.una →
           c'.incarnation.timers.ack = c.incarnation.timers.ack) ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
         (c'.incarnation.timers.idle = c.incarnation.timers.idle ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.timers.idle.val =
               min c'.incarnation.keep_alive_at.val c'.incarnation.user_timeout_at.val)) ∧
         (c.incarnation.send.max ≠ c.incarnation.send.una →
           c'.incarnation.send.next = c.incarnation.send.una) ∧
         (c.incarnation.send.max = c.incarnation.send.una →
           c'.incarnation.send.next = c.incarnation.send.next))) := by
  obtain ⟨m0, sc0, hcl, hm0⟩ := clear_limited_transmit_spec bR bM eR eM c
  let c1 : conn.Conn B E := { c with incarnation.cold_mask := m0, incarnation.send_cold := sc0 }
  obtain ⟨el, hel, -⟩ := ok_of_spec (sub0_spec now (TcpEffect.retransSince c1))
  have hdef_aged : ((TcpEffect.retransColdMask c1).val &&& conn.COLD_DEFERRED.val) =
      (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    unfold TcpEffect.retransColdMask
    split
    · exact (or_cold_rx_deferred m0).trans hm0
    · exact hm0
  have hrep_aged : c.reports.pending = true → (TcpEffect.retransReports c1).pending = true := by
    intro h
    unfold TcpEffect.retransReports
    split <;> (try split) <;> first | rfl | exact h
  cases hr2 : TcpEffect.retransR2Expired c1 el with
  | true =>
    have hsyn_f : TcpEffect.retransIsSynReceived c1 = false := by
      unfold TcpEffect.retransIsSynReceived
      cases hst : c.incarnation.state <;> first | exact absurd hst hne_synr | rfl
    obtain ⟨hasSaved, hsaved⟩ : ∃ b, conn.ReopenState.has_saved c1.reopen = ok b := by
      rewrite [conn.ReopenState.has_saved_eq]; split <;> exact ⟨_, rfl⟩
    have hnr : ((TcpEffect.retransIsSynReceived c1 && c1.reopen.from_tw) && hasSaved) = false := by
      simp only [hsyn_f, Bool.false_and]
    have hnl : (TcpEffect.retransIsSynReceived c1 &&
        (match c1.incarnation.opened with | .Active => false | .Passive => true)) = false := by
      simp only [hsyn_f, Bool.false_and]
    obtain ⟨rtx, hrtx, hrtx_st, -, -, hrtx_wf, -⟩ := ring_clear_spec lwB c1.send_buffer hwf_tx
    obtain ⟨rrx, hrrx, hrrx_st, -, -, hrrx_wf, -⟩ := ring_clear_spec lwB c1.recv_buffer hwf_rx
    have hearly := TcpEffect.runs_clear_eq eR eM c1.early
    have hsacked := TcpEffect.runs_clear_eq eR eM c1.sacked
    obtain ⟨c', hc', hc'eq, -, -⟩ := arrive_close_row_spec bR bM eR eM
      { TcpEffect.retransAged c1 with
        reports := { TcpEffect.retransReports c1 with close := .Aborted, pending := true },
        sacked := { c1.sacked with len := 0#usize, dropped := 0#u64 },
        send_buffer := rtx,
        recv_buffer := rrx,
        early := { c1.early with len := 0#usize, dropped := 0#u64 } }
    have hrun : output.Conn.retransmit_timeout bR bM eR eM c now = ok c' :=
      TcpEffect.retransmit_timeout_of_run bR bM eR eM
        (.abort_close hcl hel hr2 hsaved hnr hnl hrtx hrrx hearly hsacked hc')
    exact ⟨c', hrun, by rw [hc'eq]; exact hrtx_wf, by rw [hc'eq]; exact hrrx_wf,
      by rw [hc'eq]; exact hrtx_st, by rw [hc'eq]; exact hrrx_st,
      by rw [hc'eq], by rw [hc'eq], fun _ => by rw [hc'eq], Or.inl (by rw [hc'eq]),
      by rw [hc'eq]; exact hrtt_cfg, by rw [hc'eq]; exact hrtt_b,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq],
      Or.inl ⟨by rw [hc'eq], by rw [hc'eq], by rw [hc'eq]⟩⟩
  | false =>
    by_cases hmu : c.incarnation.send.max = c.incarnation.send.una
    · let b := TcpEffect.retransAged c1
      let syn := decide (c1.incarnation.send.una = c1.incarnation.send.iss)
      obtain ⟨t_rtt, ht_rtt, ht_rtt_eq⟩ := ok_of_spec
        (RttProofs.tcp_expire_spec b.incarnation.rtt_config b.incarnation.rtt syn hrtt_cfg hrtt_b)
      have ht_rtt_b : (RttProofs.tcp t_rtt).Bounded := by
        rw [ht_rtt_eq]
        exact RttSpec.FiniteTcp.expire_bounded
          ⟨RttProofs.config b.incarnation.rtt_config, hrtt_cfg⟩
          (RttProofs.tcp b.incarnation.rtt) _ hrtt_b
      obtain ⟨rto, hrto⟩ : ∃ rto,
          conn.Conn.rto_ms bR bM eR eM (TcpEffect.backoffPreRto b syn t_rtt) = ok rto :=
        ⟨_, TcpEffect.rto_ms_eq bR bM eR eM _⟩
      let armed := TcpEffect.backoffArmed b now syn t_rtt rto
      have rearm : ∃ after : conn.Conn B E,
          output.Conn.backoff_waiting_first bR bM eR eM b now syn = ok after ∧
          after.incarnation.state = c.incarnation.state ∧
          after.incarnation.send = c.incarnation.send ∧
          after.send_buffer = c.send_buffer ∧
          after.incarnation.recv = c.incarnation.recv ∧
          after.recv_buffer = c.recv_buffer ∧
          after.early = c.early ∧
          after.sacked = c.sacked ∧
          after.incarnation.agreed = c.incarnation.agreed ∧
          after.owes = c.owes ∧
          TcpEffect.DelayedAck c after ∧
          after.reset = c.reset ∧
          after.incarnation.idle = c.incarnation.idle ∧
          (after.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∨
            (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
              after.incarnation.keep_alive_at.val = keepAliveDeadline after)) ∧
          (after.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∨
            (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
              ((c.incarnation.probe_answered = .Yes →
                  c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
                after.incarnation.user_timeout_at.val = userTimeoutDeadline after))) ∧
          after.incarnation.probe_answered = c.incarnation.probe_answered ∧
          after.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧
          after.incarnation.tx_max_len = c.incarnation.tx_max_len ∧
          (after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
            (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (c.reports.pending = true → after.reports.pending = true) ∧
          after.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
          after.incarnation.congestion.recover = c.incarnation.send.una ∧
          after.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd ∧
          after.incarnation.congestion.ssthresh = c.incarnation.congestion.ssthresh ∧
          after.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
          (after.incarnation.timers.idle = c.incarnation.timers.idle ∨
            (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
              after.incarnation.timers.idle.val =
                min after.incarnation.keep_alive_at.val after.incarnation.user_timeout_at.val)) ∧
          after.incarnation.rtt_config = c.incarnation.rtt_config ∧
          after.incarnation.rtt = t_rtt ∧
          after.generation = c.generation ∧
          after.incarnation.ends = c.incarnation.ends ∧
          after.now = c.now := by
        cases mode : c.incarnation.idle with
        | Off =>
          have hidle_off : alive.Conn.idle_on bR bM eR eM armed = ok false := by
            rw [alive_idle_on_spec]; simp [armed, b, c1, mode]
          exact ⟨armed, TcpEffect.backoff_waiting_first_of_run bR bM eR eM
            (.idle_off ht_rtt hrto hidle_off),
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .kept rfl rfl, rfl, mode,
            Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, hdef_aged, hrep_aged, rfl, rfl, rfl, rfl, rfl,
            Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
        | On =>
          have hidle_on : alive.Conn.idle_on bR bM eR eM armed = ok true := by
            rw [alive_idle_on_spec]; simp [armed, b, c1, mode]
          obtain ⟨ka1, ut1, idle1, wake1, arm1, dl1, _, _, hka1, hut1⟩ :=
            TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM armed
          let s1 : conn.Conn B E :=
            { armed with
              incarnation.timers := { armed.incarnation.timers with idle := idle1, wake := wake1 },
              incarnation.keep_alive_at := ka1,
              incarnation.user_timeout_at := ut1 }
          obtain ⟨b_ka, hb_ka⟩ := TcpLayerTier1.reached_ok s1.incarnation.keep_alive_at now
          cases b_ka with
          | false =>
            exact ⟨s1, TcpEffect.backoff_waiting_first_of_run bR bM eR eM
              (.idle_quiet ht_rtt hrto hidle_on arm1 hb_ka),
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .kept rfl rfl, rfl, mode,
              Or.inr ⟨hmu, rfl, hka1⟩, Or.inr ⟨hmu, rfl, hut1⟩, rfl, rfl, rfl, hdef_aged,
              hrep_aged, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hmu, rfl, dl1⟩, rfl, rfl, rfl, rfl, rfl⟩
          | true =>
            have step_ka : ∃ s2 : conn.Conn B E,
                alive.Conn.keep_alive_due bR bM eR eM s1 now = ok s2 ∧
                TcpEffect.DelayedAck c s2 ∧
                s2.incarnation.state = c.incarnation.state ∧
                s2.incarnation.send = c.incarnation.send ∧
                s2.send_buffer = c.send_buffer ∧
                s2.incarnation.recv = c.incarnation.recv ∧
                s2.recv_buffer = c.recv_buffer ∧
                s2.early = c.early ∧
                s2.sacked = c.sacked ∧
                s2.incarnation.agreed = c.incarnation.agreed ∧
                s2.owes = c.owes ∧
                s2.reset = c.reset ∧
                s2.incarnation.idle = c.incarnation.idle ∧
                s2.incarnation.probe_answered = c.incarnation.probe_answered ∧
                s2.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧
                s2.incarnation.tx_max_len = c.incarnation.tx_max_len ∧
                (s2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
                  (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                (c.reports.pending = true → s2.reports.pending = true) ∧
                s2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
                s2.incarnation.congestion.recover = c.incarnation.send.una ∧
                s2.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd ∧
                s2.incarnation.congestion.ssthresh = c.incarnation.congestion.ssthresh ∧
                s2.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
                s2.incarnation.rtt_config = c.incarnation.rtt_config ∧
                s2.incarnation.rtt = t_rtt ∧
                s2.generation = c.generation ∧
                s2.incarnation.ends = c.incarnation.ends ∧
                s2.now = c.now := by
              by_cases owes : TcpEffect.KeepAliveEligible s1.incarnation.state ∧
                  s1.incarnation.send.max = s1.incarnation.send.una
              · by_cases hack : s1.incarnation.timers.ack = seq.FAR
                · exact ⟨_, TcpEffect.keep_alive_due_owed_eq bR bM eR eM s1 now owes.1 owes.2 hack,
                    .kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, hdef_aged, hrep_aged, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl⟩
                · exact ⟨_, TcpEffect.keep_alive_due_owed_ack_eq bR bM eR eM s1 now owes.1 owes.2 hack
                      (TcpEffect.settle_eq { s1.incarnation.timers with ack := seq.FAR }),
                    .owedNow owes.1 owes.2 hack rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, rfl, hdef_aged, hrep_aged, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl⟩
              · exact ⟨_, TcpEffect.keep_alive_due_restart_eq bR bM eR eM s1 now owes,
                  .kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, hdef_aged, hrep_aged, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl⟩
            obtain ⟨s2, hka_due, hda2, hst2, hsend2, hsbuf2, hrecv2, hrbuf2, hear2, hsack2,
              hag2, howes2, hrst2, hidle2, hpa2, htb2, html2, hdef2, hrep2, hmss2, hrec2,
              hcw2, hss2, htw2, hrc2, hrtt2, hgen2, hends2, hnow2⟩ := step_ka
            obtain ⟨ka2, ut2, idle2, wake2, arm2, dl2, _, _, hka2, hut2⟩ :=
              TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM s2
            let s3 : conn.Conn B E :=
              { s2 with
                incarnation.timers := { s2.incarnation.timers with idle := idle2, wake := wake2 },
                incarnation.keep_alive_at := ka2,
                incarnation.user_timeout_at := ut2 }
            exact ⟨s3, TcpEffect.backoff_waiting_first_of_run bR bM eR eM
              (.idle_keep_alive ht_rtt hrto hidle_on arm1 hb_ka hka_due arm2),
              hst2, hsend2, hsbuf2, hrecv2, hrbuf2, hear2, hsack2, hag2, howes2,
              hda2.trans_same rfl rfl, hrst2, hidle2.trans mode,
              Or.inr ⟨hmu, rfl, by
                have hka2' := hka2
                unfold keepAliveDeadline at hka2' ⊢; dsimp only at hka2' ⊢; exact hka2'⟩,
              Or.inr ⟨hmu, rfl, fun h => by
                have hut2' := hut2 (by rw [hpa2, hsend2]; exact h)
                unfold userTimeoutDeadline at hut2' ⊢; dsimp only at hut2' ⊢; exact hut2'⟩,
              hpa2, htb2, html2, hdef2, hrep2, hmss2, hrec2, hcw2, hss2, htw2,
              Or.inr ⟨hmu, rfl, dl2⟩, hrc2, hrtt2, hgen2, hends2, hnow2⟩
      obtain ⟨after, hbwf, hst, hsend, hsbuf, hrecv, hrbuf, hear, hsack, hag, howes, hda, hrst,
        hidle, hka, hut, hpa, htb, html, hdef, hrep, hmss_a, hrec_a, hcw_a, hss_a, htw_a,
        hidle_t, hrc_a, hrtt_a, hgen_a, hends_a, hnow_a⟩ := rearm
      have hrun : output.Conn.retransmit_timeout bR bM eR eM c now = ok after :=
        TcpEffect.retransmit_timeout_of_run bR bM eR eM
          (.backoff_waiting_first hcl hel hr2 hmu hbwf)
      refine ⟨after, hrun, by rw [hsbuf]; exact hwf_tx, by rw [hrbuf]; exact hwf_rx,
        by rw [hsbuf], by rw [hrbuf], by rw [hear], by rw [hsack], fun h => absurd hmu h,
        Or.inr hsack, by rw [hrc_a]; exact hrtt_cfg, by rw [hrtt_a]; exact ht_rtt_b,
        hgen_a, hends_a, hnow_a, Or.inr ⟨hst, ?_, ?_, ?_, ?_, ?_, hsbuf, ?_, hrecv, hrbuf, hear,
        hag, howes, hda, hrst, fun h => absurd hmu h, hidle, Or.inr hmu, hka, hut, hpa, htb, html,
        hdef, hrep, hmss_a, Or.inr ⟨hmu, hrec_a⟩, Or.inr hcw_a,
        fun _ hcw hss => ⟨by rw [hcw_a]; exact hcw, by rw [hss_a]; exact hss⟩,
        fun h => absurd hmu h, htw_a, hidle_t, fun h => absurd hmu h,
        fun _ => by rw [hsend]⟩⟩
      all_goals rw [hsend]
    · obtain ⟨sclear, hsacked⟩ : ∃ sc, assemble.Runs.clear eR eM c1.sacked = ok sc :=
        ⟨_, TcpEffect.runs_clear_eq eR eM c1.sacked⟩
      have hsc_len : sclear.len = 0#usize := by
        rw [TcpEffect.runs_clear_eq] at hsacked
        rw [← ok_inj hsacked]
      have hsc_rows : sclear.rows = c.sacked.rows := by
        rw [TcpEffect.runs_clear_eq] at hsacked
        rw [← ok_inj hsacked]
      have span_step : ∃ pls ple, TcpEffect.RetransLossSpan c1 (pls, ple) := by
        cases hrec : c1.incarnation.congestion.recovery with
        | Fast =>
          obtain ⟨span, hspan⟩ : ∃ span,
              seq.max64 c1.incarnation.send_cold.loss_flight 1#u64 = ok span :=
            ⟨_, TcpEffect.max64_eq _ _⟩
          exact ⟨_, _, .fast hrec hspan⟩
        | None | Timeout =>
          exact ⟨_, _, .other (by rw [hrec]; intro hc; cases hc)⟩
      obtain ⟨pls, ple, hspan⟩ := span_step
      let beyond := TcpLayerTier1.flightBeyondProbe (TcpEffect.retransPreProbeIncarnation c1 pls ple)
      have hbeyond : conn.Incarnation.flight_beyond_probe
          (TcpEffect.retransPreProbeIncarnation c1 pls ple) = ok beyond :=
        TcpLayerTier1.flight_beyond_probe_ok _
      have cong_step : ∃ cg cwrOwed cc,
          TcpEffect.RetransTimeoutCongestion c1 beyond (cg, cwrOwed, cc) ∧
          cg.mss = c.incarnation.congestion.mss ∧
          (cg.recover = c.incarnation.congestion.recover ∨
            (c.incarnation.send.max ≠ c.incarnation.send.una ∧
              cg.recover.val = c.incarnation.send.max.val - 1)) ∧
          (cg.cwnd = c.incarnation.congestion.mss ∨ cg.cwnd = c.incarnation.congestion.cwnd) ∧
          (0 < c.incarnation.congestion.mss.val → 0 < c.incarnation.congestion.cwnd.val →
            0 < c.incarnation.congestion.ssthresh.val →
            0 < cg.cwnd.val ∧ 0 < cg.ssthresh.val) := by
        by_cases hprobe : (TcpEffect.retransZeroWindow c1 && !beyond) = true
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hprobe
          obtain ⟨recover, hrecover, hrecover_val⟩ :=
            ok_of_spec (sub0_spec c1.incarnation.send.max 1#u64)
          exact ⟨_, _, _, .zero_window_probe hprobe.1 hprobe.2 hrecover,
            rfl, Or.inr ⟨hmu, hrecover_val⟩, Or.inr rfl, fun _ hcw hss => ⟨hcw, hss⟩⟩
        · have hnp := Bool.eq_false_iff.mpr hprobe
          obtain ⟨fl, hfl, -⟩ :=
            congestion_flight_spec c1.incarnation.send.una c1.incarnation.send.max
          cases halg : c1.settings.algorithm with
          | Reno =>
            obtain ⟨cg0, hcg0, hm, hcw, -, -, hrec, -, hss_pos⟩ :=
              congestion_timeout_spec c1.incarnation.congestion fl c1.incarnation.send.max
                (c1.incarnation.send.una < c1.incarnation.send_cold.timer_resent_end) hmss
            refine ⟨_, _, _, .reno hnp halg hfl hcg0, ?_, ?_, ?_, ?_⟩ <;>
              split <;> [exact hm; exact hm; exact Or.inr ⟨hmu, hrec⟩; exact Or.inr ⟨hmu, hrec⟩;
                exact Or.inl hcw; exact Or.inl hcw;
                exact fun hm_pos _ hss => ⟨by simpa [hcw] using hm_pos, hss_pos hm_pos hss⟩;
                exact fun hm_pos _ hss => ⟨by simpa [hcw] using hm_pos, hss_pos hm_pos hss⟩]
          | Cubic =>
            obtain ⟨cg0, cb1, hcg0, hm, hcw, -, -, hrec, -, hss_pos⟩ :=
              congestion_cubic_timeout_spec c1.incarnation.congestion c1.incarnation.cc.cubic fl
                c1.incarnation.send.max
                (c1.incarnation.send.una < c1.incarnation.send_cold.timer_resent_end) hmss
            refine ⟨_, _, _, .cubic hnp halg hfl hcg0, ?_, ?_, ?_, ?_⟩ <;>
              split <;> [exact hm; exact hm; exact Or.inr ⟨hmu, hrec⟩; exact Or.inr ⟨hmu, hrec⟩;
                exact Or.inl hcw; exact Or.inl hcw;
                exact fun hm_pos _ hss => ⟨by simpa [hcw] using hm_pos, hss_pos hm_pos hss⟩;
                exact fun hm_pos _ hss => ⟨by simpa [hcw] using hm_pos, hss_pos hm_pos hss⟩]
      obtain ⟨cg, cwrOwed, cc, hcong, hcg_mss, hcg_rec, hcg_cw, hcg_pos⟩ := cong_step
      obtain ⟨self2, hrefresh, hs2eq, hdef2⟩ := refresh_cold_mask_spec bR bM eR eM
        (TcpEffect.retransPreRefresh c1 sclear pls ple cg cwrOwed cc)
      obtain ⟨t_rtt, ht_rtt, ht_rtt_eq⟩ := ok_of_spec
        (RttProofs.tcp_expire_spec self2.incarnation.rtt_config self2.incarnation.rtt
          (decide (c1.incarnation.send.una = c1.incarnation.send.iss))
          (by rw [hs2eq]; exact hrtt_cfg) (by rw [hs2eq]; exact hrtt_b))
      have ht_rtt_b : (RttProofs.tcp t_rtt).Bounded := by
        rw [ht_rtt_eq]
        exact RttSpec.FiniteTcp.expire_bounded
          ⟨RttProofs.config self2.incarnation.rtt_config, by rw [hs2eq]; exact hrtt_cfg⟩
          (RttProofs.tcp self2.incarnation.rtt) _ (by rw [hs2eq]; exact hrtt_b)
      have hnext_eq : TcpEffect.retransNextSeq c1 self2 = c.incarnation.send.una := by
        unfold TcpEffect.retransNextSeq
        split
        · rename_i h; rw [hs2eq]; exact h.symm
        · rw [hs2eq]
      obtain ⟨uns, huns⟩ := conn_unsent_ok bR bM eR eM
        (TcpEffect.retransPreUnsent self2 (TcpEffect.retransNextSeq c1 self2) t_rtt)
      have hr4 : TcpEffect.retransResend c1 uns = .No ∨
          (TcpEffect.retransResend c1 uns = .First ∧
            c.incarnation.send.una ≠ c.incarnation.send.iss ∧
            c.incarnation.send.window = 0#u64) := by
        unfold TcpEffect.retransResend TcpEffect.retransZeroWindow
        split
        · rename_i h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact Or.inr ⟨rfl, h.1.1, h.1.2⟩
        · exact Or.inl rfl
      obtain ⟨rto, hrto⟩ : ∃ rto,
          conn.Conn.rto_ms bR bM eR eM
            (TcpEffect.retransPreRto self2 (TcpEffect.retransResend c1 uns)
              (TcpEffect.retransNextSeq c1 self2) t_rtt) = ok rto :=
        ⟨_, TcpEffect.rto_ms_eq bR bM eR eM _⟩
      have hrun : output.Conn.retransmit_timeout bR bM eR eM c now =
          ok (TcpEffect.retransArmed self2 now (TcpEffect.retransResend c1 uns)
            (TcpEffect.retransNextSeq c1 self2) t_rtt rto) :=
        TcpEffect.retransmit_timeout_of_run bR bM eR eM
          (.retransmit hcl hel hr2 hmu hsacked hspan hbeyond hcong hrefresh ht_rtt huns hrto)
      refine ⟨_, hrun, by rw [hs2eq]; exact hwf_tx, by rw [hs2eq]; exact hwf_rx,
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq]; exact hsc_rows,
        fun _ => by rw [hs2eq]; exact hsc_len, Or.inl (by rw [hs2eq]; exact hsc_len),
        by rw [hs2eq]; exact hrtt_cfg, ht_rtt_b, by rw [hs2eq], by rw [hs2eq], by rw [hs2eq],
        Or.inr ?_⟩
      exact ⟨by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq],
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq],
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq],
        .kept (by rw [hs2eq]) (by rw [hs2eq]), by rw [hs2eq], fun _ => hr4,
        by rw [hs2eq], Or.inl (by rw [hs2eq]), Or.inl (by rw [hs2eq]), Or.inl (by rw [hs2eq]),
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], hdef2.trans hdef_aged,
        fun hp => by rw [hs2eq]; exact hrep_aged hp,
        by rw [hs2eq]; exact hcg_mss, by rw [hs2eq]; exact Or.inl hcg_rec,
        by rw [hs2eq]; exact hcg_cw,
        fun h1 h2 h3 => by rw [hs2eq]; exact hcg_pos h1 h2 h3,
        fun _ => by rw [hs2eq], by rw [hs2eq], Or.inl (by rw [hs2eq]),
        fun _ => hnext_eq, fun h => absurd h hmu⟩

theorem output_tick_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.incarnation.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ c', output.Conn.tick bR bM eR eM c now = ok c' ∧
      RingWf lwB c'.send_buffer ∧
      RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.incarnation.ends = c.incarnation.ends ∧
      c'.now.val = max now.val c.now.val ∧
      (c'.incarnation.state = .Closed ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧
         c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧
         c'.reset = c.reset ∧
         (c.owes = true → c'.owes = true) ∧
         (c.incarnation.ack_owed = true → c'.incarnation.ack_owed = true) ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait)) := by
  have hnow'v : (TcpEffect.tickClock c now).val = max now.val c.now.val := by
    unfold TcpEffect.tickClock
    by_cases h : now > c.now
    · have : c.now.val < now.val := h
      simp only [h, ↓reduceIte]; omega
    · have : ¬ c.now.val < now.val := h
      simp only [h, ↓reduceIte]; omega
  obtain ⟨tw_due, htw_due⟩ := conn_time_wait_due_ok bR bM eR eM (TcpEffect.tickClocked c now) now
  obtain ⟨wake, hwake⟩ := TcpLayerTier1.reached_ok c.incarnation.timers.wake now
  cases tw_due with
  | true =>
    obtain ⟨c', hc', hc'eq, -⟩ := arrive_close_row_spec bR bM eR eM (TcpEffect.tickTwCloseRow c now)
    have hrun : output.Conn.tick bR bM eR eM c now = ok c' :=
      TcpEffect.tick_of_run bR bM eR eM (.time_wait_close htw_due hwake hc')
    exact ⟨c', hrun, by rw [hc'eq]; exact hwf_tx, by rw [hc'eq]; exact hwf_rx,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq], by rw [hc'eq],
      by rw [hc'eq]; exact hrtt_cfg, by rw [hc'eq]; exact hrtt_b,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq]; exact hnow'v, Or.inl (by rw [hc'eq])⟩
  | false =>
    cases wake with
    | false =>
      have hrun : output.Conn.tick bR bM eR eM c now = ok (TcpEffect.tickClocked c now) :=
        TcpEffect.tick_of_run bR bM eR eM (.quiet htw_due hwake)
      exact ⟨TcpEffect.tickClocked c now, hrun, hwf_tx, hwf_rx, rfl, rfl, rfl, rfl,
        hrtt_cfg, hrtt_b, rfl, rfl, hnow'v,
        Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, fun h => h,
          rfl, fun h => h, rfl, rfl⟩⟩
    | true =>
      obtain ⟨closed, c1, hidle, hcl_t, hcl_f⟩ :=
        alive_idle_due_spec lwB lwE (TcpEffect.tickOwedRow c now) now hwf_tx hwf_rx
      cases closed with
      | true =>
        have hrun : output.Conn.tick bR bM eR eM c now = ok c1 :=
          TcpEffect.tick_of_run bR bM eR eM (.idle_closed htw_due hwake hidle)
        have hst1 := (hcl_t rfl).state_closed
        have htx1 := (hcl_t rfl).send_wf
        have hrx1 := (hcl_t rfl).recv_wf
        have htxst1 := (hcl_t rfl).send_storage
        have hrxst1 := (hcl_t rfl).recv_storage
        have he1 := (hcl_t rfl).early_rows
        have hs1 := (hcl_t rfl).sacked_rows
        have hrtt_c1 := (hcl_t rfl).rtt_config
        have hrtt_b1 := (hcl_t rfl).rtt
        have hgen1 := (hcl_t rfl).generation
        have hends1 := (hcl_t rfl).ends
        have hnow1 := (hcl_t rfl).now
        exact ⟨c1, hrun, htx1, hrx1, htxst1, hrxst1, he1, hs1,
          by rw [hrtt_c1]; exact hrtt_cfg, by rw [hrtt_b1]; exact hrtt_b,
          hgen1, hends1, by rw [hnow1]; exact hnow'v, Or.inl hst1⟩
      | false =>
        have hc1eq := (hcl_f rfl).row_eq
        have hc1_da := (hcl_f rfl).delayed_ack
        have hc1_tw := (hcl_f rfl).time_wait
        have retrans_step : ∃ c2, TcpEffect.TickRetransRun bR bM eR eM c1 now c2 ∧
            RingWf lwB c2.send_buffer ∧ RingWf lwB c2.recv_buffer ∧
            c2.send_buffer.storage = c.send_buffer.storage ∧
            c2.recv_buffer.storage = c.recv_buffer.storage ∧
            c2.early.rows = c.early.rows ∧
            c2.sacked.rows = c.sacked.rows ∧
            (RttProofs.config c2.incarnation.rtt_config).Valid ∧
            (RttProofs.tcp c2.incarnation.rtt).Bounded ∧
            c2.generation = c.generation ∧ c2.incarnation.ends = c.incarnation.ends ∧
            c2.now.val = max now.val c.now.val ∧
            (c2.incarnation.state = .Closed ∨
              (c2.incarnation.state = c.incarnation.state ∧
               c2.incarnation.send.iss = c.incarnation.send.iss ∧
               c2.incarnation.send.una = c.incarnation.send.una ∧
               c2.incarnation.send.max = c.incarnation.send.max ∧
               c2.incarnation.send.window = c.incarnation.send.window ∧
               c2.send_buffer = c.send_buffer ∧ c2.incarnation.send.fin = c.incarnation.send.fin ∧
               c2.incarnation.recv = c.incarnation.recv ∧
               c2.recv_buffer = c.recv_buffer ∧ c2.early = c.early ∧
               c2.incarnation.agreed = c.incarnation.agreed ∧ c2.reset = c.reset ∧
               c2.owes = true ∧
               (c.incarnation.ack_owed = true → c2.incarnation.ack_owed = true) ∧
               (c2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
                 (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               (c.reports.pending = true → c2.reports.pending = true) ∧
               c2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
               c2.incarnation.timers.time_wait = c.incarnation.timers.time_wait)) := by
          obtain ⟨b2, hb2⟩ := TcpLayerTier1.reached_ok c1.incarnation.timers.retransmit now
          cases b2 with
          | false =>
            exact ⟨c1, .not_due hb2, by rw [hc1eq]; exact hwf_tx, by rw [hc1eq]; exact hwf_rx,
              by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
              by rw [hc1eq]; exact hrtt_cfg, by rw [hc1eq]; exact hrtt_b,
              by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]; exact hnow'v,
              Or.inr ⟨by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], fun h => hc1_da.owed_mono h,
                by rw [hc1eq], fun h => by rw [hc1eq]; exact h, by rw [hc1eq], hc1_tw⟩⟩
          | true =>
            by_cases hecn :
                ((c1.incarnation.send.max = c1.incarnation.send.una) &&
                  c1.incarnation.ecn.timer_hold) = true
            · cases hfh : c1.incarnation.retrans.first_handoff with
              | None =>
                have hde := TcpLayerTier1.eceDataEnd_read c1.incarnation.send
                obtain ⟨c2, hrefresh, hc2eq, hdef2⟩ := refresh_cold_mask_spec bR bM eR eM
                  (TcpEffect.tickEcnReleased c1 seq.FAR (TcpLayerTier1.eceDataEnd c1.incarnation.send))
                exact ⟨c2, .ecn_hold_none hb2 hecn hfh hde hrefresh,
                  by rw [hc2eq, hc1eq]; exact hwf_tx, by rw [hc2eq, hc1eq]; exact hwf_rx,
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hrtt_cfg,
                  by rw [hc2eq, hc1eq]; exact hrtt_b, by rw [hc2eq, hc1eq],
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hnow'v,
                  Or.inr ⟨by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], fun h => by rw [hc2eq]; exact hc1_da.owed_mono h,
                    hdef2.trans (by rw [hc1eq]),
                    fun h => by rw [hc2eq, hc1eq]; exact h, by rw [hc2eq, hc1eq],
                    by rw [hc2eq]; exact hc1_tw⟩⟩
              | Deferred =>
                obtain ⟨rto, hrto⟩ : ∃ rto,
                    conn.Conn.rto_ms bR bM eR eM (TcpEffect.tickEcnUnhold c1) = ok rto :=
                  ⟨_, TcpEffect.rto_ms_eq bR bM eR eM _⟩
                obtain ⟨retryDue, hretry⟩ := TcpLayerTier1.reached_ok
                  (core.num.U64.saturating_add c1.incarnation.retrans.retry_since rto) now
                cases retryDue with
                | false =>
                  obtain ⟨c2, hrefresh, hc2eq, hdef2⟩ := refresh_cold_mask_spec bR bM eR eM
                    (TcpEffect.tickEcnReleased c1
                      (core.num.U64.saturating_add c1.incarnation.retrans.retry_since rto)
                      c1.incarnation.ecn.reduced_until)
                  exact ⟨c2, .ecn_hold_deferred_wait hb2 hecn hfh hrto hretry hrefresh,
                    by rw [hc2eq, hc1eq]; exact hwf_tx, by rw [hc2eq, hc1eq]; exact hwf_rx,
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hrtt_cfg,
                    by rw [hc2eq, hc1eq]; exact hrtt_b, by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hnow'v,
                    Or.inr ⟨by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], fun h => by rw [hc2eq]; exact hc1_da.owed_mono h,
                      hdef2.trans (by rw [hc1eq]),
                      fun h => by rw [hc2eq, hc1eq]; exact h, by rw [hc2eq, hc1eq],
                      by rw [hc2eq]; exact hc1_tw⟩⟩
                | true =>
                  have hde := TcpLayerTier1.eceDataEnd_read c1.incarnation.send
                  obtain ⟨self3, hrefresh, hs3eq, hdef3⟩ := refresh_cold_mask_spec bR bM eR eM
                    (TcpEffect.tickEcnReleased c1
                      (core.num.U64.saturating_add c1.incarnation.retrans.retry_since rto)
                      (TcpLayerTier1.eceDataEnd c1.incarnation.send))
                  obtain ⟨c2, hto, htx2, hrx2, htxst, hrxst, hest, hsst, -, -, hrtt_c2, hrtt_b2,
                    hgen2, hends2, hnow2, hdisj⟩ := output_retransmit_timeout_guarded_spec lwB lwE self3 now
                      (by rw [hs3eq, hc1eq]; exact hne_synr)
                      (by rw [hs3eq, hc1eq]; exact hwf_tx) (by rw [hs3eq, hc1eq]; exact hwf_rx)
                      (by rw [hs3eq, hc1eq]; exact hmss) (by rw [hs3eq, hc1eq]; exact hrtt_cfg)
                      (by rw [hs3eq, hc1eq]; exact hrtt_b)
                  refine ⟨c2, .ecn_hold_deferred_due hb2 hecn hfh hrto hretry hde hrefresh hto,
                    htx2, hrx2, by rw [htxst, hs3eq, hc1eq], by rw [hrxst, hs3eq, hc1eq],
                    by rw [hest, hs3eq, hc1eq], by rw [hsst, hs3eq, hc1eq], hrtt_c2, hrtt_b2,
                    by rw [hgen2, hs3eq, hc1eq], by rw [hends2, hs3eq, hc1eq],
                    by rw [hnow2, hs3eq, hc1eq]; exact hnow'v, ?_⟩
                  rcases hdisj with ⟨hcl2, -, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, -, hbuf2, hfin2,
                    hrecv2, hrb2, hear2, hag2, howes2, hack2, hrst2, -, -, -, -, -, -, -, -, hdef2, hrep2,
                    hm2, -, -, -, -, htw2, -, -⟩
                  · exact Or.inl hcl2
                  · exact Or.inr ⟨by rw [hst2, hs3eq, hc1eq], by rw [hiss2, hs3eq, hc1eq],
                      by rw [huna2, hs3eq, hc1eq], by rw [hmax2, hs3eq, hc1eq],
                      by rw [hwin2, hs3eq, hc1eq], by rw [hbuf2, hs3eq, hc1eq],
                      by rw [hfin2, hs3eq, hc1eq], by rw [hrecv2, hs3eq, hc1eq],
                      by rw [hrb2, hs3eq, hc1eq], by rw [hear2, hs3eq, hc1eq],
                      by rw [hag2, hs3eq, hc1eq], by rw [hrst2, hs3eq, hc1eq],
                      by rw [howes2, hs3eq, hc1eq],
                      fun h => hack2.owed_mono (by rw [hs3eq]; exact hc1_da.owed_mono h),
                      by rw [hdef2]; exact hdef3.trans (by rw [hc1eq]),
                      fun h => hrep2 (by rw [hs3eq, hc1eq]; exact h), by rw [hm2, hs3eq, hc1eq],
                      by rw [htw2, hs3eq]; exact hc1_tw⟩
            · have hecn_f := Bool.eq_false_iff.mpr hecn
              obtain ⟨c2, hto, htx2, hrx2, htxst, hrxst, hest, hsst, -, -, hrtt_c2, hrtt_b2,
                hgen2, hends2, hnow2, hdisj⟩ := output_retransmit_timeout_guarded_spec lwB lwE c1 now
                  (by rw [hc1eq]; exact hne_synr)
                  (by rw [hc1eq]; exact hwf_tx) (by rw [hc1eq]; exact hwf_rx)
                  (by rw [hc1eq]; exact hmss) (by rw [hc1eq]; exact hrtt_cfg)
                  (by rw [hc1eq]; exact hrtt_b)
              refine ⟨c2, .timeout hb2 hecn_f hto,
                htx2, hrx2, by rw [htxst, hc1eq], by rw [hrxst, hc1eq],
                by rw [hest, hc1eq], by rw [hsst, hc1eq], hrtt_c2, hrtt_b2,
                by rw [hgen2, hc1eq], by rw [hends2, hc1eq], by rw [hnow2, hc1eq]; exact hnow'v, ?_⟩
              rcases hdisj with ⟨hcl2, -, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, -, hbuf2, hfin2,
                hrecv2, hrb2, hear2, hag2, howes2, hack2, hrst2, -, -, -, -, -, -, -, -, hdef2, hrep2,
                hm2, -, -, -, -, htw2, -, -⟩
              · exact Or.inl hcl2
              · exact Or.inr ⟨by rw [hst2, hc1eq], by rw [hiss2, hc1eq], by rw [huna2, hc1eq],
                  by rw [hmax2, hc1eq], by rw [hwin2, hc1eq], by rw [hbuf2, hc1eq], by rw [hfin2, hc1eq],
                  by rw [hrecv2, hc1eq], by rw [hrb2, hc1eq], by rw [hear2, hc1eq],
                  by rw [hag2, hc1eq], by rw [hrst2, hc1eq], by rw [howes2, hc1eq],
                  fun h => hack2.owed_mono (hc1_da.owed_mono h), by rw [hdef2, hc1eq],
                  fun h => hrep2 (by rw [hc1eq]; exact h), by rw [hm2, hc1eq], by rw [htw2, hc1_tw]⟩
        obtain ⟨c2, hretrans, htx2, hrx2, htxst, hrxst, hest, hsst, hrtt_c2, hrtt_b2,
          hgen2, hends2, hnow2, hdisj⟩ := retrans_step
        obtain ⟨ackDue, hack⟩ := TcpLayerTier1.reached_ok c2.incarnation.timers.ack now
        obtain ⟨persistDue, hpersist⟩ := TcpLayerTier1.reached_ok c2.incarnation.timers.persist now
        obtain ⟨uns2, huns2⟩ := conn_unsent_ok bR bM eR eM (TcpEffect.tickAcked c2 ackDue)
        obtain ⟨t', ht'⟩ : ∃ t', conn.Timers.settle
            { c2.incarnation.timers with
              persist := TcpEffect.tickPersistTimer c2 persistDue uns2,
              ack := TcpEffect.tickAckTimer c2 ackDue } = ok t' :=
          ⟨_, TcpEffect.settle_eq _⟩
        obtain ⟨ht'eq, -⟩ := TcpEffect.settle_wake _ _ ht'
        have hrun : output.Conn.tick bR bM eR eM c now = ok (TcpEffect.tickTailRow c2 ackDue t') :=
          TcpEffect.tick_of_run bR bM eR eM
            (.timers htw_due hwake hidle hretrans (.mk hack hpersist huns2 ht'))
        have hack_owed : c2.incarnation.ack_owed = true →
            TcpEffect.tickAckOwed c2 ackDue = true := by
          unfold TcpEffect.tickAckOwed
          cases ackDue <;> simp
        refine ⟨TcpEffect.tickTailRow c2 ackDue t', hrun, htx2, hrx2, htxst, hrxst, hest, hsst,
          hrtt_c2, hrtt_b2, hgen2, hends2, hnow2, ?_⟩
        rcases hdisj with hcl2 | ⟨hst2, hiss2, huna2, hmax2, hwin2, hbuf2, hfin2, hrecv2, hrb2, hear2,
          hag2, hrst2, howes2, hack2, hdef2, hrep2, hm2, htw2⟩
        · exact Or.inl hcl2
        · exact Or.inr ⟨hst2, hiss2, huna2, hmax2, hwin2, hbuf2, hfin2, hrecv2, hrb2, hear2, hag2, hrst2,
            fun _ => howes2, fun h => hack_owed (hack2 h), hdef2, hrep2, hm2, by rw [ht'eq]; exact htw2⟩

#print axioms output_retransmit_timeout_guarded_spec
#print axioms output_tick_spec
end TcpLayerTopDataTick
