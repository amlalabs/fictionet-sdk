import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Congestion.Opened
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.RecvColdEmpty
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Lemmas.PathRetry.Keeps

/-! # TcpLayerTopRowsInvPlusHost: the records fields and RowRecords of an active open -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

section OpenCalls
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Extra `RowRecords` fields established by `user.Conn.open_active` (on top of
`open_active_full_spec` and `open_active_extra_spec`). -/
theorem open_active_records_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (ends : conn.Ends) (now : U64) {generation : U64}
    (_hcl : c.state = .Closed)
    (_href : user.Conn.open_active_refusal c ends = ok none)
    (h : user.Conn.open_active bR bM eR eM c ends now generation = ok (.Ok (), c')) :
    c'.congestion.recover = c'.send.iss ∧
    c'.retrans.first_handoff = .None ∧
    c'.retrans.probe_seen = false ∧ c'.retrans.probe_at = seq.FAR ∧
    c'.send_cold.path_mss = seq.FAR ∧
    c'.send_cold.ts_bytes = 0#u32 ∧
    c'.send_cold.ts_bytes_at = 0#u64 ∧
    c'.send_cold.prev_loss_end = 0#u64 ∧
    c'.recv.unacknowledged = 0#u8 ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.recv_cold.early_fin = seq.FAR ∧
    c'.congestion.recovery = .None ∧
    c'.send_cold.active_ts_offer = .Current ∧
    c'.send_cold.timer_resent_end = 0#u64 ∧
    c'.congestion.cwnd.val ≤ 1073725440 ∧ c'.congestion.ssthresh.val ≤ 1073725440 ∧
    c'.congestion.mss.val < c'.congestion.cwnd.val ∧ 0 < c'.congestion.mss.val ∧
    c'.send_cold.limited_credit = 0#u8 ∧
    c'.congestion.mss.val ≤ c'.congestion.ssthresh.val ∧
    c'.send_cold.first_syn_ack = .Gone ∧
    c'.flight = TcpEffect.flightCleared c.flight ∧
    c'.agreed.send_mss.val + TcpLayerTopRowPath.rowOptions c' ≤ TcpLayerTopRowPath.openingMss c' ∧
    c'.congestion.mss = c'.agreed.send_mss := by
  cases (TcpEffect.open_active_effect _ _ _ _ _ _ _ _ _).mp h with
  | @opened _ s1 _ _ _ _ _ rmss smss cg1 _ resetSettings _ _ _ _ hs1 hmss hcg1 refreshColdMask =>
    rw [TcpEffect.reset_settings_eq, TcpEffect.settingsReset] at resetSettings
    obtain rfl := ok_inj resetSettings
    have hs1_f : s1.retrans.first_handoff = .None ∧ s1.retrans.probe_seen = false ∧
        s1.retrans.probe_at = seq.FAR ∧
        s1.send_cold.path_mss = seq.FAR ∧ s1.send_cold.ts_bytes = 0#u32 ∧
        s1.send_cold.ts_bytes_at = 0#u64 ∧ s1.send_cold.prev_loss_end = 0#u64 ∧
        s1.recv.unacknowledged = 0#u8 ∧ s1.recv_cold.urgent_signaled = false ∧
        s1.recv_cold.early_fin = seq.FAR ∧ s1.send_cold.active_ts_offer = .Current ∧
        s1.send_cold.timer_resent_end = 0#u64 ∧ s1.send_cold.limited_credit = 0#u8 ∧
        s1.send_cold.first_syn_ack = .Gone ∧ s1.flight = TcpEffect.flightCleared c.flight ∧
        s1.agreed.stamps = .Off ∧ s1.ends.network = ends.network := by
      simp only [TcpEffect.start_sending_eq, TcpEffect.initializedSendRow] at hs1
      obtain ⟨start, urg, hseat, -, -⟩ := TcpLayerTopHandshakeConnSpecs.seat_iss_spec bR bM eR eM _ 0#u32
      rw [hseat, bind_ok] at hs1
      simp only [TcpEffect.runs_clear_eq, TcpEffect.ring_clear_eq, TcpEffect.flight_clear_eq, bind_ok,
    TcpEffect.capacity_lawful lw] at hs1
      obtain ⟨sh, hsh, -, -⟩ := TcpLayerTopHandshakeConnSpecs.shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
      rw [hsh, bind_ok] at hs1
      have hrt_ex : ∃ rt, fictionet_core.rtt.Tcp.new c.next_rtt_config = ok rt := by
        unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
      obtain ⟨rt, hrt⟩ := hrt_ex
      rw [hrt, bind_ok] at hs1
      obtain ⟨cg0, hcg0, -⟩ := TcpLayerTopHandshakeConnOps.congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
        (by simp [conn.DEFAULT_MSS_V4_eq])
      rw [hcg0, bind_ok] at hs1
      simp only [lift, bind_ok] at hs1
      rw [TcpLayerTopHandshakeConnOps.settle_idle_spec, bind_ok] at hs1
      rw [TcpEffect.start_idle_arm] at hs1
      obtain ⟨ka, ut, idle1, w, harm, -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM _
      rw [harm, bind_ok] at hs1
      obtain ⟨m1, hm1, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
      rw [hm1] at hs1
      obtain rfl := ok_inj hs1
      exact ⟨by simp [conn.RetransLimits.DEFAULT_eq], rfl, rfl,
        by simp [conn.SendCold.EMPTY_eq], by simp [conn.SendCold.EMPTY_eq],
        by simp [conn.SendCold.EMPTY_eq], by simp [conn.SendCold.EMPTY_eq],
        rfl, by simp [conn.RecvCold.EMPTY_eq], by simp [conn.RecvCold.EMPTY_eq], by simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq],
        by simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq],
        by simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq],
        by simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq], rfl,
        rfl, rfl⟩
    have hrec1 : cg1.recover = s1.incarnation.send.iss := by
      obtain ⟨iw, -, rfl⟩ := TcpEffect.Congestion.opened_state hcg1
      rfl
    have hcg1_rec : cg1.recovery = .None := by
      obtain ⟨iw, -, rfl⟩ := TcpEffect.Congestion.opened_state hcg1
      rfl
    -- `Congestion::new` with the default SMSS: the initial window and ssthresh at the
    -- largest window
    have hsm2 : smss.val ≤ 65535 ∧ 0 < smss.val := by
      cases hn : ends.network <;>
        simp only [TcpEffect.defaultMssPair, hn] at hmss <;>
        obtain ⟨-, rfl⟩ := Prod.mk.inj hmss
      · exact ⟨by rw [conn.DEFAULT_MSS_V4_val]; decide, by rw [conn.DEFAULT_MSS_V4_val]; decide⟩
      · exact ⟨by rw [conn.DEFAULT_MSS_V6_val]; decide, by rw [conn.DEFAULT_MSS_V6_val]; decide⟩
    have hsm : smss.val ≤ 65535 := hsm2.1
    obtain ⟨cgo, hcgo, hcgo_mss, -, hcgo_ss, -, -, -, -, hcgo_cw⟩ :=
      TcpLayerTopHandshakeConnOps.congestion_opened_spec smss s1.incarnation.send.iss .Partial hsm
    have hceq : cg1 = cgo := ok_inj (hcg1.symm.trans hcgo)
    have hiw := TcpLayerTopRowReads.initialWindow_le_four smss.val
    have hcwL : cg1.cwnd.val ≤ 1073725440 := by rw [hceq, hcgo_cw]; omega
    have hssL : cg1.ssthresh.val ≤ 1073725440 := by rw [hceq, hcgo_ss]; decide
    have hwide : cg1.mss.val < cg1.cwnd.val := by
      rw [hceq, hcgo_cw, hcgo_mss]
      exact TcpLayerTopRowReads.lt_initialWindow hsm2.2
    obtain ⟨m2, hm2, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
    rw [hm2] at refreshColdMask
    obtain rfl := ok_inj refreshColdMask
    obtain ⟨f1, f2, fpa, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := hs1_f
    have hmpos : 0 < cg1.mss.val := by rw [hceq, hcgo_mss]; exact hsm2.2
    have hmss_ss : cg1.mss.val ≤ cg1.ssthresh.val := by rw [hceq, hcgo_mss, hcgo_ss]; omega
    have hopen : smss.val ≤ (match ends.network with | .V4 _ _ => 536 | .V6 _ _ => 1220) := by
      cases hn : ends.network <;>
        simp only [TcpEffect.defaultMssPair, hn] at hmss <;>
        obtain ⟨-, rfl⟩ := Prod.mk.inj hmss
      · rw [conn.DEFAULT_MSS_V4_val]
      · rw [conn.DEFAULT_MSS_V6_val]
    refine ⟨hrec1, f1, f2, fpa, f3, f4, f5, f6, f7, f8, f9, hcg1_rec, f10, f11, hcwL, hssL, hwide, hmpos, f12,
      hmss_ss, f13, f14, ?_, ?_⟩
    · unfold TcpLayerTopRowPath.rowOptions TcpLayerTopRowPath.openingMss
      show smss.val + (match s1.agreed.stamps with | .On => 12 | .Off => 0) ≤
        (match s1.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220)
      rw [f15, f16]
      revert hopen
      cases ends.network <;> intro hopen <;> simp only at hopen ⊢ <;> omega
    · show cg1.mss = smss
      rw [hceq]
      exact hcgo_mss

/-- Every freshly active-opened `SynSent` row satisfies `RowRecords`
against any singleton `[inc]` with `inc.carried = []` and
`inc.own = [.entry (.user t (.openActive la b r))]` (for any `inc.agreed`). -/
theorem rowRecords_of_open_active {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c row' : conn.Conn Bf Rn} {ends : conn.Ends} {eff generation : U64} {ts_off : U32}
    {inc : Inc Msg} {t : Nat} {la : Option AddressesRoutes.Address} {b : Bool}
    {rem : Option (List Nat)}
    (hcl : c.state = .Closed)
    (hnext : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (href : user.Conn.open_active_refusal c ends = ok none)
    (hoa : user.Conn.open_active bR bM eR eM c ends eff generation = ok (.Ok (), row'))
    (hcar : inc.carried = [])
    (hown : inc.own = [.entry (.user t (.openActive la b rem))]) :
    let row_ts : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
    LastRecords lwE row_ts [inc] := by
  intro row_ts
  obtain ⟨r0, rowFacts, emptyEst⟩ := TcpLayerTopHandshakeConnOps.open_active_full_spec bR bM eR eM lwB c ends eff generation href
  rw [hoa] at rowFacts
  obtain ⟨heq0, hr'_st, _, _, hr'_op, hr'_now, _, _, _, _, _, _, _, hr'_iss, hr'_una, hr'_nxt, hr'_max, _, _, hr'_sfin,
    _, _, _, _, hr'_rnxt, hr'_redg, _, _, _, _, _, _, _, hr'_sl, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hr'_ch, hr'_ecn, _, _, _, _, _, _, _, _, _, hr'_ta, _, _⟩ := rowFacts
  obtain rfl := (Prod.mk.inj (ok_inj heq0)).2
  obtain ⟨_, _, _, _, _, _, hr'_rto_eq, _, _, _, _, _, _, _, hr'_stamps_off, _, _, _, hr'_ps, _, _,
    hr'_prb, hr'_pa, hr'_karn, _, hr'_ecn_off, _⟩ :=
    TcpLayerTopHandshakeOpen.open_active_extra_spec bR bM eR eM lwB c row' ends eff hcl hnext href hoa
  obtain ⟨hr'_rec, hr'_fh, hr'_pseen, hr'_pat, hr'_pmss, hr'_tsb, hr'_tsba, hr'_ple, hr'_unack, hr'_urg, hr'_efin, hr'_recovery, hr'_offer, hr'_tre, hr'_cwL, hr'_ssL, hr'_wide, hr'_mpos, hr'_lc, hr'_mss_ss,
    hr'_fsa, hr'_flight, hr'_open, hr'_cs⟩ :=
    open_active_records_fields bR bM eR eM lwB c row' ends eff hcl href hoa
  have hent : entries inc.log = [.user t (.openActive la b rem)] := by
    show entries (inc.carried ++ inc.own) = _; rw [hcar, hown]; rfl
  have hproto : inc.proto = [] := by
    change proj (entries inc.log) = []; rw [hent]; rfl
  have hrts_st : row_ts.state = .SynSent := hr'_st
  have hret' : row'.timers.retransmit = seq.FAR := by
    obtain ⟨row0, hfields, _⟩ :=
      TcpLayerTopHandshakeConnOps.open_active_full_spec bR bM eR eM lwB c ends eff generation href
    have hrun := hfields.1
    have hret0 : row0.timers.retransmit = seq.FAR := by tauto
    obtain ⟨_, h2⟩ := Prod.mk.inj (ok_inj (hrun.symm.trans hoa))
    rw [← h2]; exact hret0
  have hper' : row'.timers.persist = seq.FAR := by
    obtain ⟨row0, hfields, _⟩ :=
      TcpLayerTopHandshakeConnOps.open_active_full_spec bR bM eR eM lwB c ends eff generation href
    have hrun := hfields.1
    have hper0 : row0.timers.persist = seq.FAR := by tauto
    obtain ⟨_, h2⟩ := Prod.mk.inj (ok_inj (hrun.symm.trans hoa))
    rw [← h2]; exact hper0
  have hrec : TcpLayerTopRowRecovery.RowRecovery row_ts inc :=
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by
        change row'.send.max.val = row'.send.una.val; rw [hr'_una, hr'_max]))
    { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle
        (Nat.le_of_eq (by change row'.send.max.val = row'.send.una.val; rw [hr'_una, hr'_max]))
        (by change row'.retrans.first_handoff = _; exact hr'_fh)
        (by rw [hent]; rfl) (by rw [hent]; rfl)
      newreno_sync := fun _ hlt => by
        change row'.send.iss.val < row'.send.max.val at hlt
        rw [hr'_iss, hr'_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      limited_sync := fun _ hest => by rw [hproto] at hest; simp [established, peerSyn, rxs] at hest
      rto_sync := fun _ hlt => by
        change row'.send.iss.val < row'.send.max.val at hlt
        rw [hr'_iss, hr'_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      handoff_sync := fun _ _ =>
        ⟨(fun hdef => by change row'.retrans.first_handoff = .Deferred at hdef; rw [hr'_fh] at hdef; cases hdef),
         (fun _ => by rw [hent]; rfl)⟩
      syn_resent_timeout := fun _ hgt => by rw [hproto] at hgt; simp [ourSyns, txs] at hgt
      karn_unsampled := TcpLayerTopRowRecovery.karnUnsampled_of_no_sends (by
        rw [hent]; intro e he z m h; rw [List.mem_singleton] at he; subst he; cases h)
      rto_est_sync := fun _ => by
        rw [hent]
        have hrto_init : (rtoAfter tcpEndpointConfig.rto inc.agreed ([Entry.user (Message := Msg) t (.openActive la b rem)])).estimate = none := rfl
        rw [hrto_init]
        change RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate none
        simp [RttProofs.tcp, emptyEst, RttSpec.Precision.ContainsEstimate]
      last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_none (by
        unfold TcpLayerTopRowRecovery.lastTextSendAt; rw [hent]; rfl)
      deferred_origin := fun _ => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_clear hr'_fh
        (Or.inl hret')
        (fun pre hpre => by
          rw [hent] at hpre
          rcases TcpLayerTopRowRecovery.prefix_snoc_cases (tr := []) hpre with hp | rfl
          · rw [List.prefix_nil.mp hp]; rfl
          · rfl)
        (TcpLayerTopRowRecovery.IdleProbeFar.of_far hr'_ps)
      una_since_far := TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed hret'
      fast_gate := TcpLayerTopRowRecovery.FastGate.of_not_fast
        (fun _ hne => absurd (by
          change row'.send.next = row'.send.max; rw [hr'_nxt, hr'_max]) hne)
        (fun _ hs => absurd hrts_st hs)
        (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_zero (by
          change row'.send_cold.limited_credit = 0#u8; exact hr'_lc))
        (by change row'.congestion.recovery ≠ .Fast; rw [hr'_recovery]; nofun)
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by rw [hent]; rfl)
      spec_round := by
        intro _ _ _ fast
        change row'.congestion.recovery = .Fast at fast
        rw [hr'_recovery] at fast
        cases fast
      resent_sync := TcpLayerTopRowRecovery.ResentSync.of_fresh (Nat.le_of_eq (by
          change row'.send.max.val = row'.send.una.val; rw [hr'_una, hr'_max]))
        (by change row'.send_cold.timer_resent_end.val = 0; rw [hr'_tre]; rfl)
        (by rw [hent]; rfl)
        (by change row'.congestion.recovery ≠ .Timeout; rw [hr'_recovery]; exact fun h0 => nomatch h0)
      iw_count := TcpLayerTopRowIwCount.IwCount.of_not_est (by
        rw [hproto]; simp [established, peerSyn, rxs])
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_not_est (by
        rw [hproto]; simp [established, peerSyn, rxs]) }
  have hreads : TcpLayerTopRowReads.RowReads row_ts inc := by
    -- The opened row is in SYN-SENT: only the clauses SYN-SENT leaves to prove.
    refine TcpLayerTopRowReads.RowReads.of_states [.SynSent]
      (TcpLayerTopRowReads.state_mem_single hrts_st) ?_
    states_rest
    case first_syn_ack =>
      exact TcpLayerTopRowReads.firstSynAck_of_gone_unsent hr'_fsa
        (Or.inr (by change row'.send.max = row'.send.iss; rw [hr'_max, hr'_iss]))
    case fin_past_iss =>
      exact TcpLayerTopRowReads.finPastIss_of_not_sent (fun at' h => by
        change row'.send.fin = conn.Fin.Sent at' at h; rw [hr'_sfin] at h; cases h)
    case fast_recover_lt_ru =>
      exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast (by
        change row'.congestion.recovery ≠ .Fast; rw [hr'_recovery]; exact fun e => nomatch e)
    case fast_una_le =>
      exact TcpLayerTopRowReads.fastUnaLe_of_not_fast (by
        change row'.congestion.recovery ≠ .Fast; rw [hr'_recovery]; exact fun e => nomatch e)
    case cwnd_le_largest =>
      exact TcpLayerTopRowReads.cwndLeLargest_of_le hr'_cwL hr'_ssL
    case cwnd_floor =>
      -- OPEN starts ssthresh at the largest window and cwnd at the initial window
      intro _
      refine ⟨hr'_mss_ss, fun _ => Nat.le_of_lt hr'_wide, ?_⟩
      exact Or.inl hr'_pat
    case mss_pos =>
      exact fun _ => hr'_mpos
    case timer_resend_cursor =>
      exact TcpLayerTopRowReads.timeoutResendCursor_of_not_timeout (by
        change row'.congestion.recovery ≠ .Timeout; rw [hr'_recovery]; exact fun e => nomatch e)
    case syn_sent_timeout =>
      -- the opened row starts outside recovery
      exact TcpLayerTopRowReads.synSentTimeoutCwnd_of_not_timeout (by
        change row'.congestion.recovery ≠ .Timeout; rw [hr'_recovery]; exact fun e => nomatch e)
    case iss_guard =>
      exact TcpLayerTopRowReads.issGuard_of_wide
        (by change row'.ecn.timer_hold = false; rw [hr'_ecn]; simp [conn.EcnState.OFF_eq]) hr'_wide
    case ka_off_probes =>
      exact TcpLayerTopRowReads.kaOffProbes_of_zero hr'_prb
    case syn_timers_quiet =>
      exact TcpLayerTopRowReads.synTimersQuiet_of_vals hr'_ta hper' hr'_prb
    case ecn_off_quiet =>
      exact TcpLayerTopRowReads.ecnOffQuiet_of_clear (by change row'.ecn.ece_owed = false; rw [hr'_ecn]; simp [conn.EcnState.OFF_eq])
    case challenge_sync =>
      exact TcpLayerTopRowReads.challengeSync_of_zero
        (by change row'.challenge.window_ms.val ≤ row'.now.val; rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT_eq])
        (by change row'.challenge.count = 0#u32; rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT_eq])
    case syn_sent =>
      exact fun _ =>
        { ack_far := hr'_ta
          unacked_zero := hr'_unack
          urgent_clear := hr'_urg
          no_kept_fin := TcpLayerTopRowReads.noKeptFin_of_far hr'_efin
          no_owed := by rw [hproto]; rfl
          ts_bytes_small := by change row'.send_cold.ts_bytes.val < 2 ^ 31; rw [hr'_tsb]; decide
          ts_bytes_at_le := by change row'.send_cold.ts_bytes_at.val ≤ row'.now.val; rw [hr'_tsba]; exact Nat.zero_le _
          prev_loss_zero := hr'_ple
          ece_clear := by change row'.ecn.ece_owed = false; rw [hr'_ecn]; simp [conn.EcnState.OFF_eq]
          hold_clear := by change row'.ecn.timer_hold = false; rw [hr'_ecn]; simp [conn.EcnState.OFF_eq]
          early_far := hr'_efin
          bytes_zero := fun _ => by rw [hproto]; rfl
          stamps_off := hr'_stamps_off
          probe_far := hr'_ps
          our_syn := fun _ hfind => by rw [hproto] at hfind; cases hfind
          ecn_off := hr'_ecn_off
          active := hr'_op
          recover_iss := hr'_rec
          handoff_sent := fun hlt => by
            change row'.send.iss.val < row'.send.max.val at hlt
            rw [hr'_iss, hr'_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
          not_fast := by
            change row'.congestion.recovery ≠ .Fast
            rw [hr'_recovery]
            exact fun e => nomatch e
          unsent_ts_offer := fun _ => hr'_offer
          limited_credit_zero := hr'_lc
          rewound_timeout := fun hlt => by
            change row'.send.iss.val < row'.send.max.val at hlt
            rw [hr'_iss, hr'_max] at hlt; exact absurd hlt (Nat.lt_irrefl _) }
    case probe_sync =>
      exact fun _ =>
        ⟨by change row'.retrans.probe_seen = true ↔ _; rw [hr'_pseen, hproto]; simp [withPrefix, withPrefixAux],
         fun hpa => by change row'.probe_answered = .Yes at hpa; rw [hr'_pa] at hpa; cases hpa⟩
    case fin_ack_owed =>
      exact TcpLayerTopRowReads.finAckOwed_of_far hr'_ta
    case syn_unseen =>
      exact TcpLayerTopRowReads.synUnseen_of_probe_false
        (by change row'.retrans.probe_seen = false; exact hr'_pseen)
    case synack_head =>
      exact TcpLayerTopRowReads.synackHead_of_head (by
        unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
        rw [hproto]
        exact TcpLayerTopRowSynUnacked.head_nil _)
    case seat_reads =>
      exact TcpLayerTopRowReads.seatReads_of_zero (by
        change row'.ecn.reduced_until = 0#u64; rw [hr'_ecn]; simp [conn.EcnState.OFF_eq])
        (by change row'.retrans.first_handoff = .None; exact hr'_fh)
        (by change row'.ecn.timer_hold = false; rw [hr'_ecn]; simp [conn.EcnState.OFF_eq])
        (by rw [hent]; rfl) hr'_wide
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max
        (by change row'.send.una = row'.send.max; rw [hr'_una, hr'_max])
  have hpath : TcpLayerTopRowPath.RowPathCong row_ts inc :=
    TcpLayerTopRowPath.RowPathCong.fresh (csend := fun _ _ => hr'_cs) (csendTw := fun _ => hr'_cs) (opening := fun _ => hr'_open) hr'_pmss (fun _ => by rw [hproto])
  have hsack : TcpLayerTopRowSack.RowSackCong lwE row_ts inc :=
    TcpLayerTopRowSack.RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (by change row'.send.max.val = row'.send.una.val; rw [hr'_una, hr'_max]))) (by change row'.sacked.len.val = 0; rw [hr'_sl]; rfl)
      (fun _ => TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed _ _ (by
        change sackAgreed inc.proto = false
        rw [hproto]
        rfl))
  exact LastRecords.snoc (init := []) ⟨hrec, hreads, hpath, hsack⟩
    (fun _ waiting => by rw [hrts_st] at waiting; cases waiting)
    (TcpLayerPathRetry.RowRetry.snoc fun _ =>
      TcpLayerPathRetry.RowPathRetry.of_cleared
        (by change row'.send.una = row'.send.max; rw [hr'_una, hr'_max]) hr'_flight)

end OpenCalls

#print axioms open_active_records_fields

#print axioms rowRecords_of_open_active

end TcpLayerTopRowsInvPlusHost
