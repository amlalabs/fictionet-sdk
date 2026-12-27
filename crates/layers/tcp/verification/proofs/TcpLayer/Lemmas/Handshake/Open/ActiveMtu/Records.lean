import FictionetLayerTcp
import TcpLayer.Lemmas.Row.Recovery.Base.HoldAgreed
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.StartIdle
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
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Facts
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.SendMssLe
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.CongestionMss

/-! # `RowRecords` of a row the active OPEN took at a device MTU

`rowRecords_of_open_active_mtu`: every row freshly opened actively in
SYN-SENT at device MTU `mtu` (positive device MSS) satisfies `RowRecords`
against a singleton log holding the OPEN call. It reads the row through
`open_active_mtu_full_spec`, `open_active_mtu_extra_spec` and
`open_active_mtu_records_fields`. It is the only such lemma: the standalone
OPEN is the instance `mtu = 0`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

/-- Every freshly active-opened `SynSent` row satisfies `RowRecords`
against any singleton `[inc]` with `inc.carried = []` and
`inc.own = [.entry (.user t (.openActive la b r))]` (for any `inc.agreed`). -/
theorem rowRecords_of_open_active_mtu {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c row' : conn.Conn Bf Rn} {ends : conn.Ends} {eff generation : U64} {ts_off : U32}
    {inc : Inc Msg} {t : Nat} {la : Option AddressesRoutes.Address} {b : Bool}
    {rem : Option (List Nat)} {mtu : U32}
    (hpos : 0 < (TcpEffect.deviceMss ends.network mtu).val)
    (hcl : c.state = .Closed)
    (hnext : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (href : user.Conn.open_active_refusal c ends = ok none)
    (hoa : user.Conn.open_active_with_mtu bR bM eR eM c ends eff generation mtu = ok (.Ok (), row'))
    (hcar : inc.carried = [])
    (hown : inc.own = [.entry (.user t (.openActive la b rem))])
    (hmtu : mtu = deviceMtu := by rfl) :
    let row_ts : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
    LastRecords deviceMtu lwE row_ts [inc] ∧ TcpLayerSynExpiry.Row row_ts inc := by
  intro row_ts
  obtain ⟨r0, rowFacts, emptyEst⟩ :=
    TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec bR bM eR eM lwB c ends eff generation mtu hpos href
  rw [hoa] at rowFacts
  obtain ⟨heq0, hr'_st, _, hr'_ends, hr'_op, hr'_now, _, _, _, _, _, _, _, hr'_iss, hr'_una, hr'_nxt, hr'_max, _, _, hr'_sfin,
    _, _, _, _, hr'_rnxt, hr'_redg, _, _, _, _, _, _, _, hr'_sl, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hr'_ch, hr'_ecn, _, _, _, _, _, _, _, _, _, hr'_ta, _, _⟩ := rowFacts
  obtain rfl := (Prod.mk.inj (ok_inj heq0)).2
  obtain ⟨_, _, _, _, _, _, hr'_rto_eq, _, _, _, _, _, _, _, hr'_stamps_off, _, _, _, hr'_ps, _, _,
    hr'_prb, hr'_pa, hr'_karn, _, hr'_ecn_off, _⟩ :=
    TcpLayerTopHandshakeOpenMtu.open_active_mtu_extra_spec bR bM eR eM lwB c row' ends eff hpos hcl hnext href hoa
  obtain ⟨hr'_rec, hr'_fh, hr'_pseen, hr'_pat, hr'_pmss, hr'_tsb, hr'_tsba, hr'_ple, hr'_unack, hr'_urg, hr'_efin, hr'_recovery, hr'_offer, hr'_tre, hr'_cwL, hr'_ssL, hr'_wide, hr'_mpos, hr'_lc, hr'_mss_ss,
    hr'_fsa, hr'_flight⟩ :=
    TcpLayerTopHandshakeOpenMtu.open_active_mtu_records_fields bR bM eR eM lwB c row' ends eff hpos hcl href hoa
  have hent : entries inc.log = [.user t (.openActive la b rem)] := by
    show entries (inc.carried ++ inc.own) = _; rw [hcar, hown]; rfl
  have hproto : inc.proto = [] := by
    change proj (entries inc.log) = []; rw [hent]; rfl
  have hrts_st : row_ts.state = .SynSent := hr'_st
  have hret' : row'.timers.retransmit = seq.FAR := by
    obtain ⟨row0, hfields, _⟩ :=
      TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec bR bM eR eM lwB c ends eff generation mtu hpos href
    have hrun := hfields.1
    have hret0 : row0.timers.retransmit = seq.FAR := by tauto
    obtain ⟨_, h2⟩ := Prod.mk.inj (ok_inj (hrun.symm.trans hoa))
    rw [← h2]; exact hret0
  have hper' : row'.timers.persist = seq.FAR := by
    obtain ⟨row0, hfields, _⟩ :=
      TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec bR bM eR eM lwB c ends eff generation mtu hpos href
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
      timer_start := .of_idle (Nat.le_of_eq (by
          change row'.send.max.val = row'.send.una.val; rw [hr'_una, hr'_max]))
        (by change row'.retrans.first_handoff = _; exact hr'_fh)
      hold_start := .of_free (fun _ => .of_noProc (by change TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto; rw [hproto]; exact fun _ member => nomatch member))
        (by change row'.ecn.timer_hold = false; rw [hr'_ecn]; simp [conn.EcnState.OFF_eq])
        fun put => nomatch hr'_fh.symm.trans put
      una_since_far := TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed hret'
      fast_gate := TcpLayerTopRowRecovery.FastGate.of_not_fast
        (fun _ hne => absurd (by
          change row'.send.next = row'.send.max; rw [hr'_nxt, hr'_max]) hne)
        (fun _ hs => absurd hrts_st hs)
        (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_zero (by
          change row'.send_cold.limited_credit = 0#u8; exact hr'_lc))
        (by change row'.congestion.recovery ≠ .Fast; rw [hr'_recovery]; nofun)
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_noDups (by rw [hent]; exact ⟨rfl, rfl⟩)
      spec_round := by
        intro _ _ _ fast
        change row'.congestion.recovery = .Fast at fast
        rw [hr'_recovery] at fast
        cases fast
      resent_sync := TcpLayerTopRowRecovery.ResentSync.of_fresh (Nat.le_of_eq (by
          change row'.send.max.val = row'.send.una.val; rw [hr'_una, hr'_max]))
        (by change row'.send_cold.timer_resent = assemble.Run.EMPTY; rw [hr'_tre])
        (by rw [hent]; rfl)
        (by change row'.congestion.recovery ≠ .Timeout; rw [hr'_recovery]; exact fun h0 => nomatch h0)
      iw_count := TcpLayerTopRowIwCount.IwCount.of_not_est (by
        rw [hproto]; simp [established, peerSyn, rxs])
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_not_est (by
        rw [hproto]; simp [established, peerSyn, rxs]) }
  have hreads : TcpLayerTopRowReads.RowReads deviceMtu row_ts inc := by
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
          ts_bytes_zero := by change row'.send_cold.ts_bytes.val = 0; rw [hr'_tsb]; decide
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
  have hpath : TcpLayerTopRowPath.RowPathCong deviceMtu row_ts inc :=
    TcpLayerTopRowPath.RowPathCong.fresh
      (csend := fun _ _ => by
        have e := TcpLayerTopHandshakeOpenMtu.open_active_mtu_congestion_mss hoa
        exact e)
      (csendTw := fun _ => by
        have e := TcpLayerTopHandshakeOpenMtu.open_active_mtu_congestion_mss hoa
        exact e)
      (opening := fun _ => by
        -- `open_active_with_mtu`: the send MSS is at most the device MSS, the opening MMS_S
        -- less the TCP header, and SYN-SENT carries no Timestamps option
        have le := TcpLayerTopHandshakeOpenMtu.open_active_mtu_send_mss_le hoa
        have mss := TcpLayerTopRowPath.deviceMss_val_mms row_ts mtu
        have net : row_ts.ends.network = ends.network := by
          change row'.ends.network = _; rw [hr'_ends]
        rw [net] at mss
        unfold TcpLayerTopRowPath.openingMss TcpLayerTopRowPath.rowOptions
        rw [← hmtu, show row_ts.agreed.stamps = .Off from hr'_stamps_off]
        show row'.agreed.send_mss.val + 0 ≤ _
        omega)
      hr'_pmss (fun _ => by rw [hproto])
  have hsack : TcpLayerTopRowSack.RowSackCong lwE row_ts inc :=
    TcpLayerTopRowSack.RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (by change row'.send.max.val = row'.send.una.val; rw [hr'_una, hr'_max]))) (by change row'.sacked.len.val = 0; rw [hr'_sl]; rfl)
      (fun _ => TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed _ _ (by
        change sackAgreed inc.proto = false
        rw [hproto]
        rfl))
      (fun _ => by
        have hsd : row'.send_cold.sack_dups = 0#u8 := by
          cases TcpEffect.open_active_with_mtu_to_run bR bM eR eM hoa with
          | @opened _ _ _ _ _ _ _ _ _ _ _ _ _ _ startSending _ refreshColdMask =>
            obtain ⟨_, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM _
            obtain rfl := ok_inj (refreshColdMask.symm.trans hmask)
            rw [TcpEffect.start_sending_eq] at startSending
            iterate 10 (obtain ⟨_, _, startSending⟩ := bind_ok_inv startSending)
            simp only [lift, bind_ok] at startSending
            obtain ⟨settled, hset, startSending⟩ := bind_ok_inv startSending
            obtain ⟨idled, hid, startSending⟩ := bind_ok_inv startSending
            obtain ⟨_, hmk⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM idled
            obtain rfl := ok_inj (startSending.symm.trans hmk)
            rw [TcpEffect.start_idle_eq] at hid
            obtain rfl := (ok_inj hid).symm
            rw [TcpLayerSettleIdle.settle_idle_eq] at hset
            obtain rfl := (ok_inj hset).symm
            change conn.SendCold.EMPTY.sack_dups = 0#u8
            rw [conn.SendCold.EMPTY_eq]
        exact hsd)
      (fun _ apart => absurd (by change row'.send.una = row'.send.max; rw [hr'_una, hr'_max]) apart)
  have expiry : TcpLayerSynExpiry.Row row_ts inc :=
    TcpLayerSynExpiry.Row.start (by rw [hent]; simp) hret'
  refine ⟨?_, expiry⟩
  exact LastRecords.snoc (init := []) ⟨hrec, hreads, hpath, hsack⟩
    (fun _ waiting => by rw [hrts_st] at waiting; cases waiting)
    (expiry := expiry) (TcpLayerPathRetry.RowRetry.snoc fun _ =>
      TcpLayerPathRetry.RowPathRetry.of_cleared
        (by change row'.send.una = row'.send.max; rw [hr'_una, hr'_max]) hr'_flight)

#print axioms rowRecords_of_open_active_mtu

end TcpLayerTopRowsInvPlusHost
