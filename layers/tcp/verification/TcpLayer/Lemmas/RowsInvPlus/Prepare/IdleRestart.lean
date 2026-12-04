import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Syn.Emit
import TcpLayer.Lemmas.RowsInvPlus.Syn.Rto
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Lemmas.Timers.ColdReset
import TcpLayer.Lemmas.Timers.Row.Deferred
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.IdleRestart
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Step.Timers.PrepareCompose
import TcpLayer.Lemmas.Timers.Finished
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.MinimalDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Inputs
import TcpLayer.Lemmas.Row.Sack.First
/-! # TcpLayerTopRowsInvPlusPrepare: RowRecords and the receipt after an idle restart -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowTickOfferAndPreparePlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **100% Unconditional** `RowRecords` preservation across `output.Conn.restart_after_idle`
(including when quiet `.congestion` entries are appended to `inc.log`): `restart_after_idle`
only modifies `congestion.cwnd` and `cc`, keeping `mss`, `recover`, `recovery`, and every
other field read by `RowRecords` intact. -/
theorem restart_after_idle_rowRecords {row restarted : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {now : U64} {es : List (Entry Msg)}
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hRest : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (true, restarted))
    (hr0 : RowRecords (runsLaw laws) row inc)
    (hag : inc'.agreed = inc.agreed)
    (hent : entries inc'.log = entries inc.log ++ es)
    (hquiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e ∧
      (∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n)) ∧
      e.event? = none ∧ (∀ t r, e ≠ .rtt t r) ∧ (∀ t, e ≠ .rttCleared t))
    (hnored : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → ∀ e ∈ es, TcpLayerTopRowReads.NoRedEntry e) :
    RowRecords (runsLaw laws) restarted inc' := by
  -- Extract exact field equalities from `restart_after_idle` (`idle_restart_spec` / `cubic_idle_restart_spec`).
  have hshape : ∃ c2 cc2,
      restarted = { row with incarnation.congestion := c2, incarnation.cc := cc2 } ∧
      c2.mss = row.incarnation.congestion.mss ∧
      c2.recovery = row.incarnation.congestion.recovery ∧
      c2.recover = row.incarnation.congestion.recover ∧
      c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val ∧
      c2.ssthresh = row.incarnation.congestion.ssthresh ∧
      (c2.cwnd.val = row.incarnation.congestion.cwnd.val ∨
        c2.cwnd.val = initialWindow row.incarnation.congestion.mss.val) ∧
      c2.repair = row.incarnation.congestion.repair := by
    unfold output.Conn.restart_after_idle at hRest
    obtain ⟨idle, hidle, _⟩ := TcpLayerTopTimersPlan.sub0_exists now row.incarnation.last_send
    obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
    rw [hidle, bind_ok, hrto, bind_ok] at hRest
    cases halg : row.settings.algorithm with
    | Reno =>
      rw [halg] at hRest; dsimp only at hRest
      obtain ⟨c2, hc2, hcw, hss', hmss', hrec, hrv, _, hrep, _⟩ :=
        TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle rto hmss
      simp only [hc2, bind_ok, uncurry_apply_pair] at hRest
      obtain ⟨_, hre⟩ := Prod.mk.inj (ok_inj hRest)
      refine ⟨c2, row.incarnation.cc, hre.symm, hmss', hrec, hrv, ?_, hss', ?_, hrep⟩
      · rw [hcw]
        split
        · exact Nat.min_le_right _ _
        · exact Nat.le_refl _
      · rw [hcw]
        split
        · rcases Nat.le_total (initialWindow row.incarnation.congestion.mss.val)
              row.incarnation.congestion.cwnd.val with hle | hle
          · exact Or.inr (Nat.min_eq_left hle)
          · exact Or.inl (Nat.min_eq_right hle)
        · exact Or.inl rfl
    | Cubic =>
      rw [halg] at hRest; dsimp only at hRest
      obtain ⟨c2, cb2, hc2, hcw, hss', hmss', hrec, hrv, _, hrep, _⟩ :=
        TcpLayerTopTimersEmitSent.cubic_idle_restart_spec
          row.incarnation.congestion row.incarnation.cc.cubic idle rto hmss
      simp only [hc2, bind_ok, uncurry_apply_pair] at hRest
      obtain ⟨_, hre⟩ := Prod.mk.inj (ok_inj hRest)
      refine ⟨c2, { cubic := cb2 }, hre.symm, hmss', hrec, hrv, ?_, hss', ?_, hrep⟩
      · rw [hcw]
        split
        · exact Nat.min_le_right _ _
        · exact Nat.le_refl _
      · rw [hcw]
        split
        · rcases Nat.le_total (initialWindow row.incarnation.congestion.mss.val)
              row.incarnation.congestion.cwnd.val with hle | hle
          · exact Or.inr (Nat.min_eq_left hle)
          · exact Or.inl (Nat.min_eq_right hle)
        · exact Or.inl rfl
  obtain ⟨c2, cc2, hrest_eq, hmss_eq, hrec_eq, hrv_eq, hcw_le, hss_eq, hcw_or, hrep_eq⟩ := hshape
  have hproto_eq : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hent]; unfold proj; rw [List.filterMap_append]
    have hnil : es.filterMap Entry.event? = [] := by
      rw [List.filterMap_eq_nil_iff]
      exact fun e he => (hquiet e he).2.2.1
    rw [hnil, List.append_nil]
  have hno_sent : ∀ e ∈ es, ∀ x m, e ≠ .sent x m := by
    intro e he x m heq
    have hev := (hquiet e he).2.2.1
    rw [heq] at hev; cases hev
  have hso_sub : ∀ idx, idx < (entries inc.log).length → ∀ s_tx,
      sentOnce inc'.agreed (entries inc'.log) idx s_tx →
      sentOnce inc.agreed (entries inc.log) idx s_tx := by
    intro idx hidx s_tx hso0 k hk hne z m hgk hss y0 ho1 hout
    exact hso0 k (by rw [hent, List.length_append]; omega) hne z m
      (by rw [hent, List.getElem?_append_left hk]; exact hgk)
      (by rw [hent, List.take_append_of_le_length (Nat.le_of_lt hk), hag]; exact hss)
      y0 ho1 (fun l hl1 hl2 => by
        have hl_le : l ≤ (entries inc.log).length := by omega
        rw [hent, List.take_append_of_le_length hl_le, hag]
        exact hout l hl1 hl2)
  obtain ⟨hrec0, hrd0, hpath0, hsack0⟩ := hr0
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine TcpLayerTopRowRecovery.RowRecovery.append_quiet
      (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_pre h (by rw [hrest_eq]; exact id)
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]; exact id) (by rw [hrest_eq]; exact id)
        (by rw [hrest_eq])
        (fun a b => by
          rw [hrest_eq]
          refine ⟨?_, ?_⟩
          · show c2.cwnd.val ≤ c2.mss.val
            rw [hmss_eq]; exact Nat.le_trans hcw_le a
          · show c2.recovery ≠ _
            rw [hrec_eq]; exact b)
        (TcpLayerTopRowIwCount.IwLogKept.rfl _) (by rw [hrest_eq]; exact id))
      hrec0
      (by rw [hrest_eq]; exact id) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
      (by rw [hrest_eq]) (by rw [hrest_eq]; exact hrv_eq) (by rw [hrest_eq]) (by rw [hrest_eq])
      (by rw [hrest_eq]) (by rw [hrest_eq]) hag hent (fun e he => (hquiet e he).1)
      (by rw [hrest_eq]; exact id) (by rw [hrest_eq]; exact hrec_eq)
      (fun old => TcpLayerTopRowRecovery.karnUnsampled_frame old (by rw [hrest_eq]; exact id)
        (by rw [hrest_eq]) (fun _ => by rw [hrest_eq]) (Nat.le_of_eq (by rw [hrest_eq]))
        (Nat.le_of_eq (by rw [hrest_eq])) hag hent hno_sent)
      (fun hr hf => by
        rw [hrest_eq] at hf
        have hrto_es : ∀ (tr0 es0 : List (Entry Msg)),
            (∀ e ∈ es0, TcpLayerTopRowRecovery.Quiet e ∧ e.event? = none ∧
              (∀ t r, e ≠ .rtt t r) ∧ (∀ t, e ≠ .rttCleared t)) →
            rtoAfter tcpEndpointConfig.rto inc.agreed (tr0 ++ es0) =
              rtoAfter tcpEndpointConfig.rto inc.agreed tr0 := by
          intro tr0 es0 hq0
          induction es0 generalizing tr0 with
          | nil => simp
          | cons e0 rest ih =>
            obtain ⟨hq_e, hev_e, hn1, hn2⟩ := hq0 e0 List.mem_cons_self
            rw [show tr0 ++ e0 :: rest = (tr0 ++ [e0]) ++ rest by simp,
              ih (tr0 ++ [e0]) (fun x hx => hq0 x (List.mem_cons_of_mem e0 hx)),
              TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral
                tcpEndpointConfig.rto inc.agreed tr0 e0 hev_e hn1 hn2 hq_e.2.1]
        rw [hrest_eq, hag, hent, hrto_es (entries inc.log) es
          (fun e he => ⟨(hquiet e he).1, (hquiet e he).2.2.1, (hquiet e he).2.2.2.1, (hquiet e he).2.2.2.2⟩)]
        exact hr hf)
      (fun hls hf t0 ht0 => by
        rw [hrest_eq] at hf
        unfold TcpLayerTopRowRecovery.lastTextSendAt at ht0
        change ((txs inc'.proto).filter _).getLast?.map _ = some t0 at ht0
        rw [hproto_eq] at ht0
        rw [hrest_eq]
        exact hls hf t0 ht0)
      (fun old => old.append_quiet (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) hag hent
        (fun e he => (hquiet e he).1))
      (fun old => old.of_same (by rw [hrest_eq]; exact id) (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun fc => TcpLayerTopRowRecovery.flightCover_of_same fc (by rw [hrest_eq]; exact id)
        (by rw [hrest_eq]) (by rw [hrest_eq]) hag ⟨es, hent⟩)
      (by rw [hrest_eq])
      (fun o => TcpLayerTopRowRecovery.FastGate.append_quiet o (by rw [hrest_eq]; exact id)
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]; exact hrec_eq)
        (by rw [hrest_eq]; exact hrv_eq) (by rw [hrest_eq]; exact hrep_eq) (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hrest_eq]) hag hent (fun e he => (hquiet e he).1)
        (fun h => by rw [hrest_eq]; exact h))
      (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
      (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [hrest_eq]; simp)
      (by rw [hrest_eq]; exact hrep_eq)
  · refine TcpLayerTopRowReads.RowReads.frame hrd0 ([.congestion, .cubic] ++ TcpLayerTopRowReads.unreadParts)
      (by parts_by [hrest_eq, TcpLayerUser.connSynTimestampOffer])
      []
      (by xparts_by [hrest_eq])
      (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
      (fun o ho => by
        rcases List.mem_cons.mp ho with rfl | ho
        · exact TcpLayerTopRowReads.RObs.challenge_of_append hag _ hent
        · exact TcpLayerTopRowReads.RObs.kept_of_proto hag hproto_eq o ho)
      TcpLayerTopRowReads.allStates
      (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case timer_resend_cursor =>
      exact TcpLayerTopRowReads.timeoutResendCursor_of_kept hrd0.timer_resend_cursor
        (by rw [hrest_eq]; exact id) (by rw [hrest_eq]; exact hrec_eq) (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
    case iss_guard =>
      exact TcpLayerTopRowReads.issGuard_of_restart hrd0.iss_guard hrd0.mss_pos (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]; exact hmss_eq)
        (by rw [hrest_eq]; exact hcw_or)
    case syn_sent =>
      have hold_ss := hrd0.syn_sent
      intro hss
      rw [hrest_eq] at hss
      have sf0 := hold_ss hss
      exact
        { ack_far := by rw [hrest_eq]; exact sf0.ack_far
          unacked_zero := by rw [hrest_eq]; exact sf0.unacked_zero
          urgent_clear := by rw [hrest_eq]; exact sf0.urgent_clear
          no_kept_fin := by rw [hrest_eq]; exact sf0.no_kept_fin
          no_owed := by rw [hag, hproto_eq]; exact sf0.no_owed
          ts_bytes_small := by rw [hrest_eq]; exact sf0.ts_bytes_small
          ts_bytes_at_le := by rw [hrest_eq]; exact sf0.ts_bytes_at_le
          prev_loss_zero := by rw [hrest_eq]; exact sf0.prev_loss_zero
          ece_clear := by rw [hrest_eq]; exact sf0.ece_clear
          hold_clear := by rw [hrest_eq]; exact sf0.hold_clear
          early_far := by rw [hrest_eq]; exact sf0.early_far
          bytes_zero := fun t => by rw [hproto_eq]; exact sf0.bytes_zero t
          stamps_off := by rw [hrest_eq]; exact sf0.stamps_off
          probe_far := by rw [hrest_eq]; exact sf0.probe_far
          our_syn := TcpLayerTopRowReads.ourSynIss_of_same sf0.our_syn
            (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hproto_eq])
          ecn_off := by rw [hrest_eq]; exact sf0.ecn_off
          active := by rw [hrest_eq]; exact sf0.active
          recover_iss := by rw [hrest_eq]; exact hrv_eq.trans sf0.recover_iss
          handoff_sent := by rw [hrest_eq]; exact sf0.handoff_sent
          not_fast := by
            rw [hrest_eq]
            exact (show c2.recovery ≠ .Fast by rw [hrec_eq]; exact sf0.not_fast)
          unsent_ts_offer := by rw [hrest_eq]; exact sf0.unsent_ts_offer
          limited_credit_zero := by rw [hrest_eq]; exact sf0.limited_credit_zero
          rewound_timeout := by
            rw [hrest_eq]
            intro a b
            exact (show c2.recovery = .Timeout by rw [hrec_eq]; exact sf0.rewound_timeout a b) }
    case seat_reads =>
      have hold := hrd0.seat_reads
      intro st hm due
      have st0 : row.state = .SynSent ∨ row.state = .SynReceived := by
        rw [hrest_eq] at st; exact st
      have hp : 0 < row.congestion.mss.val :=
        hrd0.mss_pos (by rcases st0 with e | e <;> rw [e] <;> trivial)
      exact TcpLayerTopRowReads.seatReads_of_append hold (by rw [hrest_eq])
          (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
          (by rw [hrest_eq]) (fun h5 => by
            rw [hrest_eq]; change c2.mss.val < c2.cwnd.val; rw [hmss_eq]
            rcases hcw_or with h | h
            · rw [h]; exact h5
            · rw [h]; exact TcpLayerTopRowReads.lt_initialWindow hp) (by rw [hrest_eq]) hag es hent hnored st hm due
    case syn_recv_fresh =>
      have hold := hrd0.syn_recv_fresh
      intro st
      -- RFC 5681 section 4.1: the restart window is at most the window before it
      have st0 : row.state = .SynReceived := by rw [hrest_eq] at st; exact st
      have h0 := hold st0
      have hm : restarted.congestion.mss = row.congestion.mss := by rw [hrest_eq]; exact hmss_eq
      have hc : restarted.congestion.cwnd.val ≤ row.congestion.cwnd.val := by
        rw [hrest_eq]; exact hcw_le
      have hagr : restarted.agreed = row.agreed := by rw [hrest_eq]
      have hrc : restarted.congestion.recovery = row.congestion.recovery := by
        rw [hrest_eq]; exact hrec_eq
      have hsc : restarted.send_cold = row.send_cold := by rw [hrest_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hm, hagr]; exact h0.mss_eq
      · rw [hrc]; exact h0.not_fast
      · rw [hsc]; exact h0.prev_loss_zero
      · rw [hm]; exact Nat.le_trans hc h0.iw_cap
      · rw [hrest_eq]; exact h0.early_far
      · intro hm' hd
        have hrv : restarted.congestion.recover = row.congestion.recover := by
          rw [hrest_eq]; exact hrv_eq
        have hsd : restarted.send = row.send := by rw [hrest_eq]
        have hid : restarted.isn = row.isn := by rw [hrest_eq]
        rw [hsd] at hm'
        rw [hid] at hd
        rw [hrv, hsd]
        exact h0.recover_unsent hm' hd
    case syn_recv_lost =>
      have hold := hrd0.syn_recv_lost
      intro st
      have st0 : row.state = .SynReceived := by rw [hrest_eq] at st; exact st
      have h0 := hold st0
      have hm : restarted.congestion.mss = row.congestion.mss := by rw [hrest_eq]; exact hmss_eq
      have hc : restarted.congestion.cwnd.val ≤ row.congestion.cwnd.val := by
        rw [hrest_eq]; exact hcw_le
      have hss : restarted.send = row.send := by rw [hrest_eq]
      rw [hproto_eq]
      refine ⟨fun ha => by rw [hss]; exact h0.1 ha, fun hl => ?_⟩
      rw [hss] at hl
      rw [hm]
      exact Nat.le_trans hc (h0.2 hl)
    case fw1_syn_cong =>
      have hold := hrd0.fw1_syn_cong
      intro st hu
      -- RFC 5681 section 4.1: the restart window is at most the window before it
      have st0 : row.state = .FinWait1 ∨ row.state = .Closing := by rw [hrest_eq] at st; exact st
      have hss : restarted.send = row.send := by rw [hrest_eq]
      have hu0 : row.send.una = row.send.iss := by rw [← hss]; exact hu
      obtain ⟨h0, hl0⟩ := hold st0 hu0
      have hm : restarted.congestion.mss = row.congestion.mss := by rw [hrest_eq]; exact hmss_eq
      have hc : restarted.congestion.cwnd.val ≤ row.congestion.cwnd.val := by
        rw [hrest_eq]; exact hcw_le
      have hagr : restarted.agreed = row.agreed := by rw [hrest_eq]
      have hrc : restarted.congestion.recovery = row.congestion.recovery := by
        rw [hrest_eq]; exact hrec_eq
      have hsc : restarted.send_cold = row.send_cold := by rw [hrest_eq]
      rw [hproto_eq]
      refine ⟨⟨by rw [hm, hagr]; exact h0.mss_eq, by rw [hrc]; exact h0.not_fast,
        by rw [hsc]; exact h0.prev_loss_zero, by rw [hm]; exact Nat.le_trans hc h0.iw_cap⟩,
        fun hl => ?_⟩
      rw [hss] at hl
      rw [hm]
      exact Nat.le_trans hc (hl0 hl)
    case fast_una_le =>
      have o := hrd0.fast_una_le
      rw [hrest_eq]; exact TcpLayerTopRowReads.fastUnaLe_of_kept o rfl hrec_eq hrv_eq rfl
    case fast_recover_lt_ru =>
      have o := hrd0.fast_recover_lt_ru
      rw [hrest_eq]; exact TcpLayerTopRowReads.fastRecoverLtRu_of_kept o rfl rfl hrec_eq hrv_eq rfl
    case cwnd_le_largest =>
      have o := hrd0.cwnd_le_largest
      rw [hrest_eq]; exact TcpLayerTopRowReads.cwndLeLargest_of_lower o rfl hcw_le hss_eq
    case cwnd_floor =>
      -- the restart keeps SMSS, ssthresh, the recovery phase, SND.UNA and the probe, and leaves
      -- cwnd as it was or at the initial window, at least one SMSS
      have o := hrd0.cwnd_floor
      rw [hrest_eq]
      intro four
      obtain ⟨ss0, cw0, ord0⟩ := o four
      refine ⟨?_, fun hp => ?_, ord0⟩
      · show c2.mss.val ≤ c2.ssthresh.val
        rw [hmss_eq, hss_eq]; exact ss0
      · show c2.mss.val ≤ c2.cwnd.val
        have hp' : row.congestion.recovery ≠ .Fast ∨ row.retrans.probe_at = row.send.una := by
          rcases hp with hp | hp
          · left; intro h; apply hp; show c2.recovery = .Fast; rw [hrec_eq]; exact h
          · exact Or.inr hp
        have c0 := cw0 hp'
        rw [hmss_eq]
        rcases hcw_or with e | e
        · rw [e]; exact c0
        · rw [e]; exact TcpLayerTopRowReads.le_initialWindow _
    case mss_pos =>
      -- the restart keeps SMSS
      intro four
      have four0 : HasFourTuple row.state := by rw [hrest_eq] at four; exact four
      rw [hrest_eq]
      change 0 < c2.mss.val
      rw [hmss_eq]
      exact hrd0.mss_pos four0
    case syn_sent_timeout =>
      -- RFC 5681 section 4.1: the restart keeps SMSS and the recovery and does not raise cwnd
      intro st hr hu
      have st0 : row.state = .SynSent := by rw [hrest_eq] at st; exact st
      have hr0 : row.congestion.recovery = .Timeout := by
        rw [hrest_eq] at hr
        change c2.recovery = _ at hr
        rw [hrec_eq] at hr
        exact hr
      have hu0 : row.send.una = row.send.iss := by rw [hrest_eq] at hu; exact hu
      have h0 := hrd0.syn_sent_timeout st0 hr0 hu0
      rw [hrest_eq]
      change c2.cwnd.val ≤ c2.mss.val
      rw [hmss_eq]
      exact Nat.le_trans hcw_le h0
  · have hv : TcpLayerTopRowPath.rowIpVersion restarted = TcpLayerTopRowPath.rowIpVersion row := by
      unfold TcpLayerTopRowPath.rowIpVersion; rw [hrest_eq]
    have ho : TcpLayerTopRowPath.rowOptions restarted = TcpLayerTopRowPath.rowOptions row := by
      unfold TcpLayerTopRowPath.rowOptions; rw [hrest_eq]
    exact
      { path_sync := fun hf hntw rb k => by
          rw [hrest_eq] at hf hntw
          rw [hv, hproto_eq, show restarted.send_cold.path_mss = row.send_cold.path_mss by rw [hrest_eq]]
          exact hpath0.path_sync hf hntw rb k
        mss_path := fun hf hntw hfar => by
          rw [hrest_eq] at hf hntw hfar
          rw [ho, show restarted.congestion.mss = row.congestion.mss by rw [hrest_eq]; exact hmss_eq,
            show restarted.send_cold.path_mss = row.send_cold.path_mss by rw [hrest_eq]]
          exact hpath0.mss_path hf hntw hfar
        path_floor := fun hf hntw => by
          rw [hrest_eq] at hf hntw ⊢
          exact hpath0.path_floor hf hntw }
  · exact TcpLayerTopRowSack.RowSackCong.of_quiet hsack0
      (by rw [hrest_eq]; exact id) hag hent (fun e he => (hquiet e he).1)
      (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]; exact hrec_eq)
      (by rw [hrest_eq]) (by rw [hrest_eq]; exact hmss_eq)

/-- `RowsInvPlus` upgrade of `TcpLayerTopTimersOfferRow.IdleRestartReceipt`. -/
def IdleRestartReceiptPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {plan : output.Plan} (now : U64),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i row →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back) →
    s.clock = effNow s now →
    row.owes = true → row.reset = .None →
    user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false →
    output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) →
    plan.text > 0#u64 →
    output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) →
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes key
    ∃ esIdle cs',
      TcpTopRel mem laws config key s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' ∧
      RowsInvPlus mem laws config key s' cs' (l ++ esIdle) ∧
      NotBeforeInv mem laws s' cs' (l ++ esIdle) ∧
      DueInv mem laws s' cs' (l ++ esIdle) ∧
      r.At (effNow s now).val esIdle ∧
      OnTime r l esIdle (effNow s now).val (effNow s now).val

theorem restart_after_idle_total_local
    (row : conn.Conn Bf Rn) (now : U64)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ (reduced : Bool) (row2 : conn.Conn Bf Rn),
      output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (reduced, row2) ∧
      (reduced = false → ∃ cc, row2 = { row with incarnation.cc := cc } ∧
        (cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic)) ∧
      (reduced = true →
        row2.incarnation.congestion.cwnd.val = initialWindow row2.incarnation.congestion.mss.val ∧
        row2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
        row2.owes = row.owes ∧ row2.reset = row.reset) ∧
      (row.incarnation.congestion.cwnd.val ≤ initialWindow row.incarnation.congestion.mss.val →
        reduced = false) := by
  unfold output.Conn.restart_after_idle
  obtain ⟨idle, hidle, _⟩ := TcpLayerTopTimersPlan.sub0_exists now row.incarnation.last_send
  obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  rw [hidle, bind_ok, hrto, bind_ok]
  cases halg : row.settings.algorithm with
  | Reno =>
    obtain ⟨c2, hc2, hcwnd, hss, hmss', hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle rto hmss
    dsimp only
    rw [hc2]
    simp only [bind_ok, uncurry_apply_pair]
    refine ⟨decide (c2.cwnd < row.incarnation.congestion.cwnd),
      { row with incarnation.congestion := c2, incarnation.cc := row.incarnation.cc }, rfl, ?_, ?_, ?_⟩
    · intro hfalse
      have hnotlt : ¬ c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_false_iff_not] using hfalse
      have hle : c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.min_le_right _ _; exact Nat.le_refl _]
      have hcwndEq : c2.cwnd = row.incarnation.congestion.cwnd := UScalar.eq_of_val_eq (by omega)
      have hcEq : c2 = row.incarnation.congestion := by
        cases c2; cases hc0 : row.incarnation.congestion
        simp only [hc0] at hcwndEq hss hmss' hrec hrv hda hrp hre
        subst hcwndEq hss hmss' hrec hrv hda hrp hre; rfl
      exact ⟨row.incarnation.cc, by rw [hcEq], fun _ => rfl⟩
    · intro htrue
      have hlt : c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using htrue
      have hiw : c2.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
        rw [hcwnd] at hlt ⊢
        split at hlt
        · rename_i hgt; rw [ite_eq_left hgt]; omega
        · omega
      exact ⟨by simpa [hmss'] using hiw, hmss', rfl, rfl⟩
    · intro hleIw
      have hge : row.incarnation.congestion.cwnd.val ≤ c2.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.le_min.mpr ⟨hleIw, Nat.le_refl _⟩; exact Nat.le_refl _]
      exact decide_eq_false (by change ¬ (c2.cwnd.val < row.incarnation.congestion.cwnd.val); omega)
  | Cubic =>
    obtain ⟨c2, cb2, hc2, hcwnd, hss, hmss', hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.cubic_idle_restart_spec
        row.incarnation.congestion row.incarnation.cc.cubic idle rto hmss
    dsimp only
    rw [hc2]
    simp only [bind_ok, uncurry_apply_pair]
    refine ⟨decide (c2.cwnd < row.incarnation.congestion.cwnd),
      { row with incarnation.congestion := c2, incarnation.cc := { cubic := cb2 } }, rfl, ?_, ?_, ?_⟩
    · intro hfalse
      have hnotlt : ¬ c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_false_iff_not] using hfalse
      have hle : c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.min_le_right _ _; exact Nat.le_refl _]
      have hcwndEq : c2.cwnd = row.incarnation.congestion.cwnd := UScalar.eq_of_val_eq (by omega)
      have hcEq : c2 = row.incarnation.congestion := by
        cases c2; cases hc0 : row.incarnation.congestion
        simp only [hc0] at hcwndEq hss hmss' hrec hrv hda hrp hre
        subst hcwndEq hss hmss' hrec hrv hda hrp hre; rfl
      refine ⟨{ cubic := cb2 }, by rw [hcEq], ?_⟩
      intro active
      change cb2.epoch_active = true at active
      obtain ⟨_, stopped, kept⟩ := TcpLayerCubic.cubic_idle_restart_rfc _ _ _ _ _ _ hc2
      by_cases gap : idle.val > rto.val
      · rw [(stopped gap).1] at active
        cases active
      · exact (kept (Nat.le_of_not_gt gap)).2
    · intro htrue
      have hlt : c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using htrue
      have hiw : c2.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
        rw [hcwnd] at hlt ⊢
        split at hlt
        · rename_i hgt; rw [ite_eq_left hgt]; omega
        · omega
      exact ⟨by simpa [hmss'] using hiw, hmss', rfl, rfl⟩
    · intro hleIw
      have hge : row.incarnation.congestion.cwnd.val ≤ c2.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.le_min.mpr ⟨hleIw, Nat.le_refl _⟩; exact Nat.le_refl _]
      exact decide_eq_false (by change ¬ (c2.cwnd.val < row.incarnation.congestion.cwnd.val); omega)

end RowTickOfferAndPreparePlus

#print axioms restart_after_idle_rowRecords

end TcpLayerTopRowsInvPlusPrepare
