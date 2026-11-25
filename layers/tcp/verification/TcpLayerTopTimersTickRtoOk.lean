import TcpLayerTopFrameReads
import TcpLayerTopTimersTickRtoCond
import TcpLayerTopTimersTickReadsEntries

/-! # Phase 4 (`TcpLayerTopTimersTickRtoOk`): the connection log with an RTO backoff

The record's last connection log `inc` grows by `rtoEntries inc r c' now` (an RTO
backoff of the row `r`, `TcpLayerTopTimersTickRtoCond`). This module shows the grown log
is correct for its pair and owes nothing:

* `flightSize_of_row`: the RFC's FlightSize is SND.MAX - SND.UNA of the row;
* `rto_cong_cond`: the congestion entry after the expiry meets the congestion rules
  (RFC 5681 §3.1 equation 4, RFC 9438 §4.6), given `ResentByTimerSync`;
* `rto_cwnd_valid`: the CWR reduction after the expiry keeps the protocol log valid;
* `rto_backoff_ok`: `Inc.Ok` and `NoPendingEndpointObligations` of the grown log, from
  `TcpLayerTopTimersRtoRfc.rto_backoff_burst_rfc`.

The resend premise relates the outstanding position in the connection log
to the end of the row's recorded timer retransmissions.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickReads (extendMany extendMany_log)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoOk

/-- The log and row agree whether the earliest outstanding position has
already been resent by a retransmission timer. -/
def ResentByTimerSync {Bf Rn : Type} (r : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  established inc.agreed inc.proto = true →
    resentByTimer inc.agreed (entries inc.log) =
      decide (r.send.una < r.send_cold.timer_resent_end)

/-- A backoff retains the earlier resend evidence when it keeps SND.UNA and
the emitted frontier. The expiry itself records no transmission. -/
theorem resentByTimerSync_backoff {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (synced : ResentByTimerSync row inc)
    (una : row'.send.una = row.send.una)
    (frontier : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    ResentByTimerSync row' (TcpLayerTopFrame.Inc.appendOwn inc
      ((TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  intro establishedAfter
  have establishedBefore : established inc.agreed inc.proto = true := by
    change established inc.agreed
      (proj (entries (TcpLayerTopFrame.Inc.appendOwn inc _).log)) = true at establishedAfter
    change established inc.agreed (proj (entries inc.log)) = true
    simpa only [TcpLayerTopFrame.appendOwn_entries,
      TcpLayerTopTimersTickRtoRmiLog.entries_map_entry, TcpLayerTopTimersTickRtoRmiQuiet.proj_backoff,
      TcpLayerTopTimersTickRtoRmiQuiet.established_cw] using establishedAfter
  change resentByTimer inc.agreed (entries (TcpLayerTopFrame.Inc.appendOwn inc _).log) = _
  rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry,
    TcpLayerTopTimersTickRtoRmiLog.resentByTimer_backoff, una, frontier]
  exact synced establishedBefore

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}

/-- FlightSize (RFC 5681 §2) of the protocol log is SND.MAX - SND.UNA of the row. -/
theorem flightSize_of_row (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826) :
    flightSize inc.agreed inc.proto = r.send.max.val - r.send.una.val := by
  obtain ⟨h1, h2, h3, _⟩ := hrm.snd_sync hft (by omega)
  unfold flightSize
  dsimp only
  rw [h1, h2, h3]
  simp only [Option.isSome_some, ↓reduceIte, UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.reducePow]
  omega

/-- **The congestion entry of an RTO backoff** meets the congestion rules: cwnd is one
SMSS, ssthresh is held on a repeated timeout and is the loss threshold otherwise. -/
theorem rto_cong_cond {net : Network} {now : U64} (c' : congestion.Congestion)
    (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hest : established inc.agreed inc.proto = true)
    (hcw : c'.cwnd = r.congestion.mss) (hmss : c'.mss = r.congestion.mss)
    (hss : c'.ssthresh.val = (if r.send.una < r.send_cold.timer_resent_end then r.congestion.ssthresh.val
      else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
        r.congestion.mss.val))
    (hresent : ResentByTimerSync r inc) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log ++ [.timerExpired now.val])
      now.val (.congestion ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩) := by
  obtain ⟨⟨pc, hpc, _, hpcs, _⟩, _, hmssle, _⟩ := hrm.cong_sync hft hest
  have hcn : congestionNow (entries inc.log ++ [.timerExpired now.val]) =
      congestionNow (entries inc.log) :=
    TcpLayerTopTimersTickRtoRmiLog.congestionNow_backoff (entries inc.log) now.val none false
      false false
  have hproj : proj (entries inc.log ++ [Entry.timerExpired now.val]) = inc.proto :=
    TcpLayerTopTimersTickRfc.proj_snoc_timerExpired _ _
  have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm hft hiss (by omega) hdiff
  simp only [hlt, ↓reduceIte] at heo
  refine ⟨?_, ?_, ?_⟩
  · rw [hcn, hpc]
    apply timeout_step_ok
    · change earliestOutstanding inc.agreed inc.proto ≠ none
      rw [heo]; simp
    · show c'.cwnd.val ≤ c'.mss.val
      rw [hcw, hmss]
    · change (if resentByTimer inc.agreed (entries inc.log) = true then c'.ssthresh.val = pc.ssthresh
        else c'.ssthresh.val ≤ lossThresholdFor (cubicOn (entries inc.log))
          (flightSize inc.agreed inc.proto) c'.mss.val)
      rw [hresent hest, flightSize_of_row hrm hft hiss hlt hdiff, hmss]
      by_cases resent : r.send.una < r.send_cold.timer_resent_end <;>
        simp [resent] at hss ⊢ <;> omega
  · show c'.mss.val ≤ sendMssNow net.version inc.agreed (proj (entries inc.log ++ [.timerExpired now.val]))
    rw [hproj]
    have hps : (peerSyn inc.proto).isSome = true := by
      unfold established at hest
      simp only [Bool.and_eq_true] at hest
      exact hest.1
    unfold sendMssNow
    rw [hps, hmss]
    simp only [↓reduceIte]
    omega
  · intro pc0 _
    show c'.cwnd.val ≤ pc0.cwnd + c'.mss.val
    rw [hcw, hmss]
    omega

/-- **The CWR reduction after the expiry** keeps the protocol log valid. -/
theorem rto_cwnd_valid {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hntw : r.state ≠ .TimeWait)
    (hvu : ValidTraceUntimed cfgOf secret net 0 inc.agreed inc.proto)
    (ht : ∀ ev ∈ inc.proto, ev.time ≤ now.val) :
    ValidTraceUntimed cfgOf secret net 0 inc.agreed
      (proj (entries inc.log) ++ [.cwndReduced now.val]) := by
  obtain ⟨htw, _, hla, hfa⟩ := hrm.state_sync hft
  refine TcpLayerTopTimersAuxRfc.validTraceUntimed_snoc_cwndReduced cfgOf secret net 0 inc.agreed
    inc.proto now.val hvu ht hrm.not_ended hrm.not_awaiting_rst hrm.not_pending_abort ?_ ?_
  · rintro ⟨h1, h2⟩
    rw [hla] at h1
    rw [hfa] at h2
    cases hs : r.state <;> simp [hs] at h1 h2
  · rintro ⟨h1, _⟩
    rw [htw] at h1
    cases hs : r.state <;> simp [hs] at h1
    exact hntw hs

/-- **The connection log with an RTO backoff** is correct for its pair and owes
nothing. -/
theorem rto_backoff_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {now : U64} (c' : congestion.Congestion)
    (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hntw : r.state ≠ .TimeWait)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (huna_le : r.retrans.una_since.val ≤ now.val)
    (hprobe_le : r.retrans.probe_since = seq.FAR ∨ r.retrans.probe_since.val ≤ now.val)
    (hr1 : r.retrans.r1_ms = 3000#u64) (hr2s : r.retrans.r2_syn_ms = 180000#u64)
    (hr2_gt : r.retrans.r2_ms = seq.FAR ∨ 3000 < r.retrans.r2_ms.val)
    (hret : r.timers.retransmit.val ≤ now.val)
    (hut : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hsyn_no_pa : SynNoProbeAnswered r inc)
    (hresent : ResentByTimerSync r inc)
    (hnr2 : ¬ RtoR2Hit r now)
    (hcw : c'.cwnd = r.congestion.mss) (hmss : c'.mss = r.congestion.mss)
    (hss : c'.ssthresh.val = (if r.send.una < r.send_cold.timer_resent_end then r.congestion.ssthresh.val
      else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
        r.congestion.mss.val))
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (ht : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val) :
    (extendMany inc ((rtoEntries inc r c' now).map Ev.entry)).Ok cfgOf secret 0 tcpEndpointConfig ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ rtoEntries inc r c' now) inc.start.isReopened := by
  obtain ⟨net, hnet, hown, htr⟩ := hok
  have htt := TcpLayerTopTimersTickEcnRfc.entries_time_le ht
  obtain ⟨h1, h2, _⟩ := TcpLayerTopTimersRtoRfc.rto_backoff_burst_rfc cfgOf secret net 0
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened now.val (rtoCong inc r c')
    (!rtoZwp r && ectEver inc.proto) (rtoR1Hit r now) (rtoR1Report r now) htr hrm.no_pending_obl
    htt
    (fun _ => rto_cwnd_valid hrm hft hntw htr.2.2.2.2.1
      (TcpLayerTopTimersTickShared.proto_time_le_of_ev_time_le ht))
    (rto_te_cond hrm hft hntw hiss hlt hdiff huna_le hprobe_le hr1 hr2s hr2_gt hret hut
      hnr2)
    (fun c hc => by
      unfold rtoCong at hc
      split at hc
      · rename_i hcond
        cases hc
        have hest : established inc.agreed inc.proto = true := by
          simp only [Bool.and_eq_true] at hcond
          exact hcond.2
        exact rto_cong_cond c' hrm hft hiss hlt hdiff hest hcw hmss hss hresent
      · cases hc)
    (fun hrep => by
      have hhit : rtoR1Hit r now = true := by
        unfold rtoR1Report at hrep
        simp only [Bool.and_eq_true] at hrep
        exact hrep.1.1
      exact rto_r1_cond hrm hft hntw hiss hlt hdiff huna_le hprobe_le hr1 hr2s hr2_gt
        hsyn_no_pa hhit)
  refine ⟨⟨net, hnet, ?_, ?_⟩, h2⟩
  · intro e he
    change e ∈ inc.own ++ (rtoEntries inc r c' now).map Ev.entry at he
    rcases List.mem_append.1 he with he | he
    · exact hown e he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff hx with rfl | hk
      · trivial
      · rcases hk with ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
  · change EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries (extendMany inc ((rtoEntries inc r c' now).map Ev.entry)).log) inc.start.isReopened
    rw [extendMany_log, TcpLayerTopTimersTickRtoRmiLog.entries_append_map]
    exact h1

end

#print axioms flightSize_of_row
#print axioms rto_cong_cond
#print axioms rto_cwnd_valid
#print axioms rto_backoff_ok
#print axioms resentByTimerSync_backoff

end TcpLayerTopTimersTickRtoOk
