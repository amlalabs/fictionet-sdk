import TcpLayerTopStreamClosed
import TcpLayerTopHandshakeSynSentDropRow
import TcpLayerTopHandshakeConnRstStep
import TcpLayerTopHandshakeSynRecvRstObsEnd

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: the row still matches its log after a bad ACK

RFC 9293 §3.10.7.3, SYN-SENT, first check: "If the ACK bit is set, If SEG.ACK =<
ISS or SEG.ACK > SND.NXT, send a reset (unless the RST bit is set, if so drop
the segment and return) <SEQ=SEG.ACK><CTL=RST> and discard the segment." The
Rust (`arrive.Conn.arrive_syn_sent`) leaves the row as it was except
`owes := true` (`TcpLayerTopHandshakeConnRstSlots.rowMatchesInc_owes` carries the match over that); the host
queues the reset. The log gains `CallsEv.connRstOwe`: `.received x m` with
`.replyRst`, then `.sent tx more` for the reset `tx = replyRstTx ...`.

`rowMatchesInc_snoc_synSent_connRst`: `RowMatchesInc` holds for the
row against the extended incarnation (`rstInc`), given
`NoPendingEndpointObligations` of the extended log (`connRst_hostReads` gives
it). It is the `hmatch'` premise of
`TcpLayerTopHandshakeConnRstStep.connRst_step_rel` for a SYN-SENT row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakePreEstRxTrace
open TcpLayerTopHandshakeSynSentDropSpec
open TcpLayerTopHandshakeSynSentDropRow (peerSyn_none_of_synSent tsState_none_of_peerSyn_none)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_replyRst quietRst_rstTx)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeConnRstStep (rstInc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentConnRstRow

open TcpLayerTopHandshakeUserTrace (getElem?_snoc_lt take_snoc_le prefixes_snoc)

/-! ## A received segment that is not processed -/

section
variable {M : Type} {x : Rx} (hne : x.d.action ≠ .process)
include hne

theorem stalledSince_snoc_np (a : Agreed) (tr : List (Entry M)) (m : RecvMore) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.received x m]) y = stalledSince a tr y := by
  unfold stalledSince
  simp only [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, proj_snoc_rx,
    sndState_snoc_np hne, hout, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    beq_process_false hne, Bool.and_false, Bool.false_and, Bool.or_false]

theorem probeTransmissions_snoc_np (a : Agreed) (tr : List (Entry M)) (m : RecvMore) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.received x m]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  simp only [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, proj_snoc_rx,
    sndState_snoc_np hne, hout, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    beq_process_false hne, Bool.and_false, Bool.false_and, Bool.or_false]

/-- A stall of `y` that runs to the end of the log runs on over a segment that
is not processed. -/
theorem sameStall_snoc_np (a : Agreed) (tr : List (Entry M)) (m : RecvMore) (y : UInt32) (k : Nat)
    (hst : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [Entry.received x m]) y k (tr ++ [Entry.received x m]).length := by
  obtain ⟨hk, h2, h3⟩ := hst
  have hlen : (tr ++ [Entry.received x m]).length = tr.length + 1 := by simp
  have hfull : sndState a (proj ((tr ++ [Entry.received x m]).take (tr.length + 1))) =
      sndState a (proj (tr.take tr.length)) := by
    rw [List.take_of_length_le (by simp), proj_snoc_rx, sndState_snoc_np hne, List.take_length]
  refine ⟨by rw [hlen]; omega, ?_, ?_⟩
  · intro l hkl hl
    rw [hlen] at hl ⊢
    rw [hfull]
    by_cases hle : l ≤ tr.length
    · rw [take_snoc_le _ _ hle]; exact h2 l hkl hle
    · have hl' : l = tr.length + 1 := by omega
      subst hl'
      rw [hfull]
      exact ⟨(h2 tr.length (Nat.le_of_lt hk) le_rfl).1, rfl⟩
  · intro l r m' hkl hl hget hack hproc
    rw [hlen] at hl
    by_cases hlt : l < tr.length
    · rw [getElem?_snoc_lt hlt] at hget
      rw [take_snoc_le _ _ (Nat.le_of_lt hlt), take_snoc_le _ _ (show l + 1 ≤ tr.length by omega)]
      exact h3 l r m' hkl hlt hget hack hproc
    · have hl' : l = tr.length := by omega
      subst hl'
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq, Entry.received.injEq] at hget
      obtain ⟨rfl, -⟩ := hget
      exact absurd hproc hne

end

/-! ## A sent reset -/

/-- A sent segment leaves the peer's FIN as it was. -/
theorem peerFinSeq_snoc_sent (a : Agreed) (p : List Event) (tx : Tx) :
    peerFinSeq a (p ++ [.sent tx]) = peerFinSeq a p := by
  unfold peerFinSeq
  rw [TcpLayerTopTimersSendRfc.receiveState_snoc_sent]
  cases receiveState a p <;> rfl

theorem state_flags_snoc_quiet (a : Agreed) (p : List Event) (tx : Tx) (hq : QuietRst tx) :
    timeWait a (p ++ [.sent tx]) = timeWait a p ∧
    closing a (p ++ [.sent tx]) = closing a p ∧
    lastAck a (p ++ [.sent tx]) = lastAck a p ∧
    ourFinAcked a (p ++ [.sent tx]) = ourFinAcked a p := by
  have h1 := TcpLayerTopHandshakeSynRecvRstObs.activeClose_snoc_quiet a p tx hq
  have h2 := TcpLayerTopHandshakeSynRecvRstObs.ourFinAcked_snoc_quiet a p tx hq
  have h3 := peerFinSeq_snoc_sent a p tx
  have h4 := TcpLayerTopHandshakeSynRecvRstObs.ourFinSeq_snoc_quiet p tx hq
  refine ⟨?_, ?_, ?_, h2⟩
  · unfold timeWait; rw [h1, h2, h3]
  · unfold closing; rw [h1, h2, h3]
  · unfold lastAck; rw [h1, h3, h4]

/-- A sent reset is no stream send, so no other send is affected by it. -/
theorem sentOnce_snoc_quiet {M : Type} (a : Agreed) (tr : List (Entry M)) (tx : Tx) (m : SendMore)
    (hq : QuietRst tx) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.sent tx m]) i s ↔ sentOnce a tr i s := by
  unfold sentOnce
  constructor
  · intro h j hj hne z n hzj hss y hocc hout
    exact h j (by simp; omega) hne z n (by rwa [getElem?_snoc_lt hj])
      (by rwa [take_snoc_le _ _ (Nat.le_of_lt hj)]) y hocc
      (fun l hl1 hl2 => by
        rw [take_snoc_le _ _ (by omega)]; exact hout l hl1 hl2)
  · intro h j hj hne z n hzj hss y hocc hout
    have hjlt : j < tr.length := by
      rcases Nat.lt_or_ge j tr.length with h0 | h0
      · exact h0
      · exfalso
        have hjeq : j = tr.length := by simp at hj; omega
        subst hjeq
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hzj
        obtain ⟨hz, -⟩ := hzj
        rw [← hz, TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet a tx hq] at hss
        cases hss
    rw [getElem?_snoc_lt hjlt] at hzj
    rw [take_snoc_le _ _ (Nat.le_of_lt hjlt)] at hss
    exact h j hjlt hne z n hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_snoc_le _ _ (by omega)] at this)

/-! ## The row after the bad ACK and its reset -/

/-- The SYN-SENT row against its log after an arrival answered by the reset
`rstTx` (either form). -/
theorem rowMatchesInc_snoc_synSent_connRst_rstTx {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm t : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {net : Network} {stamp : Option UInt32} {hold : UInt32 → Bool}
    {more : SendMore}
    (hss : row.state = .SynSent)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hact : x.d.action = .replyRst)
    (hce : x.d.ceHonored = false)
    (hout : row.send.una.val < row.send.max.val →
      outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (rstInc inc x m (rstTx net x.seg t stamp hold) more).log) inc.start.isReopened) :
    RowMatchesInc lwB lwE
      (l ++ [.connRstOwe t nm inc.pair x m (rstTx net x.seg t stamp hold) more]) nm
      row
      (rstInc inc x m (rstTx net x.seg t stamp hold) more) := by
  set tx := rstTx net x.seg t stamp hold with htx_def
  have hq : QuietRst tx := quietRst_rstTx net x.seg t stamp hold
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hss hm
  have hest : established inc.agreed inc.proto = false := by
    unfold established; simp [hps]
  have hnc : crossingSynAck inc.proto x = false := crossingSynAck_false_of_peerSyn_none hps x
  have hinc2 : rstInc inc x m tx more = ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg) := rfl
  rw [hinc2] at hno' ⊢
  have hent : entries ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log = ((entries inc.log) ++ [Entry.received x m]) ++ [.sent tx more] := by
    show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)])) =
      (entries (inc.carried ++ inc.own) ++ [Entry.received x m]) ++ [.sent tx more]
    rw [← List.append_assoc, ← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry,
      TcpLayerTopDataRfc.entries_snoc_entry]
  have hlog : ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log = (inc.log ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] := by
    show inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)]) =
      ((inc.carried ++ inc.own) ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)]
    simp only [List.append_assoc]
  have hproto : ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
    show proj (entries ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log) = _
    rw [hent, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, proj_snoc_rx]
    rfl
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hnot : ∀ {P : Prop}, row.state ≠ .SynSent → P := fun h => absurd hss h
  have hafter : owedReplies inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
        owedReplies inc.agreed inc.proto ∧
      ended ((inc.proto ++ [.received x]) ++ [.sent tx]) = false ∧
      awaitingRstClose ((inc.proto ++ [.received x]) ++ [.sent tx]) = false ∧
      pendingAbort inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) = false ∧
      sndState inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
        sndState inc.agreed (inc.proto ++ [.received x]) :=
    TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx net inc.agreed inc.proto x t stamp
      hold (owedReplies inc.agreed inc.proto) rfl hm.no_owed_rst hact hm.not_ended
  -- The protocol-log observers after both events.
  have hsnd : sndState inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      sndState inc.agreed inc.proto := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet _ _ _ hq, sndState_snoc_np hne]
  have hfl1 := state_flags_snoc_np hne inc.agreed inc.proto
  have hfl2 := state_flags_snoc_quiet inc.agreed (inc.proto ++ [.received x]) tx hq
  have hpsyn : peerSyn ((inc.proto ++ [.received x]) ++ [.sent tx]) = peerSyn inc.proto := by
    rw [TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h),
      TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inr (by rw [hact]; intro he; cases he))]
  have hosyn : ourSyns ((inc.proto ++ [.received x]) ++ [.sent tx]) = ourSyns inc.proto := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hq, ourSyns_snoc_rx]
  have hphase : phase inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      phase inc.agreed inc.proto := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.phase_snoc_quiet _ _ _ hq, phase_snoc_np hne]
  have hbs : ∀ t0, bytesSent ((inc.proto ++ [.received x]) ++ [.sent tx]) t0 = bytesSent inc.proto t0 :=
    fun t0 => by
      rw [TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet _ _ hq, bytesSent_snoc_rx]
  have hprocf : (rxs ((inc.proto ++ [.received x]) ++ [.sent tx])).filter
        (fun r => r.d.action == .process) =
      (rxs inc.proto).filter (fun r => r.d.action == .process) := by
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, rxs_snoc_rx, List.filter_append]
    simp [beq_process_false hne]
  have hts_none : tsState inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) = none :=
    tsState_none_of_peerSyn_none inc.agreed _
      (by rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, peerSyn_snoc_np hne]; exact hps)
  have hest2 : established inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) = false := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet _ _ _ hq, established_snoc_np hne]
    exact hest
  -- The endpoint-log observers after both events.
  have hnar1 : awaitingRstClose (proj ((entries inc.log) ++ [Entry.received x m])) = false := by
    rw [proj_snoc_rx]
    exact TcpLayerTopHandshakeSynRecvRstRx.awaitingRstClose_snoc_replyRst_rx _ _ hact
  have hset1 := TcpLayerTopHandshakeSynRecvRstRx.settings_observers_snoc_replyRst tcpEndpointConfig
    (entries inc.log) x m hact
  have hset2 := TcpLayerTopHandshakeSynRecvRstObsEnd.settings_observers_snoc_quiet
    ((entries inc.log) ++ [Entry.received x m]) tx more hq tcpEndpointConfig hnar1
  have hstr2 := TcpLayerTopHandshakeSynRecvRstObsEnd.stream_calls_snoc_quiet inc.agreed
    ((entries inc.log) ++ [Entry.received x m]) tx more hq
  have hcong2 := TcpLayerTopHandshakeSynRecvRstObsEnd.cong_observers_snoc_quiet inc.agreed
    ((entries inc.log) ++ [Entry.received x m]) tx more hq
  have hecn1 := ecn_snoc_np hne hnc inc.agreed
  have hecn2 := TcpLayerTopHandshakeSynRecvRstObs.ecn_observers_snoc_quiet inc.agreed
    (inc.proto ++ [.received x]) tx hq
  have hsnd1 : sndState inc.agreed (proj ((entries inc.log) ++ [Entry.received x m])) = sndState inc.agreed inc.proto := by
    rw [proj_snoc_rx, sndState_snoc_np hne]; rfl
  have hrto2 := TcpLayerTopHandshakeSynRecvRstObsEnd.retrans_rto_snoc_quiet inc.agreed
    ((entries inc.log) ++ [Entry.received x m]) tx more hq tcpEndpointConfig.rto
  have hlen2 : (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more]).length = (entries inc.log).length + 2 := by simp
  -- Positions of the endpoint log past `(entries inc.log)` hold the arrival and the reset.
  have hget_old : ∀ {i : Nat}, i < (entries inc.log).length →
      (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more])[i]? = (entries inc.log)[i]? := fun hi => by
    rw [getElem?_snoc_lt (by simp; omega), getElem?_snoc_lt hi]
  have htake_old : ∀ {i : Nat}, i ≤ (entries inc.log).length →
      (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more]).take i = (entries inc.log).take i := fun hi => by
    rw [take_snoc_le _ _ (by simp; omega), take_snoc_le _ _ hi]
  have hget_rx : (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more])[(entries inc.log).length]? =
      some (.received x m) := by
    rw [getElem?_snoc_lt (by simp)]; simp
  have hget_tx : (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more])[(entries inc.log).length + 1]? =
      some (.sent tx more) := by
    simp
  refine
    { in_names := by
        rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
        exact List.mem_append_left _ hm.in_names
      not_ended := by rw [hproto]; exact hafter.2.1
      not_awaiting_rst := by rw [hproto]; exact hafter.2.2.1
      not_pending_abort := by rw [hproto]; exact hafter.2.2.2.1
      no_abort_call := by
        rw [hent, hset2.2.2.2.2.2.2.2.2.2.2.2, hset1.2.2.2.2.2.2.2.2.2.2.2]; exact hm.no_abort_call
      no_owed_rst := fun o h => by
        apply hm.no_owed_rst o
        rw [hproto, hafter.1] at h
        exact h
      no_pending_obl := hno'
      sent_le_now := fun t0 ht => by
        show bytesSent ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).proto t0 = bytesSent ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).proto row.now.val
        rw [hproto, hbs, hbs]; exact hm.sent_le_now t0 ht
      pair_eq := fun h => hm.pair_eq h
      phase_eq := by rw [hproto, hphase]; exact hm.phase_eq
      listening_eq := by
        rw [hent, hset2.2.2.2.2.2.2.2.2.2.1, hset1.2.2.2.2.2.2.2.2.2.1]; exact hm.listening_eq
      listen_sync := fun h => absurd (show row.state = .Listen from h) (by rw [hss]; intro h0; cases h0)
      syn_sent_syns := fun h s hs => hm.syn_sent_syns h s (by rw [hproto, hosyn] at hs; exact hs)
      syn_recv_passive := fun h => absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      syn_recv_reopened := fun h => absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      syn_recv_not_resumed := fun h => absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      syn_recv_crossing_offer := fun h _ => absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      syn_recv_listen_carried := fun h =>
        absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      agreed_scaling_sync := fun _ h => hnot h
      agreed_sack_sync := fun _ h => hnot h
      repair_sack_sync := hm.repair_sack_sync
      live_sync := fun h => by
        obtain ⟨h1, h2⟩ := hm.live_sync h
        refine ⟨?_, fun hs => ?_⟩
        · rw [hent, TcpLayerTopHandshakeSynRecvRstObsEnd.connectionLive_snoc_quiet inc.agreed
            ((entries inc.log) ++ [Entry.received x m]) tx more hq _ hnar1,
            TcpLayerTopHandshakeSynRecvRstRx.connectionLive_snoc_replyRst _ _ _ x m hact]
          exact h1
        · rw [hlog, TcpLayerTopHandshakeSynRecvRstObsEnd.listens_snoc_sent, listens_snoc_rx]
          exact h2 hs
      state_sync := fun h => by
        rw [hproto, hfl2.1, hfl2.2.1, hfl2.2.2.1, hfl2.2.2.2, hfl1.1, hfl1.2.1, hfl1.2.2.1, hfl1.2.2.2]
        exact hm.state_sync h
      fin_called_iff := fun h => by
        rw [hent, hset2.2.2.2.2.2.2.2.2.2.2.1, hset1.2.2.2.2.2.2.2.2.2.2.1]; exact hm.fin_called_iff h
      fin_in_closing := fun h => hm.fin_in_closing h
      fin_sent_iff := fun h => by
        rw [hproto, TcpLayerTopHandshakeSynRecvRstObs.ourFinSeq_snoc_quiet _ _ hq, ourFinSeq_snoc_rx]
        exact hm.fin_sent_iff h
      ack_timer_unacked := fun _ h => hnot h
      syn_probe_unanswered := hm.syn_probe_unanswered
      tw_una_max := hm.tw_una_max
      tw_probe_clear := hm.tw_probe_clear
      crossing_offers := fun _ _ hcr => by
        rw [hproto, TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hq,
          crossingSyns_snoc_np hne] at hcr
        have some := peerSyn_isSome_of_crossingSyns hcr
        rw [hps] at some
        cases some
      early_above_next := hm.early_above_next
      kept_fin_backed := hm.kept_fin_backed
      rx_urgent_floor := fun _ h => hnot h
      tw_retransmit_clear := hm.tw_retransmit_clear
      settings_reads := by
        obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings inc.agreed inc.agreed
          inc.start.isReopened inc.start.isReopened (entries inc.log) [.received x m, .sent tx more]
          (by simp [Entry.setting])
        rw [hent]
        rw [show (entries inc.log ++ [Entry.received x m]) ++ [Entry.sent tx more] =
          entries inc.log ++ [.received x m, .sent tx more] from List.append_assoc _ _ _]
        change row.settings.offer_timestamps = tsOfferSetting inc.agreed
            (entries inc.log ++ [.received x m, .sent tx more]) inc.start.isReopened ∧
          row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig
            (entries inc.log ++ [.received x m, .sent tx more]) ∧
          row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig
            (entries inc.log ++ [.received x m, .sent tx more])
        rw [e1, e2, e3]
        exact hm.settings_reads
      snd_sync := fun h hiss => by rw [hproto, hsnd, hpsyn]; exact hm.snd_sync h hiss
      unsent_syn_no_syns := fun h hmax => by rw [hproto, hosyn, hpsyn]; exact hm.unsent_syn_no_syns h hmax
      rcv_sync := fun _ h => hnot h
      rx_ack_window_sync := fun h => by
        rw [hproto, TcpLayerTopTimersSendRfc.rxs_snoc_sent, rxs_process_filter_snoc_np hne]
        exact hm.rx_ack_window_sync h
      rx_urgent_sync := fun _ h => hnot h
      agreed_sync := fun _ h => hnot h
      our_syns_ws := fun hcr => by
        rw [hproto, TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hq,
          crossingSyns_snoc_np hne] at hcr
        rw [hproto, hosyn]; exact hm.our_syns_ws hcr
      ts_sync := fun h hon => by
        obtain ⟨-, t2, t3, t4, t5, t6, -⟩ := hm.ts_sync h hon
        refine ⟨fun hn => absurd hss hn, t2, t3, ?_, ?_, ?_, ?_⟩
        · intro t0; simp only [hproto, hbs]; exact t4 t0
        · simp only [hproto, hbs]; exact t5
        · intro t0 ht0; simp only [hproto, hbs]; exact t6 t0 ht0
        · intro tc htc; rw [hproto, hts_none] at htc; cases htc
      settings_sync := by
        rw [hent, hset2.1, hset2.2.1, hset2.2.2.1, hset2.2.2.2.1, hset2.2.2.2.2.1, hset2.2.2.2.2.2.1,
          hset2.2.2.2.2.2.2.1, hset2.2.2.2.2.2.2.2.1, hset2.2.2.2.2.2.2.2.2.1,
          hset1.1, hset1.2.1, hset1.2.2.1, hset1.2.2.2.1, hset1.2.2.2.2.1, hset1.2.2.2.2.2.1,
          hset1.2.2.2.2.2.2.1, hset1.2.2.2.2.2.2.2.1, hset1.2.2.2.2.2.2.2.2.1]
        exact hm.settings_sync
      cong_sync := fun _ he => by
        rw [hproto, hest2] at he; exact absurd he (by decide)
      cubic_sync := fun four _ active => by
        have prior := (hm.cubic_sync four (by rw [hss]; intro impossible; cases impossible) active).1
        rw [hest] at prior
        cases prior
      ecn_sync := fun h => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hm.ecn_sync h
        rw [hproto, hent, hecn2.1, hecn2.2.1, hecn2.2.2.1, hecn2.2.2.2.1, hecn2.2.2.2.2,
          hecn1.1, hecn1.2.1, hecn1.2.2.1, hecn1.2.2.2, eceOn_snoc_rx hce hne,
          hcong2.2.2.2.2.2, reducedThisWindow_snoc_np hne, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent,
          peerSyn_snoc_np hne]
        refine ⟨e1, e2, e3, e4, e5, e6, e7, fun htw i y m' hi hproc hece hmay hred c hc hcw hno => ?_,
          TcpLayerTopInv.reductionWindow_keep e10
            ((TcpLayerTopInv.lro_snoc_sent _ _ _ _).trans (TcpLayerTopInv.lro_snoc_received _ _ _ _))
            ((TcpLayerTopHandshakeSynRecvRstObsEnd.stream_calls_snoc_quiet inc.agreed _ tx more hq).2.2.1.trans
              (TcpLayerTopInv.sentNew_snoc_rx_kept _ _ _ _))
            ((TcpLayerTopHandshakeSynRecvRstObs.ackedStreamOffset_snoc_quiet _ _ tx hq).trans
              (ackedStreamOffset_snoc_np hne _ _))
            rfl rfl rfl rfl id rfl⟩
        have hil : i < (entries inc.log).length := by
          rcases Nat.lt_or_ge i (entries inc.log).length with hlt | hge
          · exact hlt
          · exfalso
            have hlen : i < (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more]).length :=
              (List.getElem?_eq_some_iff.mp hi).1
            rw [hlen2] at hlen
            rcases Nat.lt_or_ge i ((entries inc.log).length + 1) with h1 | h1
            · have hieq : i = (entries inc.log).length := by omega
              subst hieq
              rw [hget_rx] at hi
              simp only [Option.some.injEq, Entry.received.injEq] at hi
              obtain ⟨rfl, -⟩ := hi
              exact hne hproc
            · have hieq : i = (entries inc.log).length + 1 := by omega
              subst hieq
              rw [hget_tx] at hi; cases hi
        rw [hget_old hil] at hi
        rw [htake_old (Nat.le_of_lt hil)] at hmay hred hc
        rw [TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction _ _ _ _ rfl (by simp; omega),
          TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction _ _ _ _ rfl hil]
        refine e9 htw i y m' hi hproc hece hmay hred c hc hcw fun j hij hjl e' he' => ?_
        exact hno j hij (by rw [hlen2]; omega) e' (by rw [hget_old hjl]; exact he')
      owed_sync := fun h r hr => by
        rw [hproto, hafter.1] at hr; exact hm.owed_sync h r hr
      receive_mss_ok := hm.receive_mss_ok
      path_room := fun e he t0 n hpe => by
        rw [hproto] at he
        rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · exact hm.path_room e he t0 n hpe
          · rw [List.mem_singleton] at he; subst he; rcases hpe with h | h <;> cases h
        · rw [List.mem_singleton] at he; subst he; rcases hpe with h | h <;> cases h
      early_fin_below_edge := hm.early_fin_below_edge
      syn_sent_edge := hm.syn_sent_edge
      syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_synSent hm hss (by rw [hproto, hosyn])
      syn_unacked_fin_sent := fun _ _ h => by
        rcases h with h | h
        · exact absurd (show row.state = .FinWait1 from h) (by rw [hss]; intro h0; cases h0)
        · exact absurd (show row.state = .Closing from h) (by rw [hss]; intro h0; cases h0)
      syn_unacked_syn_acks := fun _ _ hns => absurd hss hns
      syn_ack_ts_offer := fun _ _ hns => absurd hss hns
      stream_closed := hm.stream_closed.append_eq rfl (by rw [hent, List.append_assoc])
        (by
          intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact hne
          rcases List.mem_cons.1 he with rfl | he
          · trivial
          exact absurd he List.not_mem_nil)
      unacked_rx_le := unackedRxLe_quiet hm.unacked_rx_le (fun h => h) (fun h => h)
        (fun h => absurd hss h) [.received x, .sent tx] (hproto.trans (by simp))
        (fun r hr => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
          rcases hr with hr | hr
          · cases hr
            unfold TcpProtoSpec.Rx.taken
            simp [hne]
          · cases hr)
      syn_unacked_no_text := fun _ _ h => absurd (show row.state = .FinWait1 from h) (by rw [hss]; intro h0; cases h0)
      syn_ack_peer_sync := fun _ hst => by
        exfalso
        have h1 : row.state = .SynReceived := hst
        rw [hss] at h1
        cases h1
      ecn_setup_syn_ack := fun h hecn' hu => by
        rw [hproto, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, peerSyns_snoc_np hne hnc]
        exact hm.ecn_setup_syn_ack h hecn' hu
      urgent_sync := fun h => by
        rw [hent, TcpLayerTopHandshakeSynRecvRstObsEnd.urgentEndOffset_snoc_sent, urgentEndOffset_snoc_rx,
          hproto, TcpLayerTopHandshakeSynRecvRstObs.ackedStreamOffset_snoc_quiet _ _ _ hq,
          ackedStreamOffset_snoc_np hne]
        exact hm.urgent_sync h
      alive_sync := fun h => by
        have hka := TcpLayerTopHandshakeSynRecvRstObs.keepAlive_observers_snoc_quiet inc.agreed
          (inc.proto ++ [.received x]) tx hq
        rw [hproto, hka.1, hka.2, TcpLayerTopHandshakeSynRecvRstObs.probesAnswered_snoc_quiet _ _ _ hq,
          keepAlivesUnanswered_snoc_np hne, lastKeepAliveTime_snoc_np hne, probesAnswered_snoc_np hne,
          hprocf]
        exact hm.alive_sync h
      ack_owed_read := fun _ h => hnot h
      ack_allowance_sync := fun _ h => hnot h
      probe_at_sync := (by
        have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync (Or.inl hss)
        exact TcpLayerTopFrame.probeAt_far hfar)
      retrans_sync := fun h hlt => by
        have ho := hout hlt
        have ho1 : outstanding (sndState inc.agreed (proj ((entries inc.log) ++ [Entry.received x m])))
            (UInt32.ofNat row.send.una.val) = true := by rw [hsnd1]; exact ho
        have hsl := stalledSince_snoc_np hne inc.agreed (entries inc.log) m _ ho
        have hpt := probeTransmissions_snoc_np hne inc.agreed (entries inc.log) m _ ho
        obtain ⟨r1, r0, r2, r3⟩ := hm.retrans_sync h hlt
        refine ⟨by rw [hent, hrto2.1 _ ho1, hsl]; exact r1, r0,
          fun hw => by
            rw [hent, TcpLayerTopInv.rtoProbeSince_snoc_sent _ _ tx more _ (hrto2.2.1 _ ho1),
              TcpLayerTopInv.rtoProbeSince_snoc_received_np _ _ x m _ hne hsnd1 hpt]
            exact r2 hw, ?_⟩
        intro hadv hrep
        rw [hent, hset2.2.2.2.2.2.1, hset1.2.2.2.2.2.1] at hrep
        obtain ⟨k, t0, hst, hre, hk⟩ := r3 hadv hrep
        have hkl : k < (entries inc.log).length := hst.elim (·.1) (·.1)
        have hst1 := TcpLayerTopFrame.sameR1Stall_snoc_of_stall
          (sameStall_snoc_np hne inc.agreed (entries inc.log) m _ k)
          (fun r mm e hp => hne ((Entry.received.inj e).1 ▸ hp.2))
          (by unfold earliestOutstanding; rw [hsnd1]; rfl)
          (TcpLayerTopFrame.deferredRtoOrigin_snoc_rx_np _ _ x m hne hsnd1) (fun _ => hsl) hst
        have hsnd2 : sndState inc.agreed (proj ((entries inc.log ++ [Entry.received x m]) ++
            [Entry.sent tx more])) =
            sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m])) := by
          rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
          exact TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc.agreed _ tx hq
        refine ⟨k, t0, ?_, ?_, ?_⟩
        · rw [hent]
          exact TcpLayerTopFrame.sameR1Stall_snoc_of_stall (hrto2.2.2.2.1 _ k ho1)
            (fun _ _ e => nomatch e) (by unfold earliestOutstanding; rw [hsnd2])
            (TcpLayerTopFrame.deferredRtoOrigin_snoc_sent' _ _ tx more) (fun _ => hrto2.1 _ ho1)
            hst1
        · rw [hent, htake_old (Nat.le_of_lt hkl)]
          exact hre
        · rw [hent, hget_old hkl]
          exact hk
      rto_sync := fun h => by
        have hnest' : established inc.agreed (proj (entries inc.log) ++ [.received x]) = false := by
          show established inc.agreed (inc.proto ++ [.received x]) = false
          rw [established_snoc_np hne]; exact hest
        rw [hent, hrto2.2.2.2.2.1, rtoAfter_snoc_rx_not_est _ _ _ _ _ hnest']
        exact hm.rto_sync h
      retrans_timer_ge_lastSend := fun h hr hlt t0 r0 hls => by
        rw [hent, hrto2.2.2.2.2.2, lastSend_snoc_rx (hno := synRtoReinit_false_of_unestablished (by
          rw [TcpProtoSpec.SendStream.proj_append]
          show established inc.agreed (inc.proto ++ [.received x]) = false
          rw [established_snoc_np hne]; exact hest))] at hls
        exact hm.retrans_timer_ge_lastSend h hr hlt t0 r0 hls
      last_send_rto := fun _ establishedNow => by
        rw [hproto, hest2] at establishedNow
        cases establishedNow
      karn_sync := fun h => by
        obtain ⟨hk1, hk2, hk3⟩ := hm.karn_sync h
        refine ⟨fun hact' => ?_, fun hoff hna => ?_,
          fun hk3a => hk3 hk3a⟩
        · dsimp only
          rw [hent]
          obtain ⟨h1, h2, i, s, n, hi, hget, ht, hss', hso, hocc⟩ := hk1 hact'
          refine ⟨h1, h2, i, s, n, by rw [hlen2]; omega, by rw [hget_old hi]; exact hget, ht,
            by rw [htake_old (Nat.le_of_lt hi)]; exact hss', ?_, hocc⟩
          exact (sentOnce_snoc_quiet inc.agreed ((entries inc.log) ++ [Entry.received x m]) tx more hq
            (by simp; omega) s).mpr ((sentOnce_snoc_rx _ _ x m hi s).mpr hso)
        · dsimp only at hk2 ⊢
          rw [hent]
          intro i s n hi hget hss' hso y hy1 hy2 hocc
          have hi' : i < (entries inc.log).length := by
            rcases Nat.lt_or_ge i (entries inc.log).length with hlt | hge
            · exact hlt
            · exfalso
              rw [hlen2] at hi
              rcases Nat.lt_or_ge i ((entries inc.log).length + 1) with h1 | h1
              · have hieq : i = (entries inc.log).length := by omega
                subst hieq
                rw [hget_rx] at hget; cases hget
              · have hieq : i = (entries inc.log).length + 1 := by omega
                subst hieq
                rw [hget_tx] at hget
                simp only [Option.some.injEq, Entry.sent.injEq] at hget
                obtain ⟨hs, -⟩ := hget
                rw [← hs, TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet inc.agreed tx hq] at hss'
                cases hss'
          rw [hget_old hi'] at hget
          rw [htake_old (Nat.le_of_lt hi')] at hss'
          have hso0 := (sentOnce_snoc_rx _ _ x m hi' s).mp
            ((sentOnce_snoc_quiet inc.agreed ((entries inc.log) ++ [Entry.received x m]) tx more hq (by simp; omega) s).mp hso)
          rcases hk2 hoff hna i s n hi' hget hss' hso0 y hy1 hy2 hocc with
            ⟨k, t0, r, hik, hkl, hk⟩ | ⟨k, e, hik, hkl, hk, he⟩
          · exact Or.inl ⟨k, t0, r, hik, by rw [hlen2]; omega, by rw [hget_old hkl]; exact hk⟩
          · refine Or.inr ⟨k, e, hik, by rw [hlen2]; omega, by rw [hget_old hkl]; exact hk, ?_⟩
            rw [htake_old (Nat.le_of_lt hkl)]
            exact he
      sent_before := fun h y h1 h2 => by
        rw [hproto, TcpLayerTopHandshakeSynRecvRstObs.sentBefore_snoc_quiet _ _ _ hq,
          sentBefore_snoc_np hne]
        exact hm.sent_before h y h1 h2
      written_eq := fun h => by
        rw [hent, hstr2.2.1, hstr2.2.2.1, written_snoc_rx, sentNew_snoc_rx]; exact hm.written_eq h
      send_buf_bytes := fun h => by
        rw [hent, hstr2.1, sendStream_snoc_rx]; exact hm.send_buf_bytes h
      recv_buf_bytes := fun _ h => hnot h
      recv_early_bytes := fun _ h => hnot h }

theorem rowMatchesInc_snoc_synSent_connRst {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm t : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {net : Network} {stamp : Option UInt32} {hold : UInt32 → Bool}
    {more : SendMore}
    (hss : row.state = .SynSent)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hce : x.d.ceHonored = false)
    (hout : row.send.una.val < row.send.max.val →
      outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (rstInc inc x m (replyRstTx net x.seg t stamp hold) more).log) inc.start.isReopened) :
    RowMatchesInc lwB lwE
      (l ++ [.connRstOwe t nm inc.pair x m (replyRstTx net x.seg t stamp hold) more]) nm
      row
      (rstInc inc x m (replyRstTx net x.seg t stamp hold) more) := by
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp hold hack] at hno' ⊢
  exact rowMatchesInc_snoc_synSent_connRst_rstTx lwB lwE hss hm hact hce hout hno'

#print axioms rowMatchesInc_snoc_synSent_connRst

end TcpLayerTopHandshakeSynSentConnRstRow
