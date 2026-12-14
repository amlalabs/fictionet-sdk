import TcpLayer.Lemmas.Frame.DeviceMssSync
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.TakeWindowGoFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoMatch

section Log

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The log-observer fields of the processed CLOSING or LAST-ACK row**
(`CloseGoLogFields`), CLOSING -> TIME-WAIT included, against the record's new
last log, for any call log `l'` that extends `l`. Any segment the ACK check takes: an
acceptable one owes nothing new, one outside the window with the zero-window allowance owes an
ACK (`ended_and_owed_snoc_process_outside`), never a reset. -/
theorem close_go_log_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l r : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hsyn_una : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e) (hsyns : ourSyns inc.proto ≠ []) :
    CloseGoLogFields deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hft' : HasFourTuple c'.state := by
    rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnss' : c'.state ≠ .SynSent := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnsr' : c'.state ≠ .SynReceived := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hoff : ∀ f : Fld, f.offIn c'.state = true → f.holds deviceMtu lwB lwE (l ++ r) nm c'
      (procInc inc (Entry.received x m :: es)) := fun f h => f.off_holds h
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hno_syn : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hws := cwndOnly_proj hes
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hentries : entries (procInc inc (Entry.received x m :: es)).log =
      entries inc.log ++ [Entry.received x m] ++ es := by
    rw [procInc_entries]; simp
  have hagreed : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  have hphase : phase inc.agreed inc.proto = .synchronized := env.phase
  have hph1 := phase_snoc_synchronized inc.agreed inc.proto x hno_syn hphase
  obtain ⟨hpeer1, hpeer_syns, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  -- an acceptable segment owes nothing new; one outside the window owes an ACK, not a reset
  have hlogEnd : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc.agreed
        (inc.proto ++ [.received x]) := by
    rcases hverd with hv | ⟨hv, -⟩
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact (hacc.trans hv) hphase hm.not_ended
      refine ⟨h1, h2, fun o => ?_⟩
      rw [h4]
      exact hm.no_owed_rst o
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact (hacc.trans hv) hphase hm.not_ended
      refine ⟨h1, h2, fun o ho => ?_⟩
      rw [h4, List.mem_append] at ho
      rcases ho with ho | ho
      · exact hm.no_owed_rst o ho
      · simp at ho
  obtain ⟨-, -, o_fin, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  obtain ⟨-, -, -, -, -, -, -, -, o_pss, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  obtain ⟨g_settings, g_abort, g_closecall, g_mss, -, -, -⟩ :=
    go_log (row' := c') (es := Entry.received x m :: es) hm.butKarn
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact burstEntry_of_react (hes e h))
      hft hft' hnss' hnsr' k.nagle (by rw [k.settings]) (by rw [k.settings]) k.user_timeout_ms
      k.keep_alive_ms (by rw [k.settings]) k.tos k.hop_limit k.opened (by rw [k.agreed]) k.fin
  have hrfin' : c'.recv.fin = true := by rw [k.recv]; exact hrfin
  refine
    { in_names := ?_, pair_eq := ?_, receive_mss_ok := ?_,
      device_mss_sync := TcpLayerTopFrame.device_mss_sync_kept hm.device_mss_sync (fun _ => hft)
        k.agreed k.ends,
      v6_device := TcpLayerTopFrame.v6_device_frame hm.v6_device (fun _ => hft) (by rw [k.ends]),
      sent_le_now := ?_,
      fin_sent_iff := ?_, no_abort_call := g_abort, fin_called_iff := fun _ => g_closecall,
      settings_sync := g_settings, path_room := ?_, our_syns_ws := ?_, syn_unacked_syn_acks := ?_,
      not_ended := ?_,
      not_awaiting_rst := ?_, not_pending_abort := ?_, no_owed_rst := ?_, listening_eq := ?_,
      phase_eq := ?_, live_sync := ?_, agreed_scaling_sync := ?_,
      agreed_sack_sync := fun _ _ _ => by
        rw [k.agreed, hproto,
          TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.peerSyn
            (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _ hws,
          TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.ourSyns
            (fun p _ => TcpLayerTopInv.ourSyns_snoc_nonSent_keep p _ (fun _ h => by cases h)) _ _ hws,
          hpeer1, hours]
        exact hm.agreed_sack_sync hft hnss
          (by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'),
      repair_sack_sync := fun _ => by rw [k.repair, k.agreed]; exact hm.repair_sack_sync hft,
      agreed_sync := ?_,
      rx_ack_window_sync := ?_, fin_in_closing := ?_, unsent_syn_no_syns := ?_,
      ecn_setup_syn_ack := ?_,
      listen_sync := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_sent_syns := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_passive := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_reopened := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_not_resumed := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_listen_carried := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      early_fin_below_edge := fun _ h => (by rw [hrfin'] at h; cases h),
      syn_sent_edge := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_ack_ts_offer := TcpLayerTopInv.syn_ack_ts_offer_of_ourSyns_ne
        (by rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours]; exact hsyns),
      syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_live hm.syn_ack_ts_stamps hft
        (by rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h') (by rw [k.agreed])
        (by rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours]),
      syn_unacked_fin_sent := fun _ hu _ => by
        have hu0 : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
          have h1 := k.una_ge
          have h2 := env.iss_le_una
          have h3 : c'.send.una.val = c'.send.iss.val := by rw [hu]
          rw [k.iss] at h3
          omega)
        have hcl : c.state = .FinWait1 ∨ c.state = .Closing := by
          rcases hsyn_una hu0 with h | h | h | h <;> rcases hst with h' | h' | h' <;> rw [h] at h' <;>
            first | exact Or.inr h | exact Or.inl h | cases h'
        rw [k.fin]; exact hm.syn_unacked_fin_sent hft hu0 hcl,
      syn_unacked_no_text := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_ack_peer_sync := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      rx_urgent_sync := fun _ _ h => (by rw [hrfin'] at h; cases h),
      rx_urgent_floor := fun _ _ h => (by rw [hrfin'] at h; cases h) }
  · change nm ∈ names (toHostLog (l ++ r))
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    exact Or.inl hm.in_names
  · change HasFourTuple c'.state → endsToPair c'.ends = inc.pair
    intro _
    rw [k.ends]
    exact hm.pair_eq hft
  · intro _
    rw [k.agreed, k.ends]
    exact hm.receive_mss_ok hft
  · change ∀ t, c'.now.val ≤ t → bytesSent (procInc inc (Entry.received x m :: es)).proto t =
      bytesSent (procInc inc (Entry.received x m :: es)).proto c'.now.val
    intro t ht
    rw [hproto, o_bytes, o_bytes, k.now]
    exact hm.sent_le_now t (by rwa [k.now] at ht)
  · intro _
    rw [k.fin, hproto, o_fin]
    exact hm.fin_sent_iff hft
  · dsimp only [Fld.holds]
    rw [hproto]
    intro e he t n hmtu
    rcases List.mem_append.mp he with hn | hn
    · rcases List.mem_append.mp hn with hn | hn
      · exact hm.path_room e hn t n hmtu
      · rw [List.mem_singleton] at hn
        subst e
        rcases hmtu with hm' | hm' <;> cases hm'
    · obtain ⟨t', rfl⟩ := hws e hn
      rcases hmtu with hm' | hm' <;> cases hm'
  · dsimp only [Fld.holds]
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws,
      TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hcrossing, hours]
    exact hm.our_syns_ws
  · dsimp only [Fld.holds]
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws,
      TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hcrossing, hours]
    intro _ hu _ hnc s hs
    rw [k.agreed]
    have hu0 : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
      have h1 := k.una_ge
      have h2 := env.iss_le_una
      have h3 : c'.send.una.val = c'.send.iss.val := by rw [hu]
      rw [k.iss] at h3
      omega)
    exact hm.syn_unacked_syn_acks hft hu0
      (by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h') hnc s hs
  · change ended (procInc inc (Entry.received x m :: es)).proto = false
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ended_cwnd _ _ hws]
    exact hlogEnd.1
  · change awaitingRstClose (procInc inc (Entry.received x m :: es)).proto = false
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.awaitingRstClose_cwnd _ _ hws]
    exact hlogEnd.2.1
  · change pendingAbort (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = false
    rw [hproto, hagreed]
    exact TcpLayerTopDataGeneralGoAdvRow.pendingAbort_rx_cwnd _ _ _ _ hws
  · change ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies
      (procInc inc (Entry.received x m :: es)).agreed (procInc inc (Entry.received x m :: es)).proto
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws]
    exact hlogEnd.2.2
  · change listening (entries (procInc inc (Entry.received x m :: es)).log) =
      (match c'.state with | .Listen => true | _ => false)
    have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hno_syn hm.not_ended).2.2.2.2.2.2.2.2.2.1
    rw [hentries, TcpLayerTopDataGeneralGoAdvRow.listening_react _ _ hes, hl1, hm.listening_eq]
    rcases hst with h | h | h <;> rw [h] <;> rcases k.state with h' | h' | h' | h' <;> rw [h']
  · change phase (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = rowPhase c'
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.phase_cwnd _ _ _ hws, hph1]
    unfold rowPhase
    rcases k.state with h | h | h | h <;> rw [h]
  · intro _
    refine ⟨?_, fun h => absurd h hnss'⟩
    change connectionLive inc.agreed (entries (procInc inc (Entry.received x m :: es)).log)
      inc.start.isReopened = true
    rw [hentries, TcpLayerTopDataGeneralGoAdvRow.connectionLive_react _ _ _ _ hes,
      TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
        x m inc.start.isReopened hact hphase hph1 hm.not_ended]
    exact (hm.live_sync hft).1
  · intro _ _
    rw [k.agreed, hproto, o_pss, hpeer_syns]
    exact hm.agreed_scaling_sync hft hnss
  · dsimp only [Fld.holds]
    intro _ _
    rw [k.agreed, k.ends, hagreed, hproto]
    obtain ⟨hmss, hrcv, hsnd, hts, hpaws, -⟩ := hm.agreed_sync hft hnss
    refine ⟨hmss, hrcv, hsnd, hts, hpaws, fun hest' hc => ?_⟩
    unfold crossingOptionsSettled
    rw [TcpProtoSpec.crossingAckSeen_of_established _ hest' hc]
    rfl
  · exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes hact (by rw [hxseg]; exact hack)
      k.has_rx_ack_window k.last_rx_ack_window (by rw [hxseg]; exact hseg.window)
  · intro hin
    rw [k.fin]
    rcases hst with h | h | h
    · exfalso
      have hs := k.stays (fun htw => by have := k.to_tw htw; rw [h] at this; cases this)
      rw [hs, h] at hin
      rcases hin with h0 | h0 | h0 | h0 | h0 <;> cases h0
    · exact hm.fin_in_closing (by simp [h])
    · exact hm.fin_in_closing (by simp [h])
  · intro _ h
    exfalso
    apply hsyns
    refine (hm.unsent_syn_no_syns hft ?_).1
    have h1 := congrArg UScalar.val k.max
    have h2 := congrArg UScalar.val k.iss
    omega
  · intro _ _ hui
    rw [hproto, o_pss, hpeer_syns]
    have hui0 : c.send.una = c.send.iss := by
      apply UScalar.eq_of_val_eq
      have h1 := congrArg UScalar.val hui
      have h2 := congrArg UScalar.val k.iss
      have := k.una_ge
      have := env.iss_le_una
      omega
    exact hm.ecn_setup_syn_ack hft (by rwa [← k.agreed]) hui0

#print axioms close_go_log_fields

end Log

section State

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`state_sync`, `tw_una_max` and `tw_retransmit_clear` of the processed
CLOSING or LAST-ACK row.** The ACK covers our FIN exactly when SND.UNA moves
past it (`ourFinAcked`); in CLOSING the row then enters TIME-WAIT with
SND.UNA = SND.MAX and no retransmission timer (RFC 9293 section 3.10.7.4,
CLOSING STATE: "if the ACK acknowledges our FIN, then enter the TIME-WAIT
state"), and in LAST-ACK the `Go` answer means it did not. `hsnd'` is the
processed row's `snd_sync` (`close_go_snd_sync` when ISS < SND.UNA);
`hfin_flight`: a sent FIN of a CLOSING or LAST-ACK row is not yet
acknowledged and is the last octet sent (SND.MAX is just past it). -/
theorem close_go_state_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e) (hq : x.d.queued = rs.queued)
    (hsnd' : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)))
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hkao : c'.state = .TimeWait → c'.keep_alive_owed = .No) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.state_sync.holds deviceMtu lwB lwE l' nm' c' inc' ∧
    Fld.tw_una_max.holds deviceMtu lwB lwE l' nm' c' inc' ∧
    Fld.tw_retransmit_clear.holds deviceMtu lwB lwE l' nm' c' inc' := by
  intro inc'
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hft' : HasFourTuple c'.state := by
    rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hno_syn : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨rs0, hrs0, -, hrfd, -, hpf, -⟩ := hm.rcv_sync hft hnss
  rw [env.rcv] at hrs0
  have hrseq := Option.some.inj hrs0
  subst hrseq
  obtain ⟨-, -, hpf', -⟩ :=
    TcpLayerTopDataProcRfc.receive_snoc_process_after_fin inc.agreed inc.proto x rs env.rcv
      (hrfd.trans hrfin) (hpf.trans hrfin) hq
  obtain ⟨hfa1, hla1, htw1, hcl1⟩ :=
    TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x hno_syn hpf'
  obtain ⟨-, -, -, -, -, -, -, -, -, o_tw, o_cl, o_la, o_ofa⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  obtain ⟨tw0, cl0, la0, -⟩ := hm.state_sync hft
  have hiss' : c'.send.iss.val < c'.send.max.val := by rw [k.iss, k.max]; exact hiss_max
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    have h := (hsnd' hft' hiss').2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
    exact h
  -- Our FIN is acknowledged after the arrival exactly when the row is in TIME-WAIT.
  have hF : ourFinAcked inc.agreed (inc.proto ++ [.received x]) =
      (match c'.state with | .TimeWait => true | _ => false) := by
    rw [hfa1]
    cases hcf : c.send.fin with
    | Sent at' =>
      rw [(hm.fin_sent_iff hft).1 at' hcf]
      dsimp only
      rw [huna']
      obtain ⟨hlo, hhi⟩ := hfin_flight at' hcf
      have hu1 := k.una_ge
      have hu2 := k.una_le
      have hm1 := congrArg UScalar.val k.max
      have hfl := env.flight_le
      rw [lt32_ofNat_iff (by omega) (by omega)]
      have hiff := k.fin_acked at' hcf
      by_cases htw : c'.state = .TimeWait
      · rw [htw]; simp [hiff.mpr htw]
      · have hnl : ¬ at'.val < c'.send.una.val := fun h => htw (hiff.mp h)
        rcases k.state with h | h | h | h
        · rw [h]; simp [hnl]
        · rw [h]; simp [hnl]
        · rw [h]; simp [hnl]
        · exact absurd h htw
    | None =>
      rw [(hm.fin_sent_iff hft).2 (Or.inl hcf)]
      rcases k.state with h | h | h | h <;> rw [h]
      obtain ⟨at', hs⟩ := k.tw_fin_sent h
      rw [hcf] at hs; cases hs
    | Queued =>
      rw [(hm.fin_sent_iff hft).2 (Or.inr hcf)]
      rcases k.state with h | h | h | h <;> rw [h]
      obtain ⟨at', hs⟩ := k.tw_fin_sent h
      rw [hcf] at hs; cases hs
  refine ⟨?_, ?_, ?_⟩
  · intro _
    change timeWait inc'.agreed inc'.proto = (match c'.state with | .TimeWait => true | _ => false) ∧
      closing inc'.agreed inc'.proto = (match c'.state with | .Closing => true | _ => false) ∧
      lastAck inc'.agreed inc'.proto = (match c'.state with | .LastAck => true | _ => false) ∧
      ourFinAcked inc'.agreed inc'.proto =
        (match c'.state with | .FinWait2 | .TimeWait => true | _ => false)
    rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, htw1, hcl1, hla1, hF]
    have hpfs : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
    rw [hpfs]
    rcases hst with h0 | h0 | h0
    · -- CLOSE-WAIT: the peer closed first and we have not closed.
      have ofa0 := (hm.state_sync hft).2.2.2
      rw [h0] at cl0 la0 ofa0
      simp only at cl0 la0 ofa0
      have hac : activeClose inc.agreed inc.proto = false := by
        cases hac : activeClose inc.agreed inc.proto with
        | false => rfl
        | true => unfold closing at cl0; simp [hac, hpfs, ofa0] at cl0
      rw [hac]
      have hc' : c'.state = .CloseWait := by
        have := k.stays (fun htw => by have := k.to_tw htw; rw [h0] at this; cases this)
        rw [this, h0]
      rw [hc']
      simp [la0]
    · -- CLOSING: we closed first.
      rw [h0] at cl0 la0
      simp only at cl0 la0
      have hac : activeClose inc.agreed inc.proto = true := by
        unfold closing at cl0
        simp only [Bool.and_eq_true] at cl0
        exact cl0.1.1
      rw [hac]
      rcases k.state with h | h | h | h
      · have := k.stays (by rw [h]; intro h'; cases h')
        rw [h0] at this; rw [h] at this; cases this
      · rw [h]; simp [la0]
      · have := k.stays (by rw [h]; intro h'; cases h')
        rw [h0] at this; rw [h] at this; cases this
      · rw [h]; simp [la0]
    · -- LAST-ACK: the peer closed first.
      rw [h0] at la0
      simp only at la0
      have hac : activeClose inc.agreed inc.proto = false := by
        unfold lastAck at la0
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at la0
        exact la0.1.1
      rw [hac]
      have hc' : c'.state = .LastAck := by
        have := k.stays (fun htw => by have := k.to_tw htw; rw [h0] at this; cases this)
        rw [this, h0]
      rw [hc']
      simp [la0]
  · intro htw
    obtain ⟨at', hcf⟩ := k.tw_fin_sent htw
    have hacked := (k.fin_acked at' hcf).mpr htw
    obtain ⟨-, hhi⟩ := hfin_flight at' hcf
    have hm1 := congrArg UScalar.val k.max
    have hle := k.una_le
    refine ⟨UScalar.eq_of_val_eq (by omega), hkao htw⟩
  · intro htw
    exact k.tw_retransmit htw

#print axioms close_go_state_fields

end State

section SendBuf

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoAckBuf (finAt) in
/-- **`written_eq` and `send_buf_bytes` of the processed CLOSING or LAST-ACK
row**, the ACK advancing SND.UNA or not: the ACK stage drops the acknowledged
text from the send buffer up to our FIN (`advance_una_inner`), and the receive
tail keeps the send side. `hsmb` and `hfinpos` are the old row's
`RowsInv.send_max_le_buf` and the FIN-position conjunct of its `slot_wf`. -/
theorem close_go_send_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.written_eq.holds deviceMtu lwB lwE l' nm' c' inc' ∧
    Fld.send_buf_bytes.holds deviceMtu lwB lwE l' nm' c' inc' := by
  intro inc'
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hsend : c'.send = c2.send := by rw [hshape]
  have hbuf : c'.send_buffer = c2.send_buffer := by rw [hshape]
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have h2iss := inRangeFacts.iss_kept
  have h2una := inRangeFacts.una_after
  have h2max := inRangeFacts.max_kept
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrangeInside
  have huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    rw [hsend, h2una]; split <;> rfl
  have hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val - min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val := by
    rw [hbuf]
    by_cases hadv : c.send.una.val < ack.val
    · have h := (hadvbuf hadv).1
      simp only [hadv, ↓reduceIte]
      cases hf : c.send.fin <;> simp only [finAt, textStart, hf] at h ⊢ <;> omega
    · simp only [hadv, ↓reduceIte]
      rw [hnoadv hadv]
  have hbytes : ∀ k, k < c'.send_buffer.len.val →
      ringByteAt lwB c'.send_buffer k =
        ringByteAt lwB c.send_buffer
          (k + if c.send.una.val < ack.val then
            min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val else 0) := by
    rw [hbuf]
    intro j hj
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨hl, hb⟩ := hadvbuf hadv
      rw [hb j hj]
      simp only [hadv, ↓reduceIte]
      congr 1
      cases hf : c.send.fin <;> simp only [finAt, textStart, hf] at hl ⊢ <;> omega
    · simp only [hadv, ↓reduceIte, Nat.add_zero]
      rw [hnoadv hadv]
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide)
  have hiss' : c'.send.iss = c.send.iss := by rw [hsend]; exact h2iss
  have hmax' : c'.send.max = c.send.max := by rw [hsend]; exact h2max
  exact ⟨TcpLayerTopDataGeneralGoAckBuf.written_eq_go hm.butKarn hft hes hiss_max env.iss_le_una
      env.una_le_max hmax_far hsmb hfinpos hrange.2 hiss' hmax' huna' hlen',
    TcpLayerTopDataGeneralGoAckBuf.send_buf_bytes_go hm.butKarn hft hes hiss_max env.iss_le_una
      env.una_le_max hmax_far hsmb hfinpos hrange.2 hiss' k.fin huna' hlen' hbytes⟩

#print axioms close_go_send_fields

end SendBuf

section AckDeadline

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The ACK stage of a CLOSE-WAIT, CLOSING or LAST-ACK row keeps the ACK
owed, and the delayed-ACK timer unless the row enters TIME-WAIT**
(`arrive_ack_with_stage_detail_spec`: `r_owed`, `r_ack`; an ACK of our FIN
moves CLOSING to TIME-WAIT, LAST-ACK drops the row, CLOSE-WAIT has sent no FIN). -/
theorem close_ack_stage_owed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {s : Segment} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧
            (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    c2.ack_owed = c.ack_owed ∧ (c'.state ≠ .TimeWait → c2.timers.ack = c.timers.ack) := by
  obtain ⟨-, hstate, -⟩ :=
    TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have a_fa := inRangeFacts.fin_transition
  obtain ⟨step3, c3, r, hrun3, -, -, -, r_owed, -, -, -, r_ack, -, -, -, -, -, -, -, hfa⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
      sack_len ack hlift hrangeInside env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst c3
  obtain ⟨hF, -, hC⟩ := hfa
  cases hf : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
  · obtain ⟨-, e⟩ := hF hf
    rw [e]; exact ⟨r_owed, fun _ => r_ack⟩
  · rcases hst with h | h | h
    · exfalso
      cases hcf : c.send.fin with
      | Sent at' =>
        exact TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hm h hrfin at' hcf
      | _ => rw [hcf] at hf; cases hf
    · obtain ⟨-, tm, e, -⟩ := hC hf h
      refine ⟨by rw [e]; exact r_owed, fun hne => absurd ?_ hne⟩
      rw [hstate, e]
    · obtain ⟨hdrop, -⟩ := (a_fa.2 hf).2.2.1 h
      cases hdrop

end AckDeadline
end TcpLayerTopCloseArriveClosingGoMatch
