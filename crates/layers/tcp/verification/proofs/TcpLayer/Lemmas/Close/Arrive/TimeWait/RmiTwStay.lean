import TcpLayer.Lemmas.Data.EcnRefused
import TcpLayer.Lemmas.OurSynsWs
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.SentAcks.SentAcksSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Sack.Newest.Fin
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify
open TcpLayerTopDataRfc (getElem?_snoc_lt take_snoc_of_le lt_length_of_getElem?_snoc_ne)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTimeWait

variable {M Bf Rn Rw Ow : Type}

theorem rmi_tw_stay     {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {i : Usize} {row c' : conn.Conn Bf Rn} {inc : Inc Msg} {now1 : U64}
    {x : Rx} {m : RecvMore} {rs : ReceiveState}
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hiss_lt : row.send.iss.val < row.send.max.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlh_le : row.last_heard.val ≤ row.now.val)
    (hkaf_le : row.keep_alive_from.val ≤ row.now.val)
    (hxt : x.t = now1.val)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hrs : receiveState inc.agreed inc.proto = some rs)
    (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) (hrn : x.d.rcvNxt = rs.next)
    (hfinAt : rs.fin = some (rs.next - 1))
    (hps_some : (peerSyn inc.proto).isSome = true)
    (hbounds : TcpLayerTopFrame.RowBounds row)
    (hstay : TwStayRel deviceMtu row c' now1 inc x)
    (hopen : TwStayOpen row c' inc x)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hnm_in' : slotRecordId i c' ∈ names (toHostLog l'))
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true)
    (hen : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hawaits : awaitsAt (slotRecordId i row) (toHostLog l') =
      awaitsAt (slotRecordId i row) (toHostLog l)) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c'
      (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  set inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m)) with hinc'_def
  have hag' : inc'.agreed = inc.agreed := rfl
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hnsr : row.state ≠ .SynSent := by rw [htw]; intro h; cases h
  have hent' : entries inc'.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hproto' : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = _
    rw [hent']; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, hsnd_sa, hsnd_mw, -⟩ := hrmi.snd_sync h4t hiss_lt
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h => by unfold Segment.isInitialSyn; unfold Segment.isSyn at h; simp [h]) id
  have hst_tw := state_snoc_tw htw_proto hph_sync (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn
  have hsnd' := sndState_snoc_tw (x := x) (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i
  have hset' := settings_snoc_received (entries inc.log) x m
  have hstr' := streams_snoc_received (entries inc.log) x m
  have hne_rc : x.d.action ≠ .rstClose := by
    rcases hact_stay with h | h | h <;> rw [h] <;> decide
  have htext_eq : textStart c' = textStart row := by
    unfold textStart; rw [hstay.send_una, hstay.send_iss]
  have hiss_some : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
    show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl
  have hrcv0 := hrmi.rcv_sync h4t hnsr
  obtain ⟨rs0, hrs0, hnxt0, hfd0, hfin_f0, hpf0, hsa1, hsa2, hqb⟩ := hrcv0
  rw [hrs] at hrs0; obtain rfl := Option.some.inj hrs0
  have hrfin : row.recv.fin = true := hfd0.symm.trans hdone
  have hrx : x.d.rcvNxt = UInt32.ofNat row.recv.next.val := hrn.trans hnxt0
  have hrxs : rxs inc'.proto = rxs inc.proto ++ [x] := by
    rw [hproto', TcpLayerTopDataRfcRx.rxs_snoc_received]
  have hle_self : le32 (UInt32.ofNat row.recv.next.val) (UInt32.ofNat row.recv.next.val) = true := by
    simp [le32]
  have hkept_replies : x.replyWithheld = true →
      owedReplies inc.agreed (inc.proto ++ [.received x]) = owedReplies inc.agreed inc.proto := by
    intro held
    rw [owedReplies_snoc_tw hph_sync, process_of_replyWithheld held]
    simp [held]
  have hid : slotRecordId i c' = slotRecordId i row := by unfold slotRecordId; rw [hstay.generation]
  rw [hid] at hnm_in' ⊢
  refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hrmi (fun _ => hbounds)
    [.sendTaken, .sendEdge, .sendMaxWindow, .sendBuffer, .recvBuffer, .recvColdFin, .recvColdTs, .recvColdLast, .recvColdInvalidAck, .tsRecent, .ackOwed, .ecnState, .ecnEnabled, .timersAck, .timersRetransmit, .probesUnanswered, .lastHeard, .keepAliveFrom, .keepAliveOwed, .probeAnswered, .retrySince, .rxAckWindow, .resend]
    (fun p hp => by
      cases p <;> first
        | exact absurd (by decide) hp
        | (show row.now.val ≤ c'.now.val; rw [hstay.now]; exact hnow_le)
        | exact ⟨by simp only [probeFields, hstay.retrans], by rw [hstay.retrans]; exact id⟩
        | (simp only [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer, hstay.state, htw,
            hstay.ends, hstay.bound, hstay.listener_port, hstay.orphaned, hstay.ended, hstay.agreed, hstay.recv, hstay.early, hstay.opened,
            hstay.reopen_from_tw, hstay.send_iss, hstay.send_una, hstay.send_next, hstay.send_max,
            hstay.send_fin, hstay.send_wl1, hstay.send_wl2, hstay.send_window, hstay.nagle,
            hstay.retrans, hstay.user_timeout_ms, hstay.keep_alive_ms, hstay.tos, hstay.hop_limit,
            hstay.idle, hstay.rtt, hstay.congestion, hstay.karn, hstay.send_cold, hstay.settings,
            hstay.recv_cold_urg, hstay.recv_cold_cons, hstay.cc, hstay.last_ack_sent,
            conn.Conn.offer_timestamps, and_self]))
    [.pfx] (fun o ho => by
      rw [List.mem_singleton] at ho
      subst ho
      simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
      exact ⟨_, TcpLayerTopFrame.appendOwn_entries _ _⟩) ?_
  frame_rest
  case in_names =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .in_names
    exact hnm_in'
  case not_ended =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .not_ended
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hproto']; exact ended_snoc_tw_stay hrmi.not_ended hact_stay
  case not_awaiting_rst =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .not_awaiting_rst
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hproto']; exact awaitingRstClose_snoc_tw hne_rc
  case not_pending_abort =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .not_pending_abort
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hag', hproto']; exact pendingAbort_snoc_tw inc.agreed inc.proto x
  case no_abort_call =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .no_abort_call
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hent', hstr'.2.2.2.2]; exact hrmi.no_abort_call
  case no_owed_rst =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .no_owed_rst
    exact fun o hmem => by
        rw [hag', hproto', owedReplies_snoc_tw hph_sync] at hmem
        rcases hact_stay with ha | ha | ha
        · simp only [ha] at hmem; exact hrmi.no_owed_rst o hmem
        · simp only [ha, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hmem
          exact hrmi.no_owed_rst o hmem
        · simp only [ha] at hmem
          split_ifs at hmem
          · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hmem
            exact hrmi.no_owed_rst o hmem
          · exact hrmi.no_owed_rst o hmem
  case no_pending_obl =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .no_pending_obl
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hag', hent']; exact (by exact_flag hno')
  case sent_le_now =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .sent_le_now
    exact fun t ht => by
        rw [hproto', TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx,
          TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
        rw [hstay.now] at ht ⊢
        rw [hrmi.sent_le_now t (by omega), hrmi.sent_le_now now1.val hnow_le]
  case phase_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .phase_eq
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hag', hproto', hst_tw.2.2.2.2.2]; unfold rowPhase; rw [hstay.state]
  case listening_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .listening_eq
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hent', listening_snoc_received_false _ x m hps_some, hstay.state]
  case listen_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .listen_sync
    exact fun h => by rw [hstay.state] at h; cases h
  case syn_sent_syns =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_sent_syns
    exact fun h => by rw [hstay.state] at h; cases h
  case syn_recv_passive =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_recv_passive
    exact fun h => by rw [hstay.state] at h; cases h
  case syn_recv_reopen_log =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_recv_reopen_log
    exact fun h => by rw [hstay.state] at h; cases h
  case syn_recv_listen_carried =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_recv_listen_carried
    exact fun h => by rw [hstay.state] at h; cases h
  case agreed_scaling_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .agreed_scaling_sync
    exact fun _ _ => by
        rw [hstay.agreed, hproto', (peerSyns_snoc_tw_settled hnsyn hsettled).1]
        exact hrmi.agreed_scaling_sync h4t hnsr
  case agreed_sack_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .agreed_sack_sync
    exact fun _ _ h => absurd hstay.state h
  case live_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .live_sync
    exact fun _ =>
        ⟨by rw [hag', hent']; exact connectionLive_snoc_received inc.agreed (entries inc.log)
              inc.start.isReopened x m (hrmi.live_sync h4t).1 hact_stay
              (hst_tw.2.2.2.2.2.trans hph_sync.symm),
         fun h => by rw [hstay.state] at h; cases h⟩
  case state_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .state_sync
    exact fun _ => by
        rw [hag', hproto', hstay.state]
        exact ⟨hst_tw.1, hst_tw.2.1, hst_tw.2.2.1, hst_tw.2.2.2.1⟩
  case fin_called_iff =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .fin_called_iff
    exact fun _ => by
        rw [hstay.send_fin, hent', hstr'.2.2.2.1]; exact hrmi.fin_called_iff h4t
  case fin_sent_iff =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .fin_sent_iff
    exact fun _ => by
        rw [hstay.send_fin, hproto', ourFinSeq_snoc_received]; exact hrmi.fin_sent_iff h4t
  case snd_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .snd_sync
    exact fun _ _ => by
        rw [hag', hproto', hstay.send_iss, hstay.send_una, hstay.send_max]
        exact ⟨by rw [hsnd'.1]; exact hsnd_iss, by rw [hsnd'.2.1]; exact hsnd_una,
          by rw [hsnd'.2.2.1]; exact hsnd_nxt, by rw [hsnd'.2.2.2.1]; exact hsnd_sa,
          hstay.send_max_window_eq.symm, fun h => absurd hstay.state h, fun h => absurd hstay.state h⟩
  case edge_sync => exact fun _ live => absurd hstay.state live
  case unsent_syn_no_syns =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .unsent_syn_no_syns
    exact fun _ heq => by
        rw [hstay.send_max, hstay.send_iss] at heq; omega
  case rcv_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .rcv_sync
    exact fun _ _ => by
        rw [hag', hproto', hstay.recv, hstay.early, sentAcks_snoc_received]
        simp only [hps_some, ↓reduceIte]
        refine ⟨rs, receiveState_snoc_tw hrs hdone hq, hnxt0, hfd0,
          (fun fresh => by rw [hrfin] at fresh; cases fresh),
          by rw [peerFinSeq_snoc_tw hrs hdone hq]; exact hpf0, ?_, ?_, hqb⟩
        · intro w hw y hle hin
          simp only [List.mem_filterMap] at hw
          obtain ⟨sa, hsa, hrw⟩ := hw
          rw [hrx] at hrw
          obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrw
          rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
          change decide ((y - w.1).toNat < w.2) = true at hin
          change decide ((y - UInt32.ofNat row.recv.next.val).toNat <
            row.recv.edge.val - row.recv.next.val) = true
          rw [hw1] at hin
          simp only [decide_eq_true_eq] at hin ⊢
          omega
        · intro sa hsa w hrw
          simp only [List.mem_filterMap] at hsa
          obtain ⟨sa0, hsa0, hrw0⟩ := hsa
          rw [hrx] at hrw0
          obtain ⟨hsa1', hsa2'⟩ := hsa2 sa0 hsa0 sa hrw0
          unfold remainingWindow at hrw
          rw [hsa1'] at hrw
          have hsub_self : (UInt32.ofNat row.recv.next.val - UInt32.ofNat row.recv.next.val).toNat = 0 := by
            change ((UInt32.ofNat row.recv.next.val).toBitVec -
              (UInt32.ofNat row.recv.next.val).toBitVec).toNat = 0
            simp
          simp only [hle_self, ↓reduceIte, hsub_self, Nat.sub_zero] at hrw
          by_cases hpos : 0 < sa.2
          · simp only [hpos, ↓reduceIte] at hrw
            injection hrw with hw_eq
            subst hw_eq
            exact ⟨rfl, hsa2'⟩
          · simp only [hpos, ↓reduceIte] at hrw
            cases hrw
  case window_offered =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .window_offered
    exact fun _ _ => by
      rw [hag', hproto', hstay.recv]
      exact (hrmi.window_offered h4t hnsr).unmoved
        (fun q is => by rw [Option.some.inj (is.symm.trans hrs)]; exact hrn) (peerSyn_snoc_tw hnsyn)
        ((receiveState_snoc_tw hrs hdone hq).trans hrs.symm)
  case rx_ack_window_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .rx_ack_window_sync
    exact fun _ => by
        rw [hrxs, List.filter_append]
        rcases hstay.rx_ack with ⟨hp, hk, hh, hl⟩ | ⟨hnp, hh, hl⟩
        · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [x] := by
            simp [hp, hk]
          rw [hf, List.getLast?_append, hh]
          simp [hl]
        · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
            simp [hnp]
          rw [hf, List.append_nil, hh, hl]; exact hrmi.rx_ack_window_sync h4t
  case rx_urgent_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .rx_urgent_sync
    exact fun _ _ hf => by rw [hstay.recv, hrfin] at hf; cases hf
  case agreed_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .agreed_sync
    exact fun _ _ => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrmi.agreed_sync h4t hnsr
        rw [hag', hstay.agreed, hstay.ends]
        refine ⟨a1, a2, a3, a4, a5, fun hest hcr => ?_⟩
        rw [hproto', hst_tw.2.2.2.2.1] at hest
        rw [hproto', crossingSyns_snoc_tw hnsyn] at hcr
        rw [hproto']
        exact crossingOptionsSettled_snoc_tw hnsyn hsettled (a6 hest hcr)
  case our_syns_ws =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .our_syns_ws
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hproto']
    exact hrmi.our_syns_ws.append (ourSyns_snoc_received_tw _ _)
  case ts_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .ts_sync
    exact fun _ hst => by
        have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [← hstay.agreed]; exact hst
        obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hrmi.ts_sync h4t hst0
        have hsome0 := p1 hnsr
        obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp hsome0
        obtain ⟨-, -, -, -, q5, q6⟩ := p7 tc0 htc0
        rw [hag', hproto', hstay.send_cold, hstay.now]
        refine ⟨fun _ => tsState_isSome_snoc_tw _ _ _ hps_some hsome0, p2, by omega,
          fun t => by simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]; exact p4 t,
          by simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]; exact p5,
          fun t ht => by simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]; exact p6 t ht,
          fun tc htc => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hstay.ts_sync' hst tc htc
        refine ⟨h1, h2, h3, by rw [hstay.now] at h4; exact h4, ?_, ?_⟩
        · rw [hstay.last_ack_sent, hstay.recv]; exact q5
        · rw [hstay.recv, hstay.last_ack_sent]; exact q6
  case settings_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .settings_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hent', hset'.1, hset'.2.1, hset'.2.2.1, hset'.2.2.2.1, hset'.2.2.2.2.1,
      hset'.2.2.2.2.2.1, hset'.2.2.2.2.2.2.1, hset'.2.2.2.2.2.2.2.1, hset'.2.2.2.2.2.2.2.2,
      hstay.nagle, hstay.user_timeout_ms, hstay.keep_alive_ms, hstay.tos, hstay.hop_limit,
      hstay.opened, hstay.settings]
    exact hrmi.settings_sync
  case cong_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .cong_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    intro _ hest
    have hest0 : established inc.agreed inc.proto = true := by
      rw [hag', hproto', hst_tw.2.2.2.2.1] at hest; exact hest
    have previous := hrmi.cong_sync h4t hest0
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory rowRepairHistory at previous ⊢
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, _⟩ := previous
    rw [hag', hent', hproto', congestionNow_snoc_received,
      dupAcks_snoc_tw hiss_some huna_nxt_p hnsyn_i, inRecovery_snoc_tw hiss_some huna_nxt_p hnsyn_i,
      lossEpisode_snoc_tw hiss_some huna_nxt_p hnsyn_i, rtoRecoveryPoint_snoc_tw hiss_some huna_nxt_p hnsyn_i,
      hstay.congestion, hstay.agreed, hstay.ends, hstay.send_una, hstay.send_max, hstay.send_cold,
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, hc9, ?_, ?_, hc12, ?_, ?_⟩
    · intro ep hep
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hc8 ep hep
      exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.received x m])
        (fun e he s n h => by subst h; simp at he)
        e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
    · rcases hstay.rx_ack with ⟨hp, hk, hh, -⟩ | ⟨hnp, hh, -⟩
      · rw [hh]; simp [hp, hk]
      · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
          simp [hnp]
        rw [hf, List.append_nil, hh]; exact hc10
    · intro r hr
      rcases hstay.rx_ack with ⟨hp, hk, -, hl⟩ | ⟨hnp, -, hl⟩
      · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [x] := by
          simp [hp, hk]
        rw [hf, List.getLast?_append] at hr
        simp at hr; subst hr
        rw [← hl, UInt16.toNat_ofNat_of_lt' (by
          have hb := c'.last_rx_ack_window.hBounds; simp [UScalarTy.numBits] at hb; omega)]
      · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
          simp [hnp]
        rw [hf, List.append_nil] at hr
        rw [hl]; exact hc11 r hr
    · dsimp only
      intro _ _ _ _ _ _ y low high _
      rw [huna_max] at low
      exact (Nat.not_lt.mpr low high).elim
    · dsimp only
      intro _ _ _ _ _ _ _
      refine ⟨fun impossible => (impossible hstay.state).elim, ?_⟩
      intro _ _ _ _ _ _ _ y low high _
      rw [huna_max] at low
      exact (Nat.not_lt.mpr low high).elim
  case cubic_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .cubic_sync
    exact fun _ notTimeWait => (notTimeWait hstay.state).elim
  case ecn_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .ecn_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    intro _
    obtain ⟨he1, he2, he3, he4, he5, he6, he7, -, he10⟩ := hrmi.ecn_sync h4t
    have heard := TcpLayerEcnRefused.refusesEcn_of_other
      (TcpLayerEcnRefused.repeatsOpeningSyn_of_synchronized (x := x) hph_sync)
    have hreq := TcpLayerEcnRefused.ecnRequired_snoc_kept (peerSyns_snoc_tw_settled hnsyn hsettled).1 heard
    rw [hag', hproto', hent', hstay.agreed, hstay.ecn_cwr, hstay.ecn_red, hstay.send_una,
      TcpLayerTier1.eceDataEnd_congr hstay.send_fin hstay.send_max,
      TcpLayerTier1.ecnReductionCeiling_congr hstay.send_iss hstay.send_max]
    refine ⟨by rw [ectEver_snoc_received]; exact he1,
      by rw [ecnMayMark_snoc_tw_settled hnsyn hsettled heard]; exact he2,
      by rw [hreq, peerSyn_snoc_tw hnsyn]; exact he3, ?ece,
      by rw [cwrPending_snoc_received]; exact he5,
      fun hc hect => by rw [cwrPending_snoc_received]; rw [ectEver_snoc_received] at hect; exact he6 hc hect,
      fun hlt => by rw [reducedThisWindow_snoc_tw hiss_some huna_nxt_p hnsyn_i]; exact he7 hlt,
      fun h => absurd hstay.state h,
      TcpLayerTopInv.reductionWindow_keep he10 (lastReductionOffset_snoc_received _ _ _ _)
        (sentNew_snoc_received _ _ _ _) (ackedStreamOffset_snoc_tw hiss_some huna_nxt_p hnsyn_i)
        rfl rfl rfl rfl (fun g => Or.imp_right (fun h => by rw [hstay.state] at h; cases h) g)
        (by rw [hstay.send_iss])⟩
    intro on
    have on := on.resolve_right (by rw [hstay.state]; nofun)
    refine ⟨hstay.ecn_ece_imp on, fun hece => ?_⟩
    rw [eceOn_snoc_received]
    rcases hstay.ecn_ece with ⟨hh, -⟩ | ⟨-, -, -, -, hf⟩ | ⟨hh, hnc, heq⟩
    · simp [hh]
    · rw [hf] at hece; cases hece
    · rw [hh]
      have hold : eceOn inc.proto = true := (he4 (.inl on)).mpr (by rw [← heq]; exact hece)
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcp : (x.seg.header.flags.cwr && x.d.action == .process) = true
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hcp
        cases he : row.agreed.ecn
        · have := hopen.ece_ecn_off hcp.2 he; rw [← heq, hece] at this; cases this
        · exact hnc ⟨hcp.2, hcp.1, he⟩
      · simp only [hcp, Bool.false_eq_true, ↓reduceIte]; exact hold
  case owed_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .owed_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    intro _ r hr
    rw [hag', hproto', owedReplies_snoc_tw hph_sync] at hr
    have hold : r ∈ owedReplies inc.agreed inc.proto →
        (∃ n, r = .ack n ∧ c'.ack_owed = true ∧ le32 n (UInt32.ofNat c'.recv.next.val) = true ∧
          (UInt32.ofNat c'.recv.next.val - n).toNat + (c'.recv.edge.val - c'.recv.next.val) <
            2147483648) ∨
        (r = .ackData ∧ c'.ack_owed = true ∧ c'.send.next = c'.send.max ∧
          c'.send.una = c'.send.max ∧ c'.incarnation.resend = conn.Resend.No ∧
          c'.send.iss.val < c'.send.una.val) ∨ (r = .synAck ∧ c'.send.next = c'.send.iss) := by
      intro hr0
      rw [hstay.recv, hstay.send_next, hstay.send_iss, hstay.send_una, hstay.send_max, hstay.resend]
      rcases hrmi.owed_sync h4t r hr0 with ⟨n, h1, h2, h3⟩ | ⟨h1, h2, hsendA⟩ | h3
      · exact Or.inl ⟨n, h1, hstay.ack_owed_mono h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, hstay.ack_owed_mono h2, hsendA⟩)
      · exact Or.inr (Or.inr h3)
    -- the new ACK owes RCV.NXT, whose serial window is the offered window
    have hnew : c'.ack_owed = true →
        (∃ n, Reply.ack x.d.rcvNxt = .ack n ∧ c'.ack_owed = true ∧
          le32 n (UInt32.ofNat c'.recv.next.val) = true ∧
          (UInt32.ofNat c'.recv.next.val - n).toNat + (c'.recv.edge.val - c'.recv.next.val) <
            2147483648) := fun ha =>
      ⟨x.d.rcvNxt, rfl, ha, by rw [hstay.recv, hrx]; exact hle_self,
        by rw [hstay.recv, hrx]; exact TcpLayerTopInv.owedWindow_self _ _ hen⟩
    rcases hact_stay with ha | ha | ha
    · simp only [ha] at hr; exact hold hr
    · simp only [ha, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hold hr
      · exact Or.inl (hnew (hstay.ack_owed_reply ha))
    · simp only [ha] at hr
      split_ifs at hr with hv
      · simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hold hr
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hv
          exact Or.inl (hnew (hstay.ack_owed_outside ha hv.1 hv.2))
      · exact hold hr
  case path_room =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .path_room
    exact fun e he t n hpm => by
        rw [hproto'] at he
        rcases List.mem_append.mp he with h | h
        · exact hrmi.path_room e h t n hpm
        · simp only [List.mem_singleton] at h; subst h
          rcases hpm with h | h <;> cases h
  case syn_unacked_no_text =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_unacked_no_text
    exact fun _ _ h => by rw [hstay.state] at h; cases h
  case syn_ack_peer_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_ack_peer_sync
    exact fun _ h => by rw [hstay.state] at h; cases h
  case ecn_setup_syn_ack =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .ecn_setup_syn_ack
    exact fun _ _ h => by
        exfalso; rw [hstay.send_una, hstay.send_iss, huna_max] at h
        have := congrArg UScalar.val h; omega
  case urgent_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .urgent_sync
    exact fun _ => by
        have h0 := hrmi.urgent_sync h4t
        rw [hent', TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx, hag', hproto',
          ackedStreamOffset_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i, hstay.send_cold,
          hstay.send_iss]
        exact h0
  case alive_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .alive_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    intro _
    obtain ⟨al1, al2, _⟩ := hrmi.alive_sync h4t
    rw [hag', hproto', hent']
    by_cases hp : x.d.action = .process
    · have hk0 : keepAlivesUnanswered inc.agreed (entries inc.log ++ [.received x m]) = 0 := by
        unfold keepAlivesUnanswered
        rw [prefixes_append_singleton, List.foldl_append]
        simp [hp]
      have hl0 : lastKeepAliveTime inc.agreed (entries inc.log ++ [.received x m]) = none := by
        unfold lastKeepAliveTime
        rw [prefixes_append_singleton, List.foldl_append]
        simp [hp]
      rw [hk0, hl0, TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
      refine ⟨?_, fun hon => ?_, fun active => (active hstay.state).elim,
        fun active => (active hstay.state).elim, .of_ineligible (by rw [hstay.state]; rfl)⟩
      · rcases hstay.alive with ⟨-, -, h0, -⟩ | ⟨hoff, h0, -⟩
        · rw [h0]; simp
        · rw [h0, hopen.probes_idle_off hp (hoff hp)]; simp
      · rcases hstay.alive with ⟨-, -, -, hlh, hkf, -⟩ | ⟨hoff, -⟩
        · rw [hlh, hkf]
          have hon0 : row.idle = conn.Idle.On := by rw [← hstay.idle]; exact hon
          obtain ⟨b1, b2, -⟩ := al2 hon0
          refine ⟨fun r hr => ?_, fun r hr => ?_, fun t0 ht0 => by cases ht0⟩
          · rcases List.mem_append.mp hr with hr | hr
            · have := b1 r hr; omega
            · simp only [List.mem_filter, List.mem_singleton] at hr; exact le_of_eq (by rw [hr.1, hxt])
          · rcases List.mem_append.mp hr with hr | hr
            · have := b2 r hr; omega
            · simp only [List.mem_filter, List.mem_singleton] at hr; exact le_of_eq (by rw [hr.1, hxt])
        · rw [hstay.idle, hoff hp] at hon; cases hon
    · rw [TcpLayerTopDataArriveRfcCore.keepAlivesUnanswered_snoc_nonProcess _ _ _ hp,
        TcpLayerTopDataArriveRfcCore.lastKeepAliveTime_snoc_nonProcess _ _ _ hp,
        TcpLayerTopDataArriveRfcCore.rxs_process_snoc_nonProcess _ _ hp]
      rcases hstay.alive with ⟨h, -⟩ | ⟨-, hpr, hlh, hkf, -⟩
      · exact absurd h hp
      · rw [hpr, hlh, hkf, hstay.idle]
        exact ⟨al1, al2, fun active => (active hstay.state).elim,
          fun active => (active hstay.state).elim, .of_ineligible (by rw [hstay.state]; rfl)⟩
  case ack_allowance_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .ack_allowance_sync
    exact fun _ _ => by
        obtain ⟨k1, k2, k3⟩ := hrmi.ack_allowance_sync h4t hnsr
        rw [hag', hproto', ackAllowance_snoc_received, hstay.recv]
        cases held : x.replyWithheld
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, fun h => by simp at h, fun _ => Or.inl (by split <;> omega)⟩
          split
          · next h => rw [k2 h]; simp
          · omega
        · simp only [↓reduceIte]
          refine ⟨k1, k2, fun owed => ?_⟩
          have before : 0 < (ackAllowance inc.agreed inc.proto).1 ∨
              (owedReplies inc.agreed inc.proto).any Reply.isAck = true ∨
              OfferOpens row := by
            rcases hstay.ack_owed_withheld held owed with old | armed
            · exact k3 old
            · exact Or.inl (Nat.lt_of_lt_of_le (hrmi.ack_timer_unacked h4t hnsr armed) k1)
          rcases before with credit | reply | opens
          · exact Or.inl credit
          · refine Or.inr (Or.inl ?_)
            rw [hkept_replies held]
            exact reply
          · refine Or.inr (Or.inr ?_)
            unfold OfferOpens at opens ⊢
            rw [hstay.recv, hstay.recv_buffer, hstay.agreed]
            exact opens
  case ack_owed_read =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .ack_owed_read
    exact fun _ _ howedNow h0 hnoAck => by
        rw [hag', hproto'] at h0
        cases held : x.replyWithheld
        · have := ackAllowance_snoc_received_pos inc.agreed inc.proto x held
          omega
        · rw [ackAllowance_snoc_received, held] at h0
          simp only [↓reduceIte] at h0
          rw [hag', hproto', hkept_replies held] at hnoAck
          rw [hent']
          rcases hstay.ack_owed_withheld held howedNow with old | armed
          · exact readSinceAck_append (by simp [AckSend]) (hrmi.ack_owed_read h4t hnsr old h0 hnoAck)
          · have := hrmi.ack_timer_unacked h4t hnsr armed
            have := (hrmi.ack_allowance_sync h4t hnsr).1
            omega
  case ack_timer_unacked =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .ack_timer_unacked
    exact fun _ _ hne => by
        rw [hstay.recv]
        rcases hstay.ack_eq_or_owed with h | ⟨h, -, -⟩
        · rw [h] at hne; exact hrmi.ack_timer_unacked h4t hnsr hne
        · exact absurd h hne
  case syn_probe_unanswered =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_probe_unanswered
    exact fun _ h => by
        exfalso; rw [hstay.send_una, hstay.send_iss, huna_max] at h
        have := congrArg UScalar.val h; omega
  case tw_una_max =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .tw_una_max
    exact fun _ => ⟨by rw [hstay.send_una, hstay.send_max]; exact huna_max,
      hstay.idle_far.2.2.2.elim id (fun kept => kept.trans (hrmi.tw_probe_clear htw))⟩
  case tw_retransmit_clear =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .tw_retransmit_clear
    exact fun _ => hstay.retx_eq_or_far.elim
        (fun kept => kept.trans (hrmi.tw_retransmit_clear htw)) id
  case settings_reads =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .settings_reads
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hent']
    exact settingsReads_of_append (by simp [Entry.setting]) (hstay.settings) hrmi.settings_reads
  case retrans_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .retrans_sync
    exact fun _ hlt => by
        rw [hstay.send_una, hstay.send_max, huna_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  case window_probe_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .window_probe_sync
    exact .of_timeWait hstay.state
  case rto_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .rto_sync
    exact fun _ => by
        rw [hag', hent', hstay.rtt]
        exact TcpLayerRtoWhole.stored_kept
          (rtoAfter_snoc_tw _ (by rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received _ x m]; exact hst_tw.2.2.2.2.1))
          (by simp [Entry.isRtt]) (hrmi.rto_sync h4t)
  case retrans_timer_ge_lastSend =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .retrans_timer_ge_lastSend
    exact fun _ _ hlt => by
        rw [hstay.send_una, hstay.send_max, huna_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  case last_send_rto =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .last_send_rto
    exact fun _ _ y _ _ hout _ => by
        rw [hag', hproto'] at hout
        unfold outstanding inRange32 at hout
        rw [hsnd'.2.1, hsnd'.2.2.1] at hout
        rw [huna_nxt_p, UInt32.sub_self, UInt32.toNat_zero] at hout
        cases distance : SerialArithmetic.distance SerialArithmetic.tcpBits
            (sndState inc.agreed inc.proto).nxt.toNat y.toNat <;> simp [distance] at hout
  case karn_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .karn_sync
    exact fun _ => by
        have hk0 := hrmi.karn_sync h4t
        rw [hstay.karn, hstay.send_una, hstay.send_max]
        refine ⟨fun ha => by have h1 := (hk0.1 ha).1; have h2 := (hk0.1 ha).2.1; rw [huna_max] at h1; omega,
          fun _ _ _ _ _ _ _ _ _ _ y hge hlt => by rw [huna_max] at hge; omega⟩
  case sent_before =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .sent_before
    exact fun _ y h1 h2 => by
        rw [htext_eq] at h1 h2
        rw [hstay.send_buf_len, hstay.send_una] at h2
        rw [hag', hproto', hstay.send_max,
          sentBefore_snoc_tw (UInt32.ofNat y) (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i]
        exact hrmi.sent_before h4t y h1 h2
  case written_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .written_eq
    exact fun _ => by
        rw [hag', hent', hstr'.2.2.1, sentNew_snoc_received, htext_eq, hstay.send_buf_len, hstay.send_max]
        exact hrmi.written_eq h4t
  case send_buf_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .send_buf_bytes
    exact fun _ => by
        rw [hent', hstr'.1, htext_eq, hstay.send_fin, hstay.send_una, hstay.send_iss, hstay.send_buf_len]
        obtain ⟨hlen0, hbytes0⟩ := hrmi.send_buf_bytes h4t
        refine ⟨hlen0, fun k hk => ?_⟩
        rw [hstay.send_buf_byte (bufLaw laws) k]
        exact hbytes0 k hk
  case recv_buf_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .recv_buf_bytes
    exact fun _ _ => by
        have hrb0 := hrmi.recv_buf_bytes h4t hnsr
        rw [hag', hent', hproto', hstr'.2.1, hstay.recv, hstay.recv_buf_len, hstay.recv_cold_urg, hstay.recv_cold_cons,
          rcvdData_snoc_tw hrs hdone hq]
        refine ⟨hrb0.1, hrb0.2.1, hrb0.2.2.1, fun held k hk => ?_⟩
        rw [hstay.recv_buf_byte (bufLaw laws) k]
        obtain ⟨hp0, ha0⟩ := hrb0.2.2.2 (fun gone => held ⟨hstay.orphaned.trans gone.1, .inl hstay.state⟩) k hk
        refine ⟨?_, acceptedBytes_snoc_sub ha0⟩
        unfold peerOctets at hp0 ⊢
        rw [recvOctets_snoc_tw_stream hrs hdone hq]; exact hp0
  case recv_early_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .recv_early_bytes
    exact fun _ _ r hr p hp1 hp2 => by
        have hre0 := hrmi.recv_early_bytes h4t hnsr
        rw [hstay.early] at hr
        rw [hstay.recv, hstay.recv_buf_len]
        intro k b
        have hb : b = ringByteAt (bufLaw laws) row.recv_buffer k :=
          hstay.recv_buf_byte (bufLaw laws) k
        rw [hb]
        obtain ⟨hlk, hab⟩ := hre0 r hr p hp1 hp2
        have hmem_q : rs.queued.contains (UInt32.ofNat p) = true :=
          recvOctets_held_lookup_mem_queued hrs hlk
        rw [hag', hproto']
        exact ⟨by rw [recvOctets_snoc_tw_held_lookup hrs hdone hq hmem_q]; exact hlk, acceptedBytes_snoc_sub hab⟩
  case kept_fin_backed =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .kept_fin_backed
    exact fun _ active => by
        have done : c'.recv.fin = true := by rw [hstay.recv, hrfin]
        simp [keptPeerFin, done] at active
  case rx_urgent_floor =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .rx_urgent_floor
    exact fun _ _ hf => by rw [hstay.recv, hrfin] at hf; cases hf
  case crossing_offers =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .crossing_offers
    exact fun _ _ hcr hset => by
        rw [hproto', crossingSyns_snoc_tw hnsyn] at hcr
        rw [hproto'] at hset
        have settled := crossingOptionsSettled_snoc_tw hnsyn hsettled (hsettled hcr)
        rw [hset] at settled
        cases settled
  case syn_recv_crossing_offer =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_recv_crossing_offer
    exact fun h _ => by rw [hstay.state] at h; cases h
  case early_fin_below_edge =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .early_fin_below_edge
    exact fun _ hf => by rw [hstay.recv, hrfin] at hf; cases hf
  case syn_unacked_syn_acks =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_unacked_syn_acks
    exact fun _ h _ _ _ _ => by
        exfalso; rw [hstay.send_una, hstay.send_iss, huna_max] at h
        have := congrArg UScalar.val h; omega
  case syn_ack_ts_stamps =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_ack_ts_stamps
    exact TcpLayerTopInv.syn_ack_ts_stamps_of_live hrmi.syn_ack_ts_stamps h4t (by rw [hstay.state]; intro h; cases h) (by rw [hstay.agreed]) (by rw [hproto', ourSyns_snoc_received_tw])
  case syn_ack_ts_offer =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .syn_ack_ts_offer
    exact fun _ h _ _ _ _ => by
        exfalso; rw [hstay.send_una, hstay.send_iss, huna_max] at h
        have := congrArg UScalar.val h; omega
  case unacked_rx_le =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .unacked_rx_le
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hproto']
    exact TcpLayerTopInv.unackedRxLe_append hrmi.unacked_rx_le (fun _ => h4t)
      (fun h => by rw [hstay.state] at h; cases h)
      (fun _ => ⟨hag', Nat.le_of_eq (by rw [hstay.recv]), Nat.le_of_eq (by rw [hstay.recv])⟩)
      (fun h => by rw [hstay.state] at h; cases h)
      (fun _ j rx q _ hx hn _ _ => by
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            TcpProtoSpec.Event.received.injEq] at hx
          subst hx
          have htake : (inc.proto ++ [TcpProtoSpec.Event.received x]).take
              (inc.proto.length + 0) = inc.proto := by simp
          have hnf : TcpProtoSpec.needsAck inc.agreed inc.proto x = false := by
            unfold TcpProtoSpec.needsAck TcpProtoSpec.receiveArrival
            rw [hrs]
            cases ht : x.taken
            · rfl
            · have hself : TcpProtoSpec.lt32 rs.next rs.next = false := by
                rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
                unfold TcpProtoSpec.Before.lt32
                simp
              simp [ht, hdone, hself]
          rw [htake, hag', hnf] at hn
          cases hn
        | succ j => simp at hx)
  case stream_closed =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .stream_closed
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    show StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc'.log)
    rw [hent']
    have htwL : twLive inc.agreed (proj (entries inc.log ++ [.received x m])) = true := by
      have hp : proj (entries inc.log ++ [.received x m]) = inc.proto ++ [.received x] := by
        rw [← hent']; exact hproto'
      have hi : (sndState inc.agreed inc.proto).iss.isSome = true := hiss_some
      rw [hp]; unfold twLive; rw [hst_tw.1, hsnd'.1, hi]; rfl
    refine hrmi.stream_closed.append_ok ?_ (fun _ => htwL)
    intro j e hj
    rcases j with _ | j <;> simp at hj
    subst hj
    right; right; right; left
    exact TcpLayerTopStreamClosed.rxClosed_of_timeWait
      (by rw [TcpLayerTopStreamClosed.take_len_add]; simpa using
        acksNew_tw_false hiss_some huna_nxt_p hnsyn_i) htwL
  case early_last_newest =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .early_last_newest
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    refine TcpLayerTopSackNewest.earlyLastNewest_of_none fun y hy _ => ?_
    rw [hproto'] at hy
    change newestOctet inc.agreed (inc.proto ++ [.received x]) y = true at hy
    rw [TcpLayerTopSackNewest.newestOctet_snoc_received_finDone _ _ x hrs hfinAt hps_some hrn] at hy
    cases hy
  case ka_owed_rxs_due =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .ka_owed_rxs_due
    exact fun _ ho => by
      have hno := hstay.idle_far.2.2.2.elim id (fun kept => kept.trans (hrmi.tw_probe_clear htw))
      rw [hno] at ho
      cases ho
  case invalid_ack_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .invalid_ack_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact fun _ rb k => by rw [hag', hproto']; exact hstay.invalid_ack_sync rb k
  case passive_binding_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .passive_binding_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    have hl : listens inc'.log = listens inc.log := by
      unfold listens
      rw [hent', TcpLayerTopDataGeneralGoAdvCong.lastCall_append_noUser _ _ _
        (by intro e he t c h; subst h; simp at he)]
    rw [hl, hawaits, hstay.listener_port, hstay.bound]
    exact hrmi.passive_binding_sync
  case release_orphaned =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ c' inc' .release_orphaned
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [TcpLayerLogReleased.releasedIn_of_entries_noUser hent'
      (by intro e he t c h; subst h; simp at he), hstay.orphaned, hstay.ended]
    exact hrmi.release_orphaned
end TcpLayerTopCloseArriveTimeWait
