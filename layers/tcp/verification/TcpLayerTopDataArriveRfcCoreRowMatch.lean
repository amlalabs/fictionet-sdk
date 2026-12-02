import TcpLayerTopStreamClosed
import TcpLayerTopDataArrivePrep
import TcpLayerTopDataReclaimCore
import TcpLayerTopDataRfcHostRx
import TcpLayerTopDataRfcReact
import TcpLayerTopDataRfcLossHost
import TcpProtoSpec.Progress
import TcpLayerTopDataArriveRfcCoreEndpoint

/-! # TcpLayerTopDataArriveRfcCore: RowMatchesInc kept by a non-process open-row arrival -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataKept TcpLayerTopDataTake
open TcpLayerTopDataUserHelpers TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcHostRx TcpLayerTopDataRelOnTime TcpLayerTopDataAlign
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore
open TcpLayerAcceptable (lifted dist)
open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)

/-! ## `RowMatchesInc` preservation for non-process open-row arrivals -/

theorem rowMatchesInc_snoc_nonProcess_open {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hft : HasFourTuple row.state)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hact : IsNonProcessReply x.d.action)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648)
    (hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826)
    (hrwin : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hrn : row.state ≠ .SynSent → ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next)
    (hack_mono : row.ack_owed = true → row'.ack_owed = true)
    (hreply_ack : x.d.action = .replyAck → row'.ack_owed = true ∧ row.state ≠ .SynSent)
    -- Unchanged row fields:
    (hstate : row'.state = row.state)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hsend : row'.send = row.send)
    (hrecv : row'.recv = row.recv)
    (hsendBuf : row'.send_buffer = row.send_buffer)
    (hrecvBuf : row'.recv_buffer = row.recv_buffer)
    (hearly : row'.early = row.early)
    (hsettings : row'.settings = row.settings)
    (hrcold : row'.recv_cold = row.recv_cold)
    (hscold : row'.send_cold = row.send_cold)
    (hagreed : row'.agreed = row.agreed)
    (hnagle : row'.nagle = row.nagle)
    (hretrans : row'.retrans = row.retrans)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (htos : row'.tos = row.tos)
    (hhop : row'.hop_limit = row.hop_limit)
    (hopened : row'.opened = row.opened)
    (hreopen : row'.reopen = row.reopen)
    (hcong : row'.congestion = row.congestion)
    (hcc : row'.cc = row.cc)
    (hkarn : row'.karn = row.karn)
    (htimers : row'.timers = row.timers)
    (hrtt : row'.rtt = row.rtt)
    (hidle : row'.idle = row.idle)
    (hprobes : row'.probes_unanswered = row.probes_unanswered)
    (hprobe_ans : row'.probe_answered = row.probe_answered)
    (hlast_heard : row'.last_heard = row.last_heard)
    (hka_from : row'.keep_alive_from = row.keep_alive_from)
    (hka_owed : row'.keep_alive_owed = row.keep_alive_owed)
    (hlast_ka : row'.last_keep_alive = row.last_keep_alive)
    (hout_since : row'.outstanding_since = row.outstanding_since)
    (hoffer_ts : row'.offer_timestamps = row.offer_timestamps)
    (hecn_en : row'.ecn.enabled = row.ecn.enabled)
    (hhas_rxw : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast_rxw : row'.last_rx_ack_window = row.last_rx_ack_window)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (hecn_cwr : row'.ecn.cwr_owed = row.ecn.cwr_owed)
    (hecn_red : row'.ecn.reduced_until = row.ecn.reduced_until)
    (hecn_hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hts_sync' : row'.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row'.last_ack_sent.val ∧
        tc.lastRecordMs = row'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row'.now.val - row'.recv_cold.ts_recent_at.val) ∧
        row'.last_ack_sent.val ≤ row'.recv.next.val ∧
        row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ row'.ecn.ece_owed = true) :
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
    RowMatchesInc lwB lwE (l ++ [ev]) nm row' inc' := by
  intro ev inc'
  have hne := isNonProcessReply_ne_process hact
  have hnot_lis : row.state ≠ .Listen := fun h => by rw [h] at hft; exact False.elim hft
  have hlog_eq : inc'.log = inc.log ++ [.entry (.received x m)] := by
    show inc.carried ++ (inc.own ++ [.entry (.received x m)]) = (inc.carried ++ inc.own) ++ [.entry (.received x m)]
    rw [List.append_assoc]
  have hent_eq : entries inc'.log = entries inc.log ++ [.received x m] := by
    rw [hlog_eq, entries_snoc_entry]
  have hproto_eq : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hent_eq, proj_snoc_received]
  have hobs := settings_observers_snoc_rx tcpEndpointConfig (entries inc.log) x m hact
  have hcong_obs := cong_observers_snoc_nonProcess inc.agreed (entries inc.log) x m hne
  have hstr_obs := stream_calls_snoc_rx inc.agreed (entries inc.log) x m
  have hst_flags := state_flags_snoc_nonProcess_gen inc.agreed inc.proto x hne hq
  have hecn_obs := ecn_observers_snoc_nonProcess inc.agreed inc.proto x hne hnc
  have hrr := retrans_rto_snoc_nonProcess tcpEndpointConfig.rto inc.agreed (entries inc.log) x m hne
  -- The arrival is a `.received` entry on `nm`, never an OPEN: no record's awaited bound changes.
  have hawait : awaitsAt nm (toHostLog (l ++ [ev])) = awaitsAt nm (toHostLog l) := by
    simp only [toHostLog_append, ev, toHostLog]
    exact awaitsAt_snoc_nonOpen nm nm (toHostLog l) _ rfl
  refine
    { in_names := by
        rw [toHostLog_append, names_append]
        exact List.mem_append_left _ hm.in_names
      not_ended := by rw [hproto_eq, ended_snoc_nonProcessReply _ _ hact]; exact hm.not_ended
      not_awaiting_rst := by rw [hproto_eq]; exact awaitingRstClose_snoc_nonProcessReply _ _ hact
      not_pending_abort := by rw [hproto_eq]; exact pendingAbort_snoc_rx _ _ _
      no_abort_call := by rw [hent_eq, hobs.2.2.2.2.2.2.2.2.2.2.2]; exact hm.no_abort_call
      no_owed_rst := by rw [hproto_eq]; exact no_owed_rst_snoc_nonProcessReply _ _ _ hact hm.no_owed_rst
      no_pending_obl := by rw [hent_eq]; exact noPendingEndpointObligations_snoc_nonProcessReply _ _ _ _ _ _ hact hflt hm.no_pending_obl
      sent_le_now := fun t0 ht0 => by
        rw [hproto_eq, bytesSent_snoc_rx, bytesSent_snoc_rx]
        exact (hm.sent_le_now t0 (Nat.le_trans hnow_ge ht0)).trans
          (hm.sent_le_now row'.now.val hnow_ge).symm
      pair_eq := fun _ => by rw [hends]; exact hm.pair_eq hft
      phase_eq := by
        rw [hproto_eq, phase_snoc_nonProcess _ _ _ hne]
        show phase inc.agreed inc.proto = rowPhase row'
        rw [hm.phase_eq]; unfold rowPhase; rw [hstate, hsend]
      listening_eq := by rw [hent_eq, hobs.2.2.2.2.2.2.2.2.2.1, hstate]; exact hm.listening_eq
      listen_sync := fun hs => absurd (hstate ▸ hs) hnot_lis
      syn_sent_syns := fun hss => by
        unfold TcpLayerUser.connSynTimestampOffer
        rw [hproto_eq, ourSyns_snoc_received, hagreed, hscold, hoffer_ts, hecn_en, hrecvBuf]
        exact hm.syn_sent_syns (hstate ▸ hss)
      syn_recv_passive := fun hsr => by
        rw [hproto_eq, passiveOpen_snoc_nonProcess _ _ hne, hopened, hreopen]
        exact hm.syn_recv_passive (hstate ▸ hsr)
      syn_recv_reopened := fun hsr hre => by
        rw [hreopen]; exact hm.syn_recv_reopened (hstate ▸ hsr) hre
      syn_recv_listen_carried := fun hsr hop hftw => by
        have hsr0 : row.state = .SynReceived := hstate ▸ hsr
        have hph_snoc : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
          rw [entries_snoc_entry, proj_snoc_received, phase_snoc_nonProcess _ _ _ hne]
          show phase inc.agreed inc.proto ≠ .start
          rw [hm.phase_eq]; unfold rowPhase; rw [hsr0]; dsimp only; decide
        have hlc : listenCarried inc.agreed inc'.log = listenCarried inc.agreed inc.log := by
          rw [hlog_eq]
          exact listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by cases h)
        rw [show inc'.agreed = inc.agreed from rfl, hlc, hbound, hends, hawait]
        exact hm.syn_recv_listen_carried hsr0 (hopened ▸ hop) (hreopen ▸ hftw)
      syn_recv_not_resumed := fun hsr => hm.syn_recv_not_resumed (hstate ▸ hsr)
      syn_recv_crossing_offer := TcpLayerTopInv.synRecvCrossingOffer_of_same hm.syn_recv_crossing_offer hstate
        (by rw [hscold])
        (by unfold TcpLayerUser.connSynTimestampOffer; rw [hscold, hoffer_ts])
        (by rw [hproto_eq, ourSyns_snoc_received])
      path_room := fun e he t n hpm => by
        rw [hproto_eq, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hm.path_room e he t n hpm
        · rcases hpm with h | h <;> cases h
      early_fin_below_edge := fun _ hrf => by
        simpa only [hrecv, hrcold, hstate] using hm.early_fin_below_edge hft (hrecv ▸ hrf)
      syn_sent_edge := fun hss => by rw [hrecv]; exact hm.syn_sent_edge (hstate ▸ hss)
      syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_same hm hstate (by rw [hagreed]) (by rw [hproto_eq, ourSyns_snoc_received])
      syn_unacked_fin_sent := fun hft' huna hfw => by
        rw [hsend]
        exact hm.syn_unacked_fin_sent (hstate ▸ hft') (hsend ▸ huna) (hstate ▸ hfw)
      syn_unacked_syn_acks := fun hft' huna hns hcr => by
        have hcr0 : crossingSyns inc.proto = false := by
          rw [hproto_eq, crossingSyns_snoc_nonProcess _ _ hne] at hcr; exact hcr
        rw [hproto_eq, ourSyns_snoc_received, hagreed]
        exact hm.syn_unacked_syn_acks (hstate ▸ hft') (hsend ▸ huna) (hstate ▸ hns) hcr0
      syn_ack_ts_offer := syn_ack_ts_offer_of_append hm hstate (by rw [hagreed]) (by rw [hsend])
        (by rw [hsend]) (by rw [hproto_eq, ourSyns_snoc_received])
        (by rw [hproto_eq]; exact peerInitialSyn_snoc_of (fun y hy => by cases hy; simp [hne])) ⟨_, hent_eq⟩
      stream_closed := hm.stream_closed.append_eq rfl hent_eq
        (by intro e he; rw [List.mem_singleton] at he; subst he
            exact TcpLayerTopDataArriveRfcCore.isNonProcessReply_ne_process hact)
      unacked_rx_le := unackedRxLe_quiet hm.unacked_rx_le (fun h => hstate ▸ h) (fun h => hstate ▸ h)
        (fun _ => ⟨rfl, Nat.le_of_eq (congrArg (fun r => r.next.val) hrecv.symm),
          Nat.le_of_eq (congrArg (fun r => r.edge.val) hrecv)⟩) [.received x] hproto_eq (fun r hr => by
          simp only [List.mem_singleton, TcpProtoSpec.Event.received.injEq] at hr
          subst hr
          unfold TcpProtoSpec.Rx.taken
          simp [hne])
      syn_unacked_no_text := fun hft' huna hfw => by
        rw [hsendBuf]
        exact hm.syn_unacked_no_text (hstate ▸ hft') (hsend ▸ huna) (hstate ▸ hfw)
      agreed_scaling_sync := fun _ hne_ss => by
        rw [hproto_eq, peerSyns_snoc_nonProcess _ _ hne hnc, hagreed]
        exact hm.agreed_scaling_sync hft (hstate ▸ hne_ss)
      agreed_sack_sync := fun _ hne_ss htw => by
        rw [hproto_eq, TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inr hne), ourSyns_snoc_received, hagreed]
        exact hm.agreed_sack_sync hft (hstate ▸ hne_ss) (hstate ▸ htw)
      repair_sack_sync := fun _ => by rw [hcong, hagreed]; exact hm.repair_sack_sync hft
      live_sync := fun _ => by
        obtain ⟨hl1, hl2⟩ := hm.live_sync hft
        exact ⟨by rw [hent_eq, connectionLive_snoc_nonProcessReply _ _ _ _ _ hact]; exact hl1,
               fun hss => by rw [hlog_eq, listens_snoc_rx]; exact hl2 (hstate ▸ hss)⟩
      state_sync := fun _ => by
        rw [hproto_eq, hst_flags.1, hst_flags.2.1, hst_flags.2.2.1, hst_flags.2.2.2, hstate]
        exact hm.state_sync hft
      fin_called_iff := fun _ => by rw [hsend, hent_eq, hobs.2.2.2.2.2.2.2.2.2.2.1]; exact hm.fin_called_iff hft
      fin_in_closing := fun hc => by rw [hsend]; exact hm.fin_in_closing (hstate ▸ hc)
      fin_sent_iff := fun _ => by rw [hsend, hproto_eq, ourFinSeq_snoc_rx]; exact hm.fin_sent_iff hft
      snd_sync := fun _ hiss => by
        rw [hproto_eq, sndState_snoc_nonProcess _ _ _ hne, hsend, hstate, hrecv,
          TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inr hne)]
        exact hm.snd_sync hft (hsend ▸ hiss)
      unsent_syn_no_syns := fun _ hmax => by
        rw [hproto_eq, ourSyns_snoc_received, hsend, hrecv,
          TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inr hne)]
        exact hm.unsent_syn_no_syns hft (hsend ▸ hmax)
      rcv_sync := fun _ hne_ss => by
        have hne_ss0 : row.state ≠ .SynSent := hstate ▸ hne_ss
        obtain ⟨rs, hrs, hnext, hfinD, hfinN, hpf, hsa1, hsa2, hqu⟩ := hm.rcv_sync hft hne_ss0
        have hfinRead (fresh : row.recv.fin = false) : rs.fin = keptPeerFin row' := by
          simpa only [keptPeerFin, hrecv, hrcold] using hfinN fresh
        rw [hproto_eq, receiveState_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
            peerFinSeq_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs), sentAcks_snoc_rx, hrecv, hearly]
        refine ⟨rs, rfl, hnext, hfinD, hfinRead, hpf, ?_, ?_, hqu⟩
        · intro w hw y hle hin
          by_cases hps : (peerSyn inc.proto).isSome = true
          · simp only [hps, ↓reduceIte, List.mem_filterMap] at hw
            obtain ⟨sa, hsa, hrw⟩ := hw
            rw [hrn hne_ss0 rs hrs, hnext] at hrw
            obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrw
            rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
            change decide ((y - w.1).toNat < w.2) = true at hin
            change decide ((y - UInt32.ofNat row.recv.next.val).toNat < row.recv.edge.val - row.recv.next.val) = true
            rw [hw1] at hin
            simp only [decide_eq_true_eq] at hin ⊢
            omega
          · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hw
            exact hsa1 w hw y hle hin
        · intro sa hsa w hrw
          by_cases hps : (peerSyn inc.proto).isSome = true
          · simp only [hps, ↓reduceIte, List.mem_filterMap] at hsa
            obtain ⟨sa0, hsa0, hrw0⟩ := hsa
            rw [hrn hne_ss0 rs hrs, hnext] at hrw0
            obtain ⟨hsa1', hsa2'⟩ := hsa2 sa0 hsa0 sa hrw0
            unfold remainingWindow at hrw
            rw [hsa1'] at hrw
            have hle_self : le32 (UInt32.ofNat row.recv.next.val) (UInt32.ofNat row.recv.next.val) = true := by
              simp [le32]
            have hsub_self : (UInt32.ofNat row.recv.next.val - UInt32.ofNat row.recv.next.val).toNat = 0 := by
              change ((UInt32.ofNat row.recv.next.val).toBitVec - (UInt32.ofNat row.recv.next.val).toBitVec).toNat = 0
              simp
            simp only [hle_self, ↓reduceIte, hsub_self, Nat.sub_zero] at hrw
            by_cases hpos : 0 < sa.2
            · simp only [hpos, ↓reduceIte] at hrw
              injection hrw with hw_eq
              subst hw_eq
              exact ⟨rfl, hsa2'⟩
            · simp only [hpos, ↓reduceIte] at hrw
              cases hrw
          · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hsa
            exact hsa2 sa hsa w hrw
      rx_ack_window_sync := fun _ => by
        rw [hproto_eq, rxs_process_ack_snoc_nonProcess _ _ hne, hhas_rxw, hlast_rxw]
        exact hm.rx_ack_window_sync hft
      rx_urgent_sync := fun _ hne_ss hnf => by
        rw [hproto_eq, hent_eq, rcvUpOffset_snoc_nonProcess _ _ _ hne, hstr_obs.2.2.2, hrecv, hrcold]
        exact hm.rx_urgent_sync hft (hstate ▸ hne_ss) (hrecv ▸ hnf)
      early_above_next := fun _ => by
        rw [hrecv, hearly]; exact hm.early_above_next hft
      kept_fin_backed := fun _ => by
        simpa only [keptPeerFin, hrecv, hrcold, hearly] using hm.kept_fin_backed hft
      rx_urgent_floor := fun _ hne_ss hnf => by
        rw [hproto_eq, hent_eq, rcvUpOffset_snoc_nonProcess _ _ _ hne, hstr_obs.2.2.2, hrecv, hrcold]
        exact hm.rx_urgent_floor hft (hstate ▸ hne_ss) (hrecv ▸ hnf)
      agreed_sync := fun _ hne_ss => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.agreed_sync hft (hstate ▸ hne_ss)
        rw [hagreed, hends, hproto_eq, established_snoc_nonProcess _ _ _ hne,
            crossingSyns_snoc_nonProcess _ _ hne]
        refine ⟨a1, a2, a3, a4, a5, fun hest hcr => ?_⟩
        unfold crossingOptionsSettled
        rw [crossingAckSeen_snoc_nonProcess _ _ hne, ourSyns_snoc_received,
            peerSyns_snoc_nonProcess _ _ hne hnc]
        exact a6 hest hcr
      our_syns_ws := fun hcr => by
        have hcr0 : crossingSyns inc.proto = false := by
          rw [hproto_eq, crossingSyns_snoc_nonProcess _ _ hne] at hcr; exact hcr
        rw [hproto_eq, ourSyns_snoc_received]; exact hm.our_syns_ws hcr0
      ts_sync := fun _ hs => by
        obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := hm.ts_sync hft (hagreed ▸ hs)
        rw [hproto_eq, hscold]
        refine ⟨fun hne_ss => tsState_isSome_snoc_nonProcess _ _ _ hne (p1 (hstate ▸ hne_ss)),
          p2, Nat.le_trans p3 hnow_ge,
          fun t0 => by simp only [bytesSent_snoc_rx]; exact p4 t0,
          by simp only [bytesSent_snoc_rx]; exact p5,
          fun t0 ht0 => by simp only [bytesSent_snoc_rx]; exact p6 t0 ht0,
          hts_sync' hs⟩
      settings_sync := by
        obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hm.settings_sync
        rw [hent_eq]
        exact ⟨by rw [hobs.1, hnagle]; exact s1,
          by rw [hobs.2.1, hsettings]; exact s2,
          by rw [hobs.2.2.1, hsettings]; exact s3,
          by rw [hobs.2.2.2.1, hut_ms]; exact s4,
          by rw [hobs.2.2.2.2.1, hka_ms]; exact s5,
          fun hka => by rw [hobs.2.2.2.2.1, hka_ms]; exact s6 (by rw [← hka_ms]; exact hka),
          by rw [hobs.2.2.2.2.2.1, hsettings]; exact s7,
          by rw [hobs.2.2.2.2.2.2.1, htos]; exact s8,
          by rw [hobs.2.2.2.2.2.2.2.1, hhop]; exact s9,
          by rw [hobs.2.2.2.2.2.2.2.2.1, hopened]; exact s10⟩
      cubic_sync := fun _ notTimeWait active => by
        have noAdvance : acksNew inc.agreed inc.proto x = false := by
          unfold acksNew
          rw [sndState_snoc_nonProcess _ _ _ hne, TcpProtoSpec.SendStream.lt32_self]
        rw [hcc] at active
        rw [show inc'.agreed = inc.agreed from rfl, hproto_eq,
          established_snoc_nonProcess _ _ _ hne, hent_eq,
          cubicCaBounds_snoc_no_new_ack _ _ _ _ noAdvance, hsettings, hcong, hsend, hcc]
        exact hm.cubic_sync hft (hstate ▸ notTimeWait) active
      cong_sync := fun _ hest => by
        have hest0 : established inc.agreed inc.proto = true := by
          rw [hproto_eq, established_snoc_nonProcess _ _ _ hne] at hest; exact hest
        have previous := hm.cong_sync hft hest0
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩ := previous
        have hrep : rowRepairHistory row' inc' :=
          rowRepairHistory_append [.received x m] hc14 hent_eq rfl
            (le_of_eq (by rw [hcong])) (le_of_eq (by rw [hcong])) (Or.inl (by rw [hcong]))
            (by rw [hsend]) (by rw [hsend])
            (by rw [hstate]; exact id)
            (fun j x' m' hj => by
              match j with
              | 0 =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
                obtain ⟨rfl, rfl⟩ := hj
                rw [Nat.add_zero, List.take_left' rfl]
                unfold repairs acksNew
                rw [sndState_snoc_nonProcess _ _ _ hne, TcpProtoSpec.SendStream.lt32_self]
                split <;> simp
              | _ + 1 => simp at hj)
            (fun j t' cv' pc' hj => by
              match j with
              | 0 => simp at hj
              | _ + 1 => simp at hj)
        rw [hent_eq, hproto_eq, hcong_obs.1, hcong_obs.2.1, hcong_obs.2.2.1, hcong_obs.2.2.2.1,
            rtoRecoveryPoint_snoc_nonProcess _ _ _ _ hne, rxs_process_ack_snoc_nonProcess _ _ hne,
            hcong, hagreed, hends, hsend, hscold, hhas_rxw, hlast_rxw]
        refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, hc9, hc10, hc11, hc12,
          fun i s n hilt hi hss y hy1 hy2 hocc hstay => ?_, hrep⟩
        · intro ep hep
          dsimp only [inc']
          obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hc8 ep hep
          exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.received x m])
            (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
            e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
        · have hlt_tr : i < (entries inc.log).length :=
            (lt_length_of_getElem?_snoc_ne hi (fun heq => by cases heq)).1
          rw [getElem?_snoc_lt hlt_tr] at hi
          rw [take_snoc_of_le (Nat.le_of_lt hlt_tr)] at hss
          set tr : List (Entry Msg) := entries inc.log
          set e_rx : Entry Msg := Entry.received x m
          have hsum_gen : ∀ (f g : Nat → Nat),
              f tr.length = 0 →
              (∀ k < tr.length, f k = g k) →
              (((List.range (tr ++ [e_rx]).length).filter
                  (fun k => decide (i < k ∧ k ≤ (tr ++ [e_rx]).length - 1))).map f).sum =
              (((List.range tr.length).filter
                  (fun k => decide (i < k ∧ k ≤ tr.length - 1))).map g).sum := by
            intro f g hf_end hfg
            have hlen_eq : (tr ++ [e_rx]).length = tr.length + 1 := by simp
            rw [hlen_eq, List.range_succ, List.filter_append, List.map_append, List.sum_append]
            have htail : (([tr.length].filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1))).map f).sum = 0 := by
              simp only [List.filter_cons, List.filter_nil]
              split <;> simp [hf_end]
            rw [htail, Nat.add_zero]
            have hfilt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
                (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
              apply List.filter_congr
              intro k hk; simp only [List.mem_range] at hk
              simp only [decide_eq_decide]; omega
            rw [hfilt]
            congr 1
            apply List.map_congr_left
            intro k hk
            exact hfg k (List.mem_range.mp (List.mem_filter.mp hk).1)
          have hmax_eq : maxSmssInRange (tr ++ [e_rx]) i ((tr ++ [e_rx]).length - 1) =
              maxSmssInRange tr i (tr.length - 1) := by
            unfold maxSmssInRange
            have hlen_eq : (tr ++ [e_rx]).length = tr.length + 1 := by simp
            rw [hlen_eq, List.range_succ, List.filter_append, List.filterMap_append]
            have htr_at : (tr ++ [e_rx])[tr.length]? = some e_rx := by simp
            have htail_len : (List.filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) [tr.length]) =
                if decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) then [tr.length] else [] := by
              simp only [List.filter_cons, List.filter_nil]
            rw [htail_len]
            split
            · simp only [List.filterMap_cons, List.filterMap_nil, htr_at, e_rx, List.append_nil]
              have hf_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
                  (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
                apply List.filter_congr; intro k hk; simp only [List.mem_range] at hk
                simp only [decide_eq_decide]; omega
              rw [hf_eq]
              congr 1
              apply List.filterMap_congr
              intro k hk
              rw [getElem?_snoc_lt (List.mem_range.mp (List.mem_filter.mp hk).1)]
            · simp only [List.filterMap_nil, List.append_nil]
              have hf_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
                  (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
                apply List.filter_congr; intro k hk; simp only [List.mem_range] at hk
                simp only [decide_eq_decide]; omega
              rw [hf_eq]
              congr 1
              apply List.filterMap_congr
              intro k hk
              rw [getElem?_snoc_lt (List.mem_range.mp (List.mem_filter.mp hk).1)]
          obtain ⟨hca1, hca2⟩ := hc13 i s n hlt_tr hi hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
          dsimp only [inc'] at hca1 hca2 ⊢
          refine ⟨fun h1 => ?_, fun h2 => ?_⟩
          · exact Eq.trans (hsum_gen _ _ (by simp [e_rx])
              (fun k hk => by rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)])) (hca1 h1)
          · rw [hmax_eq]
            exact Nat.le_trans (Nat.le_of_eq (hsum_gen _ _ (by simp [e_rx])
              (fun k hk => by rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)]))) (hca2 h2)
      ecn_sync := fun _ => by
        obtain ⟨he1, he2, he3, -, he5, he6, he7, he9, he10⟩ := hm.ecn_sync hft
        rw [hproto_eq, hent_eq, hecn_obs.1, hecn_obs.2.1, hecn_obs.2.2.1, hecn_obs.2.2.2,
            hcong_obs.2.2.2.2.2, hagreed, hecn_cwr, hecn_red, hecn_hold, hsend, htimers, hstate,
            peerSyn_snoc_nonProcess _ _ hne]
        refine ⟨he1, he2, he3, hece_sync', he5, he6, he7, ?_,
          TcpLayerTopInv.reductionWindow_keep he10
            (by unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl)
            (stream_calls_snoc_rx inc.agreed (entries inc.log) x m).2.2.1
            (ackedStreamOffset_snoc_nonProcess _ _ _ hne) rfl rfl rfl rfl id rfl⟩
        intro hntw
        dsimp only
        intro i x0 m0 hi hpr hece hmay hred c hc hcw hnote
        have hlti : i < (entries inc.log).length := by
          by_contra hge
          have hlen : i < (entries inc.log ++ [Entry.received x m]).length := by
            by_contra hge'
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge')] at hi; cases hi
          have heq : i = (entries inc.log).length := by simp at hlen; omega
          subst heq
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq] at hi
          injection hi with hx_eq _
          subst hx_eq; exact hne hpr
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hmay hred hc
        rw [rtoAtReaction_snoc_nonReact _ _ _ _ i hlti rfl]
        exact he9 hntw i x0 m0 hi hpr hece hmay hred c hc hcw
          (fun j hij hjlt e' hj => hnote j hij (by simp; omega) e' (by rw [getElem?_snoc_lt hjlt]; exact hj))
      owed_sync := fun _ r hr => by
        rw [hproto_eq] at hr
        rcases hact with hrep | hdrop
        · rw [owedReplies_snoc_replyAck _ _ _ hrep, List.mem_append, List.mem_singleton] at hr
          rcases hr with hr0 | rfl
          · rcases hm.owed_sync hft r hr0 with ⟨n, rfl, ha, hle⟩ | ⟨rfl, ha⟩ | ⟨rfl, hn⟩
            · exact Or.inl ⟨n, rfl, hack_mono ha, by rw [hrecv]; exact hle⟩
            · exact Or.inr (Or.inl ⟨rfl, hack_mono ha⟩)
            · exact Or.inr (Or.inr ⟨rfl, by rw [hsend]; exact hn⟩)
          · obtain ⟨ha', hne_ss0⟩ := hreply_ack hrep
            obtain ⟨rs, hrs, hnext, -⟩ := hm.rcv_sync hft hne_ss0
            have hrn_eq := hrn hne_ss0 rs hrs
            exact Or.inl ⟨x.d.rcvNxt, rfl, ha', by rw [hrn_eq, hnext, hrecv]; simp [le32],
              by rw [hrn_eq, hnext, hrecv]; exact TcpLayerTopInv.owedWindow_self _ _ hrwin⟩
        · rw [owedReplies_snoc_dropSilent _ _ _ hdrop] at hr
          rcases hm.owed_sync hft r hr with ⟨n, rfl, ha, hle⟩ | ⟨rfl, ha⟩ | ⟨rfl, hn⟩
          · exact Or.inl ⟨n, rfl, hack_mono ha, by rw [hrecv]; exact hle⟩
          · exact Or.inr (Or.inl ⟨rfl, hack_mono ha⟩)
          · exact Or.inr (Or.inr ⟨rfl, by rw [hsend]; exact hn⟩)
      receive_mss_ok := fun hft' => by rw [hagreed]; exact hm.receive_mss_ok (hstate ▸ hft')
      syn_ack_peer_sync := fun _ hst huna => by
        rw [hproto_eq, peerSyn_snoc_nonProcess _ _ hne, hrecv]
        exact hm.syn_ack_peer_sync hft (hstate ▸ hst) (hsend ▸ huna)
      ecn_setup_syn_ack := fun _ hecn huna => by
        rw [hproto_eq, peerSyns_snoc_nonProcess _ _ hne hnc]
        exact hm.ecn_setup_syn_ack hft (hagreed ▸ hecn) (hsend ▸ huna)
      urgent_sync := fun _ => by
        rw [hent_eq, hproto_eq, urgentEndOffset_snoc_rx, ackedStreamOffset_snoc_nonProcess _ _ _ hne, hscold, hsend]
        exact hm.urgent_sync hft
      alive_sync := fun _ => by
        rw [hproto_eq, keepAlivesUnanswered_snoc_nonProcess _ _ _ hne,
            rxs_process_snoc_nonProcess _ _ hne,
            lastKeepAliveTime_snoc_nonProcess _ _ _ hne,
            probesAnswered_snoc_nonProcess _ _ _ hne,
            hprobes, hidle, hlast_heard, hka_from, hsend, hprobe_ans, hstate, hlast_ka]
        exact hm.alive_sync hft
      ack_owed_read := fun _ _ _ h0 _ => by
        rw [hproto_eq] at h0
        have := ackAllowance_snoc_received_pos inc'.agreed inc.proto x
        omega
      ack_allowance_sync := fun _ hne_ss => by
        have hne_ss0 : row.state ≠ .SynSent := hstate ▸ hne_ss
        have halw : ackAllowance inc.agreed (inc.proto ++ [.received x]) =
            if (ackAllowance inc.agreed inc.proto).2 then (1, false)
            else ((ackAllowance inc.agreed inc.proto).1 + 1, false) := by
          unfold ackAllowance
          rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hproto_eq, halw, hrecv]
        have hle0 := (hm.ack_allowance_sync hft hne_ss0).1
        split_ifs with hb
        · have hz := (hm.ack_allowance_sync hft hne_ss0).2.1 hb
          rw [hz]; exact ⟨by decide, (fun h => by cases h), fun _ => Or.inl (by decide)⟩
        · exact ⟨by omega, (fun h => by cases h), fun _ => Or.inl (by omega)⟩
      ack_timer_unacked := fun _ hne_ss hack => by
        rw [hrecv]
        exact hm.ack_timer_unacked hft (hstate ▸ hne_ss) (by rwa [htimers] at hack)
      syn_probe_unanswered := fun _ hsyn => by
        rw [hprobe_ans]
        rw [hsend] at hsyn
        exact hm.syn_probe_unanswered hft hsyn
      tw_una_max := fun htw => by
        rw [hsend]
        exact hm.tw_una_max (by rw [← hstate]; exact htw)
      tw_probe_clear := fun htw => hka_owed.trans (hm.tw_probe_clear (hstate ▸ htw))
      tw_retransmit_clear := fun htw => by
        rw [htimers]; exact hm.tw_retransmit_clear (hstate ▸ htw)
      settings_reads := by
        obtain ⟨o1, o2, o3⟩ := hm.settings_reads
        obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings inc.agreed inc.agreed
          inc.start.isReopened inc.start.isReopened (entries inc.log) [.received x m]
          (by simp [Entry.setting])
        rw [hent_eq, e1, e2, e3, hsettings]
        exact ⟨o1, o2, o3⟩
      crossing_offers := by
        have hset : crossingOptionsSettled (inc.proto ++ [.received x]) =
            crossingOptionsSettled inc.proto := by
          unfold crossingOptionsSettled
          rw [crossingAckSeen_snoc_nonProcess _ _ hne, ourSyns_snoc_received,
            peerSyns_snoc_nonProcess _ _ hne hnc]
        rw [hproto_eq]
        exact crossingOffers_of_same hm.crossing_offers hstate (by rw [hagreed])
          (established_snoc_nonProcess _ _ _ hne) (crossingSyns_snoc_nonProcess _ _ hne) hset
          (ourSyns_snoc_received _ _) (peerSyns_snoc_nonProcess _ _ hne hnc)
      probe_at_sync := TcpLayerTopFrame.probeAt_keep hm.probe_at_sync hstate (by rw [hretrans]) (by rw [hsend])
        (by rw [hsend]) (fun hl => by
          rw [hproto_eq]
          exact probeLatched_snoc_received _ _ x hl (by rw [sndState_snoc_nonProcess _ _ _ hne]))
      retrans_sync := fun _ hlt => by
        have hlt0 : row.send.una.val < row.send.max.val := by rw [hsend] at hlt; exact hlt
        have hss := hm.snd_sync hft (by omega)
        have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true :=
          outstanding_una_true_rfc _ _ _ (by rw [hss.1]; rfl) hss.2.1 hss.2.2.1 hlt0 hflt_row.2.2
        obtain ⟨r1, r2, r3, r4⟩ := hm.retrans_sync hft hlt0
        have hsndrx : sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
            sndState inc.agreed (proj (entries inc.log)) := by
          rw [proj_snoc_received]; exact sndState_snoc_nonProcess _ _ _ hne
        rw [hent_eq, hsend, hretrans, hidle, hout_since, hrr.1 _ hout,
          TcpLayerTopInv.rtoProbeSince_snoc_received_np _ _ x m _ hne hsndrx (hrr.2.1 _ hout)]
        refine ⟨r1, r2, r3, fun hrad hrep => ?_⟩
        rw [hobs.2.2.2.2.2.1] at hrep
        obtain ⟨k, tk, hsame, hreach, hk⟩ := r4 hrad hrep
        have hkl : k < (entries inc.log).length := hsame.elim (·.1) (·.1)
        refine ⟨k, tk, TcpLayerTopFrame.sameR1Stall_snoc_of_stall (hrr.2.2.1 _ k hout)
            (fun r mm e hp => hne ((Entry.received.inj e).1 ▸ hp.2))
            (by unfold earliestOutstanding; rw [hsndrx])
            (TcpLayerTopFrame.deferredRtoOrigin_snoc_rx_np _ _ x m hne hsndrx)
            (fun eoy => hrr.1 _ (TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding eoy))
            hsame, ?_, by rw [getElem?_snoc_lt hkl]; exact hk⟩
        rw [take_snoc_of_le (Nat.le_of_lt hkl)]; exact hreach
      rto_sync := fun _ => by
        rw [hent_eq, hrtt, hrr.2.2.2.1]; exact hm.rto_sync hft
      retrans_timer_ge_lastSend := fun _ hne_rt hlt t0 r0 hls => by
        rw [hent_eq, hsend, hrr.2.2.2.2] at hls
        rw [htimers] at hne_rt ⊢
        exact hm.retrans_timer_ge_lastSend hft hne_rt (by rw [hsend] at hlt; exact hlt) t0 r0 hls
      last_send_rto := fun _ he y t0 r0 hout hls => by
        rw [hent_eq, hrr.2.2.2.2] at hls
        rw [hproto_eq, established_snoc_nonProcess _ _ _ hne] at he
        rw [hproto_eq, sndState_snoc_nonProcess _ _ _ hne] at hout
        rw [hent_eq, hrr.2.2.2.1]
        exact hm.last_send_rto hft he y t0 r0 hout hls
      karn_sync := fun _ => by
        obtain ⟨hk1, hk2, hk3⟩ := hm.karn_sync hft
        rw [hkarn, hsend, hagreed, hent_eq]
        refine ⟨fun hact_k => ?_, fun hoff hfa i s n hilt hi hss hso y hy1 hy2 hocc => ?_,
          fun hk3a => hk3 hk3a⟩
        · obtain ⟨h1, h2, i, s, n, hilt, hi, ht, hss, hso, hocc⟩ := hk1 hact_k
          refine ⟨h1, h2, i, s, n, by simp; omega, by rw [getElem?_snoc_lt hilt]; exact hi, ht,
            by rw [take_snoc_of_le (Nat.le_of_lt hilt)]; exact hss, ?_, hocc⟩
          unfold sentOnce at hso ⊢
          intro j hjlt hji z mz hj hss' y hy hall
          have hjlt' : j < (entries inc.log).length :=
            (lt_length_of_getElem?_snoc_ne hj (fun heq => by cases heq)).1
          rw [getElem?_snoc_lt hjlt'] at hj
          rw [take_snoc_of_le (Nat.le_of_lt hjlt')] at hss'
          exact hso j hjlt' hji z mz hj hss' y hy (fun l hl1 hl2 => by
            have := hall l hl1 hl2
            rwa [take_snoc_of_le (by omega)] at this)
        · have hlt_i : i < (entries inc.log).length :=
            (lt_length_of_getElem?_snoc_ne hi (fun heq => by cases heq)).1
          rw [getElem?_snoc_lt hlt_i] at hi
          rw [take_snoc_of_le (Nat.le_of_lt hlt_i)] at hss
          have hso0 : sentOnce inc.agreed (entries inc.log) i s := by
            intro j hjlt hji z mz hj hss' y0 hy0 hall
            exact hso j (by simp; omega) hji z mz (by rw [getElem?_snoc_lt hjlt]; exact hj)
              (by rw [take_snoc_of_le (Nat.le_of_lt hjlt)]; exact hss') y0 hy0 (fun l hl1 hl2 => by
                rw [take_snoc_of_le (by omega)]; exact hall l hl1 hl2)
          rcases hk2 hoff hfa i s n hlt_i hi hss hso0 y hy1 hy2 hocc with
            ⟨k, t, r, hik, hkl, hk⟩ | ⟨k, e0, hik, hkl, hk, hmatch_e⟩
          · exact Or.inl ⟨k, t, r, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk⟩
          · refine Or.inr ⟨k, e0, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
            cases e0 with
            | sent z mz =>
              rw [take_snoc_of_le (Nat.le_of_lt hkl)]; exact hmatch_e
            | _ => exact hmatch_e
      sent_before := fun _ y hy1 hy2 => by
        unfold textStart at hy1 hy2
        rw [hsend] at hy1 hy2 ⊢
        rw [hsendBuf] at hy2
        rw [hproto_eq, sentBefore_snoc_nonProcess _ _ _ _ hne]
        exact hm.sent_before hft y hy1 hy2
      written_eq := fun _ => by
        unfold textStart; rw [hsend, hsendBuf, hent_eq, hstr_obs.2.1, hstr_obs.2.2.1]
        exact hm.written_eq hft
      send_buf_bytes := fun _ => by
        unfold textStart; rw [hsend, hsendBuf, hent_eq, hstr_obs.1]
        exact hm.send_buf_bytes hft
      recv_buf_bytes := fun _ hne_ss => by
        obtain ⟨rs, hrs, -⟩ := hm.rcv_sync hft (hstate ▸ hne_ss)
        rw [hrecv, hrecvBuf, hrcold, hent_eq, hproto_eq, hstr_obs.2.2.2,
            rcvdData_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
            peerOctets_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
            acceptedBytes_snoc_nonProcess _ _ _ hne]
        exact hm.recv_buf_bytes hft (hstate ▸ hne_ss)
      recv_early_bytes := fun _ hne_ss => by
        obtain ⟨rs, hrs, -⟩ := hm.rcv_sync hft (hstate ▸ hne_ss)
        rw [hrecv, hrecvBuf, hearly, hproto_eq,
            recvOctets_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
            acceptedBytes_snoc_nonProcess _ _ _ hne]
        exact hm.recv_early_bytes hft (hstate ▸ hne_ss) }

#print axioms rowMatchesInc_snoc_nonProcess_open

end TcpLayerTopDataArriveRfcCore
