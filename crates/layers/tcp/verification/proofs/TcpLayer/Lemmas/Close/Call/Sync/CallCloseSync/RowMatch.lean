import TcpLayer.Lemmas.OurSynsWs
import TcpLayer.Lemmas.Frame.DeviceMssSync
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import RfcFormTcpUniq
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Call.Observers
import TcpLayer.Lemmas.Close.Call.RowRecords.RowReadsSnocClose
import TcpLayer.Lemmas.Close.Call.RowRecords.RowRecordsSnocClose
import TcpLayer.Lemmas.Close.Call.Sync.SlotWfCloseQueued
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Spec.HostCloseSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Close.User.Rfc.EndpointSnocClosedAfterAbort
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.KeepAliveNoSegment
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}


theorem close_sync_rowMatch
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (r r1 : conn.Conn Bf Rn) (now1 X : U64)
    (tm1 : conn.Timers) (ka1 ut1 : U64)
    {inc : Inc Msg}
    (hslI : SlotSome mem s nm.row r)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row r) r inc)
    (hX : r.now.val ≤ X.val ∧ (r.now.val ≤ now1.val → X.val ≤ now1.val))
    (hr1_eq' : r1 = { r with
      now := X,
      owes := true,
      changed := true,
      incarnation := { r.incarnation with
        cold_mask := TcpLayerTopCloseSpec.closeIwMask r,
        state := TcpLayerTopCloseSpec.finQueuedState r.state,
        send := { r.send with fin := conn.Fin.Queued },
        timers := tm1,
        keep_alive_at := ka1,
        user_timeout_at := ut1 } })
    (htm_rto : tm1.retransmit = r.timers.retransmit)
    (htm_ack : tm1.ack = r.timers.ack)
    (hfin_none : r.send.fin = conn.Fin.None)
    (hsync_st : r.state = conn.State.SynReceived ∨ r.state = conn.State.Established ∨
      r.state = conn.State.CloseWait)
    (releaseRecorded : r.orphaned = true → OrphanReleaseRecorded r (entries inc.log))
    (hno1 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close])
      inc.start.isReopened (inc.own.any Ev.isRebuilt)) :
    let nmId := slotRecordId nm.row r
    let t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let e1 : Ev Msg := .entry (.user t .close)
    let x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
    let inc1 := TcpLayerTopRecoverable.extendLast inc e1
    let es : List (CallsEv Msg) := [.host (.conn nmId x1)]
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId nm.row r1) r1 inc1 := by
  intro nmId t e1 x1 inc1 es
  have hft_r : HasFourTuple r.state := by rcases hsync_st with h0 | h0 | h0 <;> simp [HasFourTuple, h0]
  have hwfI := hrows.slot_wf nm.row r hslI
  have b2_iss_le := (hwfI.connected hft_r).iss_le_una
  have b6_span := (hwfI.connected hft_r).send_room
  have hst1_cases : r1.state = .SynReceived ∨ r1.state = .FinWait1 ∨ r1.state = .CloseWait := by
    rw [hr1_eq']; rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst]
  have hgen1 : r1.generation = r.generation := by rw [hr1_eq']
  have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1].map (HostEv.conn nmId) := by
    rw [toHostLog_append]; rfl
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.user t .close] :=
    entries_extendLast_entry inc (.user t .close)
  have hinc1_proto : inc1.proto = inc.proto ++ [.closeRequested t] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.closeRequested t]
    rw [hinc1_ent, proj_snoc_close_user]
  have hid1 : slotRecordId nm.row r1 = nmId := by
    show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
  rw [hid1]
  have hph1 : rowPhase r1 = rowPhase r := by
    rw [hr1_eq']; rcases hsync_st with hst | hst | hst <;> simp [rowPhase, TcpLayerTopCloseSpec.finQueuedState, hst]
  have hst1_ne_ss : r1.state ≠ .SynSent := by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0]
  have hr_ne_ss : r.state ≠ .SynSent := by rcases hsync_st with h0 | h0 | h0 <;> simp [h0]
  refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hm
    (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslI) [.state, .sendFin]
    (fun p hp => by
      rw [hr1_eq']
      cases p <;> first
        | exact absurd (by decide) hp
        | exact hX.1
        | exact htm_ack
        | exact htm_rto
        | rfl
        | exact ⟨rfl, id⟩
        | exact ⟨rfl, rfl⟩
        | exact ⟨rfl, rfl, rfl⟩
        | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    [.names, .awaits, .pfx, .newest, .pathRoom, .ackSince, .cubicCa] ?_ ?_
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
      intro n hn
      rw [hhost_eq, TcpLayerTopRecoverable.names_append]
      exact List.mem_append_left _ hn
    · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
      rw [hhost_eq]
      exact TcpLayerTopRecoverable.awaitsAt_snoc nmId nmId x1 (toHostLog l) rfl
    · exact ⟨_, hinc1_ent⟩
    · intro y h
      change newestOctet inc.agreed inc1.proto y = true at h
      rw [hinc1_proto, TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h
      exact h
    · intro old e he t0 n0 hk
      change e ∈ inc1.proto at he
      rw [hinc1_proto, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact old e he t0 n0 hk
      · rcases hk with h0 | h0 <;> cases h0
    · exact TcpLayerTopFrame.Obs.ackSince_kept (fun e he => by
        rw [show entries [e1] = [Entry.user t .close] from rfl, List.mem_singleton] at he
        subst he; rfl)
    · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
      change _ ≤ (cubicCaBounds inc.agreed (entries inc1.log)).2
      rw [hinc1_ent, cubicCaBounds_snoc_quiet _ _ (.user t .close) (fun _ _ eq => by cases eq)
        (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
  frame_rest
  case passive_binding_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .passive_binding_sync
    have haw : awaitsAt nmId (toHostLog (l ++ es)) = awaitsAt nmId (toHostLog l) := by
      rw [hhost_eq]; exact TcpLayerTopRecoverable.awaitsAt_snoc nmId nmId x1 (toHostLog l) rfl
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [haw, show listens inc1.log = listens inc.log from listens_extendLast_close inc t, hr1_eq']
    exact hm.passive_binding_sync
  case release_orphaned =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .release_orphaned
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [TcpLayerLogReleased.releasedIn_of_entries_noRelease hinc1_ent
      (by intro e he t h; subst h; simp at he), hr1_eq']
    exact hm.release_orphaned
  case orphan_release =>
    intro _ _ released
    have prior : r.orphaned = true := by rwa [hr1_eq'] at released
    rw [TcpLayerTopFrame.appendOwn_entries]
    exact (releaseRecorded prior).append (by rw [hr1_eq'])
  case not_ended =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .not_ended
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc1_proto, ended_snoc_closeRequested]; exact hm.not_ended
  case not_awaiting_rst =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .not_awaiting_rst
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc1_proto, awaitingRstClose_snoc_closeRequested]; exact hm.not_awaiting_rst
  case not_pending_abort =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .not_pending_abort
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc1_proto]; exact pendingAbort_snoc_closeRequested inc.agreed inc.proto t
  case no_abort_call =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .no_abort_call
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc1_ent, List.any_append]; simp [hm.no_abort_call, Entry.abortCall]
  case no_owed_rst =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .no_owed_rst
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc1_proto, owedReplies_snoc_closeRequested]; exact hm.no_owed_rst
  case no_pending_obl =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .no_pending_obl
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc1_ent]; exact (by exact_flag hno1)
  case sent_le_now =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .sent_le_now
    exact fun t0 ht0 => by
      rw [hinc1_proto, bytesSent_snoc_closeRequested, bytesSent_snoc_closeRequested]
      rw [hr1_eq'] at ht0 ⊢
      rw [hm.sent_le_now t0 (Nat.le_trans hX.1 ht0), hm.sent_le_now X.val hX.1]
  case pair_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .pair_eq
    exact fun _ => by rw [hr1_eq']; exact hm.pair_eq hft_r
  case phase_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .phase_eq
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc1_proto, phase_snoc_closeRequested, hph1]; exact hm.phase_eq
  case listening_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .listening_eq
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc1_ent, listening_snoc_close, hm.listening_eq]
    rcases hsync_st with hst | hst | hst <;>
      simp [hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst]
  case listen_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .listen_sync
    exact fun h0 => by rcases hst1_cases with h1 | h1 | h1 <;> (rw [h1] at h0; cases h0)
  case syn_sent_syns =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_sent_syns
    exact fun h0 => absurd h0 hst1_ne_ss
  case syn_recv_passive =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_recv_passive
    exact fun hsr1 => by
      have hsr0 : r.state = .SynReceived := by
        rw [hr1_eq'] at hsr1
        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
      rw [hinc1_proto, passiveOpen_snoc_closeRequested, hr1_eq']
      exact hm.syn_recv_passive hsr0
  case syn_recv_reopened =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_recv_reopened
    exact fun hsr1 hre => by
      have hsr0 : r.state = .SynReceived := by
        rw [hr1_eq'] at hsr1
        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
      rw [hr1_eq']; exact hm.syn_recv_reopened hsr0 hre
  case syn_recv_reopen_log =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_recv_reopen_log
    exact fun hsr1 => by
      have hsr0 : r.state = .SynReceived := by
        rw [hr1_eq'] at hsr1
        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
      rw [hinc1_proto, reopenedLog_snoc_closeRequested]
      exact hm.syn_recv_reopen_log hsr0
  case syn_recv_not_resumed =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_recv_not_resumed
    exact fun hsr1 => by
      have hsr0 : r.state = .SynReceived := by
        rw [hr1_eq'] at hsr1
        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
      exact hm.syn_recv_not_resumed hsr0
  case syn_recv_listen_carried =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_recv_listen_carried
    exact fun hsr1 hop => by
      have hsr0 : r.state = .SynReceived := by
        rw [hr1_eq'] at hsr1
        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
      rw [hr1_eq'] at hop ⊢
      have hinc1_log : inc1.log = inc.log ++ [.entry (.user t .close)] := by
        show inc.carried ++ (inc.own ++ [e1]) = (inc.carried ++ inc.own) ++ [.entry (.user t .close)]
        rw [List.append_assoc]
      have hsp_eq : startPrefix inc1.agreed inc1.log = startPrefix inc.agreed inc.log := by
        rw [show inc1.agreed = inc.agreed from rfl, hinc1_log]
        apply Uniq.startPrefix_snoc
        rw [← hinc1_log]
        change phase inc.agreed inc1.proto ≠ .start
        rw [hinc1_proto, phase_snoc_closeRequested, hm.phase_eq]
        simp [rowPhase, hsr0]
      have hlc_eq : listenCarried inc1.agreed inc1.log = listenCarried inc.agreed inc.log := by
        unfold listenCarried
        rw [hsp_eq, hinc1_log]
        have hle : (startPrefix inc.agreed inc.log).length ≤ inc.log.length :=
          Uniq.startPrefix_length_le inc.agreed inc.log
        dsimp only
        rw [List.drop_append_of_le_length hle, List.filter_append]
        simp [isListenerSetting, UserCall.isSetting]
      rw [hlc_eq]
      have hawl : awaitsAt nmId (toHostLog (l ++ es)) = awaitsAt nmId (toHostLog l) := by
        rw [hhost_eq]; exact TcpLayerTopRecoverable.awaitsAt_snoc nmId nmId x1 (toHostLog l) rfl
      rw [hawl]
      exact hm.syn_recv_listen_carried hsr0 hop
  case agreed_scaling_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .agreed_scaling_sync
    exact fun _ _ => by
      rw [hinc1_proto, peerSyns_snoc_closeRequested, hr1_eq']
      exact hm.agreed_scaling_sync hft_r hr_ne_ss
  case agreed_sack_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .agreed_sack_sync
    exact fun _ _ _ => by
      rw [hinc1_proto, TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h),
        TcpLayerTopInv.ourSyns_snoc_nonSent_keep _ _ (fun _ h => by cases h), hr1_eq']
      exact hm.agreed_sack_sync hft_r hr_ne_ss
        (by rcases hsync_st with h | h | h <;> rw [h] <;> intro h' <;> cases h')
  case repair_sack_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .repair_sack_sync
    exact fun _ => by rw [hr1_eq']; exact hm.repair_sack_sync hft_r
  case live_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .live_sync
    exact fun _ => ⟨by rw [hinc1_ent, connectionLive_snoc_close]; exact (hm.live_sync hft_r).1,
      fun hss1 => by
        exfalso; rcases hsync_st with hst | hst | hst <;> simp [hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst] at hss1⟩
  case state_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .state_sync
    exact fun _ => by
      rw [hinc1_proto, ourFinAcked_snoc_closeRequested]
      obtain ⟨htw, hcl0, hla, hofa⟩ := hm.state_sync hft_r
      have hnfa0 : ourFinAcked inc.agreed inc.proto = false := by
        rcases hsync_st with hst | hst | hst <;> (rw [hst] at hofa; exact hofa)
      have htw1 : timeWait inc.agreed (inc.proto ++ [.closeRequested t]) = false :=
        timeWait_snoc_closeRequested_of_not_ourFinAcked inc.agreed inc.proto t hnfa0
      have hcl1 : closing inc.agreed (inc.proto ++ [.closeRequested t]) = false :=
        closing_snoc_closeRequested_of_not_closing inc.agreed inc.proto t
          (by rcases hsync_st with hst | hst | hst <;> (rw [hst] at hcl0; exact hcl0))
          hnfa0
      have hla1 : lastAck inc.agreed (inc.proto ++ [.closeRequested t]) = false := by
        unfold lastAck
        rw [ourFinSeq_snoc_closeRequested, (hm.fin_sent_iff hft_r).2 (Or.inl hfin_none)]
        simp
      rcases hsync_st with hst | hst | hst <;>
        simp [hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst] at htw hcl0 hla hofa ⊢ <;>
        exact ⟨htw1, hcl1, hla1, hofa⟩
  case fin_called_iff =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .fin_called_iff
    exact fun _ => by
      rw [hinc1_ent, List.any_append, hr1_eq']; simp [Entry.closeCall]
  case fin_in_closing =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .fin_in_closing
    exact fun _ => by rw [hr1_eq']; simp
  case fin_sent_iff =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .fin_sent_iff
    exact fun _ => by
      rw [hinc1_proto, ourFinSeq_snoc_closeRequested]
      refine ⟨(fun at' h0 => by rw [hr1_eq'] at h0; cases h0),
        fun _ => (hm.fin_sent_iff hft_r).2 (Or.inl hfin_none)⟩
  case snd_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .snd_sync
    exact fun _ hlt0 => by
      rw [hinc1_proto, sndState_snoc_closeRequested,
        TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)]; rw [hr1_eq'] at hlt0 ⊢
      have h0 := hm.snd_sync hft_r hlt0
      have hntw : r.state ≠ .TimeWait := by rcases hsync_st with hst | hst | hst <;> simp [hst]
      exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1,
        fun _ => h0.2.2.2.2.2.1 hntw, fun _ => h0.2.2.2.2.2.2 hntw⟩
  case edge_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .edge_sync
    exact fun _ _ => by
      have hntw : r.state ≠ .TimeWait := by rcases hsync_st with hst | hst | hst <;> simp [hst]
      rw [hinc1_proto, sndState_snoc_closeRequested,
        TcpLayerEdge.maxOfferedEdge_not_received (fun _ h => by cases h), hr1_eq']
      exact hm.edge_sync hft_r hntw
  case unsent_syn_no_syns =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .unsent_syn_no_syns
    exact fun _ heq0 => by
      rw [hinc1_proto, ourSyns_snoc_closeRequested,
        TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)]; rw [hr1_eq'] at heq0 ⊢
      exact hm.unsent_syn_no_syns hft_r heq0
  case rcv_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .rcv_sync
    exact fun _ _ => by
      rw [hinc1_proto, receiveState_snoc_closeRequested, peerFinSeq_snoc_closeRequested,
        sentAcks_snoc_closeRequested, hr1_eq']
      exact hm.rcv_sync hft_r hr_ne_ss
  case window_offered =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .window_offered
    exact fun _ _ => by
      rw [hinc1_proto, hr1_eq']
      exact (hm.window_offered hft_r hr_ne_ss).quiet (by simp [Event.tx?, Event.rx?]) (receiveState_snoc_closeRequested ..)
  case rx_ack_window_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .rx_ack_window_sync
    exact fun _ => by
      rw [hinc1_proto, rxs_snoc_closeRequested, hr1_eq']; exact hm.rx_ack_window_sync hft_r
  case rx_urgent_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .rx_urgent_sync
    exact fun _ _ hnf => by
      rw [hinc1_proto, hinc1_ent, receivedStream_snoc_close, rcvUpOffset_snoc_closeRequested, hr1_eq']
      rw [hr1_eq'] at hnf
      exact hm.rx_urgent_sync hft_r hr_ne_ss hnf
  case agreed_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .agreed_sync
    exact fun _ _ => by
      rw [hinc1_proto, established_snoc_closeRequested, crossingSyns_snoc_closeRequested,
        crossingOptionsSettled_snoc_closeRequested, hr1_eq']
      exact hm.agreed_sync hft_r hr_ne_ss
  case our_syns_ws =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .our_syns_ws
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc1_proto]
    exact hm.our_syns_ws.append (ourSyns_snoc_closeRequested _ _)
  case ts_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .ts_sync
    exact fun _ hts0 => by
      rw [hinc1_proto, tsState_snoc_closeRequested]
      have hbs : ∀ t0, bytesSent (inc.proto ++ [.closeRequested t]) t0 = bytesSent inc.proto t0 :=
        fun t0 => bytesSent_snoc_closeRequested inc.proto t t0
      rw [hr1_eq'] at hts0 ⊢
      obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hm.ts_sync hft_r hts0
      refine ⟨fun _ => t1 hr_ne_ss, t2, Nat.le_trans t3 hX.1,
        fun t0 => by rw [hbs]; split_ifs with hz
                     · simpa [hz] using t4 t0
                     · rw [hbs]; simpa [hz] using t4 t0,
        by rw [hbs]; split_ifs with hz
           · simpa [hz] using t5
           · rw [hbs]; simpa [hz] using t5,
        fun t0 ht0 => by rw [hbs]; split_ifs with hz
                         · simpa [hz] using t6 t0 ht0
                         · rw [hbs]; simpa [hz] using t6 t0 ht0,
        fun tc htc => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t7 tc htc
      exact ⟨h1, h2, h3, fun hinv => by
        have h4' := h4 hinv; have := hX.1
        dsimp only [conn.Conn.recv_cold] at h4' ⊢; omega, h5, h6⟩
  case settings_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .settings_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc1_ent, nagleOn_snoc_close, cubicOn_snoc_close, r2Now_snoc_close,
      userTimeoutNow_snoc_close, keepAliveNow_snoc_close, reportsOn_snoc_close,
      diffservNow_snoc_close, ttlNow_snoc_close, openedPassively_snoc_close, hr1_eq']
    exact hm.settings_sync
  case cong_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .cong_sync
    exact fun _ hest => by
      rw [hinc1_proto, established_snoc_closeRequested] at hest
      have previous := hm.cong_sync hft_r hest
      unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := previous
      have hrep : rowRepairHistory r1 inc1 :=
        rowRepairHistory_append [Entry.user t .close] h14 hinc1_ent rfl
          (le_of_eq (by rw [hr1_eq'])) (le_of_eq (by rw [hr1_eq'])) (Or.inl (by rw [hr1_eq']))
          (by rw [hr1_eq']) (by rw [hr1_eq'])
          (fun _ => by rcases hsync_st with hst | hst | hst <;> rw [hst] <;> intro h <;> cases h)
          (fun j x m hj => by cases j <;> simp at hj)
          (fun j t' cv pc hj => by cases j <;> simp at hj)
      refine ⟨by rw [hinc1_ent, congestionNow_snoc_close, hr1_eq']; exact h1,
        by rw [hr1_eq']; exact h2, by rw [hr1_eq']; exact h3,
        by rw [hinc1_ent, dupAcks_snoc_close, hr1_eq']; exact h4,
        by rw [hinc1_ent, dupAcks_snoc_close, hr1_eq']; exact h5,
        by rw [hinc1_ent, inRecovery_snoc_close, lossEpisode_snoc_close, hr1_eq']; exact h6,
        by rw [hinc1_ent, inRecovery_snoc_close, lossEpisode_snoc_close]; exact h7,
        fun ep hep => ?_,
        by rw [hinc1_ent, rtoRecoveryPoint_snoc_close, hr1_eq']; exact h9,
        by rw [hinc1_proto, rxs_snoc_closeRequested, hr1_eq']; exact h10,
        by rw [hinc1_proto, rxs_snoc_closeRequested, hr1_eq']; exact h11,
        by rw [hinc1_ent, lossEpisode_snoc_close, hr1_eq']; exact h12,
        fun i s0 n hi hget hss y hy1 hy2 hocc hstay => ?_, hrep⟩
      · rw [hinc1_ent, lossEpisode_snoc_close] at hep
        obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h8 ep hep
        rw [hr1_eq', hinc1_ent]
        exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.user t .close])
          (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
          e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
      · rw [hr1_eq'] at hy1 hy2
        rw [hinc1_ent] at hi hget hss hstay ⊢
        have hilt : i < (entries inc.log).length := by
          simp only [List.length_append, List.length_singleton] at hi
          by_contra hge
          have hieq : i = (entries inc.log).length := by omega
          subst hieq; simp at hget
        rw [List.getElem?_append_left hilt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
        have hbase := h13 i s0 n hilt hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
        have hlen_sub : (entries inc.log ++ [Entry.user t .close]).length - 1 = (entries inc.log).length := by simp
        have hlen_succ : (entries inc.log ++ [Entry.user t .close]).length = (entries inc.log).length + 1 := by simp
        have hsum_gen : ∀ (n : Nat) (f g : Nat → Nat) (p1 p2 : Nat → Bool),
            f n = 0 → (∀ k < n, f k = g k) → (∀ k < n, p1 k = p2 k) →
            (((List.range (n + 1)).filter p1).map f).sum = (((List.range n).filter p2).map g).sum := by
          intro n f g p1 p2 hlast hfg hp
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          have htail : (([n].filter p1).map f).sum = 0 := by
            cases hp1 : p1 n <;> simp [hp1, hlast]
          rw [htail, Nat.add_zero]
          congr 1
          have hfil : (List.range n).filter p1 = (List.range n).filter p2 :=
            List.filter_congr fun k hk => hp k (List.mem_range.mp hk)
          rw [hfil]
          exact List.map_congr_left fun k hk => hfg k (List.mem_range.mp (List.mem_filter.mp hk).1)
        have hfm_gen : ∀ (n : Nat) (f g : Nat → Option Nat) (p1 p2 : Nat → Bool),
            f n = none → (∀ k < n, f k = g k) → (∀ k < n, p1 k = p2 k) →
            ((List.range (n + 1)).filter p1).filterMap f = ((List.range n).filter p2).filterMap g := by
          intro n f g p1 p2 hlast hfg hp
          rw [List.range_succ, List.filter_append, List.filterMap_append]
          have htail : ([n].filter p1).filterMap f = [] := by
            cases hp1 : p1 n <;> simp [hp1, hlast]
          rw [htail, List.append_nil]
          have hfil : (List.range n).filter p1 = (List.range n).filter p2 :=
            List.filter_congr fun k hk => hp k (List.mem_range.mp hk)
          rw [hfil]
          have hcongr : ∀ (xs : List Nat), (∀ k ∈ xs, f k = g k) → xs.filterMap f = xs.filterMap g := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons a rest ih =>
              intro h; simp only [List.filterMap_cons, h a (List.mem_cons_self ..)]
              cases g a <;> simp [ih fun k hk => h k (List.mem_cons_of_mem _ hk)]
          exact hcongr _ fun k hk => hfg k (List.mem_range.mp (List.mem_filter.mp hk).1)
        have hmax_eq : maxSmssInRange (entries inc.log ++ [Entry.user t .close]) i
              ((entries inc.log ++ [Entry.user t .close]).length - 1) =
            maxSmssInRange (entries inc.log) i ((entries inc.log).length - 1) := by
          unfold maxSmssInRange
          rw [hlen_sub, hlen_succ]
          congr 1
          exact hfm_gen (entries inc.log).length _ _ _ _
            (by simp)
            (fun k hk => by rw [List.getElem?_append_left hk])
            (fun k hk => by simp only [decide_eq_decide]; omega)
        dsimp only
        rw [hmax_eq, hlen_sub, hlen_succ, hr1_eq']
        have hca_eq := hsum_gen (entries inc.log).length
          (fun k => match (entries inc.log ++ [Entry.user t .close])[k]?,
              congestionNow ((entries inc.log ++ [Entry.user t .close]).take k) with
            | some (Entry.congestion _ c), some pc =>
              if cubicOn ((entries inc.log ++ [Entry.user t .close]).take k) = false ∧
                 pc.ssthresh ≤ pc.cwnd ∧
                 caGrowth inc1.agreed ((entries inc.log ++ [Entry.user t .close]).take k) = true
              then c.cwnd - pc.cwnd else 0
            | _, _ => 0)
          (fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
            | some (Entry.congestion _ c), some pc =>
              if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                 caGrowth inc.agreed ((entries inc.log).take k) = true
              then c.cwnd - pc.cwnd else 0
            | _, _ => 0)
          (fun k => decide (i < k ∧ k ≤ (entries inc.log).length))
          (fun k => decide (i < k ∧ k ≤ (entries inc.log).length - 1))
          (by simp)
          (fun k hk => by
            rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]; rfl)
          (fun k hk => by simp only [decide_eq_decide]; omega)
        exact ⟨fun hy => hca_eq.trans (hbase.1 hy), fun hy => hca_eq.symm ▸ hbase.2 hy⟩
  case cubic_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .cubic_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    unfold rowCubicSync
    intro _ _ active
    rw [hr1_eq'] at active ⊢
    rw [hinc1_proto, established_snoc_closeRequested, hinc1_ent,
      cubicCaBounds_snoc_quiet _ _ (.user t .close)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)]
    have notTimeWait : r.state ≠ .TimeWait := by
      rcases hsync_st with state | state | state <;> simp [state]
    exact hm.cubic_sync hft_r notTimeWait active
  case ecn_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .ecn_sync
    exact fun _ => by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hm.ecn_sync hft_r
      have hr_ne_tw : r.state ≠ .TimeWait := by rcases hsync_st with hst | hst | hst <;> simp [hst]
      -- CLOSE queues the FIN (`Fin::Queued`): no FIN is sent, the data end stays SND.MAX.
      have hde1 : TcpLayerTier1.eceDataEnd r1.send = TcpLayerTier1.eceDataEnd r.send := by
        rw [hr1_eq']
        unfold TcpLayerTier1.eceDataEnd
        rw [hfin_none]
      -- CLOSE keeps the agreed ECN and moves the state to SYN-RECEIVED, FIN-WAIT-1 or
      -- CLOSE-WAIT, never SYN-SENT: the old guard covers the new one.
      have guard : r.agreed.ecn = .On ∨ TcpLayerTopCloseSpec.finQueuedState r.state = .SynSent →
          r.agreed.ecn = .On ∨ r.state = .SynSent := Or.imp_right fun h => by
        exfalso
        rcases hsync_st with hst | hst | hst <;>
          simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h
      refine ⟨by rw [hinc1_proto, ectEver_snoc_closeRequested, hr1_eq']; exact e1,
        by rw [hinc1_proto, ecnMayMark_snoc_closeRequested, hr1_eq']; exact e2,
        by rw [hinc1_proto, ecnRequired_snoc_closeRequested, peerSyn_snoc_closeRequested, hr1_eq']; exact e3,
        by rw [hinc1_proto, eceOn_snoc_closeRequested, hr1_eq']; exact fun on => e4 (guard on),
        by rw [hinc1_proto, cwrPending_snoc_closeRequested, hr1_eq']; exact e5,
        by rw [hinc1_proto, ectEver_snoc_closeRequested, cwrPending_snoc_closeRequested, hr1_eq']; exact e6,
        fun hlt0 => by
          rw [hinc1_ent, reducedThisWindow_snoc_close]; rw [hde1] at hlt0; rw [hr1_eq'] at hlt0
          exact e7 hlt0,
        fun _ i x m hi hact hece hmay hred c hc hcwnd hno_tim => ?_,
        by
          rw [hinc1_ent, hinc1_proto, lastReductionOffset_snoc_close, sentNew_snoc_close,
            ackedStreamOffset_snoc_closeRequested, hde1, hr1_eq']
          obtain ⟨e10a, e10b, e10c⟩ := e10
          refine ⟨e10a, e10b, fun g off hoff => ?_⟩
          rw [lastReductionOffset_snoc_close] at hoff
          rw [sentNew_snoc_close]
          exact e10c (guard g) off hoff⟩
      rw [hinc1_ent] at hi hmay hred hc hno_tim ⊢
      have hilt : i < (entries inc.log).length := by
        have hlt' := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlt'
        by_contra hge
        have hieq : i = (entries inc.log).length := by omega
        subst hieq; simp at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hred hc
      have hno_tim0 : ∀ j, i < j → j < (entries inc.log).length → ∀ e',
          (entries inc.log)[j]? = some e' → e'.ecnHoldExpiry? = none :=
        fun j hij hjlt e' hj => hno_tim j hij (by simp; omega) e' (by rwa [List.getElem?_append_left hjlt])
      have hbase := e9 hr_ne_tw i x m hi hact hece hmay hred c hc hcwnd hno_tim0
      have hrto_eq : rtoAtReaction tcpEndpointConfig.rto inc1.agreed
          (entries inc.log ++ [Entry.user t .close]) i =
          rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i := by
        unfold rtoAtReaction
        have hre := reactionEnd_snoc_nonReaction (entries inc.log) (Entry.user t .close) rfl hilt
        have hle := TcpLayerTopHandshakeUserTrace.reactionEnd_le_length (entries inc.log) hilt
        rw [hre, List.take_append_of_le_length hle]; rfl
      rw [hrto_eq, hr1_eq', htm_rto]
      exact hbase
  case owed_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .owed_sync
    exact fun _ r0 hr0 => by
      rw [hinc1_proto, owedReplies_snoc_closeRequested] at hr0
      rw [hr1_eq']; exact hm.owed_sync hft_r r0 hr0
  case receive_mss_ok =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .receive_mss_ok
    exact fun _ => by rw [hr1_eq']; exact hm.receive_mss_ok hft_r
  case device_mss_sync =>
    exact TcpLayerTopFrame.device_mss_sync_kept hm.device_mss_sync (fun _ => hft_r)
      (by rw [hr1_eq']) (by rw [hr1_eq'])
  case v6_device =>
    exact TcpLayerTopFrame.v6_device_frame hm.v6_device (fun _ => hft_r) (by rw [hr1_eq'])
  case smss_le_send_mss =>
    exact TcpLayerTopFrame.smss_le_send_mss_of_mss hm.smss_le_send_mss (fun _ => hft_r)
      (by rw [hr1_eq']) (by rw [hr1_eq'])
  case syn_unacked_no_text =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_unacked_no_text
    exact fun _ huna hfw => by
      rw [hr1_eq'] at huna hfw
      exfalso
      have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
      rcases hsync_st with hst | hst | hst <;>
        simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 hfw
  case syn_ack_peer_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_ack_peer_sync
    exact fun _ hst_or huna => by
      rw [hr1_eq'] at huna ⊢
      have hsr : r.state = .SynReceived := by
        have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
        rcases hsync_st with hst | hst | hst <;> simp [hst] at h0 ⊢
      have hps_eq : peerSyn inc1.proto = peerSyn inc.proto := by
        rw [hinc1_proto]; unfold peerSyn; rw [rxs_snoc_closeRequested]
      rw [hps_eq]
      exact hm.syn_ack_peer_sync hft_r hsr huna
  case ecn_setup_syn_ack =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .ecn_setup_syn_ack
    exact fun _ hecn huna => by
      rw [hr1_eq'] at hecn huna
      rw [hinc1_proto, peerSyns_snoc_closeRequested]
      exact hm.ecn_setup_syn_ack hft_r hecn huna
  case urgent_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .urgent_sync
    exact fun _ => by
      rw [hinc1_ent, urgentEndOffset_snoc_close, hinc1_proto, ackedStreamOffset_snoc_closeRequested, hr1_eq']
      exact hm.urgent_sync hft_r
  case alive_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .alive_sync
    exact fun _ => by
      have quiet : TcpLayerTopLogKeepAlive.NoSegment (Entry.user (Message := Msg) t .close) :=
        ⟨fun _ _ => nofun, fun _ _ => nofun⟩
      have last := TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment inc.agreed (entries inc.log) _ quiet
      rw [show inc1.agreed = inc.agreed from rfl, hinc1_ent, hinc1_proto, TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _ _ _ quiet,
        rxs_snoc_closeRequested, last, probesAnswered_snoc_closeRequested, hr1_eq']
      obtain ⟨count, clocks, answered, lkaL, rests⟩ := hm.alive_sync hft_r
      have live : r.state ≠ .TimeWait := by rcases hsync_st with h | h | h <;> simp [h]
      refine ⟨count, clocks, fun _ => answered live, fun _ => lkaL live, fun eligible => ?_⟩
      change TcpEffect.KeepAliveEligible (TcpLayerTopCloseSpec.finQueuedState r.state) at eligible
      have before : TcpEffect.KeepAliveEligible r.state := by
        rcases hsync_st with h | h | h
        · rw [h] at eligible; rcases eligible with e | e | e <;> cases e
        · rw [h] at eligible; rcases eligible with e | e | e <;> cases e
        · exact .inr (.inl h)
      exact rests.append rfl last before
  case ack_allowance_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .ack_allowance_sync
    exact fun _ _ => by
      rw [hinc1_proto, ackAllowance_snoc_closeRequested, owedReplies_snoc_closeRequested, hr1_eq']
      exact hm.ack_allowance_sync hft_r hr_ne_ss
  case ack_owed_read =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .ack_owed_read
    exact fun _ _ hao h0 hno => by
      rw [hinc1_proto, ackAllowance_snoc_closeRequested] at h0
      rw [hinc1_proto, owedReplies_snoc_closeRequested] at hno
      rw [hr1_eq'] at hao
      rw [hinc1_ent]
      exact readSinceAck_append (by simp [AckSend]) (hm.ack_owed_read hft_r hr_ne_ss hao h0 hno)
  case ack_timer_unacked =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .ack_timer_unacked
    exact fun _ _ hack => by
      have hack1 : r1.timers.ack = r.timers.ack := by rw [hr1_eq']; exact htm_ack
      have hrecv1 : r1.recv = r.recv := by rw [hr1_eq']
      rw [hrecv1]
      exact hm.ack_timer_unacked hft_r hr_ne_ss (by rwa [hack1] at hack)
  case syn_probe_unanswered =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_probe_unanswered
    exact fun _ huna => by
      rw [hr1_eq'] at huna ⊢
      exact hm.syn_probe_unanswered hft_r huna
  case tw_una_max =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .tw_una_max
    exact fun htw => by
      exfalso
      rw [hr1_eq'] at htw
      rcases hsync_st with hst | hst | hst <;>
        simp [TcpLayerTopCloseSpec.finQueuedState, hst] at htw
  case tw_retransmit_clear =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .tw_retransmit_clear
    exact fun htw => by
      exfalso
      rw [hr1_eq'] at htw
      rcases hsync_st with hst | hst | hst <;>
        simp [TcpLayerTopCloseSpec.finQueuedState, hst] at htw
  case settings_reads =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .settings_reads
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc1_ent]
    exact settingsReads_of_append (by simp [Entry.setting, UserCall.isSetting]) (by rw [hr1_eq']) hm.settings_reads
  case retrans_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .retrans_sync
    exact fun _ hlt0 => by
      rw [hr1_eq'] at hlt0
      have hiss_lt : r.send.iss.val < r.send.max.val := Nat.lt_of_le_of_lt b2_iss_le hlt0
      have hsnd0 := hm.snd_sync hft_r hiss_lt
      have hout0 : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat r.send.una.val) = true :=
        outstanding_una_of_lt (by rw [hsnd0.1]; rfl) hsnd0.2.1 hsnd0.2.2.1 hlt0 (span_of_room b6_span)
      obtain ⟨r1s, r3s, r4s⟩ := hm.retrans_sync hft_r hlt0
      have huna1 : r1.send.una = r.send.una := by rw [hr1_eq']
      have hag1 : inc1.agreed = inc.agreed := rfl
      refine ⟨by rw [hag1, hinc1_ent, huna1, stalledSince_snoc_close _ _ _ _ hout0, hr1_eq']; exact r1s,
        by rw [hag1, hinc1_ent, huna1, TcpLayerTopInv.rtoProbeSince_congr
            (deferredRtoOrigin_snoc_close _ _ _) (probeTransmissions_snoc_close _ _ _ _ hout0),
            hr1_eq']; exact r3s,
        fun hrad hrep => ?_⟩
      rw [hinc1_ent, reportsOn_snoc_close] at hrep
      rw [hr1_eq'] at hrad ⊢
      obtain ⟨k, tk, hss, hreach, hgetk⟩ := r4s hrad hrep
      have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hgetk).1
      exact ⟨k, tk, by
          rw [hinc1_ent]
          exact TcpLayerTopFrame.sameR1Stall_snoc_of_stall
            (sameStall_snoc_close inc.agreed (entries inc.log) t _ k) (fun _ _ e => nomatch e)
            (by rw [proj_snoc_close_user, earliestOutstanding_snoc_closeRequested])
            (deferredRtoOrigin_snoc_close _ _ _)
            (fun _ => stalledSince_snoc_close _ _ _ _ hout0) hss,
        by rw [hinc1_ent, List.take_append_of_le_length (Nat.le_of_lt hklt)]; exact hreach,
        by rw [hinc1_ent, List.getElem?_append_left hklt]; exact hgetk⟩
  case window_probe_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .window_probe_sync
    have live : r.state ≠ .TimeWait := by rcases hsync_st with h | h | h <;> simp [h]
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc1_ent, hr1_eq']
    -- the FIN waits now, so a row that asked for a probe still does
    exact hm.window_probe_sync.quiet trivial
      (fun shut => by simpa only [Shut, zeroWindowRegime, adoptedZero, effectiveWindow, earliestOutstanding,
        proj_snoc_close_user, sndState_snoc_closeRequested] using shut)
      (fun _ on => (reportsOn_snoc_close _ _ _).symm.trans on) (fun _ _ => ⟨hft_r, live⟩) fun _ probing =>
        have ⟨window, max, acked, _⟩ := TcpEffect.probing_iff.mp probing
        TcpEffect.probing_iff.mpr ⟨window, max, acked, Bool.or_true _⟩
  case rto_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .rto_sync
    exact fun _ => by
      rw [hinc1_ent, hr1_eq']
      exact TcpLayerRtoWhole.stored_kept (rtoAfter_snoc_close _ _ _ _) (by simp [Entry.isRtt])
        (hm.rto_sync hft_r)
  case retrans_timer_ge_lastSend =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .retrans_timer_ge_lastSend
    exact fun _ hrt_ne hlt0 t0 r0 hls => by
      rw [hinc1_ent, lastSend_snoc_close] at hls
      rw [hr1_eq', htm_rto] at hrt_ne ⊢
      rw [hr1_eq'] at hlt0 hls
      exact hm.retrans_timer_ge_lastSend hft_r hrt_ne hlt0 t0 r0 hls
  case last_send_rto =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .last_send_rto
    exact fun _ he y t0 r0 hout hls => by
      rw [hinc1_ent, lastSend_snoc_close] at hls
      rw [hinc1_ent, rtoAfter_snoc_close]
      rw [hinc1_proto, established_snoc_closeRequested] at he
      rw [hinc1_proto, sndState_snoc_closeRequested] at hout
      exact hm.last_send_rto hft_r he y t0 r0 hout hls
  case karn_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .karn_sync
    exact fun _ => by
      obtain ⟨k1, k2⟩ := hm.karn_sync hft_r
      refine ⟨fun hact => ?_, fun hst0 hact i s0 n hi hget hck hss honce y hy1 hy2 hocc => ?_⟩
      · rw [hr1_eq'] at hact ⊢
        obtain ⟨ha, hb0, i, s0, n, hi, hget, hst_at, hss, honce, hocc⟩ := k1 hact
        refine ⟨ha, hb0, i, s0, n, by rw [hinc1_ent]; simp; omega,
          by rw [hinc1_ent, List.getElem?_append_left hi]; exact hget, hst_at,
          by rw [hinc1_ent, List.take_append_of_le_length (Nat.le_of_lt hi)]; exact hss,
          by rw [hinc1_ent]; exact (sentOnce_snoc_close_iff inc.agreed (entries inc.log) t i hi s0).mpr honce,
          hocc⟩
      · rw [hr1_eq'] at hst0 hact hy1 hy2
        rw [hinc1_ent] at hi hget hss honce ⊢
        have hilt : i < (entries inc.log).length := by
          simp only [List.length_append, List.length_singleton] at hi
          by_contra hge
          have hieq : i = (entries inc.log).length := by omega
          subst hieq; simp at hget
        rw [List.getElem?_append_left hilt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
        have honce0 := (sentOnce_snoc_close_iff inc.agreed (entries inc.log) t i hilt s0).mp honce
        rcases k2 hst0 hact i s0 n hilt hget (karnCookie_prefix hck) hss honce0 y hy1 hy2 hocc with
          ⟨k, tk, rtt, hik, hklt, hgetk⟩ | ⟨k, evk, hik, hklt, hgetk, hmk⟩
        · exact Or.inl ⟨k, tk, rtt, hik, by simp; omega, by rw [List.getElem?_append_left hklt]; exact hgetk⟩
        · refine Or.inr ⟨k, evk, hik, by simp; omega, by rw [List.getElem?_append_left hklt]; exact hgetk, ?_⟩
          cases evk with
          | lossDetected _ _ | timerExpired _ => exact hmk
          | sent z m =>
            rw [List.take_append_of_le_length (Nat.le_of_lt hklt)]; exact hmk
          | _ => exact hmk
  case sent_before =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .sent_before
    exact fun _ => by rw [hinc1_proto, hr1_eq']; intro y hy1 hy2; rw [sentBefore_snoc_closeRequested]; exact hm.sent_before hft_r y hy1 hy2
  case written_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .written_eq
    exact fun _ => by
      rw [hinc1_ent, show written (entries inc.log ++ [.user t .close]) = written (entries inc.log) from
        by unfold written; rw [sendStream_snoc_close], sentNew_snoc_close, hr1_eq']
      exact hm.written_eq hft_r
  case send_buf_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .send_buf_bytes
    exact fun _ => by
      have h0 := hm.send_buf_bytes hft_r
      dsimp only at h0 ⊢
      rw [hfin_none] at h0
      rw [hinc1_ent, sendStream_snoc_close]
      have hts : textStart r1 = textStart r := by unfold textStart; rw [hr1_eq']
      have hbuf : r1.send_buffer = r.send_buffer := by rw [hr1_eq']
      have huna : r1.send.una = r.send.una := by rw [hr1_eq']
      have hiss : r1.send.iss = r.send.iss := by rw [hr1_eq']
      have hfin1 : r1.send.fin = conn.Fin.Queued := by rw [hr1_eq']
      rw [hts, hbuf, huna, hiss, hfin1]; exact h0
  case recv_buf_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .recv_buf_bytes
    exact fun _ _ => by
      have h0 := hm.recv_buf_bytes hft_r hr_ne_ss
      dsimp only at h0 ⊢
      have hag1 : inc1.agreed = inc.agreed := rfl
      unfold peerOctets at h0 ⊢
      rw [hag1, hinc1_proto, hinc1_ent, receivedStream_snoc_close, rcvdData_snoc_closeRequested,
        recvOctets_snoc_closeRequested, acceptedBytes_snoc_closeRequested, hr1_eq']
      obtain ⟨count, next, consumed, octets⟩ := h0
      exact ⟨count, next, consumed, fun _ => octets (by rcases hsync_st with is | is | is <;> exact LetGo.not_of_state is)⟩
  case recv_early_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .recv_early_bytes
    exact fun _ _ => by
      rw [hinc1_proto, recvOctets_snoc_closeRequested, acceptedBytes_snoc_closeRequested, hr1_eq']
      exact hm.recv_early_bytes hft_r hr_ne_ss
  case early_above_next =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .early_above_next
    exact fun _ => by
      rw [hr1_eq']; exact hm.early_above_next hft_r
  case kept_fin_backed =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .kept_fin_backed
    exact fun _ => by
      rw [hr1_eq']; exact hm.kept_fin_backed hft_r
  case rx_urgent_floor =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .rx_urgent_floor
    exact fun _ _ hnf => by
      rw [hinc1_proto, hinc1_ent, receivedStream_snoc_close, rcvUpOffset_snoc_closeRequested, hr1_eq']
      rw [hr1_eq'] at hnf
      exact hm.rx_urgent_floor hft_r hr_ne_ss hnf
  case crossing_offers =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .crossing_offers
    exact fun _ he hcr hst => by
      rw [hinc1_proto, established_snoc_closeRequested] at he
      rw [hinc1_proto, crossingSyns_snoc_closeRequested] at hcr
      rw [hinc1_proto, crossingOptionsSettled_snoc_closeRequested] at hst
      rw [hinc1_proto, ourSyns_snoc_closeRequested, peerSyns_snoc_closeRequested, hr1_eq']
      exact hm.crossing_offers hft_r he hcr hst
  case syn_recv_crossing_offer =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_recv_crossing_offer
    exact fun hsr1 hcr1 => by
      have hsr0 : r.state = .SynReceived := by
        rw [hr1_eq'] at hsr1
        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
      rw [hr1_eq'] at hcr1
      intro hpo
      rw [hinc1_proto, ourSyns_snoc_closeRequested] at hpo
      rw [hinc1_proto, ourSyns_snoc_closeRequested, hr1_eq']
      exact hm.syn_recv_crossing_offer hsr0 hcr1 hpo
  case syn_unacked_fin_sent =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_unacked_fin_sent
    exact fun _ huna hfw => by
      rw [hr1_eq'] at huna hfw
      exfalso
      have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
      rcases hsync_st with hst | hst | hst <;>
        simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 hfw
  case early_fin_below_edge =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .early_fin_below_edge
    exact fun _ hrf => by
      rw [hr1_eq'] at hrf ⊢
      rcases hm.early_fin_below_edge hft_r hrf with h | ⟨_, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, h⟩
        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst]
  case syn_unacked_syn_acks =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_unacked_syn_acks
    exact fun _ huna _ hnc => by
      rw [hr1_eq'] at huna
      rw [hinc1_proto, crossingSyns_snoc_closeRequested] at hnc
      rw [hinc1_proto, ourSyns_snoc_closeRequested, hr1_eq']
      exact hm.syn_unacked_syn_acks hft_r huna hr_ne_ss hnc
  case syn_ack_ts_stamps =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_ack_ts_stamps
    exact fun _ s0 hf => by
      rw [hinc1_proto, ourSyns_snoc_closeRequested] at hf
      obtain ⟨h1, h2⟩ := hm.syn_ack_ts_stamps hft_r s0 hf
      rw [hr1_eq']
      refine ⟨?_, h2⟩
      rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst]
  case syn_sent_edge =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_sent_edge
    exact fun h0 => absurd h0 hst1_ne_ss
  case syn_ack_ts_offer =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .syn_ack_ts_offer
    exact syn_ack_ts_offer_of_append' hm (fun _ => hft_r) (fun _ => hr_ne_ss) (by rw [hr1_eq'])
      (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hinc1_proto, ourSyns_snoc_closeRequested])
      (by rw [hinc1_proto]; exact peerInitialSyn_snoc_of (fun y hy => by cases hy)) ⟨_, hinc1_ent⟩
  case unacked_rx_le =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .unacked_rx_le
    exact unackedRxLe_quiet hm.unacked_rx_le (fun _ => hft_r) (fun h => absurd h hst1_ne_ss)
      (fun _ => ⟨rfl, Nat.le_of_eq (by rw [hr1_eq']), Nat.le_of_eq (by rw [hr1_eq'])⟩) _ hinc1_proto
      (fun r hr => by simp at hr)
  case stream_closed =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .stream_closed
    exact hm.stream_closed.append_eq rfl hinc1_ent
        (by intro e he; rw [List.mem_singleton] at he; subst he; trivial)
  case early_last_newest =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .early_last_newest
    exact TcpLayerTopSackNewest.EarlyLastNewest.of_same hm.early_last_newest (fun _ => hft_r)
      (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (fun y h => by
        rw [hinc1_proto, TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h
        exact h)
  case ka_owed_rxs_due =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .ka_owed_rxs_due
    exact fun _ ho hmu hpu r hr => by
      rw [hr1_eq'] at ho hmu hpu ⊢
      have hr' : r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process) := by
        have hrxs : rxs inc1.proto = rxs inc.proto := by
          rw [hinc1_proto]; unfold rxs; rw [List.filterMap_append]; simp [Event.rx?]
        rwa [hrxs] at hr
      exact le_trans (hm.ka_owed_rxs_due hft_r ho hmu hpu r hr') hX.1
  case invalid_ack_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ r1 inc1 .invalid_ack_sync
    exact TcpLayerTopInv.invalidAckSync_of_nonReceived hm.invalid_ack_sync (fun _ => hft_r)
      (by rw [hr1_eq']) rfl hinc1_proto (fun _ h => by cases h)

end main

end TcpLayerTopCloseCall
