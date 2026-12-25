import TcpLayer.Lemmas.Frame.Events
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # A STATUS or setting call through the frame (`TcpLayerTopStatusSetFrame`)

A STATUS call or a setting (`IsStatusOrSetting`) is no protocol event and no send; it changes
only the setting reads of the log. `quietUser_log_kept`: it keeps every group of `statusSetKept`.
The row step it makes (`RowStepOk`) changes only the parts in `statusSetChanged`
(`statusSet_parts_same`). The match of the row after it comes from the frame
(`TcpLayerTopFrame.rowMatchesInc_frame_extendLast`); the step proves the fields that read the
calls and setting observers, the congestion, ECN, Karn and LISTEN observers, or a changed part. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace (IsStatusOrSetting)
open TcpLayerTopFrame (Obs Part)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStatusSetFrame

open TcpLayerTopHandshakeStatusSet

/-- The groups of log observers a STATUS or setting call keeps. -/
def statusSetKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .syns, .stateFlags, .snd, .streams,
   .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .ackAllowance, .ackSince,
   .probeLatch, .newest, .closures, .cubicCa, .karnF, .congF, .ecnF, .invalidAckAt]

private theorem quietUser_congestion_history {B E : Type} {row : conn.Conn B E}
    (inc : Inc Msg) (t : Nat) (uc : UserCall)
    (history : rowCongestionHistory row inc) :
    rowCongestionHistory row (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t uc)]) := by
  let extended := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t uc)]
  have entriesEq : entries extended.log = entries inc.log ++ [.user t uc] :=
    TcpLayerTopFrame.appendOwn_entries inc _
  change rowCongestionHistory row extended
  unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at history ⊢
  obtain ⟨previous, avoids, repair⟩ := history
  have repair' : rowRepairHistory row extended :=
    TcpLayerTopInv.rowRepairHistory_append [Entry.user t uc] repair entriesEq rfl
      (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
      (fun j x m hj => by cases j <;> simp at hj)
      (fun j t' cv pc hj => by cases j <;> simp at hj)
  rw [entriesEq]
  refine ⟨by rw [lossEpisode_snoc_user]; exact previous, ?_, repair'⟩
  intro tr idx s0 n0 hidx hget hss y hy1 hy2 hocc hstay caSum
  dsimp only [tr] at hidx hget hss hstay
  have hilt : idx < (entries inc.log).length :=
    TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
  rw [List.getElem?_append_left hilt] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  have prior := avoids idx s0 n0 hilt hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
  have hca_eq : caSum =
      (((List.range (entries inc.log).length).filter
          (fun k => idx < k ∧ k ≤ (entries inc.log).length - 1)).map
        fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
               caGrowth inc.agreed ((entries inc.log).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0).sum := by
    dsimp only [caSum, tr]
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.map_append, List.sum_append]
    have hcond_last : decide (idx < (entries inc.log).length ∧
        (entries inc.log).length ≤ (entries inc.log).length + 1 - 1) = true := by simp; omega
    have hget_last : (entries inc.log ++ [Entry.user t uc])[(entries inc.log).length]? =
        some (Entry.user t uc) := by simp
    simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.map_cons,
      List.map_nil, hget_last, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hfeq : (List.range (entries inc.log).length).filter
          (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length + 1 - 1)) =
        (List.range (entries inc.log).length).filter
          (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length - 1)) := by
      apply List.filter_congr; intro k hk
      have hklt := List.mem_range.mp hk
      simp only [decide_eq_decide]; omega
    rw [hfeq]
    congr 1
    apply List.map_congr_left; intro k hk
    have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [List.getElem?_append_left hklt, List.take_append_of_le_length (Nat.le_of_lt hklt)]
    cases (entries inc.log)[k]? with
    | none => rfl
    | some ek => cases ek <;> rfl
  rw [hca_eq, show maxSmssInRange tr idx (tr.length - 1) = maxSmssInRange (entries inc.log) idx ((entries inc.log).length - 1) from
    TcpLayerTopHandshakeStatusSet.maxSmssInRange_snoc_user_pub _ _ _ idx hilt]
  exact prior

/-- A status, setting or release entry keeps the observers shared by these calls. -/
theorem quietUser_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg) (t : Nat)
    {uc : UserCall} {es : List (CallsEv Msg)}
    (kind : IsStatusOrSetting uc ∨ uc = .release)
    (host : toHostLog es = [.conn nm ⟨none, none, .entry (.user t uc)⟩])
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.user t uc]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    ∀ o ∈ statusSetKept, o.Kept deviceMtu nm l inc (l ++ es) [Ev.entry (.user t uc)] := by
  have hnc : uc ≠ .close := kind.elim ne_close_of_isStatusOrSetting (by rintro rfl impossible; cases impossible)
  have htr : entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.user t uc)]).log =
      entries inc.log ++ [.user t uc] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj : proj (entries inc.log ++ [.user t uc]) = proj (entries inc.log) :=
    TcpLayerTopHandshakeUserTrace.proj_snoc_user _ t uc hnc
  have hproto : (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.user t uc)]).proto =
      inc.proto := by
    show proj (entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.user t uc)]).log) =
      inc.proto
    rw [htr, hproj]; rfl
  have habort : Entry.abortCall (Entry.user t uc : Entry Msg) = false := by
    cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at kind <;> rfl
  have hquiet : TcpLayerTopRowRecovery.Quiet (Entry.user t uc : Entry Msg) :=
    ⟨Or.inl (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at kind <;> rfl),
      fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  intro o ho
  cases o
  case congF =>
    intro B E bR bM eR eM lwB lwE row before four established'
    rw [hproto] at established'
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, history⟩ := before four established'
    rw [htr, hproto, congestionNow_snoc_user, dupAcks_snoc_user, inRecovery_snoc_user,
      lossEpisode_snoc_user, rtoRecoveryPoint_snoc_user]
    refine ⟨c1, c2, c3, c4, c5, c6, c7, ?_, c9, c10, c11,
      quietUser_congestion_history inc t uc history⟩
    intro episode found
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 episode found
    exact ⟨e1, e2, e3, e4, e5, TcpLayerTopInv.round_part_append (es := [Entry.user t uc])
      (fun e he _ _ => by rw [List.mem_singleton.mp he]; intro h; cases h)
      e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
  case ecnF =>
    intro B E bR bM eR eM lwB lwE row before four
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := before four
    rw [hproto, htr, reducedThisWindow_snoc_user _ _ _ _ hnc]
    refine ⟨e1, e2, e3, e4, e5, e6, e7, ?_, ?_⟩
    · intro notTw
      dsimp only
      intro i x m found process echo eligible reduced cwnd recorded marked noExpiry
      have beforeEnd := TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne found (by simp)
      rw [List.getElem?_append_left beforeEnd] at found
      rw [List.take_append_of_le_length (Nat.le_of_lt beforeEnd)] at eligible reduced recorded
      rw [TcpLayerTopHandshakeUserTrace.rtoAtReaction_snoc_user _ _ _ _ _ beforeEnd]
      exact e8 notTw i x m found process echo eligible reduced cwnd recorded marked
        (fun j after earlier entry atEntry =>
          noExpiry j after (by simp; omega) entry (by rwa [List.getElem?_append_left earlier]))
    · exact TcpLayerTopInv.reductionWindow_keep e9
        (by unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl)
        (sentNew_snoc_status_or_setting _ _ t uc) rfl rfl rfl rfl rfl id rfl
  case karnF => exact TcpLayerTopFrame.karn_kept_snoc (fun _ _ h => by cases h)
  case ackSince =>
    exact TcpLayerTopFrame.Obs.ackSince_kept (fun e he => by
      rw [show entries [Ev.entry (Entry.user t uc : Entry Msg)] = [.user t uc] from rfl,
        List.mem_singleton] at he
      subst he; rfl)
  case invalidAckAt =>
    intro rb key
    rw [hproto]
  all_goals first
    | exact False.elim ((by decide : _ ∉ statusSetKept) ho)
    | simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf, htr, hproto,
        TcpLayerTopFrame.appendOwn_pair]
  case newest => exact fun _ h => h
  case names =>
    rw [toHostLog_append, host, TcpLayerTopRecoverable.names_append]
    exact fun _ member => List.mem_append_left _ member
  case awaits =>
    rw [toHostLog_append, host]
    exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm ⟨none, none, .entry (.user t uc)⟩ (toHostLog l)
      (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at kind <;> rfl)
  case live =>
    refine ⟨id, id, id, fun h => ?_, fun h => ?_⟩
    · rw [List.any_append]; simp [h, habort]
    · rcases kind with setting | rfl
      · rw [connectionLive_snoc_status_or_setting _ _ _ t uc setting]; exact h
      · simpa [connectionLive, List.any_append, Entry.openCall, hproj] using h
  case obl => exact fun _ => (by exact_flag obligations)
  case bytesSent => exact fun _ => trivial
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case streams =>
    rcases kind with setting | rfl
    · exact ⟨sendStream_snoc_status_or_setting _ t uc setting, written_snoc_status_or_setting _ t uc setting,
        sentNew_snoc_status_or_setting _ _ t uc, receivedStream_snoc_status_or_setting _ t uc setting,
        urgentEndOffset_snoc_status_or_setting _ t uc setting⟩
    · exact ⟨by simp [sendStream, List.filterMap_append], by simp [written, sendStream, List.filterMap_append],
        sentNew_snoc_status_or_setting _ _ t .release, by simp [receivedStream, List.filterMap_append],
        by simp only [urgentEndOffset, TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
          List.foldl_cons, List.foldl_nil]⟩
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive => simp
  case rto =>
    have kept := rtoAfter_snoc_user tcpEndpointConfig.rto inc.agreed (entries inc.log) t uc hnc
    exact ⟨kept, TcpLayerRtoWhole.wholeRto_same kept (by simp [Entry.isRtt]), fun y => lastSend_snoc_user _ _ _ y t uc⟩
  case stall =>
    refine ⟨by rw [hproj], fun y hout => ⟨stalledSince_snoc_user _ _ y t uc hnc hout, ?_, ?_⟩⟩
    · exact rtoProbeSince_snoc_keep _ _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (probeTransmissions_snoc_user _ _ y t uc hnc hout)
    · exact fun k hk => TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_] _ _
        (fun _ he => by rw [List.mem_singleton] at he; subst he; exact hquiet) hk
  case pfx => exact ⟨_, rfl⟩
  case pathRoom => exact id
  case closures =>
    exact fun h => h.append_eq rfl rfl (fun e he => by
      rw [List.mem_singleton] at he; subst he; trivial)
  case cubicCa =>
    rw [cubicCaBounds_snoc_quiet _ _ (.user t uc) (fun _ _ eq => by cases eq)
      (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]

/-- Releasing a name leaves the tracked calls and setting reads unchanged. -/
theorem release_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg) (t : Nat)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.user t .release]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    ∀ o ∈ .calls :: .settingsRead :: statusSetKept,
      o.Kept deviceMtu nm l inc (l ++ [.release t nm false]) [.entry (.user t .release)] := by
  intro o member
  simp only [List.mem_cons] at member
  have nextEntries : entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t .release)]).log =
      entries inc.log ++ [.user t .release] :=
    TcpLayerTopFrame.appendOwn_entries inc _
  rcases member with rfl | rfl | kept
  · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf, nextEntries]
    have protocol := TcpLayerTopHandshakeUserTrace.proj_snoc_user (entries inc.log) t .release
      (by intro h; cases h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [listening, lastCall, protocol]
    · unfold listens
      rw [nextEntries]
      simp [lastCall]
    · simp [List.any_append, Entry.closeCall]
    all_goals simp [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
      diffservNow, ttlNow, openedPassively, settingsNow, Settings.read, lastCall]
  · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf, nextEntries]
    exact settingsReads_append_noSettings _ _ _ _ _ _ (by simp [Entry.setting, UserCall.isSetting])
  · exact quietUser_log_kept nm l inc t (Or.inr rfl) rfl obligations o kept

/-- The row parts a STATUS or setting call can change (`RowStepOk`): the settings and what
reads them, the SYN timestamp offer, the ECN enablement, the CUBIC state, the keep-alive and
idle clocks, and the R1-advised flag (in `retransState`). -/
def statusSetChanged : List Part :=
  [.offerTs, .ecnEnabled, .nagle, .ccAlgorithm, .retransLimits, .userTimeoutMs, .keepAliveMs,
   .reportsEnabled, .tos, .hopLimit, .cubic, .idle, .lastHeard, .keepAliveFrom, .keepAliveOwed,
   .probesUnanswered, .outstandingSince, .settingsRead, .retransState]

/-- A STATUS or setting call keeps every row part outside `statusSetChanged`. -/
theorem statusSet_parts_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {t : Nat}
    (hstep : RowStepOk row row' t) (hnow_ge : row.now.val ≤ row'.now.val) :
    ∀ p, p ∉ statusSetChanged → p.Same row row' := by
  have hpres := hstep.preserves
  have c0 : row'.send_cold.crossing = row.send_cold.crossing := congrArg (·.crossing) hpres.send_cold
  have c1 : row'.send_cold.ts_bytes = row.send_cold.ts_bytes := congrArg (·.ts_bytes) hpres.send_cold
  have c2 : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at :=
    congrArg (·.ts_bytes_at) hpres.send_cold
  have c3 : row'.send_cold.loss_flight = row.send_cold.loss_flight :=
    congrArg (·.loss_flight) hpres.send_cold
  have c4 : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget :=
    congrArg (·.ep_seg_budget) hpres.send_cold
  have c5 : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent :=
    congrArg (·.ep_seg_sent) hpres.send_cold
  have c6 : row'.send_cold.ep_last_seq = row.send_cold.ep_last_seq :=
    congrArg (·.ep_last_seq) hpres.send_cold
  have c7 : (row'.send_cold.ep_min_until, row'.send_cold.ep_round_until) =
      (row.send_cold.ep_min_until, row.send_cold.ep_round_until) :=
    congrArg (fun s => (s.ep_min_until, s.ep_round_until)) hpres.send_cold
  have c8 : row'.send_cold.prev_loss_start = row.send_cold.prev_loss_start :=
    congrArg (·.prev_loss_start) hpres.send_cold
  have c9 : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end :=
    congrArg (·.prev_loss_end) hpres.send_cold
  have c10 : row'.send_cold.urgent = row.send_cold.urgent := congrArg (·.urgent) hpres.send_cold
  have c11 : row'.send_cold.urgent_active = row.send_cold.urgent_active :=
    congrArg (·.urgent_active) hpres.send_cold
  intro p hp
  cases p <;> first
    | exact False.elim (hp (by decide))
    | exact hnow_ge
    | exact hpres.resend
    | exact hpres.orphaned
    | exact hstep.karn_eq
    | exact ⟨hstep.has_rx_ack, hstep.last_rx_ack⟩
    | exact ⟨hstep.ecn_ece, hstep.ecn_cwr, hstep.ecn_red, hstep.ecn_th, hpres.ecn_hold_end⟩
    | (simp only [Part.Same, hpres.state, hpres.ends, hpres.bound, hpres.agreed, hpres.send,
        hpres.timer_ack, hpres.recv, hpres.recv_cold, hpres.opened, hpres.congestion,
        hstep.probe_ans_eq, hpres.reopen, hpres.ack_owed, hpres.last_ack_sent, hpres.send_buffer,
        hpres.recv_buffer, hpres.timer_retx, hpres.rtt, hpres.retrans_probe_at, hpres.early, hpres.listener_port, hpres.ended,
        hpres.ts_recent, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, and_self])

end TcpLayerTopStatusSetFrame
