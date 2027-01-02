import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.WindowProbesNonTxRx
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv RowsInvPlus
  recordsInv_step)
open TcpLayerTopRowsInvPlusSteps (SendColdKept rowRecords_of_append_finAckOwed)
open TcpLayerTopRecoverable (extendLast csSnoc)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickHeldFuture

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Release an ECN pacing hold while the first handoff is still deferred

The native tick clears the hold and restores the first-handoff deadline. The
recorded pacing expiry preserves the existing retransmission history and gives
the ECN send rule its expiry witness. The selected row and its host records
advance together.
-/

/-- Under `RowReads`, a row with `retrans.first_handoff = .Deferred` cannot be in `TIME-WAIT`
(`RowReads.tw_no_handoff`). -/
theorem no_timeWait_of_rowReads_deferred {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (deferred : row.retrans.first_handoff = .Deferred) :
    row.state ≠ .TimeWait := by
  intro htw
  have hnone := reads.tw_no_handoff htw
  rw [deferred] at hnone
  cases hnone

private def holdReleaseKept : List Obs :=
  [.closures, .names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .released, .syns,
   .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall,
   .pfx, .karnF, .pathRoom, .ackAllowance, .settingsRead, .windowProbes, .newest]

private theorem holdRelease_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.ecnHoldReleased t]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    let release : Entry Msg := .ecnHoldReleased t
    let events := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair release]
    ∀ o ∈ holdReleaseKept, o.Kept deviceMtu nm l inc (l ++ events) [Ev.entry release] := by
  dsimp only
  set release : Entry Msg := .ecnHoldReleased t
  set es : List (Entry Msg) := [release]
  have hentries : entries (Inc.appendOwn inc [Ev.entry release]).log = entries inc.log ++ es := by
    rw [appendOwn_entries]
    simp [entries, es]
  have hproto : (Inc.appendOwn inc [Ev.entry release]).proto = inc.proto := by
    unfold Conn.proto
    rw [show (Inc.appendOwn inc [Ev.entry release]).toConn.log = (Inc.appendOwn inc [Ev.entry release]).log from rfl]
    rw [show inc.toConn.log = inc.log from rfl]
    rw [hentries]
    simp [es, release, proj, List.filterMap_append, Entry.event?]
  have hquiet : ∀ e ∈ es, TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨(fun _ _ h => by dsimp only [release] at h; cases h), (fun _ _ h => by dsimp only [release] at h; cases h),
      (fun _ h => by dsimp only [release] at h; cases h), (fun _ h => by dsimp only [release] at h; cases h)⟩
  have hstall_q : ∀ e ∈ es, TcpLayerTopTimersTickRtoRmiLog.StallQuiet e := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨hquiet release (by simp [es, release]),
      (fun _ _ h => by dsimp only [release] at h; cases h),
      (fun _ _ h => by dsimp only [release] at h; cases h),
      (fun _ _ _ h => by dsimp only [release] at h; cases h)⟩
  have hlast_eq : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc.log ++ es) f = lastCall (entries inc.log) f := fun f => by
    simp [lastCall, es, release, List.reverse_append]
  have hany_eq : ∀ (g : Entry Msg → Bool), g release = false →
      (entries inc.log ++ es).any g = (entries inc.log).any g := fun g hg => by
    simp [es, List.any_append, hg]
  have hproj_eq : proj (entries inc.log ++ es) = proj (entries inc.log) := by
    rw [TcpLayerTopDataRfc.proj_append]
    simp [es, release, proj, Entry.event?]
  intro o ho
  cases o
  case closures => exact TcpLayerTopStreamClosed.closures_kept_one trivial
  all_goals first
    | exact False.elim ((by decide : _ ∉ holdReleaseKept) ho)
    | simp only [Obs.Kept, keptOf, hentries, hproto]
  case newest => exact fun _ h => h
  case names =>
    rw [toHostLog_append]
    exact fun _ member => TcpLayerTopTimersTickLogParts.names_subset_append _ _ member
  case awaits =>
    rw [toHostLog_append,
      show [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair release] =
        [release].map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair) from rfl,
      TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs]
    apply TcpLayerTopTimersTickLogParts.awaitsAt_append_conns
    intro tag member
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
    obtain rfl := List.mem_singleton.mp he
    rfl
  case live =>
    refine ⟨id, id, id, ?_, ?_⟩
    · rw [hany_eq Entry.abortCall rfl]
      exact id
    · unfold connectionLive
      rw [hany_eq Entry.openCall rfl, hproj_eq]
      exact id
  case obl => exact fun _ => (by exact_flag obligations)
  case bytesSent => exact fun _ => trivial
  case calls =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold listening
      rw [hlast_eq, hproj_eq]
    · rw [appendOwn_log]
      apply TcpLayerTopTimersTickReads.listens_append_noOpen (hnoR := fun _ he _ _ h => by
        subst h; simp at he)
      intro event member
      obtain rfl := List.mem_singleton.mp member
      rfl
    · exact hany_eq Entry.closeCall rfl
    · simp only [es, nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
        ttlNow, openedPassively, hlast_eq, and_self]
  case released =>
    simp only [TcpLayerLogReleased.releasedIn_eq_lastCall, hentries, hlast_eq]
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case streams =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold sendStream; simp [es, release, List.filterMap_append]
    · unfold written sendStream; simp [es, release, List.filterMap_append]
    · exact TcpLayerTopTimersTickRtoRmiLog.sentNew_append_noSent inc.agreed es (entries inc.log)
        (fun e he => by obtain rfl := List.mem_singleton.mp he; exact fun _ _ h => by dsimp only [release] at h; cases h)
    · unfold receivedStream; simp [es, release, List.filterMap_append]
    · unfold urgentEndOffset
      rw [show es = [release] from rfl, TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
      rfl
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h, fun _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive =>
    have quiet : TcpLayerTopLogKeepAlive.NoSegment release := ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    exact ⟨TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _ _ _ quiet,
      TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment _ _ _ quiet, trivial⟩
  case rto =>
    have kept := TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto
        inc.agreed (entries inc.log) release rfl
        (fun _ _ h => by dsimp only [release] at h; cases h) (fun _ h => by dsimp only [release] at h; cases h) (fun _ h => by dsimp only [release] at h; cases h)
    exact ⟨kept, TcpLayerRtoWhole.wholeRto_same kept (fun e member => by obtain rfl := List.mem_singleton.mp member; rfl),
      fun y => TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto
        inc.agreed (entries inc.log) release y trivial trivial⟩
  case stall =>
    refine ⟨by rw [hproj_eq], fun y hout => ?_⟩
    obtain ⟨_, hstall, _, _⟩ := TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
      inc.agreed y t es (entries inc.log) hstall_q hout
    exact ⟨hstall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y es
        (entries inc.log) hstall_q hout, fun k hss =>
      TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet inc.agreed _ es y k hstall_q hout
        hss⟩
  case pfx => exact ⟨es, rfl⟩
  case karnF =>
    intro Bf Rn bR bM eR eM lwB lwE rw h hft
    dsimp only [Fld.holds] at h ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries] at h ⊢
    obtain ⟨k1, k2⟩ := h hft
    refine ⟨fun ha => ?_, fun hst hna i s n hi hget hck hss honce y hy1 hy2 hocc => ?_⟩
    · obtain ⟨h1, h2, i, s, n, hi, hget, hs_at, hss, honce, hocc⟩ := k1 ha
      refine ⟨h1, h2, i, s, n, by simp; omega, by rwa [List.getElem?_append_left hi], hs_at,
        by rwa [List.take_append_of_le_length (Nat.le_of_lt hi)],
        (TcpLayerTopRowRecovery.sentOnce_snoc_iff (fun _ _ h => by dsimp only [release] at h; cases h) hi).mpr honce, hocc⟩
    · have hilt : i < (entries inc.log).length :=
        TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (fun h0 => by dsimp only [release] at h0; cases h0)
      rw [List.getElem?_append_left hilt] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
      have honce0 := (TcpLayerTopRowRecovery.sentOnce_snoc_iff (fun _ _ h => by dsimp only [release] at h; cases h) hilt).mp honce
      rcases k2 hst hna i s n hilt hget (karnCookie_prefix hck) hss honce0 y hy1 hy2 hocc with
        ⟨k, tk, rk, hik, hklt, hkt⟩ | ⟨k, e', hik, hklt, hke, hmat⟩
      · exact Or.inl ⟨k, tk, rk, hik, by simp; omega, by rwa [List.getElem?_append_left hklt]⟩
      · exact Or.inr ⟨k, e', hik, by simp; omega, by rwa [List.getElem?_append_left hklt],
          by rwa [List.take_append_of_le_length (Nat.le_of_lt hklt)]⟩
  case pathRoom => exact fun old e hmem t0 n0 hkind => old e hmem t0 n0 hkind
  case windowProbes =>
    intro _ _ _ _ _ _ _ _ row old
    dsimp only [Fld.holds] at old ⊢
    simp only [appendOwn_agreed, hentries]
    exact TcpLayerTopFrame.windowProbes_snoc_nonTxRx (hquiet release (by simp [es])) trivial
      (by
        unfold reportsOn
        rw [TcpLayerTopInv.settingsNow_append_noSettings _ [release]
          (fun e he => by obtain rfl := List.mem_singleton.mp he; rfl)]) old
  case settingsRead =>
    apply TcpLayerTopInv.settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) es
    intro e member
    obtain rfl := List.mem_singleton.mp member
    rfl

/-- The pacing release records the expiry while preserving the existing
retransmission history. The selected row has no transmitted flight. -/
theorem rmi_ecn_hold_released {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {mask : U8} {deadline : U64} {now : Nat}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (bounds : HasFourTuple row.state → RowBounds row)
    (four : HasFourTuple row.state)
    (emptyFlight : row.send.una = row.send.max)
    (notTimeWait : row.state ≠ .TimeWait)
    (clean : established inc.agreed inc.proto = true →
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.ecnHoldReleased now]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    let release : Entry Msg := .ecnHoldReleased now
    let out := { row with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask }
    RowMatchesInc deviceMtu lwB lwE (l ++ [closeEv nm inc.pair release]) nm out
      (Inc.appendOwn inc [.entry release]) := by
  dsimp only
  set release : Entry Msg := .ecnHoldReleased now
  set inc' := Inc.appendOwn inc [Ev.entry release]
  have logEq : entries inc'.log = entries inc.log ++ [release] := by
    rw [appendOwn_entries]; simp [entries, release]
  have protoEq : inc'.proto = inc.proto := by
    unfold Conn.proto
    rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl, logEq]
    simp [release, proj, List.filterMap_append, Entry.event?]
  have agb : inc'.agreed = inc.agreed := rfl
  have quiet : TcpLayerTopRowRecovery.Quiet release :=
    ⟨Or.inl rfl, (fun _ h => by dsimp only [release] at h; cases h), (fun _ _ _ h => by dsimp only [release] at h; cases h), (fun _ _ h => by dsimp only [release] at h; cases h)⟩
  have congEq : congestionNow (entries inc'.log) = congestionNow (entries inc.log) := by
    unfold congestionNow
    rw [logEq, List.reverse_append]
    rfl
  have dupEq : dupAcks inc'.agreed (entries inc'.log) = dupAcks inc.agreed (entries inc.log) := by
    rw [agb, logEq]
    exact TcpLayerTopRowRecovery.dupAcks_snoc_quiet _ _ _ quiet
  have lossEq : lossEpisode inc'.agreed (entries inc'.log) = lossEpisode inc.agreed (entries inc.log) := by
    rw [agb, logEq]
    exact TcpLayerTopRowRecovery.lossEpisode_snoc_quiet _ _ _ quiet
  have noOutstanding : ¬ row.send.una.val < row.send.max.val := by
    rw [emptyFlight]
    exact Nat.lt_irrefl _
  have kept := holdRelease_log_kept (deviceMtu := deviceMtu) nm l inc now pending
  refine rowMatchesInc_frame hrm bounds [.ecnState, .timersRetransmit] ?_ holdReleaseKept kept ?_
  · intro part unchanged
    cases part <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer] <;>
      exact False.elim (unchanged (by decide))
  frame_rest
  case ack_owed_read =>
    exact ackOwedRead_of_kept hrm bounds rfl rfl (kept _ (by decide)) (kept _ (by decide))
      (by simp [entries, AckSend, release])
  case listen_sync =>
    intro listens
    change row.state = .Listen at listens
    simp [listens, HasFourTuple] at four
  case syn_recv_listen_carried =>
    intro sr hs
    change row.state = .SynReceived at sr
    have started : phase inc.agreed inc.proto ≠ .start := by
      rw [hrm.phase_eq]
      simp [rowPhase, sr]
    have carried : listenCarried (Inc.appendOwn inc [.entry release]).agreed
        (Inc.appendOwn inc [.entry release]).log = listenCarried inc.agreed inc.log := by
      rw [appendOwn_log, appendOwn_agreed]
      exact TcpLayerTopTimersTickShared.listenCarried_snoc_nonUser_nonStart _ inc.log release started
        (fun _ _ eq => by dsimp only [release] at eq; cases eq) (fun _ eq => by dsimp only [release] at eq; cases eq)
    have awaits : awaitsAt nm (toHostLog (l ++ [closeEv nm inc.pair release])) =
        awaitsAt nm (toHostLog l) := by
      rw [toHostLog_append]
      exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm
        ⟨some inc.pair, none, .entry release⟩ (toHostLog l) rfl
    rw [carried, awaits]
    exact hrm.syn_recv_listen_carried sr hs
  case cubic_sync =>
    intro _ _ active
    have old := hrm.cubic_sync four notTimeWait active
    have boundEq : cubicCaBounds inc'.agreed (entries inc'.log) =
        cubicCaBounds inc.agreed (entries inc.log) := by
      rw [agb, logEq]
      exact cubicCaBounds_snoc_quiet _ _ release
        (fun _ _ impossible => by dsimp only [release] at impossible; cases impossible)
        (fun _ _ impossible => by dsimp only [release] at impossible; cases impossible)
        (fun _ impossible => by dsimp only [release] at impossible; cases impossible)
    change established inc'.agreed inc'.proto = true ∧ _
    rw [protoEq, boundEq, agb]
    exact old
  case cong_sync =>
    intro _ est'
    have est : established inc.agreed inc.proto = true := by rwa [agb, protoEq] at est'
    obtain ⟨_, noEpisode⟩ := clean est
    obtain ⟨nowCong, smssLo, smssHi, dupAtLeast, dupBelow, fast, openEpisode, _, rto,
      hasWindow, lastWindow, prev, _, repair⟩ := hrm.cong_sync four est
    have recoveryEq : inRecovery inc'.agreed (entries inc'.log) = inRecovery inc.agreed (entries inc.log) := by
      unfold inRecovery
      rw [agb, logEq, TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have rtoEq : rtoRecoveryPoint inc'.agreed (entries inc'.log) = rtoRecoveryPoint inc.agreed (entries inc.log) := by
      unfold rtoRecoveryPoint
      rw [agb, logEq, TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, smssLo, smssHi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [congEq]
    · rwa [dupEq]
    · rwa [dupEq]
    · rwa [recoveryEq, lossEq]
    · rwa [recoveryEq, lossEq]
    · intro ep episode
      rw [lossEq, noEpisode] at episode
      cases episode
    · rwa [rtoEq]
    · rwa [protoEq]
    · rwa [protoEq]
    · unfold rowPreviousLoss at prev ⊢
      rw [lossEq]
      exact prev
    · intro i tx more hi hget hsend y hlo hhi hocc _
      exact False.elim (noOutstanding (lt_of_le_of_lt hlo hhi))
    · exact rowRepairHistory_append [release] repair logEq agb (Nat.le_refl _) (Nat.le_refl _)
        (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
        (fun j x m found => by cases j <;> simp [release] at found)
        (fun j t cv pc found => by cases j <;> simp [release] at found)
  case ecn_sync =>
    intro _
    obtain ⟨ever, mark, must, echo, cwr, owed, reduced, _, offset, bound, cover⟩ := hrm.ecn_sync four
    have sentEq : sentNew inc'.agreed (entries inc'.log) = sentNew inc.agreed (entries inc.log) := by
      unfold sentNew
      rw [agb, logEq, TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
      simp [release]
    have offsetEq : lastReductionOffset inc'.agreed (entries inc'.log) =
        lastReductionOffset inc.agreed (entries inc.log) := by
      unfold lastReductionOffset
      rw [agb, logEq, TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, bound, ?_⟩
    · rwa [protoEq]
    · rwa [protoEq]
    · rwa [protoEq]
    · rwa [protoEq]
    · rwa [protoEq]
    · rwa [protoEq]
    · unfold reducedThisWindow at reduced ⊢
      rw [offsetEq, sentEq, show proj (entries inc'.log) = inc.proto from protoEq]
      exact reduced
    · intro _ tr i x m hi _ _ _ _ _ _ _ noExpiry
      have beforeRelease : i < (entries inc.log).length := by
        dsimp only [tr] at hi
        rw [logEq] at hi
        exact TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hi (fun h => by dsimp only [release] at h; cases h)
      have contradiction := noExpiry (entries inc.log).length beforeRelease
        (by dsimp only [tr]; rw [logEq]; simp) release
        (by dsimp only [tr]; rw [logEq]; simp)
      cases contradiction
    · rw [offsetEq, sentEq, protoEq]
      exact offset
    · -- The release is no reduction and sends nothing: the marker clause carries.
      intro g off hoff
      rw [offsetEq] at hoff
      rw [sentEq]
      exact cover g off hoff
  case retrans_timer_ge_lastSend => exact fun _ _ hlt => False.elim (noOutstanding hlt)
  case tw_retransmit_clear => exact fun tw => False.elim (notTimeWait tw)
  case invalid_ack_sync =>
    exact fun four' rb k => by rw [agb, protoEq]; exact hrm.invalid_ack_sync four' rb k

section HeldFutureSlotAndRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

private theorem idleKept_records_fields {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) :
    row'.probes_unanswered = row.probes_unanswered ∧
    row'.challenge = row.challenge ∧
    row'.incarnation.last_send = row.incarnation.last_send := by
  rcases h with rfl | ⟨r1, _, rfl, rearmed⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- **`RowRecords` preservation across the `heldFuture` tick.**
Every field read by `RowRecovery`, `RowReads`, `RowPathCong`, and `RowSackCong` is kept
(or cleared to `timer_hold = false` / `timers.ack = seq.FAR`), and `inc` is unchanged. -/
theorem rowRecords_of_held_future
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI ready row1 : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    {mask : U8} {deadline : U64} {ack : Bool} {ackAt persist wake : U64}
    (hold : RowRecords deviceMtu lwE row inc)
    (hnow_le : row.now.val ≤ now.val)
    (hidle : ¬ row.send.una.val < row.send.max.val)
    (hk : IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now)
    (hready : ready = { rowI with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask })
    (hack : (ready.timers.ack.val ≤ now.val ∧ ready.timers.ack.val < seq.FAR.val ∧
        ack = true ∧ ackAt = seq.FAR) ∨
      (ack = ready.ack_owed ∧ ackAt = ready.timers.ack))
    (hrow1 : row1 = { ready with
      incarnation.ack_owed := ack,
      incarnation.timers := { ready.timers with ack := ackAt, persist := persist, wake := wake } })
    (hdef : row.retrans.first_handoff = .Deferred)
    (hret : row.timers.retransmit ≠ seq.FAR)
    (hheld : row.ecn.timer_hold = true)
    (hdeadline : deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val)
    (hretry : row.retrans.retry_since.val ≤ now.val)
    (later : row.timers.retransmit.val ≤ row.retrans.retry_since.val + row.rtt.rto.val)
    (hmaskLim : (mask.val &&& conn.COLD_LIMITED.val) = (rowI.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hmaskIw : (mask.val &&& conn.COLD_IW.val) = (rowI.cold_mask.val &&& conn.COLD_IW.val)) :
    RowRecords deviceMtu lwE row1 (Inc.appendOwn inc [.entry (.ecnHoldReleased now.val)]) := by
  let release : Entry Msg := .ecnHoldReleased now.val
  let inc' := Inc.appendOwn inc [Ev.entry release]
  have logEq : entries inc'.log = entries inc.log ++ [release] := by
    rw [appendOwn_entries]; simp [entries, release]
  have protoEq : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [logEq]
    simp [release, proj, List.filterMap_append, Entry.event?]
  have quiet : TcpLayerTopRowRecovery.Quiet release :=
    ⟨Or.inl rfl, (fun _ h => by dsimp only [release] at h; cases h), (fun _ _ _ h => by dsimp only [release] at h; cases h), (fun _ _ h => by dsimp only [release] at h; cases h)⟩
  have noSend : ∀ tx more, release ≠ .sent tx more := fun _ _ e => by dsimp only [release] at e; cases e
  have keptIdleFields := idleKept_fields hk
  obtain ⟨r1, r2, r3⟩ := idleKept_records_fields hk
  have hstate : row1.state = row.state := by rw [hrow1, hready]; exact keptIdleFields.state
  have hsend : row1.send = row.send := by rw [hrow1, hready]; exact keptIdleFields.send
  have hcong : row1.congestion = row.congestion := by rw [hrow1, hready]; exact keptIdleFields.congestion
  have hretrans : row1.retrans = row.retrans := by rw [hrow1, hready]; exact keptIdleFields.retrans
  have hsendCold : row1.send_cold = row.send_cold := by rw [hrow1, hready]; exact keptIdleFields.send_cold
  have hagreed : row1.agreed = row.agreed := by rw [hrow1, hready]; exact keptIdleFields.agreed
  have hends : row1.ends = row.ends := by rw [hrow1, hready]; exact keptIdleFields.ends
  have hka : row1.keep_alive_ms = row.keep_alive_ms := by rw [hrow1, hready]; exact keptIdleFields.keep_alive_ms
  have hprobes : row1.probes_unanswered = row.probes_unanswered := by rw [hrow1, hready]; exact r1
  have hece : row1.ecn.ece_owed = row.ecn.ece_owed := by
    rw [hrow1, hready]
    change rowI.ecn.ece_owed = row.ecn.ece_owed
    rw [keptIdleFields.ecn]
  have hhold_false : row1.ecn.timer_hold = false := by rw [hrow1, hready]
  have hclk : row.now.val ≤ row1.now.val := by
    rw [hrow1, hready]
    change row.now.val ≤ rowI.now.val
    rw [keptIdleFields.now]
    exact hnow_le
  have hchal : row1.challenge = row.challenge := by rw [hrow1, hready]; exact r2
  have hlastSend : row1.incarnation.last_send = row.incarnation.last_send := by
    rw [hrow1, hready]; exact r3
  have hsacked : row1.sacked = row.sacked := by rw [hrow1, hready]; exact keptIdleFields.sacked
  have hkarn : row1.karn = row.karn := by rw [hrow1, hready]; exact keptIdleFields.karn
  have hrtt : row1.rtt = row.rtt := by rw [hrow1, hready]; exact keptIdleFields.rtt
  have hrecv : row1.recv = row.recv := by rw [hrow1, hready]; exact keptIdleFields.recv
  have hrecvCold : row1.recv_cold = row.recv_cold := by rw [hrow1, hready]; exact keptIdleFields.recv_cold
  have hreopen : row1.reopen = row.reopen := by rw [hrow1, hready]; exact keptIdleFields.reopen
  have hopened : row1.opened = row.opened := by rw [hrow1, hready]; exact keptIdleFields.opened
  have hpa : row1.probe_answered = row.probe_answered := by rw [hrow1, hready]; exact keptIdleFields.probe_answered
  have hack_eq : row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack := by
    rw [hrow1]
    rcases hack with ⟨_, _, _, hfar⟩ | ⟨_, hsame⟩
    · exact Or.inl hfar
    · rw [hsame, hready]
      exact keptIdleFields.delayed_ack.timer_cases
  have hsynSent : row1.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row1 inc' := by
    intro hst
    have holdSyn := hold.2.1.syn_sent (hstate ▸ hst)
    refine
      { ack_far := ?_
        unacked_zero := by rw [hrecv]; exact holdSyn.unacked_zero
        urgent_clear := by rw [hrecvCold]; exact holdSyn.urgent_clear
        no_kept_fin := by rw [hrecv, hrecvCold]; exact holdSyn.no_kept_fin
        no_owed := by rw [protoEq]; exact holdSyn.no_owed
        ts_bytes_zero := by rw [hsendCold]; exact holdSyn.ts_bytes_zero
        ts_bytes_at_le := by
          rw [hsendCold]
          exact Nat.le_trans holdSyn.ts_bytes_at_le hclk
        prev_loss_zero := by rw [hsendCold]; exact holdSyn.prev_loss_zero
        ece_clear := by rw [hece]; exact holdSyn.ece_clear
        hold_clear := hhold_false
        early_far := by rw [hrecvCold]; exact holdSyn.early_far
        bytes_zero := by rw [protoEq]; exact holdSyn.bytes_zero
        stamps_off := by rw [hagreed]; exact holdSyn.stamps_off
        probe_far := by rw [hretrans]; exact holdSyn.probe_far
        our_syn := by rw [protoEq]; exact TcpLayerTopRowReads.ourSynIss_of_send holdSyn.our_syn hsend
        ecn_off := by rw [hagreed]; exact holdSyn.ecn_off
        active := by rw [hopened]; exact holdSyn.active
        recover_iss := by rw [hcong, hsend]; exact holdSyn.recover_iss
        handoff_sent := by rw [hsend, hretrans]; exact holdSyn.handoff_sent
        not_fast := by rw [hcong]; exact holdSyn.not_fast
        unsent_ts_offer := by rw [hsend, hsendCold]; exact holdSyn.unsent_ts_offer
        rewound_timeout := by rw [hsend, hcong]; exact holdSyn.rewound_timeout
        limited_credit_zero := by rw [hsendCold]; exact holdSyn.limited_credit_zero }
    rcases hack_eq with hfar | hsame
    · exact hfar
    · rw [hsame]; exact holdSyn.ack_far
  have hfinAckOwed (old : TcpLayerTopRowReads.FinAckOwed row) :
      TcpLayerTopRowReads.FinAckOwed row1 := by
    rcases hack with ⟨_, _, htrue, _⟩ | ⟨hsame, hsameTimer⟩
    · apply TcpLayerTopRowReads.finAckOwed_of_owed
      rw [hrow1]
      exact htrue
    · match keptIdleFields.delayed_ack with
      | .kept (ack_owed := ha) (timer := ht) =>
        refine TcpLayerTopRowReads.finAckOwed_of_same old hstate (by rw [hrecv]) ?_ ?_
        · rw [hrow1]
          change ackAt = row.timers.ack
          rw [hsameTimer, hready]
          exact ht
        · intro owed
          rw [hrow1]
          change ack = true
          rw [hsame, hready]
          exact ha.trans owed
      | .owedNow (ack_owed := ha) .. =>
        apply TcpLayerTopRowReads.finAckOwed_of_owed
        rw [hrow1]
        change ack = true
        rw [hsame, hready]
        exact ha
  have hlastAck : row1.last_ack_sent = row.last_ack_sent := by
    rw [hrow1, hready]
    change rowI.last_ack_sent = row.last_ack_sent
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hoffer : TcpLayerUser.connSynTimestampOffer row1 = TcpLayerUser.connSynTimestampOffer row := by
    rw [hrow1, hready]
    change TcpLayerUser.connSynTimestampOffer rowI = TcpLayerUser.connSynTimestampOffer row
    unfold TcpLayerUser.connSynTimestampOffer
    rw [keptIdleFields.send_cold]
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hbuf : row1.send_buffer = row.send_buffer := by
    rw [hrow1, hready]
    change rowI.send_buffer = row.send_buffer
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have horigin0 (old : TcpLayerTopRowRecovery.DeferredOriginRowInv row inc) :
      TcpLayerTopRowRecovery.DeferredOriginRowInv row1 inc :=
    { unheld_deferred := fun _ _ _ _ _ _ => by rw [hretrans]; exact hdef
      flight_no_handoff := fun hfl => by
        rw [hsend] at hfl; rw [hretrans]; exact old.flight_no_handoff hfl
      non_live_no_handoff := fun hnl => by
        rw [hstate] at hnl; rw [hretrans]; exact old.non_live_no_handoff hnl
      fin_acked_no_handoff := fun hfw => by
        rw [hstate] at hfw; rw [hretrans]; exact old.fin_acked_no_handoff hfw
      syn_prefix_sync := old.syn_prefix_sync
      idle_probe_sync := fun h4 huna hd o ho => by
        rw [hstate] at h4; rw [hsend] at huna ⊢; rw [hretrans] at hd ⊢
        exact old.idle_probe_sync h4 huna hd o ho
      idle_probe_far := old.idle_probe_far.of_send (fun h => by rw [hstate] at h; exact h) hsend
        (by rw [hretrans]) }
  have horigin (old : TcpLayerTopRowRecovery.DeferredOriginRowInv row inc) :
      TcpLayerTopRowRecovery.DeferredOriginRowInv row1 inc' :=
    (horigin0 old).append_quiet rfl rfl rfl rfl rfl rfl rfl logEq
      (fun e mem => by obtain rfl := List.mem_singleton.mp mem; exact quiet)
  have hackm : row.ack_owed = true → row1.ack_owed = true := by
    intro owed
    rw [hrow1]
    change ack = true
    rcases hack with ⟨_, _, htrue, _⟩ | ⟨hsame, _⟩
    · exact htrue
    · rw [hsame, hready]; exact keptIdleFields.delayed_ack.owed_mono owed
  have hred : row1.ecn.reduced_until = row.ecn.reduced_until := by
    rw [hrow1, hready]
    change rowI.ecn.reduced_until = row.ecn.reduced_until
    rw [keptIdleFields.ecn]
  have hisn : row1.isn = row.isn ∧ row1.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
    rw [hrow1, hready]
    change rowI.isn = row.isn ∧ rowI.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact ⟨rfl, rfl⟩
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl⟩
  have hopened : row1.opened = row.opened := by
    rw [hrow1, hready]
    change rowI.opened = row.opened
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hftw : row1.reopen.from_tw = row.reopen.from_tw := by
    rw [hrow1, hready]
    change rowI.reopen.from_tw = row.reopen.from_tw
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hres1 : row1.incarnation.resend = row.incarnation.resend := by
    rw [hrow1, hready]
    change rowI.incarnation.resend = row.incarnation.resend
    rcases hk with rfl | ⟨rr, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have timed (f : TcpLayerTopRowRecovery.Timed row1) : TcpLayerTopRowRecovery.Timed row :=
    ⟨hstate ▸ f.1, fun t => f.2 (hstate.trans t)⟩
  have until_ : row1.timers.retransmit.val ≤ row.retrans.retry_since.val + row.rtt.rto.val := by
    rw [hrow1, hready]
    exact hdeadline.trans_le (Nat.min_le_left _ _)
  have hrec' : RowRecords deviceMtu lwE row1 inc' :=
    rowRecords_of_append_finAckOwed
      (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_same h (fun f => hstate ▸ f)
        (by rw [hsend]) (by rw [hsend]) (by rw [hsend]) (by rw [hsend]) (by rw [hbuf])
        (by
          obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
          have e : (row1.cold_mask.val &&& conn.COLD_IW.val) = (mask.val &&& conn.COLD_IW.val) := by
            rw [hrow1, hready]
          rw [e, hmaskIw, hrI])
        (by rw [hsendCold]) (by rw [hcong]) (by rw [hcong]) (by rw [hcong])
        (TcpLayerTopRowIwCount.IwLogKept.rfl _) (fun t => by rw [hstate] at t; exact t))
      (ltRow := fun h => h.of_same (fun four => hstate ▸ four)
        (congrArg conn.SendCold.limited_credit hsendCold)
        (TcpLayerTopRowIwCount.LtLogKept.rfl _) (by rw [hstate]; exact id))
      (es := [release]) (timerStart := fun old => old.released logEq rfl
        (by simp [release, List.takeWhile, Entry.isReaction]) (.of_quiet (by simp [release])) timed
        (by rw [hsend]) (by rw [hretrans]) (by rw [hrtt]) hdef until_
        (by simp [release]) hret (by
          rw [hrow1, hready]
          exact (Nat.le_min.mpr ⟨later, TcpLayerTopTimersTickRow.u64_val_le_far _⟩).trans_eq hdeadline.symm))
      (holdStart := fun old => old.release rfl logEq (by simp [release]) timed hhold_false fun _ =>
        ⟨release, by rw [logEq]; exact List.mem_append_right _ List.mem_cons_self, by
          rw [hrtt]; exact until_.trans (Nat.add_le_add_right hretry _)⟩) (rxtEq := by rw [hsendCold])
      (fsaEq := congrArg conn.SendCold.first_syn_ack hsendCold)
      (earlyEq := by
        rw [hrow1, hready]
        change rowI.early = row.early
        rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
        · rfl
        · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl)
      (advisedKept := fun _ a s => by
        obtain ⟨_, _, _, _, _, -, hI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
        rw [hretrans] at a
        refine ⟨a, ?_⟩
        rw [hrow1, hready, hI] at s; exact s)
      (may := (·.of_same hsend (by
        obtain ⟨_, _, _, _, _, -, hI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
        rw [hrow1, hready, hI])))
      (resendEq := hres1) (creditEq := by rw [hsendCold]) (budgetEq := by rw [hsendCold])
      (limitedEq := fun h h0 => h (by
        have e := hmaskLim.symm.trans (show mask.val &&& conn.COLD_LIMITED.val = 0 by
          rw [hrow1, hready] at h0; exact h0)
        obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
        rw [hrI] at e; exact e))
      (sentEq := by rw [hsendCold]) (partialEq := by rw [hsendCold])
      (isnDue := fun o => TcpLayerTopRowReads.isnDuePassive_of_same o hstate (by rw [hsend])
        (by rw [hsend]) hisn.1 hopened hftw)
      (fastRu := fun o => TcpLayerTopRowReads.fastRecoverLtRu_of_same o hstate hagreed hcong hred)
      (isnKept := fun _ => hisn)
      (unheld := fun _ => TcpLayerTopRowReads.synRecvUnheld_of_clear hhold_false)
      (synTimers := fun _ st => by
        -- no hold is released in SYN-SENT or SYN-RECEIVED: neither holds
        rcases st with st | st
        · have c := (hold.2.1.syn_sent (hstate ▸ st)).hold_clear
          rw [hheld] at c; cases c
        · have c := hold.2.1.syn_recv_unheld (hstate ▸ st)
          rw [hheld] at c; cases c)
      (cursor := fun _ four1 t => absurd (by rw [hcong] at t; exact t)
        (hold.1.resent_sync.not_timeout (by rw [← hstate]; exact four1) (by omega)))
      hold hstate hsend hcong (.of_eq hretrans)
      (SendColdKept.of_eq hsendCold) hagreed hends hka hprobes hece hclk hchal hsynSent
      (by rw [hretrans]) hpa (by rw [protoEq]; rfl)
      (fun old => TcpLayerTopRowReads.crossingTaken_of_same old hstate
        (congrArg conn.SendCold.crossing hsendCold) (by rw [protoEq]) (by rw [protoEq]; exact id))
      (fun old => TcpLayerTopRowReads.crossingAwaited_of_same old hstate
        (congrArg conn.SendCold.crossing hsendCold) (by rw [protoEq]) (by rw [protoEq]; exact id))
      (fun old => TcpLayerTopRowRecovery.karnUnsampled_snoc old (fun four => hstate ▸ four)
        (by rw [hagreed]) hkarn (by rw [hsend]) (by rw [hsend]) rfl logEq noSend)
      (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old (fun four => hstate ▸ four) hrtt
        (by
          rw [logEq]
          exact congrArg (·.estimate) (TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral
            tcpEndpointConfig.rto inc.agreed (entries inc.log) release rfl
            (fun _ _ e => by dsimp only [release] at e; cases e)
            (fun _ e => by dsimp only [release] at e; cases e)
            (fun _ e => by dsimp only [release] at e; cases e))))
      hlastSend (by rw [hsacked]) rfl logEq
      (fun e mem => by obtain rfl := List.mem_singleton.mp mem; exact quiet)
      (fun e mem _ _ => by obtain rfl := List.mem_singleton.mp mem; exact ⟨nofun, nofun⟩)
      (fun old => by rw [protoEq]; exact old)
      (by rw [hrecv]) (by rw [hrecv]) (by rw [hrecv]) (by rw [hreopen]) hfinAckOwed
      hlastAck hoffer (congrArg conn.SendCold.ts_bytes hsendCold)
      (congrArg conn.SendCold.ts_bytes_at hsendCold)
      (fun old => TcpLayerTopRowReads.closingNoText_of_same old hstate (by rw [hsend])
        (by rw [hsend]) (by rw [hbuf]))
      horigin
      (fun u => fun f hcase hs =>
        u.of_armed (hstate ▸ f) (Or.inr hdef) hret (by rw [hretrans]) f hcase hs)
      (fun o => TcpLayerTopRowReads.synAckAck_of_step o hstate
        (fun h => by rw [protoEq] at h; exact h) (by rw [hsend]) (by rw [hsend])
        hackm (by rw [hsend]) (congrArg conn.SendCold.first_syn_ack hsendCold)
        (fun received _ _ => by
          have clear := hold.2.1.syn_recv_unheld received
          rw [hheld] at clear; cases clear))
      (fun o => TcpLayerTopRowReads.seatReads_of_same o hstate (by rw [hsend]) (by rw [hsend])
        hred hisn.1 (by rw [hretrans]) (by rw [hcong]; exact id) (fun _ _ _ _ h => ⟨by rw [hrow1, hready], by
          have h' := TcpLayerTopRowReads.lastReductionOffset_append_noRed inc.agreed _ [release] h
            (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil)
          rw [← logEq] at h'
          exact h'⟩))
      (fun _ => TcpLayerTopRowReads.rtoArmed_of_idle (by rw [hsend]; exact Nat.le_of_not_lt hidle))
      (fun o => TcpLayerTopRowReads.issGuard_of_clear o hstate (by rw [hsend]) (by rw [hsend])
        hhold_false hcong (by rw [hsend]) (by rw [hsend]) hred)
      (congrArg (·.early_fin) hrecvCold) (congrArg (·.fin) hrecv)
  exact hrec'

end HeldFutureSlotAndRecords

section HeldFutureCore

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

/-! ## Section 4: Core `heldFuture` relation, slot-out, and `RecordsInv` theorems -/

/-- Step decomposition for `TickEcnRelease` with a retained `first_handoff = .Deferred`
whose restored deadline is not yet reached (`¬ DeferredDeadlineDue`), exposing the
`refresh_cold_mask` call that produces `ready`. -/
theorem tick_ecn_deferred_not_due_step
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (clock : now = clk) (release : TickEcnRelease row now)
    (pending : row.retrans.first_handoff = .Deferred)
    (notDue : ¬ (row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
      row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val))
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    HasFourTuple row.state ∧
    ∃ (idleRow ready : conn.Conn Bf Rn) (deadline : U64)
      (ack : Bool) (ackAt persist wake : U64),
      IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) idleRow now ∧
      deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val ∧
      conn.Conn.refresh_cold_mask bR bM eR eM
        { idleRow with
          incarnation.ecn.timer_hold := false,
          incarnation.timers.retransmit := deadline } = ok ready ∧
      (if ready.timers.ack.val ≤ now.val ∧ ready.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = ready.ack_owed ∧ ackAt = ready.timers.ack) ∧
      (persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped ready ∨ persist = ready.timers.persist) ∧
      wake.val = min ready.timers.retransmit.val
        (min ackAt.val (min ready.timers.time_wait.val (min persist.val ready.timers.idle.val))) ∧
      ((ready.timers.persist.val ≤ now.val ∧ ready.timers.persist.val < seq.FAR.val →
          TcpEffect.probing
            { ready with incarnation.ack_owed := ack, incarnation.timers := { ready.timers with ack := ackAt } } = false) →
        after = { ready with
          incarnation.ack_owed := ack,
          incarnation.timers := { ready.timers with ack := ackAt, persist := persist, wake := wake } }) ∧
      (ready.timers.persist.val ≤ now.val ∧ ready.timers.persist.val < seq.FAR.val →
        TcpEffect.probing
          { ready with incarnation.ack_owed := ack, incarnation.timers := { ready.timers with ack := ackAt } } = true →
        TcpEffect.ProbingTail bR bM eR eM
          { ready with incarnation.ack_owed := ack, incarnation.timers := { ready.timers with ack := ackAt } }
          now after) := by
  obtain ⟨hft, idleRow, ready, ack, ackAt, persist, wake, kept, released, tail, probed⟩ :=
    tick_ecn_shape_native bR bM eR eM inv clock release run
  have keptIdleFields := idleKept_fields kept
  have retrans := keptIdleFields.retrans
  have rtt := keptIdleFields.rtt
  change idleRow.retrans = row.retrans at retrans
  change idleRow.rtt = row.rtt at rtt
  have pending' : idleRow.retrans.first_handoff = .Deferred := by rw [retrans, pending]
  obtain ⟨_, deadline, exactAt, hmask, observed⟩ :=
    TcpLayerTopTimersTickRto.tickEcnRelease_deferred_step bR bM eR eM idleRow now pending'
  dsimp only at exactAt hmask observed
  rw [retrans, rtt] at exactAt
  have notReached : ¬ (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val) := by
    rw [exactAt]
    by_cases finite : row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val
    · rwa [Nat.min_eq_left (Nat.le_of_lt finite)]
    · rw [Nat.min_eq_right (Nat.le_of_not_gt finite)]
      exact fun h => (Nat.lt_irrefl _) h.2
  rw [ite_eq_right notReached, released] at observed
  simp only [TcpLayerTopTimersTickRto.deferredReleaseEcn, notReached, ↓reduceIte] at hmask observed
  obtain rfl := ok_inj observed
  exact ⟨hft, idleRow, _, deadline, ack, ackAt, persist, wake, kept, exactAt, hmask, tail, probed⟩

end HeldFutureCore

#print axioms no_timeWait_of_rowReads_deferred
#print axioms rmi_ecn_hold_released
#print axioms rowRecords_of_held_future
#print axioms tick_ecn_deferred_not_due_step
end TcpLayerTopTimersTickHeldFuture
