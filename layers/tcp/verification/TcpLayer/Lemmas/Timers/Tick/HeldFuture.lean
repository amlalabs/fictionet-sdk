import TcpLayer.Lemmas.Stream.Closed
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rel
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Waiting
import TcpLayer.Step.Timers.PrepareCompose
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
/-! # Release an ECN pacing hold while the first handoff is still deferred

The native tick clears the hold and restores the first-handoff deadline. The
recorded pacing expiry preserves the existing retransmission history and gives
the ECN send rule its expiry witness. The selected row and its host records
advance together.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoOk (TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv RowsInvPlus ReopenKept
  recordsInv_step)
open TcpLayerTopRowsInvPlusSteps (SendColdKept rowRecords_of_append_finAckOwed)
open TcpLayerTopRecoverable (extendLast csSnoc)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickHeldFuture

/-- Under `RowReads`, a row with `retrans.first_handoff = .Deferred` cannot be in `TIME-WAIT`
(`RowReads.tw_no_handoff`). -/
theorem no_timeWait_of_rowReads_deferred {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : TcpLayerTopRowReads.RowReads row inc)
    (deferred : row.retrans.first_handoff = .Deferred) :
    row.state ≠ .TimeWait := by
  intro htw
  have hnone := reads.tw_no_handoff htw
  rw [deferred] at hnone
  cases hnone

private def holdReleaseKept : List Obs :=
  [.closures, .names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .syns,
   .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall,
   .pfx, .karnF, .pathRoom, .ackAllowance, .settingsRead, .newest]

private theorem holdRelease_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.ecnHoldReleased t]) inc.start.isReopened) :
    let release : Entry Msg := .ecnHoldReleased t
    let events := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair release]
    ∀ o ∈ holdReleaseKept, o.Kept nm l inc (l ++ events) [Ev.entry release] := by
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
  case obl => exact fun _ => obligations
  case bytesSent => exact fun _ => trivial
  case calls =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold listening
      rw [hlast_eq, hproj_eq]
    · rw [appendOwn_log]
      apply TcpLayerTopTimersTickReads.listens_append_noOpen
      intro event member
      obtain rfl := List.mem_singleton.mp member
      rfl
    · exact hany_eq Entry.closeCall rfl
    · simp only [es, nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
        ttlNow, openedPassively, hlast_eq, and_self]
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
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive => simp
  case rto =>
    exact ⟨TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto
        inc.agreed (entries inc.log) release rfl
        (fun _ _ h => by dsimp only [release] at h; cases h) (fun _ h => by dsimp only [release] at h; cases h) (fun _ h => by dsimp only [release] at h; cases h),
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
    obtain ⟨k1, k2, k3⟩ := h hft
    refine ⟨fun ha => ?_, fun hst hna i s n hi hget hss honce y hy1 hy2 hocc => ?_,
      fun hk3a => k3 hk3a⟩
    · obtain ⟨h1, h2, i, s, n, hi, hget, hs_at, hss, honce, hocc⟩ := k1 ha
      refine ⟨h1, h2, i, s, n, by simp; omega, by rwa [List.getElem?_append_left hi], hs_at,
        by rwa [List.take_append_of_le_length (Nat.le_of_lt hi)],
        (TcpLayerTopRowRecovery.sentOnce_snoc_iff (fun _ _ h => by dsimp only [release] at h; cases h) hi).mpr honce, hocc⟩
    · have hilt : i < (entries inc.log).length :=
        TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (fun h0 => by dsimp only [release] at h0; cases h0)
      rw [List.getElem?_append_left hilt] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
      have honce0 := (TcpLayerTopRowRecovery.sentOnce_snoc_iff (fun _ _ h => by dsimp only [release] at h; cases h) hilt).mp honce
      rcases k2 hst hna i s n hilt hget hss honce0 y hy1 hy2 hocc with
        ⟨k, tk, rk, hik, hklt, hkt⟩ | ⟨k, e', hik, hklt, hke, hmat⟩
      · exact Or.inl ⟨k, tk, rk, hik, by simp; omega, by rwa [List.getElem?_append_left hklt]⟩
      · exact Or.inr ⟨k, e', hik, by simp; omega, by rwa [List.getElem?_append_left hklt],
          by rwa [List.take_append_of_le_length (Nat.le_of_lt hklt)]⟩
  case pathRoom => exact fun old e hmem t0 n0 hkind => old e hmem t0 n0 hkind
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
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (bounds : HasFourTuple row.state → RowBounds row)
    (four : HasFourTuple row.state)
    (emptyFlight : row.send.una = row.send.max)
    (notTimeWait : row.state ≠ .TimeWait)
    (clean : established inc.agreed inc.proto = true →
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.ecnHoldReleased now]) inc.start.isReopened) :
    let release : Entry Msg := .ecnHoldReleased now
    let out := { row with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask }
    RowMatchesInc lwB lwE (l ++ [closeEv nm inc.pair release]) nm out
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
  have kept := holdRelease_log_kept nm l inc now pending
  refine rowMatchesInc_frame hrm bounds [.ecnState, .timersRetransmit] ?_ holdReleaseKept kept ?_
  · intro part unchanged
    cases part <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer] <;>
      exact False.elim (unchanged (by decide))
  frame_rest
  case ack_owed_read =>
    exact ackOwedRead_of_kept hrm bounds rfl rfl (kept _ (by decide)) (kept _ (by decide))
      (by simp [entries, AckSend, release])
  case probe_at_sync =>
    show ProbeAtSync _ inc'.agreed inc'.proto
    rw [protoEq]
    exact TcpLayerTopFrame.probeAt_keep hrm.probe_at_sync rfl rfl rfl (Nat.le_refl _) id
  case listen_sync =>
    intro listens
    change row.state = .Listen at listens
    simp [listens, HasFourTuple] at four
  case syn_recv_listen_carried =>
    intro sr hs hr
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
    exact hrm.syn_recv_listen_carried sr hs hr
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

section HeldFutureSlotAndRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem idleKept_records_fields {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) :
    row'.probes_unanswered = row.probes_unanswered ∧
    row'.challenge = row.challenge ∧
    row'.incarnation.last_send = row.incarnation.last_send := by
  rcases h with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- **`RowRecords` preservation across the `heldFuture` tick.**
Every field read by `RowRecovery`, `RowReads`, `RowPathCong`, and `RowSackCong` is kept
(or cleared to `timer_hold = false` / `timers.ack = seq.FAR`), and `inc` is unchanged. -/
theorem rowRecords_of_held_future
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI ready row1 : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    {mask : U8} {deadline : U64} {ack : Bool} {ackAt persist wake : U64}
    (hold : RowRecords lwE row inc)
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
    (hmaskLim : (mask.val &&& conn.COLD_LIMITED.val) = (rowI.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hmaskIw : (mask.val &&& conn.COLD_IW.val) = (rowI.cold_mask.val &&& conn.COLD_IW.val)) :
    RowRecords lwE row1 (Inc.appendOwn inc [.entry (.ecnHoldReleased now.val)]) ∧
      ReopenKept row row1 := by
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
  obtain ⟨f1, _, f3, _, _, _, f7, _, _, f10, f11, f12, f13, f14, _, f16, _, _, f19, f20, _⟩ :=
    idleKept_fields hk
  obtain ⟨m1, m2, _, m4, m5, m6, _, m8, m9, _, _, m12, _, m14, _⟩ :=
    TcpLayerTopTimersTickRtoShape.idleKept_more hk
  obtain ⟨r1, r2, r3⟩ := idleKept_records_fields hk
  have hstate : row1.state = row.state := by rw [hrow1, hready]; exact f1
  have hsend : row1.send = row.send := by rw [hrow1, hready]; exact f10
  have hcong : row1.congestion = row.congestion := by rw [hrow1, hready]; exact f19
  have hretrans : row1.retrans = row.retrans := by rw [hrow1, hready]; exact f7
  have hsendCold : row1.send_cold = row.send_cold := by rw [hrow1, hready]; exact m4
  have hagreed : row1.agreed = row.agreed := by rw [hrow1, hready]; exact m2
  have hends : row1.ends = row.ends := by rw [hrow1, hready]; exact f3
  have hka : row1.keep_alive_ms = row.keep_alive_ms := by rw [hrow1, hready]; exact m12
  have hprobes : row1.probes_unanswered = row.probes_unanswered := by rw [hrow1, hready]; exact r1
  have hece : row1.ecn.ece_owed = row.ecn.ece_owed := by
    rw [hrow1, hready]
    change rowI.ecn.ece_owed = row.ecn.ece_owed
    rw [f12]
  have hhold_false : row1.ecn.timer_hold = false := by rw [hrow1, hready]
  have hclk : row.now.val ≤ row1.now.val := by
    rw [hrow1, hready]
    change row.now.val ≤ rowI.now.val
    rw [f14]
    exact hnow_le
  have hchal : row1.challenge = row.challenge := by rw [hrow1, hready]; exact r2
  have hlastSend : row1.incarnation.last_send = row.incarnation.last_send := by
    rw [hrow1, hready]; exact r3
  have hsacked : row1.sacked = row.sacked := by rw [hrow1, hready]; exact m5
  have hkarn : row1.karn = row.karn := by rw [hrow1, hready]; exact m6
  have hrtt : row1.rtt = row.rtt := by rw [hrow1, hready]; exact f20
  have hrecv : row1.recv = row.recv := by rw [hrow1, hready]; exact f11
  have hrecvCold : row1.recv_cold = row.recv_cold := by rw [hrow1, hready]; exact m14
  have hreopen : row1.reopen = row.reopen := by rw [hrow1, hready]; exact m9
  have hopened : row1.opened = row.opened := by rw [hrow1, hready]; exact m8
  have hpa : row1.probe_answered = row.probe_answered := by rw [hrow1, hready]; exact m1
  have hack_eq : row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack := by
    rw [hrow1]
    rcases hack with ⟨_, _, _, hfar⟩ | ⟨_, hsame⟩
    · exact Or.inl hfar
    · right
      rw [hsame, hready]
      exact f16
  have hsynSent : row1.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row1 inc' := by
    intro hst
    have holdSyn := hold.2.1.syn_sent (hstate ▸ hst)
    refine
      { ack_far := ?_
        unacked_zero := by rw [hrecv]; exact holdSyn.unacked_zero
        urgent_clear := by rw [hrecvCold]; exact holdSyn.urgent_clear
        no_kept_fin := by rw [hrecv, hrecvCold]; exact holdSyn.no_kept_fin
        no_owed := by rw [protoEq]; exact holdSyn.no_owed
        ts_bytes_small := by rw [hsendCold]; exact holdSyn.ts_bytes_small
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
    · refine TcpLayerTopRowReads.finAckOwed_of_same old hstate (by rw [hrecv]) ?_ ?_
      · rw [hrow1]
        change ackAt = row.timers.ack
        rw [hsameTimer, hready]
        exact f16
      · intro owed
        rw [hrow1]
        change ack = true
        rw [hsame, hready]
        exact f13.trans owed
  have hlastAck : row1.last_ack_sent = row.last_ack_sent := by
    rw [hrow1, hready]
    change rowI.last_ack_sent = row.last_ack_sent
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hoffer : TcpLayerUser.connSynTimestampOffer row1 = TcpLayerUser.connSynTimestampOffer row := by
    rw [hrow1, hready]
    change TcpLayerUser.connSynTimestampOffer rowI = TcpLayerUser.connSynTimestampOffer row
    unfold TcpLayerUser.connSynTimestampOffer
    rw [m4]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hbuf : row1.send_buffer = row.send_buffer := by
    rw [hrow1, hready]
    change rowI.send_buffer = row.send_buffer
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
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
        exact Or.inl (old.probe h4 huna hd hret o ho)
      idle_probe_far := old.idle_probe_far.of_send (fun h => by rw [hstate] at h; exact h) hsend
        (by rw [hretrans]) (by rw [hretrans]) }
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
    · rw [hsame, hready]; exact f13.trans owed
  have hred : row1.ecn.reduced_until = row.ecn.reduced_until := by
    rw [hrow1, hready]
    change rowI.ecn.reduced_until = row.ecn.reduced_until
    rw [f12]
  have hisn : row1.isn = row.isn := by
    rw [hrow1, hready]
    change rowI.isn = row.isn
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hopened : row1.opened = row.opened := by
    rw [hrow1, hready]
    change rowI.opened = row.opened
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hftw : row1.reopen.from_tw = row.reopen.from_tw := by
    rw [hrow1, hready]
    change rowI.reopen.from_tw = row.reopen.from_tw
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hres1 : row1.incarnation.resend = row.incarnation.resend := by
    rw [hrow1, hready]
    change rowI.incarnation.resend = row.incarnation.resend
    rcases hk with rfl | ⟨_, rr, _, _, _, _, hrr, rfl, _⟩
    · rfl
    · rcases hrr with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hrec' : RowRecords lwE row1 inc' :=
    rowRecords_of_append_finAckOwed
      (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_same h (fun f => hstate ▸ f)
        (by rw [hsend]) (by rw [hsend]) (by rw [hsend]) (by rw [hsend]) (by rw [hbuf])
        (by
          obtain ⟨_, _, _, _, _, _, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
          have e : (row1.cold_mask.val &&& conn.COLD_IW.val) = (mask.val &&& conn.COLD_IW.val) := by
            rw [hrow1, hready]
          rw [e, hmaskIw, hrI])
        (by rw [hsendCold]) (by rw [hcong]) (by rw [hcong]) (by rw [hcong])
        (TcpLayerTopRowIwCount.IwLogKept.rfl _) (fun t => by rw [hstate] at t; exact t))
      (es := [release]) (rxtEq := by rw [hsendCold])
      (earlyEq := by
        rw [hrow1, hready]
        change rowI.early = row.early
        rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
        · rfl
        · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl)
      (advisedKept := fun _ a s => by
        obtain ⟨_, _, _, _, _, _, hI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
        rw [hretrans] at a
        refine ⟨a, ?_⟩
        rw [hrow1, hready, hI] at s; exact s)
      (resendEq := hres1) (creditEq := by rw [hsendCold]) (budgetEq := by rw [hsendCold])
      (limitedEq := fun h h0 => h (by
        have e := hmaskLim.symm.trans (show mask.val &&& conn.COLD_LIMITED.val = 0 by
          rw [hrow1, hready] at h0; exact h0)
        obtain ⟨_, _, _, _, _, _, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
        rw [hrI] at e; exact e))
      (sentEq := by rw [hsendCold]) (partialEq := by rw [hsendCold])
      (isnDue := fun o => TcpLayerTopRowReads.isnDuePassive_of_same o hstate (by rw [hsend])
        (by rw [hsend]) hisn hopened hftw)
      (fastRu := fun o => TcpLayerTopRowReads.fastRecoverLtRu_of_same o hstate hagreed hcong hred)
      (synRecvIsn := fun _ => hisn)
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
      hold hstate hsend hcong hretrans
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
        hackm (by rw [hsend]))
      (fun o => TcpLayerTopRowReads.seatReads_of_same o hstate (by rw [hsend]) (by rw [hsend])
        hred hisn (by rw [hretrans]) (by rw [hcong]; exact id) (fun _ _ _ _ h => ⟨by rw [hrow1, hready], by
          have h' := TcpLayerTopRowReads.lastReductionOffset_append_noRed inc.agreed _ [release] h
            (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil)
          rw [← logEq] at h'
          exact h'⟩))
      (fun _ => TcpLayerTopRowReads.rtoArmed_of_idle (by rw [hsend]; exact Nat.le_of_not_lt hidle))
      (fun o => TcpLayerTopRowReads.issGuard_of_clear o hstate (by rw [hsend]) (by rw [hsend])
        hhold_false hcong (by rw [hsend]) (by rw [hsend]) hred)
      (congrArg (·.early_fin) hrecvCold) (congrArg (·.fin) hrecv)
  exact ⟨hrec', ReopenKept.of_same hstate hreopen hclk⟩

end HeldFutureSlotAndRecords

/-! ## Section 4: Core `heldFuture` relation, slot-out, and `RecordsInv` theorems -/

section HeldFutureCore

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Step decomposition for `TickEcnRelease` with a retained `first_handoff = .Deferred`
whose restored deadline is not yet reached (`¬ DeferredDeadlineDue`), exposing the
`refresh_cold_mask` call that produces `ready`. -/
theorem tick_ecn_deferred_not_due_step
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row)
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
      (persist = seq.FAR ∨ persist = ready.timers.persist) ∧
      wake.val = min ready.timers.retransmit.val
        (min ackAt.val (min ready.timers.time_wait.val (min persist.val ready.timers.idle.val))) ∧
      after = { ready with
        incarnation.ack_owed := ack,
        incarnation.timers := { ready.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨hft, idleRow, ready, ack, ackAt, persist, wake, kept, released, tail⟩ :=
    tick_ecn_shape_native bR bM eR eM inv clock release run
  obtain ⟨_, _, _, _, _, _, retrans, _, _, _, _, _, _, _, _, _, _, _, _, rtt, _⟩ :=
    idleKept_fields kept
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
  exact ⟨hft, idleRow, _, deadline, ack, ackAt, persist, wake, kept, exactAt, hmask, tail⟩

/-- **A `heldFuture` ECN timer-hold release keeps `TcpTopRel` and `RecordsInv` with `es = []`.**
Slot `at_` holds `row` satisfying `TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now`
and records the pacing expiry on the selected incarnation.
The arrival tick runs `Conn::tick` at the host clock `now` and writes `row1` back with flags
raised. Because the deferred deadline is not yet due, `es = []` (`cs' = cs`), preserving
`TcpTopRel`, `RowsInv`, `NotBeforeInv`, `DueInv`, and `RecordsInv`. -/
theorem tick_row_held_future_rel_with_last {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (held : TickHeldDeferred row now)
    (notDue : ¬ DeferredDeadlineDue row now)
    (notTimeWait : row.state ≠ .TimeWait)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1) :
    let after := raiseFlags row1 { s with rows := back (some row1) }
    let nm := slotRecordId at_ row
    let es := [closeEv nm (endsToPair row.ends) (.ecnHoldReleased now.val)]
    TcpTopRel mem laws config key after (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At now.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
    OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val ∧
    (∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key after cs' (l ++ es) ∧
      NotBeforeInv mem laws after cs' (l ++ es) ∧ DueInv mem laws after cs' (l ++ es) ∧
      (∀ n, n ≠ nm → cs' n = cs n) ∧
      (RecordsInv laws s cs → RecordsInv laws after cs')) ∧
    row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = row.state := by
  set bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  set bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  set eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  set eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hnow_le : row.now.val ≤ now.val := by
    rw [← hnow]
    exact hRel.clock_inv.row_now_le at_ row hslot
  have hle : row.now.val ≤ row0.now.val := by
    change row.now.val ≤ (if now > row.now then now else row.now).val
    split
    · exact hnow_le
    · exact Nat.le_refl _
  have hclk : row0.now.val ≤ s.clock.val := by
    change (if now > row.now then now else row.now).val ≤ s.clock.val
    split
    · rw [hnow]
    · exact hRel.clock_inv.row_now_le at_ row hslot
  have hle0 : row0.now.val ≤ now.val := by rw [← hnow]; exact hclk
  have hnc : now.val ≤ s.clock.val := by rw [hnow]
  have hold0 := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hslot0 : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row0 :=
    slotInv_now_bump hold0 hle hclk
  obtain ⟨hft, rowI, r2, deadline, a', at', pt', wt', hk, hdeadline, hr2,
    hack_s, hpers, hwt, hrow1⟩ :=
    tick_ecn_deferred_not_due_step bR bM eR eM hslot0 hnow.symm held.1 held.2 notDue hrun
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, _, _, _, f14, f15, _, _, _, _, f20, _⟩ :=
    idleKept_fields hk
  obtain ⟨mask, hm, hbit⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
    { rowI with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline }
  have hr2eq : r2 = { rowI with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask } := ok_inj (hr2.symm.trans hm)
  have hmaskLim : (mask.val &&& conn.COLD_LIMITED.val) = (rowI.cold_mask.val &&& conn.COLD_LIMITED.val) :=
    have h := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ mask hm; h
  have hmaskIw : (mask.val &&& conn.COLD_IW.val) = (rowI.cold_mask.val &&& conn.COLD_IW.val) :=
    have h := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of bR bM eR eM _ mask hm; h
  have k1 : r2.state = row.state := by rw [hr2eq]; exact f1
  have k2 : r2.generation = row.generation := by rw [hr2eq]; exact f2
  have k3 : r2.ends = row.ends := by rw [hr2eq]; exact f3
  have k4 : r2.bound = row.bound := by rw [hr2eq]; exact f4
  have k5 : r2.reset = row.reset := by rw [hr2eq]; exact f5
  have k6 : r2.reports = row.reports := by rw [hr2eq]; exact f6
  have k9 : r2.owes = true := by rw [hr2eq]; exact f9
  have kbit : (r2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hr2eq]
    exact hbit.trans (show (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) = _ by rw [f8])
  have g1 : row1.state = row.state := by rw [hrow1]; exact k1
  have g2 : row1.generation = row.generation := by rw [hrow1]; exact k2
  have g3 : row1.ends = row.ends := by rw [hrow1]; exact k3
  have g4 : row1.bound = row.bound := by rw [hrow1]; exact k4
  have g5 : row1.reset = row.reset := by rw [hrow1]; exact k5
  have g6 : row1.reports = row.reports := by rw [hrow1]; exact k6
  have gbit : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by rw [hrow1]; exact kbit
  have hftI : HasFourTuple rowI.state := by rw [f1]; exact hft
  have hid : slotRecordId at_ rowI = slotRecordId at_ row := by unfold slotRecordId; rw [f2]
  have hid1 : slotRecordId at_ row1 = slotRecordId at_ row := by unfold slotRecordId; rw [g2]
  have hdeadI : deadline.val =
      min (rowI.retrans.retry_since.val + rowI.rtt.rto.val) seq.FAR.val := by
    rw [f7, f20]; exact hdeadline
  set nm := slotRecordId at_ row
  set p := endsToPair row.ends
  set release : Entry Msg := .ecnHoldReleased now.val
  set tag : Tagged Msg := ⟨some p, none, .entry release⟩
  set e0 : CallsEv Msg := closeEv nm p release
  set after := raiseFlags row1 { s with rows := back (some row1) }
  have noWireClose : NoWireClose (toHostLog [e0]) :=
    NoWireClose.conn (by
      intro _ equal
      dsimp only [release] at equal
      cases equal)
  have noWireClose_nrc : NoRttClearLog (toHostLog [e0]) :=
    NoRttClearLog.conn (by
      intro _ equal
      dsimp only [release] at equal
      cases equal)
  have timeList : ∀ e ∈ [e0], e.time = some s.clock.val := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    rw [hnow]
    rfl
  have atClock : (tcpHostForm config.receive_bytes key).At s.clock.val [e0] :=
    TcpLayerTopTimersTickShared.at_of_time_list _ timeList
  have own : ∀ e ∈ [e0], (tcpHostForm config.receive_bytes key).Own e := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨rfl, rfl⟩
  let recordStep (cs' : Nat → List (Inc Msg)) : Prop :=
    (TcpTopRel mem laws config key after (l ++ [e0]) h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ [e0])) cs' →
      RowsInv mem laws config key after cs' (l ++ [e0]) →
      OnTime (tcpHostForm config.receive_bytes key) l [e0] now.val now.val) ∧
    ∃ pre inc, cs nm = pre ++ [inc] ∧ cs' nm = pre ++ [extendLast inc (.entry release)]
  have hframed :=
    TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (s := s) (s' := raiseFlags row1 { s with rows := back (some row1) })
      (l := l) (h := h) (at_ := at_) (row := row) (row' := row1)
      (es := [e0]) (xs := [tag]) (cs := cs) (recordsFit := recordStep)
      (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by rw [g1]; exact notTimeWait))
      hRel hslot hup raiseFlags_ro raiseFlags_ao g2 g3 g4 g5
      (ne_closed_of_ft hft) (Or.inl g1)
      (fun _ hb => ⟨ne_closed_of_ft hft, by rw [← gbit]; exact hb⟩)
      rfl noWireClose noWireClose_nrc
      (by intro x hx; obtain rfl := List.mem_singleton.mp hx; rfl)
      (by intro x hx; obtain rfl := List.mem_singleton.mp hx; rw [hnow]; rfl)
      (by intro e he; obtain rfl := List.mem_singleton.mp he; exact ⟨rfl, rfl, rfl, rfl⟩)
      timeList
      (by intro st e he; obtain rfl := List.mem_singleton.mp he; rfl)
      (fun prs hprs hnd hmem => by
        refine ⟨prs, ?_, hnd, ?_⟩
        · unfold pendingReports at hprs ⊢
          rw [pendingReportsFrom_append, hprs, Option.bind_some]
          rfl
        · intro n r
          have hrp : rowPendingReports row1 = rowPendingReports row := by
            unfold rowPendingReports; rw [g6]
          rw [hrp]
          constructor
          · intro hin
            by_cases hn : n = nm
            · subst hn; exact Or.inr ⟨rfl, (hmem r).1 hin⟩
            · exact Or.inl ⟨hin, hn⟩
          · rintro (⟨hin, _⟩ | ⟨rfl, hr⟩)
            · exact hin
            · exact (hmem r).2 hr)
      (by
        obtain ⟨_, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
        have hrp : rowPendingReports row1 = rowPendingReports row := by
          unfold rowPendingReports; rw [g6]
        rw [g6, hrp]
        exact hp2 at_ row hslot)
      hR hRows oldNotBefore oldDue
      (fun hold => by
        have h1 := slotInv_now_bump (slotInv_now_bump hold hle hclk) hle0 hnc
        have hB := slotInv_idle_kept (slotInv_owes_true h1 hft) hft rfl hk
        have hfr := hold.slot_wf.connected
        obtain ⟨_, issLE, unaLE, nextLE, _, flight, _, maxWindow, _, _, _, _, _, _, _, _, _, _,
          _, _, lastClock, _, _, _, _, _, _, _, _, inc, last, hrm0, _⟩ := hfr hft
        obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.mp last
        have hmI : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm rowI inc :=
          rmi_idle_kept
            (TcpLayerTopTimersTickRfc.rmi_owes_true
              (TcpLayerTopTimersTickRfc.rmi_now_bump (TcpLayerTopTimersTickRfc.rmi_now_bump hrm0 hle) hle0))
            (Nat.le_refl _) (fun _ => Nat.le_trans lastClock (Nat.le_trans hle hle0)) hk
        have hunaI : rowI.send.una = rowI.send.max := by
          rw [f10]
          exact UScalar.eq_of_val_eq (Nat.le_antisymm (le_trans unaLE nextLE)
            (Nat.le_of_not_gt held.1.2.2.2.2.1))
        have bounds (_ : HasFourTuple rowI.state) : RowBounds rowI := by
          unfold RowBounds
          rw [f10]
          exact ⟨issLE, le_trans unaLE nextLE, (span_of_room flight)⟩
        have hntwI : rowI.state ≠ .TimeWait := by rw [f1]; exact notTimeWait
        have hnm : nm ∈ names (toHostLog l) := hmI.in_names
        have hinc_mem : inc ∈ cs nm := by rw [hcs]; simp
        have clockInv := hRel.clock_inv
        have oldRecord := hR.1 nm hnm
        have hok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
          oldRecord.2.2.2.2.2.2.2.2 inc hinc_mem
        have timeOrder : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val := by
          rw [← hnow]
          exact TcpLayerTopTimersTickShared.ev_time_le_of_recReads oldRecord
            (fun ev mem ta time => clockInv.host_time_le _ (TcpLayerTopRecoverable.mem_subLog mem) ta time)
            inc hinc_mem
        have hretI : rowI.timers.retransmit.val ≤ now.val ∧
            rowI.timers.retransmit.val < seq.FAR.val := by
          rw [f15]
          exact held.1.2.2.2.1
        obtain ⟨hok', hno'⟩ := TcpLayerTopTimersTickEcnRfc.ecn_hold_released_ok
          hok hmI.no_pending_obl timeOrder
          (TcpLayerTopTimersTickEcnRfc.ecn_release_deadlines hmI hftI hntwI
            (bounds hftI).1 hunaI hretI).2
        have hpair : inc.pair = p := (hmI.pair_eq hftI).symm.trans (by rw [f3])
        set inc' := extendLast inc (.entry release)
        set newCs := csSnoc cs nm pre inc (.entry release)
        have hlog : entries inc'.log = entries inc.log ++ [release] :=
          TcpLayerTopTimersTickEcnRfc.entries_extendLast inc release
        have hpr : inc'.proto = inc.proto := by
          change proj (entries inc'.log) = proj (entries inc.log)
          rw [hlog]
          simp [release, proj, List.filterMap_append, Entry.event?]
        have newLast : newCs nm = pre ++ [inc'] := by simp [newCs, csSnoc, inc']
        have keepOther : ∀ n, n ≠ nm → newCs n = cs n :=
          fun n ne => by unfold newCs csSnoc; exact ite_eq_right ne
        have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ [e0])) newCs := by
          rw [toHostLog_append]
          exact TcpLayerTopTimersTickShared.hostReads_snoc_timer_entry hR hnm hcs (t := now.val) (some p)
            release
            (fun ev mem ta time => by rw [← hnow]; exact clockInv.host_time_le ev mem ta time)
            (fun q eq => by cases eq; exact hpair.symm) rfl rfl rfl rfl rfl
            (fun ev eq => by dsimp only [release] at eq; cases eq) (fun _ eq => by dsimp only [release] at eq; cases eq)
            ⟨(fun _ _ eq => by dsimp only [release] at eq; cases eq), (fun _ _ eq => by dsimp only [release] at eq; cases eq), (fun _ _ eq => by dsimp only [release] at eq; cases eq)⟩
            (fun hend => by change ended inc'.proto = true at hend; rw [hpr, hmI.not_ended] at hend; cases hend)
            hok'
        obtain ⟨net, _, _, trace⟩ := hok
        have hclean := cong_clean_of_row hmI (bounds hftI).1 hunaI
          (by rw [f10]; exact maxWindow) trace
        have hrm2 : ∀ mask' : U8,
            r2 = { rowI with
              incarnation.ecn.timer_hold := false
              incarnation.timers.retransmit := deadline
              incarnation.cold_mask := mask' } →
            ∀ w : U64, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [e0]) nm
              { r2 with incarnation.timers := { r2.timers with wake := w } } inc' := by
          intro mask' heq w
          have kept := rmi_ecn_hold_released (mask := mask') (deadline := deadline) (now := now.val)
            hmI bounds hftI hunaI hntwI (fun est => (hclean hftI est).2) (by rw [← hlog]; exact hno')
          rw [hpair] at kept
          rw [heq]
          exact rmi_wake_set w kept
        obtain ⟨w, _, hw⟩ := TcpLayerTopTimersTickRow.timers_settle_spec r2.timers
        have hC := (TcpLayerTopTimersTickEcnSlot.slotInv_ecn_release (es := [e0]) (cs' := newCs)
          (inc := inc) (inc' := inc') bR bM eR eM hB hftI hunaI f9 (Or.inr hdeadI) hr2 hw
          (by rw [hid]; exact hcs) (by rw [hid]; exact newLast) rfl hpr rfl rfl
          (fun f => by unfold lastCall; rw [hlog, List.reverse_append]; rfl) hno'
          (fun mask' heq => by rw [hid]; exact hrm2 mask' heq w)).1
        have hT := slotInv_tick_tail hC (show HasFourTuple r2.state by rw [k1]; exact hft) k9
          (tick_ack_cases hack_s) hpers hwt
        have hT1 : SlotInv laws config key newCs (l ++ [e0]) s.clock s.reports_owed s.advice_owed at_ row1 := by
          rw [hrow1]
          exact hT
        refine ⟨newCs, inc', hR', keepOther, ?_, hRows.reopen_no_syn_data nm hnm inc hinc_mem,
          ?_, ?_, slotInv_host hT1 hup.clock raiseFlags_ro raiseFlags_ao,
          (fun hc => absurd (g1.symm.trans hc) (ne_closed_of_ft hft)), ?_, ?_⟩
        · intro c hc
          rw [newLast] at hc
          rw [hcs, List.dropLast_concat]
          rcases List.mem_append.mp hc with old | new
          · exact Or.inl old
          · exact Or.inr (List.mem_singleton.mp new)
        · intro listening
          have ended' := ended_of_nextStart_listen inc'.toConn listening
          change ended inc'.proto = true at ended'
          rw [hpr, hmI.not_ended] at ended'
          cases ended'
        · rw [hpr]
          exact hRows.all_syns_ws nm hnm inc hinc_mem
        · intro _
          rw [hrow1]
          exact rmi_tick_tail_of (row := { r2 with incarnation.timers := { r2.timers with wake := w } })
            (hrm2 r2.cold_mask (by rw [hr2eq]) w) (tick_ack_cases hack_s)
        · refine ⟨fun post postReads postRows => ?_, pre, inc, hcs, newLast⟩
          have changed :
              TcpLayerTopFrameHost.SlotStep mem laws s after cs newCs l [e0]
                s.clock.val at_ row row1 pre inc inc' := by
            refine
              { slot := hslot
                at_row := hup.at_row
                count := hup.count
                other := hup.other
                generation_eq := g2
                cs_nm := hcs
                cs'_nm := newLast
                cs'_other := keepOther
                start_eq := rfl
                pair_eq := rfl
                carried_eq := rfl
                agreed_eq := rfl
                match0 := hrm0
                quiet := ?_
                clk_le := by rw [hup.clock]
                reports_owed := raiseFlags_ro }
            intro tagged found
            change tagged ∈ [HostEv.conn nm tag] at found
            obtain rfl := List.mem_singleton.mp found
            exact ⟨tag, rfl, rfl, by rw [hnow]; rfl⟩
          have timed := TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step
            (reduced := false) hRel hR hRows post postReads postRows changed hup.clock
            (ne_closed_of_ft hft) g1 hpr atClock own
            (by intro event member t feedback; obtain rfl := List.mem_singleton.mp member; nofun)
          simpa only [hnow] using timed.2.2)
  obtain ⟨rel', cs', reads', rows', nb', due', other, timed, pre, inc, oldLast, newLast⟩ := hframed
  have hk_row : IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now := hk
  have hrowClock : row.now.val ≤ row1.now.val := by
    rw [hrow1, hr2eq]
    change row.now.val ≤ rowI.now.val
    rw [f14]
    exact hnow_le
  have hrec_step : RecordsInv laws s cs → RecordsInv laws after cs' := by
    intro holdRec
    refine recordsInv_step holdRec hup.count hup.other other hslot hup.at_row (fun lastRec => ?_)
    rw [oldLast] at lastRec
    rw [hid1, newLast]
    exact lastRec.of_snoc
      (ReopenKept.of_same g1
        (by
          obtain ⟨_, _, _, _, _, _, _, _, m9, _⟩ := TcpLayerTopTimersTickRtoShape.idleKept_more hk
          rw [hrow1, hr2eq]
          exact m9)
        hrowClock)
      (fun old => (rowRecords_of_held_future (hheld := held.1.2.2.2.2.2) old hnow_le held.1.2.2.2.2.1 hk_row hr2eq
        (tick_ack_cases hack_s) hrow1
        held.2 (fun hfar => by
          have hlt := held.1.2.2.2.1.2
          rw [hfar] at hlt
          exact Nat.lt_irrefl _ hlt) hmaskLim hmaskIw).1)
  exact ⟨rel', by simpa only [hnow] using atClock, own, timed rel' reads' rows',
    ⟨cs', reads', rows', nb', due', other, hrec_step⟩, g2, g3, g1⟩

/-- The `heldFuture` arrival tick step with exact slot write-back, frame, and `RecordsInv`. -/
theorem tick_row_out_held_future_with_last {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (held : TickHeldDeferred row now)
    (notDue : ¬ DeferredDeadlineDue row now)
    (notTimeWait : row.state ≠ .TimeWait)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    let nm := slotRecordId at_ row
    let es := [closeEv nm (endsToPair row.ends) (.ecnHoldReleased now.val)]
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TickFrame mem s s' at_ ∧
    TcpTopRel mem laws config key s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At now.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
    OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val ∧
    (∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ es) ∧
      NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
      (∀ n, n ≠ nm → cs' n = cs n) ∧
      (RecordsInv laws s cs → RecordsInv laws s' cs')) ∧
    row1.generation = row.generation ∧ row1.state = row.state ∧ SlotSome mem s' at_ row1 := by
  obtain ⟨kept, atNow, own, timed, records, gen, _, state⟩ :=
    tick_row_held_future_rel_with_last rel hR hRows oldNotBefore oldDue clock slot read
      held notDue notTimeWait run
  have step : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simpa [TickRun, held.1.2.1] using run
  have result := tick_row_out_of_due slot read (Or.inl held.1.2.1) step (Or.inl state)
    ⟨_, kept, atNow, own⟩ tick
  have direct : backToListen row.state row1.state = false := by rw [state, backToListen_same]
  rw [tick_row_for_take_spec mem s at_ now row row1 back read step, direct] at tick
  simp only [Bool.false_eq_true, ↓reduceIte] at tick
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj tick)
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) read
  exact ⟨result, tickFrame_of_slotUpdate hup rfl rfl, kept, atNow, own, timed, records,
    gen, state, (slot_cases hup slot at_ row1).2 (Or.inl ⟨rfl, rfl⟩)⟩

end HeldFutureCore

#print axioms no_timeWait_of_rowReads_deferred
#print axioms rmi_ecn_hold_released
#print axioms rowRecords_of_held_future
#print axioms tick_ecn_deferred_not_due_step
#print axioms tick_row_held_future_rel_with_last
#print axioms tick_row_out_held_future_with_last

end TcpLayerTopTimersTickHeldFuture
