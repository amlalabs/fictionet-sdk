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
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.WindowProbesKept
import TcpLayer.Lemmas.Log.KeepAliveNoSegment
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.IdleRestart.EndpointTraceUntimedSnocIdleRestart
import TcpLayer.Lemmas.Timers.IdleRestart.PlanOpenZeroOfEmpty
import TcpLayer.Lemmas.Timers.IdleRestart.RestartAfterIdleFullFrame
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Output.Plan
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersIdleRestart

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PlannerState

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem established_of_open_state
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {plan : output.Plan}
    (hold : SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed i row)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hp : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (hpos : plan.text > 0#u64)
    (four : HasFourTuple row.state)
    (noTw : row.state ≠ .TimeWait)
    (noSs : row.state ≠ .SynSent)
    (noSr : row.state ≠ .SynReceived)
    (hcnt : TcpLayerTopRowReads.ClosingNoText row) :
    established inc.agreed inc.proto = true := by
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]
    cases hst : row.state with
    | Closed | Listen => rw [hst] at four; exact absurd four (by simp [HasFourTuple])
    | SynSent => exact (noSs hst).elim
    | SynReceived => exact (noSr hst).elim
    | TimeWait => exact (noTw hst).elim
    | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      simp [rowPhase, hst]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hft := hold.slot_wf.connected
  obtain ⟨_, hiss_una, huna_nxt, hnxt_max, _⟩ := hft four
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    by_contra hnot
    have heq_u : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
    rcases (hold.syn_una_iss_sync four).2 heq_u with h1 | h2 | h3 | h4
    · exact noSs h1
    · exact noSr h2
    · have hempty : row.send_buffer.len = 0#usize := hm.syn_unacked_no_text four heq_u h3
      have hrun := hp
      have h3' : row.incarnation.state = .FinWait1 := h3
      rw [TcpEffect.plan_of_opened _ _ _ _ (Or.inr (Or.inl h3'))] at hrun
      have htxt := plan_open_zero_of_empty mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hempty hrun
      rw [htxt] at hpos
      exact absurd hpos (by decide)
    · have hempty : row.send_buffer.len = 0#usize := hcnt h4 heq_u
      have hrun := hp
      have h4' : row.incarnation.state = .Closing := h4
      rw [TcpEffect.plan_of_opened _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4')))))] at hrun
      have htxt := plan_open_zero_of_empty mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hempty hrun
      rw [htxt] at hpos
      exact absurd hpos (by decide)
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  have hsynack := (hm.snd_sync four hiss_lt_max).2.2.2.1
  unfold established
  rw [hpeer, hsynack]
  simp [hiss_lt_una]

end PlannerState

end TcpLayerTopTimersIdleRestart

namespace TcpLayerTopTimersIdleRestart

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame

section EndpointTracePreservation

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem hostReads_append_idleRestart
{cookies : Option TcpProtoSpec.Cookie.Tag}    {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {pre : List (Inc Msg)}
    {inc : Inc Msg} {nm : Nat} {t : Nat} (cv : CongestionVars)
    (reads : HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (named : nm ∈ names (toHostLog l)) (last : cs nm = pre ++ [inc])
    (times : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (live : ended inc.proto = false)
    (hstep : IdleRestartStepOk tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv)
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt)) :
    let eIdle : Entry Msg := .idleRestart t cv
    let inc' := Inc.appendOwn inc [Ev.entry eIdle]
    let esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
    HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog (l ++ esIdle))
      (TcpLayerTopTimersTickReads.csAppend cs nm pre inc [Ev.entry eIdle]) cookies ∧
    NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) ∧
    inc'.proto = inc.proto := by
  dsimp only
  have hmem : inc ∈ cs nm := by rw [last]; simp
  obtain ⟨net, hnet, hown, htrace⟩ := (reads.1 nm named).incOk inc hmem
  have ht_entries : ∀ y ∈ entries inc.log, y.time ≤ t :=
    entries_time_le_of_ev_time_le inc.log
      (TcpLayerTopTimersTickShared.ev_time_le_of_recReads (reads.1 nm named)
        (fun x hx ta hta => times (.conn nm x) (TcpLayerTopRecoverable.mem_subLog hx) ta hta) inc hmem)
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_snoc_idleRestart (ownConfig cfgOf nm) secret net 0
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t cv htrace hno
    ht_entries hstep
  have hlog : entries (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).log =
      entries inc.log ++ [.idleRestart t cv] := by
    rw [appendOwn_entries]
    simp [entries]
  have hproto : (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).proto = inc.proto := by
    unfold Conn.proto
    rw [show (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).toConn.log =
        (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).log from rfl]
    rw [show inc.toConn.log = inc.log from rfl]
    rw [hlog]
    simp [proj, List.filterMap_append, Entry.event?]
  have okBefore : (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).Ok (ownConfig cfgOf nm) secret 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net, hnet, ?_, ?_⟩
    · intro ev hev
      change ev ∈ inc.own ++ [Ev.entry (.idleRestart t cv)] at hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hown ev h1
      · obtain rfl := List.mem_singleton.mp h2; trivial
    · rw [hlog]; exact htrace'.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  have hreads' : HostReads cfgOf secret 0 tcpEndpointConfig
      (toHostLog (l ++ [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair (.idleRestart t cv)]))
      (TcpLayerTopTimersTickReads.csAppend cs nm pre inc [Ev.entry (.idleRestart t cv)]) cookies := by
    rw [toHostLog_append]
    have hcl : toHostLog [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair (.idleRestart t cv)] =
        ([Entry.idleRestart t cv].map (TcpLayerTopTimersTickReads.tickTag inc.pair)).map (HostEv.conn nm) :=
      TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair [.idleRestart t cv]
    rw [hcl]
    refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens reads named last rfl
      [.idleRestart t cv] times ?_ ?_ ?_ ?_ complete ?_ okBefore
    · intro e he; obtain rfl := List.mem_singleton.mp he; rfl
    · intro e he; obtain rfl := List.mem_singleton.mp he; trivial
    · intro t0 hmem'; obtain h := List.mem_singleton.mp hmem'; cases h
    · intro hend
      change ended (Inc.appendOwn inc [Ev.entry (.idleRestart t cv)]).proto = true at hend
      rw [hproto, live] at hend
      cases hend
    · intro u member
      have impossible := List.mem_singleton.mp member
      cases impossible
  exact ⟨hreads', by rw [hlog]; exact (by exact_flag hno'), hproto⟩

end EndpointTracePreservation

section ReceiptAndPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private theorem idleRestart_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat) (cv : CongestionVars)
    (started : phase inc.agreed inc.proto ≠ .start)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.idleRestart t cv]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    let eIdle : Entry Msg := .idleRestart t cv
    let esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
    ∀ o ∈ idleRestartKept, o.Kept deviceMtu nm l inc (l ++ esIdle) [Ev.entry eIdle] := by
  dsimp only
  set eIdle : Entry Msg := .idleRestart t cv
  set es : List (Entry Msg) := [eIdle]
  have hentries : entries (Inc.appendOwn inc [Ev.entry eIdle]).log = entries inc.log ++ es := by
    rw [appendOwn_entries]
    simp [entries, es]
  have hproto : (Inc.appendOwn inc [Ev.entry eIdle]).proto = inc.proto := by
    unfold Conn.proto
    rw [show (Inc.appendOwn inc [Ev.entry eIdle]).toConn.log = (Inc.appendOwn inc [Ev.entry eIdle]).log from rfl]
    rw [show inc.toConn.log = inc.log from rfl]
    rw [hentries]
    simp [es, eIdle, proj, List.filterMap_append, Entry.event?]
  have hnoOpen : ∀ ev ∈ ([Ev.entry eIdle] : List (Ev Msg)), ev.isOpen = false := by
    intro ev hev
    obtain rfl := List.mem_singleton.mp hev
    rfl
  have hquiet : ∀ e ∈ es, TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact entry_idleRestart_quiet t cv
  have hstall_q : ∀ e ∈ es, TcpLayerTopTimersTickRtoRmiLog.StallQuiet e := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨entry_idleRestart_quiet t cv,
      (fun _ _ h => by dsimp only [eIdle] at h; cases h),
      (fun _ _ h => by dsimp only [eIdle] at h; cases h),
      (fun _ _ _ h => by dsimp only [eIdle] at h; cases h)⟩
  have hlisten_q : ∀ e ∈ es, (∀ t0 c0, e ≠ Entry.user t0 c0) ∧
      (∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨(fun _ _ h => by dsimp only [eIdle] at h; cases h), (fun _ hev => by cases hev)⟩
  have hnoSet : ∀ e ∈ es, e.setting = false := fun e he => by
    obtain rfl := List.mem_singleton.mp he; rfl
  have hfold_inert : ∀ {β : Type} (f : β → List (Entry Msg) × Entry Msg → β) (init : β),
      (∀ p acc, f acc (p, eIdle) = acc) →
      (prefixes (entries inc.log ++ es)).foldl f init = (prefixes (entries inc.log)).foldl f init :=
    fun f init h => TcpLayerTopTimersTickRtoRmiLog.foldl_prefixes_append_inert f init (entries inc.log) es
      (fun e he => by obtain rfl := List.mem_singleton.mp he; exact h)
  have hlast_eq : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc.log ++ es) f = lastCall (entries inc.log) f := fun f => by
    simp [lastCall, es, eIdle, List.reverse_append, List.filterMap_append]
  have hany_eq : ∀ (g : Entry Msg → Bool), g eIdle = false →
      (entries inc.log ++ es).any g = (entries inc.log).any g := fun g hg => by
    simp [es, List.any_append, hg]
  have hproj_eq : proj (entries inc.log ++ es) = proj (entries inc.log) := by
    rw [TcpLayerTopDataRfc.proj_append]
    simp [es, eIdle, proj, Entry.event?]
  intro o ho
  cases o
  case closures => exact TcpLayerTopStreamClosed.closures_kept_one trivial
  all_goals first
    | exact False.elim ((by decide : _ ∉ idleRestartKept) ho)
    | simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, hentries, hproto]
  case newest => exact fun _ h => h
  case names =>
    rw [toHostLog_append]
    exact fun _ member => TcpLayerTopTimersTickLogParts.names_subset_append _ _ member
  case awaits =>
    rw [toHostLog_append,
      show [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle] =
        [eIdle].map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair) from rfl,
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
      exact TcpLayerTopTimersTickReads.listens_append_noOpen _ _ hnoOpen
    · exact hany_eq Entry.closeCall rfl
    · simp only [es, nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
        ttlNow, openedPassively, settingsNow, Settings.read_append,
        Settings.read_of_noSettings _ _ hnoSet, hlast_eq, and_self, trivial]
  case released =>
    simp only [TcpLayerLogReleased.releasedIn_eq_lastCall, hentries, hlast_eq]
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case streams =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold sendStream; simp [es, eIdle, List.filterMap_append]
    · unfold written sendStream; simp [es, eIdle, List.filterMap_append]
    · exact TcpLayerTopTimersTickRtoRmiLog.sentNew_append_noSent inc.agreed es (entries inc.log)
        (fun e he => by obtain rfl := List.mem_singleton.mp he; exact fun _ _ h => by dsimp only [eIdle] at h; cases h)
    · unfold receivedStream; simp [es, eIdle, List.filterMap_append]
    · unfold urgentEndOffset
      rw [show es = [eIdle] from rfl, TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
      rfl
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h, fun _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive =>
    have none : TcpLayerTopLogKeepAlive.NoSegment eIdle := ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    simp [es, TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _ _ _ none,
      TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment _ _ _ none]
  case windowProbes =>
    have silent : ∀ e ∈ es, WindowSilent e := fun e he => by
      obtain rfl := List.mem_singleton.mp he
      exact entry_idleRestart_quiet t cv
    exact windowProbes_keptTo_of_silent es rfl hentries silent
  case rto =>
    exact ⟨rtoAfter_snoc_idleRestart tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv,
      TcpLayerRtoWhole.wholeRto_same
        (rtoAfter_snoc_idleRestart tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv)
        (by simp [es, eIdle, Entry.isRtt]),
      fun y => lastSend_snoc_idleRestart tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv y⟩
  case stall =>
    refine ⟨by rw [hproj_eq], fun y hout => ?_⟩
    obtain ⟨_, hstall, _, _⟩ := TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
      inc.agreed y t es (entries inc.log) hstall_q hout
    exact ⟨hstall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y es
        (entries inc.log) hstall_q hout, fun k hss =>
      TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet inc.agreed _ es y k hstall_q hout
        hss⟩
  case pfx => exact ⟨es, rfl⟩
  case ecnF =>
    intro Bf Rn bR bM eR eM lwB lwE rw h hft
    dsimp only [Fld.holds] at h ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries, hproto] at h ⊢
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h hft
    have hsn_s : sentNew inc.agreed (entries inc.log ++ [eIdle]) = sentNew inc.agreed (entries inc.log) :=
      TcpLayerTopTimersTickRtoRmiLog.sentNew_append_noSent inc.agreed [eIdle] (entries inc.log)
        (fun e he => by obtain rfl := List.mem_singleton.mp he; exact fun _ _ h => by dsimp only [eIdle] at h; cases h)
    have hlro : lastReductionOffset inc.agreed (entries inc.log ++ [eIdle]) =
        lastReductionOffset inc.agreed (entries inc.log) := by
      unfold lastReductionOffset
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hred_imp : reducedThisWindow inc.agreed (entries inc.log) = true →
        reducedThisWindow inc.agreed (entries inc.log ++ [eIdle]) = true := by
      intro hred
      unfold reducedThisWindow at hred ⊢
      rw [hproj_eq, hsn_s, hlro]
      exact hred
    refine ⟨e1, e2, e3, e4, e5, e6, fun hred => hred_imp (e7 hred), ?_, ?_⟩
    · intro hntw i x m hi hact hece hmay hred c hc hcw hmid
      have hilt : i < (entries inc.log).length :=
        lt_of_getElem?_snoc_ne_local hi (fun h0 => by dsimp only [eIdle] at h0; cases h0)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hred hc
      have hmid' : ∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
          (e'.ecnHoldExpiry? = none) :=
        fun j hij hjl e' hj => hmid j hij (by simp; omega) e' (by rwa [List.getElem?_append_left hjl])
      obtain ⟨h1, h2⟩ := e8 hntw i x m hi hact hece hmay hred c hc hcw hmid'
      refine ⟨h1, ?_⟩
      rw [rtoAtReaction_snoc_idleRestart tcpEndpointConfig.rto inc.agreed (entries inc.log) t cv hilt]
      exact h2
    · rw [hlro, hsn_s]
      exact ⟨e9, e10.1, fun g off hoff => by
        rw [hlro] at hoff
        rw [hsn_s]
        exact e10.2 g off hoff⟩
  case karnF =>
    intro Bf Rn bR bM eR eM lwB lwE rw h hft
    dsimp only [Fld.holds] at h ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries] at h ⊢
    obtain ⟨k1, k2⟩ := h hft
    refine ⟨fun ha => ?_, fun hst hna i s n hi hget hck hss honce y hy1 hy2 hocc => ?_⟩
    · obtain ⟨h1, h2, i, s, n, hi, hget, hs_at, hss, honce, hocc⟩ := k1 ha
      refine ⟨h1, h2, i, s, n, by simp; omega, by rwa [List.getElem?_append_left hi], hs_at,
        by rwa [List.take_append_of_le_length (Nat.le_of_lt hi)],
        (sentOnce_snoc_idleRestart inc.agreed (entries inc.log) t cv hi s).mpr honce, hocc⟩
    · have hilt : i < (entries inc.log).length :=
        lt_of_getElem?_snoc_ne_local hget (fun h0 => by dsimp only [eIdle] at h0; cases h0)
      rw [List.getElem?_append_left hilt] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
      have honce0 := (sentOnce_snoc_idleRestart inc.agreed (entries inc.log) t cv hilt s).mp honce
      rcases k2 hst hna i s n hilt hget (karnCookie_prefix hck) hss honce0 y hy1 hy2 hocc with
        ⟨k, tk, rk, hik, hklt, hkt⟩ | ⟨k, e', hik, hklt, hke, hmat⟩
      · exact Or.inl ⟨k, tk, rk, hik, by simp; omega, by rwa [List.getElem?_append_left hklt]⟩
      · exact Or.inr ⟨k, e', hik, by simp; omega, by rwa [List.getElem?_append_left hklt],
          by rwa [List.take_append_of_le_length (Nat.le_of_lt hklt)]⟩
  case pathRoom => exact fun old e hmem t0 n0 hkind => old e hmem t0 n0 hkind
  case listenCarried =>
    rw [TcpLayerTopFrame.appendOwn_log]
    exact TcpLayerTopTimersTickRtoRmiLog.listenCarried_append inc.agreed es inc.log started hlisten_q
  case settingsRead =>
    exact TcpLayerTopInv.settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) es hnoSet

variable {M Bf Rn Rw Ow : Type}

theorem rowMatchesInc_after_idleRestart     {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row restarted : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s i row)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (four : HasFourTuple row.state) (noTw : row.state ≠ .TimeWait)
    (noSs : row.state ≠ .SynSent) (noSr : row.state ≠ .SynReceived)
    (mssBound : row.congestion.mss.val ≤ 65535)
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (true, restarted))
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.idleRestart now.val
        ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩])
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    let cv : CongestionVars := ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val,
      restarted.congestion.mss.val⟩
    let nm := slotRecordId i row
    let eIdle : Entry Msg := .idleRestart now.val cv
    let esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
    let inc' := Inc.appendOwn inc [Ev.entry eIdle]
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ esIdle) nm restarted inc' := by
  dsimp only
  set cv : CongestionVars := ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val,
    restarted.congestion.mss.val⟩
  set nm := slotRecordId i row
  set eIdle : Entry Msg := .idleRestart now.val cv
  set esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
  set inc' := Inc.appendOwn inc [Ev.entry eIdle]
  have hstarted : phase inc.agreed inc.proto ≠ .start := by
    rw [hrm.phase_eq]
    cases hst : row.state with
    | Closed | Listen => rw [hst] at four; exact absurd four (by simp [HasFourTuple])
    | SynSent => exact (noSs hst).elim
    | SynReceived => exact (noSr hst).elim
    | TimeWait => exact (noTw hst).elim
    | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      simp [rowPhase, hst]
  have hframe := restart_after_idle_full_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted now mssBound hrun
  have unchanged := idleRestart_unchanged hframe
  have kept := idleRestart_log_kept (deviceMtu := deviceMtu) nm l inc now.val cv hstarted hno'
  have bounds := rowBounds_of_rowsInv hRows hslot
  refine rowMatchesInc_frame hrm bounds idleRestartChangedParts unchanged idleRestartKept kept ?_
  frame_rest
  case smss_le_send_mss =>
    exact TcpLayerTopFrame.smss_le_send_mss_of_mss hrm.smss_le_send_mss (fun _ => four)
      (unchanged .agreed (by decide)) hframe.mss
  case ack_owed_read =>
    exact ackOwedRead_of_kept hrm bounds (unchanged .state (by decide)) (unchanged .ackOwed (by decide))
      (kept _ (by decide)) (kept _ (by decide)) (by simp [entries, AckSend, eIdle])
  case listen_sync =>
    intro hlisten
    rw [unchanged .state (by decide)] at hlisten
    rw [hlisten] at four
    exact absurd four (by simp [HasFourTuple])
  case invalid_ack_sync =>
    intro _ rb k
    have hproto : inc'.proto = inc.proto := by
      unfold Conn.proto
      rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl,
        appendOwn_entries]
      simp [entries, eIdle, proj, List.filterMap_append, Entry.event?]
    change match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc'.agreed inc'.proto with
      | none => restarted.recv_cold.invalid_ack_at = seq.FAR
      | some t => restarted.recv_cold.invalid_ack_at.val = t
    rw [hproto, show inc'.agreed = inc.agreed from rfl, hframe.recv_cold]
    exact hrm.invalid_ack_sync four rb k
  case cubic_sync =>
    intro _ _ active
    obtain ⟨previous, reno⟩ := hframe.active_epoch active
    have cubic := (hrm.cubic_sync four noTw previous).2.1
    rw [reno] at cubic
    cases cubic
  case cong_sync =>
    intro _ hest'
    have hent : entries inc'.log = entries inc.log ++ [eIdle] := by
      rw [appendOwn_entries]; simp [entries, eIdle]
    have hproto : inc'.proto = inc.proto := by
      unfold Conn.proto
      rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl]
      rw [show entries inc'.log = entries inc.log ++ [eIdle] from hent]
      simp [eIdle, proj, List.filterMap_append, Entry.event?]
    have hagr : inc'.agreed = inc.agreed := rfl
    have hest : established inc.agreed inc.proto = true := by
      rwa [hagr, hproto] at hest'
    obtain ⟨_, hm1, hm2, hda1, hda2, hrec1, hrec2, hep, hrto,
        hhas, hlast, hcongH⟩ := hrm.cong_sync four hest
    have hmss_eq : restarted.congestion.mss = row.congestion.mss := hframe.mss
    have hrec_eq : restarted.congestion.recovery = row.congestion.recovery := hframe.recovery
    have hrecpt_eq : restarted.congestion.recover = row.congestion.recover := hframe.recover
    have hdup_eq : restarted.congestion.duplicate_acks = row.congestion.duplicate_acks := hframe.duplicate_acks
    have hre_eq : restarted.congestion.round_end = row.congestion.round_end := hframe.round_end
    have hlog_eq : entries inc'.log = entries inc.log ++ [eIdle] := hent
    have hquiet : ∀ e ∈ [eIdle], TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := fun e he => by
      obtain rfl := List.mem_singleton.mp he; exact entry_idleRestart_quiet now.val cv
    have hcn_after : congestionNow (entries inc'.log) = some cv := by
      rw [hlog_eq]; exact congestionNow_snoc_idleRestart (entries inc.log) now.val cv
    have hdup_after : dupAcks inc'.agreed (entries inc'.log) = dupAcks inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact dupAcks_snoc_idleRestart _ _ now.val cv
    have hrec_after : inRecovery inc'.agreed (entries inc'.log) = inRecovery inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact inRecovery_snoc_idleRestart _ _ now.val cv
    have hep_after : lossEpisode inc'.agreed (entries inc'.log) = lossEpisode inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact lossEpisode_snoc_idleRestart _ _ now.val cv
    have hrto_after : rtoRecoveryPoint inc'.agreed (entries inc'.log) = rtoRecoveryPoint inc.agreed (entries inc.log) := by
      rw [hagr, hlog_eq]; exact rtoRecoveryPoint_snoc_idleRestart _ _ now.val cv
    refine ⟨⟨cv, hcn_after, rfl, rfl, rfl⟩,
      by rw [hframe.agreed, hmss_eq]; exact hm1,
      by rw [hframe.agreed, hframe.ends, hmss_eq]; exact hm2,
      by rw [hdup_eq, hdup_after]; exact hda1,
      fun h => by rw [hdup_eq] at h; rw [hdup_eq, hdup_after]; exact hda2 h,
      by rw [hrec_eq, hrec_after, hep_after]; exact hrec1,
      fun h => by rw [hrec_after] at h; rw [hep_after]; exact hrec2 h,
      fun ep' hep' => ?_,
      ⟨fun hne => by rw [hframe.send, hrecpt_eq]; exact hrto.1 (by rwa [hrto_after] at hne),
        fun rp hrp => by rw [hframe.send, hrecpt_eq]; exact hrto.2 rp (by rwa [hrto_after] at hrp)⟩,
      by rw [hframe.eq, hproto]; exact hhas,
      fun r hr => by rw [hframe.eq]; exact hlast r (by rwa [hproto] at hr),
      ?_⟩
    · rw [hep_after] at hep'
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hep ep' hep'
      rw [hframe.send, hframe.send_cold, hrecpt_eq, hagr, hlog_eq]
      exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [eIdle])
        (fun e he s n h => by
          obtain rfl := List.mem_singleton.mp he
          dsimp only [eIdle] at h
          cases h)
        e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
    · unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at hcongH ⊢
      dsimp only at hcongH ⊢
      obtain ⟨hprev, havoid, hrepH⟩ := hcongH
      refine ⟨?_, ?_, repairHist_append_idleRestart hlog_eq⟩
      · change match (lossEpisode inc'.agreed (entries inc'.log)).2 with
          | none => restarted.send_cold.prev_loss_end = 0#u64
          | some w =>
              restarted.send_cold.prev_loss_end ≠ 0#u64 ∧
              UInt32.ofNat restarted.send_cold.prev_loss_start.val = w.start ∧
              UInt32.ofNat restarted.send_cold.prev_loss_end.val = w.windowEnd ∧
              restarted.send_cold.prev_loss_start.val < restarted.send_cold.prev_loss_end.val ∧
              ((lossEpisode inc'.agreed (entries inc'.log)).1 = none →
                restarted.send.una.val < restarted.send_cold.prev_loss_end.val) ∧
              restarted.send_cold.prev_loss_end.val - restarted.send_cold.prev_loss_start.val < 2147483648 ∧
              restarted.send_cold.prev_loss_start.val - restarted.send.una.val < 2147483648 ∧
              restarted.send_cold.prev_loss_end.val - restarted.send.una.val < 2147483648
        rw [hep_after, hframe.send, hframe.send_cold]
        exact hprev
      · intro k s0 n0 hk hget hss_s y hy1 hy2 hocc hstay
        have hkL : k < (entries inc.log).length := by
          rw [hlog_eq] at hk hget
          exact lt_of_getElem?_snoc_ne_local hget (fun h => by dsimp only [eIdle] at h; cases h)
        rw [hlog_eq, List.getElem?_append_left hkL] at hget
        rw [hlog_eq, hagr, List.take_append_of_le_length (Nat.le_of_lt hkL)] at hss_s
        rw [hframe.send] at hy1 hy2
        rw [hlog_eq, hagr] at hstay
        have hcold := havoid k s0 n0 hkL hget hss_s y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
        have sums := TcpLayerTopTimersTickRtoRmiLog.avoidance_sum_snoc_zero inc.agreed (entries inc.log)
          eIdle k (by dsimp only [eIdle])
        rw [hlog_eq, hagr]
        dsimp only at sums
        constructor
        · intro hre_le
          have oldBeyond : row.congestion.round_end.val ≤ y := by rwa [hre_eq] at hre_le
          refine Eq.trans ?_ (hcold.1 oldBeyond)
          convert sums using 1 <;>
            (congr 1
             apply List.map_congr_left
             intro j _
             clear havoid hcold sums hrepH hprev hhas hlast hrto hep hrm hRows hrun
             split <;> split <;> simp_all)
        · intro hre_lt
          have oldBefore : y < row.congestion.round_end.val := by rwa [hre_eq] at hre_lt
          have hmax_le : maxSmssInRange (entries inc.log) k ((entries inc.log).length - 1) ≤
              maxSmssInRange (entries inc.log ++ [eIdle]) k ((entries inc.log ++ [eIdle]).length - 1) := by
            simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
            exact maxSmssInRange_snoc_end_ge (entries inc.log) eIdle k hkL
          refine Nat.le_trans ?_ ((hcold.2 oldBefore).trans hmax_le)
          apply Nat.le_of_eq
          convert sums using 1 <;>
            (congr 1
             apply List.map_congr_left
             intro j _
             clear havoid hcold sums hmax_le hrepH hprev hhas hlast hrto hep hrm hRows hrun
             split <;> split <;> simp_all)

end ReceiptAndPlus

#print axioms established_of_open_state
#print axioms hostReads_append_idleRestart
#print axioms rowMatchesInc_after_idleRestart
end TcpLayerTopTimersIdleRestart
