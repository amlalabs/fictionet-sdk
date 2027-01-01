import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Lemmas.Close.Call.Records.CallClose.SameAndSync

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2 TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
open TcpLayerTopTimersTickSlot
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
open CallCloseInternal


/-- Prepare the same early CLOSE trace after recording the application's RELEASE. -/
private theorem release_early_endpoint {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {nm t : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {init : List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (last : cs nm = init ++ [inc])
    (times : ∀ ev ∈ toHostLog l, ∀ time, ev.time = some time → time ≤ t)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (phaseRead : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent)
    (stillEarly : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false)
    (live : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true)
    (notClosing : (entries inc.log).any Entry.closeCall = false) :
    let ev : Ev Msg := .entry (.user t .release)
    let released := TcpLayerTopFrame.Inc.appendOwn inc [ev]
    let host := toHostLog l ++ [.conn nm ⟨none, none, ev⟩]
    let record := fun n => if n = nm then init ++ [released] else cs n
    let tr := entries released.log
    let first := tr ++ [Entry.user t .close]
    let closed := first ++ [Entry.wire (.closed t .userClose)]
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig host record (tcpCookieTags cookieKey) ∧
    released.proto = inc.proto ∧
    ∃ net, network inc.pair = some net ∧ (∀ e ∈ released.own, e.Ok net) ∧
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed first inc.start.isReopened
          (hostStaleOffer host record nm released) (hostHandedOff host record nm released)
          (released.own.any Ev.isRebuilt) ∧
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed closed inc.start.isReopened
          (hostStaleOffer host record nm released) (hostHandedOff host record nm released)
          (released.own.any Ev.isRebuilt) ∧
      (queued inc.agreed (entries inc.log) = 0 →
        NoPendingEndpointObligations tcpEndpointConfig inc.agreed closed inc.start.isReopened (cookie := released.own.any Ev.isRebuilt)) ∧
      (0 < queued inc.agreed (entries inc.log) →
        EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 tcpEndpointConfig
          inc.agreed (closed ++ [.report t .closing]) inc.start.isReopened
          (hostStaleOffer host record nm released) (hostHandedOff host record nm released)
          (released.own.any Ev.isRebuilt) ∧
        NoPendingEndpointObligations tcpEndpointConfig inc.agreed
          (closed ++ [.report t .closing]) inc.start.isReopened (cookie := released.own.any Ev.isRebuilt)) := by
  intro ev released host record tr first closed
  obtain ⟨reads', obligations⟩ := release_call_reads reads matched last times complete
  have hostReads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig host record (tcpCookieTags cookieKey) := by
    rw [toHostLog_append] at reads'
    exact reads'
  have original : nm ∈ names host := by
    rw [show host = toHostLog l ++ [_] from rfl, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ matched.in_names
  have member : released ∈ record nm := by simp [record]
  obtain ⟨net, netEq, own, trace⟩ := (hostReads.1 nm original).2.2.2.2.2.2.2.2 released member
  have entriesEq : tr = entries inc.log ++ [.user t .release] := TcpLayerTopFrame.appendOwn_entries inc _
  have protoEq : released.proto = inc.proto := by
    change proj tr = proj (entries inc.log)
    rw [entriesEq, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ (by decide)]
  have eachTime : ∀ e ∈ tr, e.time ≤ t := by
    apply entries_time_le_of_host hostReads original member
    intro ev member time stamp
    change ev ∈ toHostLog l ++ [_] at member
    rcases List.mem_append.1 member with old | new
    · exact times ev old time stamp
    · obtain rfl := List.mem_singleton.1 new
      cases stamp
      exact Nat.le_refl _
  have stillLive : connectionLive inc.agreed tr inc.start.isReopened = true := by
    rw [entriesEq]
    unfold connectionLive
    rw [List.any_append, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ (by decide)]
    simpa only [connectionLive, List.any_cons, List.any_nil, show Entry.openCall (.user t .release : Entry Msg) = false from rfl,
      Bool.or_false] using live
  have noClose : tr.any Entry.closeCall = false := by rw [entriesEq, List.any_append, notClosing]; rfl
  have noAbort : tr.any Entry.abortCall = false := by rw [entriesEq, List.any_append, matched.no_abort_call]; rfl
  have queueEq : queued inc.agreed tr = queued inc.agreed (entries inc.log) := by
    unfold queued
    rw [entriesEq, TcpLayerTopHandshakeStatusSet.sentNew_snoc_status_or_setting]
    simp [written, sendStream, List.filterMap_append]
  obtain ⟨closeTrace, endTrace, noReport, report⟩ :=
    endpoint_close_early_steps (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed tr inc.start.isReopened t trace (by exact_flag obligations) eachTime
      (by rw [show proj tr = inc.proto from protoEq]; exact matched.not_ended)
      (by rw [show proj tr = inc.proto from protoEq]; exact matched.not_awaiting_rst)
      (by rw [show proj tr = inc.proto from protoEq]; exact matched.not_pending_abort)
      (by rw [show proj tr = inc.proto from protoEq]; exact phaseRead)
      (by rw [show proj tr = inc.proto from protoEq]; exact stillEarly.1)
      (by rw [show proj tr = inc.proto from protoEq]; exact stillEarly.2)
      stillLive noClose noAbort
  exact ⟨hostReads, protoEq, net, netEq, own, closeTrace, endTrace,
    fun h => noReport (queueEq ▸ h), fun h => report (queueEq ▸ h)⟩

/-- Append the early CLOSE and its closed observation to the selected release record. -/
private theorem release_early_reads {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {nm t : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {init : List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (last : cs nm = init ++ [inc])
    (times : ∀ ev ∈ toHostLog l, ∀ time, ev.time = some time → time ≤ t)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (phaseRead : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent)
    (stillEarly : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false)
    (live : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true)
    (notClosing : (entries inc.log).any Entry.closeCall = false)
    (report : Bool)
    (hasQueued : if report then 0 < queued inc.agreed (entries inc.log)
      else queued inc.agreed (entries inc.log) = 0) :
    let wire : CallsEv Msg := .host (.conn nm ⟨none, none, .entry (.wire (.closed t .userClose))⟩)
    let es := [.release t nm true, wire] ++ if report then [.queueReport nm t .closing] else []
    let log : List (Ev Msg) := [.entry (.user t .release), .entry (.user t .close),
      .entry (.wire (.closed t .userClose))] ++ if report then [.entry (.report t .closing)] else []
    let next := TcpLayerTopFrame.Inc.appendOwn inc log
    let records := fun n => if n = nm then init ++ [next] else cs n
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) records (tcpCookieTags cookieKey) ∧
    next.proto = inc.proto ++ [.closeRequested t, .closed t .userClose] ∧
    ∃ net, network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed (entries next.log) inc.start.isReopened
        (hostStaleOffer (toHostLog (l ++ es)) records nm next)
        (hostHandedOff (toHostLog (l ++ es)) records nm next) (next.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries next.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  intro wire es log next records
  obtain ⟨afterRelease, keptProto, net, networkEq, releaseOwn, closeTrace, endTrace, noReport, queueReport⟩ :=
    release_early_endpoint reads matched last times complete phaseRead stillEarly live notClosing
  let release : Ev Msg := .entry (.user t .release)
  let close : Ev Msg := .entry (.user t .close)
  let closed : Ev Msg := .entry (.wire (.closed t .userClose))
  let r0 := TcpLayerTopFrame.Inc.appendOwn inc [release]
  let r1 := TcpLayerTopRecoverable.extendLast r0 close
  let r2 := TcpLayerTopRecoverable.extendLast r1 closed
  let c0 := fun n => if n = nm then init ++ [r0] else cs n
  let c1 := TcpLayerTopRecoverable.csSnoc c0 nm init r0 close
  let c2 := TcpLayerTopRecoverable.csSnoc c1 nm init r1 closed
  let L0 := toHostLog l ++ [.conn nm ⟨none, none, release⟩]
  let L1 := L0 ++ [.conn nm ⟨none, none, close⟩]
  let L2 := L1 ++ [.conn nm ⟨none, none, closed⟩]
  have read0 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig L0 c0 (tcpCookieTags cookieKey) := afterRelease
  have names0 : nm ∈ names L0 := by
    dsimp only [L0]
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ matched.in_names
  have names1 : nm ∈ names L1 := by
    dsimp only [L1]
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ names0
  have names2 : nm ∈ names L2 := by
    dsimp only [L2]
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ names1
  have snocTimes (L : List (HostEv Msg)) (e : Ev Msg) (atTime : e.time = some t)
      (old : ∀ ev ∈ L, ∀ time, ev.time = some time → time ≤ t) :
      ∀ ev ∈ L ++ [.conn nm ⟨none, none, e⟩], ∀ time, ev.time = some time → time ≤ t := by
    intro ev member time stamp
    rcases List.mem_append.1 member with before | single
    · exact old ev before time stamp
    · obtain rfl := List.mem_singleton.1 single
      exact Nat.le_of_eq (Option.some.inj (stamp.symm.trans atTime))
  have time0 := snocTimes (toHostLog l) release rfl times
  have time1 := snocTimes L0 close rfl time0
  have time2 := snocTimes L1 closed rfl time1
  have r1Entry : entries r1.log = entries r0.log ++ [.user t .close] := entries_extendLast_entry _ _
  have r2Entry : entries r2.log = entries r1.log ++ [.wire (.closed t .userClose)] := entries_extendLast_entry _ _
  have r1Proto : r1.proto = inc.proto ++ [.closeRequested t] := by
    change proj (entries r1.log) = _
    rw [r1Entry, proj_snoc_close_user, show proj (entries r0.log) = inc.proto from keptProto]
  have r2Proto : r2.proto = inc.proto ++ [.closeRequested t, .closed t .userClose] := by
    change proj (entries r2.log) = _
    rw [r2Entry, proj_snoc_closed, show proj (entries r1.log) = _ from r1Proto, List.append_assoc]
    rfl
  have ended2 : ended r2.proto = true := by
    change ended (proj (entries r2.log)) = true
    rw [r2Entry, proj_snoc_closed]
    exact ended_snoc_closed _ _ _
  have addOwn (c : Inc Msg) (e : Ev Msg) (entry : e.Ok net) (own : ∀ x ∈ c.own, x.Ok net) :
      ∀ x ∈ (TcpLayerTopRecoverable.extendLast c e).own, x.Ok net := by
    intro x member
    rcases List.mem_append.1 member with before | added
    · exact own x before
    · obtain rfl := List.mem_singleton.1 added
      exact entry
  have own1 := addOwn r0 close trivial releaseOwn
  have own2 := addOwn r1 closed trivial own1
  have good1Before : r1.Ok (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer L0 c0 nm r0) (hostHandedOff L0 c0 nm r0) :=
    ⟨net, networkEq, own1, by rw [r1Entry]; exact_flag closeTrace⟩
  have good2Before : r2.Ok (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer L0 c0 nm r0) (hostHandedOff L0 c0 nm r0) :=
    ⟨net, networkEq, own2, by rw [r2Entry, r1Entry]; exact_flag endTrace⟩
  have last0 : c0 nm = init ++ [r0] := by simp [c0]
  have complete0 : TcpLayerTopFrameToListen.HandOffsComplete L0 := by
    apply TcpLayerTopFrameToListen.handOffsComplete_append_safe complete
    intro n x u member same
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
    dsimp only [release] at same
    cases same
  have good1 := TcpLayerTopRecoverable.incOk_snoc_no_receive read0 names0 last0
    ⟨none, none, close⟩ (by intro r m bad; simp [close, entries] at bad) complete0 good1Before
  have last1 : c1 nm = init ++ [r1] := by simp [c1, TcpLayerTopRecoverable.csSnoc, r1]
  have last2 : c2 nm = init ++ [r2] := by simp [c2, TcpLayerTopRecoverable.csSnoc, r2]
  have r0Live : ended r0.proto = false := by rw [keptProto]; exact matched.not_ended
  have r1Live : ended r1.proto = false := by rw [r1Proto, ended_snoc_closeRequested]; exact matched.not_ended
  have beforeClosed : phase r0.agreed r1.proto = phase r0.agreed r0.proto := by
    rw [r1Proto, keptProto, phase_snoc_closeRequested]
  have read1 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig L1 c1 (tcpCookieTags cookieKey) := by
    exact TcpLayerTopRecoverable.hostReads_snoc read0 names0 last0 ⟨none, none, close⟩ time0 rfl
      (tagOk_none r0.pair (.user t .close) rfl rfl rfl) rfl rfl (fun _ _ => trivial)
      (fun endNow => by change ended r1.proto = true at endNow; rw [r1Live] at endNow; cases endNow)
      (stateOf_same_phase_tcbs init r0 close _ beforeClosed r1Live r0Live
        (fun _ _ _ _ h => by dsimp only [close] at h; cases h) (fun _ _ h => by dsimp only [close] at h; cases h))
      complete0 (by intro u same; dsimp only [close] at same; cases same)
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
        change (sndState inc.agreed r1.proto).iss = (sndState inc.agreed r0.proto).iss
        rw [r1Proto, keptProto, sndState_snoc_closeRequested]))
      good1 (incReopens_extendLast_closeAbort read0 names0 last0 time0 rfl
        (fun _ _ h => by dsimp only [close] at h; cases h) (fun _ h => by dsimp only [close] at h; cases h)
        (by change (sndState inc.agreed r1.proto).iss = (sndState inc.agreed r0.proto).iss
            rw [r1Proto, keptProto, sndState_snoc_closeRequested]) good1)
  have complete1 : TcpLayerTopFrameToListen.HandOffsComplete L1 := by
    apply TcpLayerTopFrameToListen.handOffsComplete_append_safe complete0
    intro n x u member same
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
    dsimp only [close] at same
    cases same
  have carry {suffix : List (HostEv Msg)} {tailEntries : List (Ev Msg)}
      {after : Inc Msg} {afterRecords : Nat → List (Inc Msg)}
      (extension : TcpLayerTopTimersTickReads.extendMany r0 tailEntries = after)
      (afterLast : afterRecords nm = init ++ [after])
      (other : ∀ n, n ≠ nm → afterRecords n = c0 n)
      (noReceive : ∀ r m, Entry.received r m ∉ entries tailEntries)
      (ordinary : ∀ n x u, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed u .handOff)))
      (before : after.Ok (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer L0 c0 nm r0) (hostHandedOff L0 c0 nm r0)) :
      after.Ok (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer (L0 ++ suffix) afterRecords nm after)
        (hostHandedOff (L0 ++ suffix) afterRecords nm after) := by
    subst after
    have length : (subLog nm L0).length = TcpLayerTopRecoverable.total init + r0.own.length := by
      have flat := congrArg List.length (read0.1 nm names0).ownEvents
      rw [last0] at flat
      simpa [TcpLayerTopRecoverable.total] using flat
    have frame (i n : Nat) :
        (current (afterRecords n) (subLog n (L0.take i)).length).map TcpLayerTopRecoverable.key =
        (current (c0 n) (subLog n (L0.take i)).length).map TcpLayerTopRecoverable.key := by
      by_cases named : n = nm
      · subst n
        rw [afterLast, last0]
        apply TcpLayerTopTimersTickReads.current_key_extendMany
        rw [← length]
        exact TcpLayerTopRecoverable.subLog_take_length_le nm L0 i
      · rw [other n named]
    exact TcpLayerTopRecoverable.incOk_extendOwn_no_receive last0 afterLast (read0.1 nm names0)
      rfl rfl rfl rfl rfl noReceive complete0
      (by intro j donor x u y outside found closes paired
          rw [List.getElem?_append_right outside] at found
          exact (ordinary donor x u (List.mem_of_getElem? found) closes).elim)
      frame before
  have good2 : r2.Ok (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer L2 c2 nm r2) (hostHandedOff L2 c2 nm r2) := by
    have result := carry (suffix := [HostEv.conn nm ⟨none, none, close⟩, HostEv.conn nm ⟨none, none, closed⟩])
      (tailEntries := [close, closed])
      (by simp [TcpLayerTopTimersTickReads.extendMany, r1, r2, TcpLayerTopRecoverable.extendLast, List.append_assoc])
      last2 (by intro n named; simp [c2, c1, TcpLayerTopRecoverable.csSnoc, named])
      (by intro r m bad; simp [close, closed, entries] at bad)
      (by intro donor x u member closes
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with equal | equal <;>
            obtain ⟨_, rfl⟩ := HostEv.conn.inj equal <;>
            dsimp only [close, closed] at closes <;> cases closes)
      good2Before
    simpa only [L2, L1, List.append_assoc, List.singleton_append] using result
  have read2 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig L2 c2 (tcpCookieTags cookieKey) := by
    exact TcpLayerTopRecoverable.hostReads_snoc read1 names1 last1 ⟨none, none, closed⟩ time1 rfl
      (tagOk_none r1.pair (.wire (.closed t .userClose)) rfl rfl rfl) rfl rfl (fun _ _ => trivial)
      (fun _ => nextStart_of_closed r1 t .userClose (by decide))
      (fun pair held => by rw [stateOf_end_tcbs_empty init r1 closed _ ended2] at held; cases held)
      complete1 (by intro u same; dsimp only [closed] at same; cases same)
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
        change (sndState inc.agreed r2.proto).iss = (sndState inc.agreed r1.proto).iss
        rw [show r2.proto = r1.proto ++ [.closed t .userClose] by
          change proj (entries r2.log) = _
          rw [r2Entry, proj_snoc_closed]
          rfl, sndState_snoc_closed]))
      good2 (incReopens_extendLast_closeAbort read1 names1 last1 time1 rfl
        (fun _ _ h => by dsimp only [closed] at h; cases h) (fun _ h => by dsimp only [closed] at h; cases h)
        (by change (sndState inc.agreed r2.proto).iss = (sndState inc.agreed r1.proto).iss
            rw [show r2.proto = r1.proto ++ [.closed t .userClose] by
              change proj (entries r2.log) = _
              rw [r2Entry, proj_snoc_closed]
              rfl, sndState_snoc_closed]) good2)
  cases report with
  | false =>
    have same : next = r2 := by simp [next, log, r0, r1, r2, release, close, closed,
      TcpLayerTopFrame.Inc.appendOwn, TcpLayerTopRecoverable.extendLast, List.append_assoc]
    rw [same]
    have exactRecords : records = c2 := by
      funext n
      by_cases here : n = nm <;>
        simp [records, c2, c1, c0, TcpLayerTopRecoverable.csSnoc, here, same, r2]
    refine ⟨?_, r2Proto, net, networkEq, ?_, ?_⟩
    · rw [exactRecords]
      simpa only [es, wire, toHostLog_append, toHostLog, L2, L1, L0, release, close, closed,
        Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using read2
    · obtain ⟨net', netRead, _, tr⟩ := good2
      have sameNet : net' = net := Option.some.inj (netRead.symm.trans networkEq)
      subst net'
      rw [show r2.agreed = inc.agreed from rfl, show r2.start = inc.start from rfl] at tr
      rw [exactRecords]
      simpa only [es, wire, toHostLog_append, toHostLog, L2, L1, L0, release, close, closed,
        Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using tr
    · rw [r2Entry, r1Entry]; exact_flag noReport hasQueued
  | true =>
    let closing : Ev Msg := .entry (.report t .closing)
    let r3 := TcpLayerTopRecoverable.extendLast r2 closing
    have same : next = r3 := by simp [next, log, r0, r1, r2, r3, release, close, closed, closing,
      TcpLayerTopFrame.Inc.appendOwn, TcpLayerTopRecoverable.extendLast, List.append_assoc]
    have r3Entry : entries r3.log = entries r2.log ++ [.report t .closing] := entries_extendLast_entry _ _
    have r3Proto : r3.proto = r2.proto := by
      change proj (entries r3.log) = proj (entries r2.log)
      rw [r3Entry, TcpLayerTopCloseUserRfc.proj_snoc_report]
    obtain ⟨trace, pending⟩ := queueReport hasQueued
    have good3Before : r3.Ok (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer L0 c0 nm r0) (hostHandedOff L0 c0 nm r0) :=
      ⟨net, networkEq, addOwn r2 closing trivial own2, by rw [r3Entry, r2Entry, r1Entry]; exact_flag trace⟩
    let c3 := TcpLayerTopRecoverable.csSnoc c2 nm init r2 closing
    let L3 := L2 ++ [HostEv.conn nm ⟨none, none, closing⟩]
    have complete2 : TcpLayerTopFrameToListen.HandOffsComplete L2 := by
      apply TcpLayerTopFrameToListen.handOffsComplete_append_safe complete1
      intro n x u member same
      obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
      dsimp only [closed] at same
      cases same
    have good3 : r3.Ok (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer L3 c3 nm r3) (hostHandedOff L3 c3 nm r3) := by
      have result := carry (suffix := [HostEv.conn nm ⟨none, none, close⟩,
        HostEv.conn nm ⟨none, none, closed⟩, HostEv.conn nm ⟨none, none, closing⟩])
        (tailEntries := [close, closed, closing])
        (by simp [TcpLayerTopTimersTickReads.extendMany, r1, r2, r3,
          TcpLayerTopRecoverable.extendLast, List.append_assoc])
        (show c3 nm = init ++ [r3] by simp [c3, TcpLayerTopRecoverable.csSnoc, r3])
        (by intro n named; simp [c3, c2, c1, TcpLayerTopRecoverable.csSnoc, named])
        (by intro r m bad; simp [close, closed, closing, entries] at bad)
        (by intro donor x u member closes
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with equal | equal | equal <;>
              obtain ⟨_, rfl⟩ := HostEv.conn.inj equal <;>
              dsimp only [close, closed, closing] at closes <;> cases closes)
        good3Before
      simpa only [L3, L2, L1, List.append_assoc, List.singleton_append] using result
    have ended3 : ended r3.proto = true := r3Proto ▸ ended2
    have read3 := TcpLayerTopRecoverable.hostReads_snoc read2 names2 last2 ⟨none, none, closing⟩ time2 rfl
      (tagOk_none r2.pair (.report t .closing) rfl rfl rfl) rfl rfl (fun _ _ => trivial)
      (fun _ => by unfold nextStart; rw [show r3.toConn.proto = r3.proto from rfl,
        r3Proto, r2Proto, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
      (fun pair held => by rw [stateOf_end_tcbs_empty init r2 closing _ ended3] at held; cases held)
      complete2 (by intro u same; dsimp only [closing] at same; cases same)
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
        change (sndState inc.agreed r3.proto).iss = (sndState inc.agreed r2.proto).iss
        rw [r3Proto]))
      good3 (incReopens_extendLast_closeAbort read2 names2 last2 time2 rfl
        (fun _ _ h => by dsimp only [closing] at h; cases h) (fun _ h => by dsimp only [closing] at h; cases h)
        (by change (sndState inc.agreed r3.proto).iss = (sndState inc.agreed r2.proto).iss; rw [r3Proto]) good3)
    have exactRecords : records = TcpLayerTopRecoverable.csSnoc c2 nm init r2 closing := by
      funext n
      by_cases here : n = nm <;> simp [records, c2, c1, c0, TcpLayerTopRecoverable.csSnoc, here, same, r3]
    refine ⟨?_, same ▸ r3Proto.trans r2Proto, net, networkEq, ?_, ?_⟩
    · rw [exactRecords]
      simpa only [es, wire, toHostLog_append, toHostLog, L2, L1, L0, release, close, closed, closing,
        ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using read3
    · obtain ⟨net', netRead, _, tr⟩ := good3
      have sameNet : net' = net := Option.some.inj (netRead.symm.trans networkEq)
      subst net'
      rw [show r3.agreed = inc.agreed from rfl, show r3.start = inc.start from rfl] at tr
      rw [same, exactRecords]
      simpa only [c3, es, wire, toHostLog_append, toHostLog, L3, L2, L1, L0, release, close, closed,
        closing, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using tr
    · rw [same, r3Entry, r2Entry, r1Entry]; exact (by exact_flag pending)

private def earlyReleaseRow (row : conn.Conn Bf Rn) (clock : U64) (clear report : Bool) :
    conn.Conn Bf Rn :=
  { TcpLayerTopCloseSpec.closedRow { row with
      now := clock
      send_buffer := if clear then { row.send_buffer with start := 0#usize, len := 0#usize }
        else row.send_buffer
      reports := if report then { row.reports with close := .Closing, pending := true }
        else row.reports } with orphaned := true }

private theorem early_release_slot {config : RowPlaces}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {clock : U64} {ro ao : Bool}
    {i : Usize} {row : conn.Conn Bf Rn} {clear report : Bool}
    (old : SlotInv laws config key cookieKey deviceMtu cs l clock ro ao i row)
    (window : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (empty : clear = false → row.send_buffer.len = 0#usize) :
    let next := earlyReleaseRow row clock clear report
    SlotInv laws config key cookieKey deviceMtu cs' l' clock (ro || next.reports.pending) ao i next := by
  intro next
  have sendStorage : next.send_buffer.storage = row.send_buffer.storage := by
    cases clear <;> rfl
  have sendRing : RingSized next.send_buffer := by
    cases clear
    · exact old.slot_wf.send_ring
    · exact old.slot_wf.send_ring.cleared
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed_of_challenge_count (row1 := next) old window rfl (Nat.le_refl _)
    (fun h => (Bool.or_eq_false_iff.mp h).2) old.advice_owed_sound
    (TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed rfl
      (fun cold => old.cold_mask_sound.1 (coldTx_mono cold fun clear =>
        { clear with window := fun _ => .inl rfl }))
      (fun cold => old.cold_mask_sound.2 (TcpLayerTopTimersTickCloseRow.coldRx_close_row
        cold rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl)))
    rfl sendStorage rfl rfl old.slot_wf.recv_ring sendRing old.slot_wf.sack_board old.slot_wf.early_runs
    rfl rfl rfl old.slot_wf.challenge_le rfl rfl rfl rfl rfl rfl
    rfl rfl (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw _).1 rfl rfl rfl rfl
    (hempty := by cases clear; exacts [empty rfl, rfl])
    (send_size := by cases clear <;> rfl) (orphaned := fun _ => rfl)

private theorem early_release_frame
    {before after : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {row : conn.Conn Bf Rn} {t : Nat}
    {inc : Inc Msg} {init : List (Inc Msg)} {placed : Rw}
    (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8) (clear report : Bool)
    (rel0 : TcpTopRel mem laws config key cookieKey deviceMtu before L h)
    (reads0 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog L) cs (tcpCookieTags cookieKey))
    (rows0 : RowsInv mem laws config key cookieKey deviceMtu before cs L)
    (nb0 : NotBeforeInv deviceMtu mem laws before cs L) (due0 : DueInv deviceMtu mem laws before cs L)
    (slot0 : SlotSome mem before nm.row row) (notClosed : row.state ≠ .Closed)
    (hn : slotRecordId nm.row row = tcpNameId nm) (ht : before.clock.val = t)
    (last : (cs (slotRecordId nm.row row)).getLast? = some inc)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) L (slotRecordId nm.row row) row inc)
    (initEq : cs (slotRecordId nm.row row) = init ++ [inc])
    (window : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (textless : clear = false → row.send_buffer.len = 0#usize)
    (phaseRead : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent)
    (stillEarly : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false)
    (live : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true)
    (noClose : (entries inc.log).any Entry.closeCall = false)
    (queue : if report then 0 < queued inc.agreed (entries inc.log)
      else queued inc.agreed (entries inc.log) = 0)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem before after nm.row
      (earlyReleaseRow row before.clock clear report))
    (afterEq : after = { before with
      rows := placed
      reports_owed := before.reports_owed || (earlyReleaseRow row before.clock clear report).reports.pending }) :
    let n := slotRecordId nm.row row
    let wire : CallsEv Msg := .host (.conn n ⟨none, none, .entry (.wire (.closed t .userClose))⟩)
    let tail := wire :: if report then [.queueReport n t .closing] else []
    let es := .release t n true :: tail
    TcpTopRel mem laws config key cookieKey deviceMtu after (L ++ es)
      (h ++ [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))]) ∧
    (∀ e ∈ es, e.time = some t) ∧ OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) L es t t ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu before cs after (L ++ es) := by
  intro n wire tail es
  let next := earlyReleaseRow row before.clock clear report
  let old := slotInv_of_invs rel0.clock_inv rel0.host_queue rows0 nb0 due0 slot0
  have member := List.mem_of_getLast? last
  have times : ∀ ev ∈ toHostLog L, ∀ time, ev.time = some time → time ≤ t := by
    rw [← ht]
    exact rel0.clock_inv.host_time_le
  let suffix : List (Ev Msg) := [.entry (.user t .release), .entry (.user t .close),
    .entry (.wire (.closed t .userClose))] ++ if report then [.entry (.report t .closing)] else []
  let record := TcpLayerTopFrame.Inc.appendOwn inc suffix
  let records := fun j => if j = n then init ++ [record] else cs j
  obtain ⟨reads1, proto, net, netEq, trace, pending⟩ :=
    release_early_reads reads0 matched initEq times rows0.handOffs_complete phaseRead stillEarly live noClose report queue
  have reads1 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (L ++ es)) records (tcpCookieTags cookieKey) := reads1
  have proto : record.proto = inc.proto ++ [.closeRequested t, .closed t .userClose] := proto
  let tags : List (Tagged Msg) := suffix.map (fun e => ⟨none, none, e⟩)
  have hostLog : toHostLog es = tags.map (HostEv.conn n) := by
    cases showReport : report <;> simp [es, tail, wire, tags, suffix, showReport, toHostLog]
  have tagCases (x : Tagged Msg) (hx : x ∈ tags) :
      x.ev = .entry (.user t .release) ∨ x.ev = .entry (.user t .close) ∨
      x.ev = .entry (.wire (.closed t .userClose)) ∨ x.ev = .entry (.report t .closing) := by
    obtain ⟨event, inSuffix, rfl⟩ := List.mem_map.mp hx
    cases report
    · simp only [suffix, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at inSuffix
      exact inSuffix.imp_right (Or.imp_right Or.inl)
    · simpa only [suffix, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] using inSuffix
  have tailCases (e : CallsEv Msg) (inTail : e ∈ tail) :
      e = wire ∨ e = .queueReport n t .closing := by
    cases showReport : report <;> simp [tail, showReport] at inTail
    · exact Or.inl inTail
    · exact inTail
  have stepCases (e : CallsEv Msg) (member : e ∈ es) :
      e = .release t n true ∨ e = wire ∨ e = .queueReport n t .closing :=
    (List.mem_cons.1 member).imp_right (tailCases e)
  have times1 : ∀ e ∈ es, e.time = some t := by
    intro e member
    rcases stepCases e member with rfl | rfl | rfl <;> rfl
  have observed := release_log_observation nm data rel0.kept (tail := tail) (t := t)
    (by intro e member; rcases tailCases e member with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    (by
      intro e member at_ feedback
      rcases tailCases e member with rfl | rfl
      · intro eq; dsimp only [wire] at eq; cases eq
      · intro eq; cases eq)
  have observed : TcpLayerTopTimersTickFrameLog.SlotLogObservation config.receive_bytes key cookieKey deviceMtu L es
      (h ++ [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))]) := by
    rw [show es = .release t n true :: tail from rfl, show n = tcpNameId nm from hn]
    exact observed
  have reportNone := old.live_no_close_report notClosed
  have reports : rowPendingReports next =
      if report then .closing :: rowPendingReports row else rowPendingReports row := by
    cases showReport : report <;> simp [next, earlyReleaseRow, rowPendingReports, reportNone, showReport]
  have endPending : next.reports.pending = true ↔ rowPendingReports next ≠ [] := by
    rw [reports]
    cases showReport : report
    · obtain ⟨_, _, _, pendingMatches, _⟩ := rel0.host_queue.pending_reports_match
      simpa [next, earlyReleaseRow, showReport] using pendingMatches nm.row row slot0
    · simp [next, earlyReleaseRow, showReport]
  have ended : ended record.proto = true := by
    rw [proto, show [Event.closeRequested t, .closed t .userClose] =
      [Event.closeRequested t] ++ [.closed t .userClose] from rfl, ← List.append_assoc]
    exact ended_snoc_closed _ _ _
  have protoSnoc : record.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := by
    rw [proto, List.append_assoc]
    rfl
  have keepOther : ∀ j, j ≠ n → records j = cs j := by
    intro j other
    simp [records, other]
  have keepName : records n = init ++ [record] := by simp [records]
  have result := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
    (xs := tags) (recordsFit := fun result => result = records) (hplaces := by cases clear <;> rfl)
    (stillReopen := fun nonclosed => (nonclosed rfl).elim)
    (way := by cases report <;> exact Or.inl rfl)
    (resets := by cases report <;> exact .of_none rfl)
    (timer := .none (by cases report <;> rfl))
    (ordinary := by
      intro i tag t present impossible
      rw [hostLog] at present
      obtain ⟨x, member, same⟩ := List.mem_map.mp present
      obtain rfl := (HostEv.conn.inj same).2
      rcases tagCases x member with equal | equal | equal | equal <;>
        rw [equal] at impossible <;> cases impossible)
    rel0 slot0 update
    (by intro owed; rw [afterEq]; simp [owed]) (by rw [afterEq]; exact id)
    rfl rfl (Or.inl rfl) notClosed (Or.inr rfl) (fun nonclosed => (nonclosed rfl).elim)
    hostLog
    (by
      rw [hostLog]; apply OnlyLogged.taggedList
      intro x hx _
      rcases tagCases x hx with equal | equal | equal | equal <;> rw [equal] <;>
        (intro impossible; cases impossible; rfl))
    (by intro x hx; rcases tagCases x hx with equal | equal | equal | equal <;> rw [equal] <;> rfl)
    (by intro x hx; rw [ht]; rcases tagCases x hx with equal | equal | equal | equal <;> rw [equal] <;> rfl)
    observed (by rw [ht]; exact times1)
    (by intro _ st e member; rcases stepCases e member with rfl | rfl | rfl <;> rfl)
    (by
      intro prs read nodup own
      rw [reports]
      have oldAbsent : (n, Report.closing) ∉ prs := by
        intro added
        have inRow := (own .closing).mp added
        simp [rowPendingReports, reportNone] at inRow
      have splitOld (j : Nat) (r : Report) : (j, r) ∈ prs ↔
          ((j, r) ∈ prs ∧ j ≠ n) ∨ (j = n ∧ r ∈ rowPendingReports row) := by
        by_cases here : j = n
        · subst j; simpa using own r
        · simp [here]
      cases showReport : report
      · refine ⟨prs, ?_, nodup, splitOld⟩
        unfold pendingReports at read ⊢
        rw [pendingReportsFrom_append, read]
        simp [es, tail, wire, showReport, pendingReportsFrom, reportsStep]
      · refine ⟨prs ++ [(n, .closing)], ?_, ?_, ?_⟩
        · unfold pendingReports at read ⊢
          rw [pendingReportsFrom_append, read]
          simp [es, tail, wire, showReport, pendingReportsFrom, reportsStep, upsertReport_closing]
        · rw [List.nodup_append]
          refine ⟨nodup, List.nodup_singleton _, ?_⟩
          intro x hx y hy eq
          obtain rfl := List.mem_singleton.1 hy
          exact oldAbsent (eq ▸ hx)
        · intro j r
          change (j, r) ∈ prs ++ [(n, .closing)] ↔
            (((j, r) ∈ prs ∧ j ≠ n) ∨ (j = n ∧ r ∈ .closing :: rowPendingReports row))
          rw [List.mem_append, List.mem_singleton, Prod.mk.injEq, List.mem_cons]
          by_cases here : j = n
          · subst j
            have oldReport : (n, r) ∈ prs ↔ r ∈ rowPendingReports row := own r
            simp [oldReport, or_comm]
          · simp [here])
    endPending reads0 rows0 nb0 due0
    (by
      intro _
      refine ⟨records, record, reads1, keepOther, ?_, ?_, ?_, ?_, ?_, ?_,
        fun nonclosed => (nonclosed rfl).elim, rfl⟩
      · exact ⟨init, inc, initEq, keepName, rfl, rfl, rfl, rfl⟩
      · exact rows0.reopen_no_syn_data n matched.in_names inc member
      · intro listens
        unfold nextStart at listens
        rw [show record.toConn.proto = record.proto from rfl, protoSnoc,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at listens
        cases listens
      · intro noCross
        have our : ourSyns record.proto = ourSyns inc.proto := by
          rw [protoSnoc, ourSyns_snoc_closed, ourSyns_snoc_closeRequested]
        have received : rxs record.proto = rxs inc.proto := by
          rw [proto]
          simp [rxs, List.filterMap_append, Event.rx?]
        unfold crossingSyns at noCross
        rw [our, received] at noCross
        rw [our]
        exact rows0.all_syns_ws n matched.in_names inc member noCross
      · rw [afterEq]
        exact early_release_slot old window textless
      · intro _ timed
        exact TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended ended netEq
          (by rw [protoSnoc]; exact owedReplies_snoc_closed _ _ _ _)
          (by rw [protoSnoc]; exact pendingAbort_snoc_closed _ _ _ _) (by exact_flag pending)
          (timed ended))
    (hdtw := fun _ _ nonclosed _ => (nonclosed rfl).elim)
  obtain ⟨related, found, readAfter, rowsAfter, nbAfter, dueAfter, _, rfl⟩ := result
  have logAfter : toHostLog (L ++ es) = toHostLog L ++ tags.map (HostEv.conn n) := by
    rw [toHostLog_append, hostLog]
  have nameBack : ∀ j, j ∈ names (toHostLog (L ++ es)) → j ∈ names (toHostLog L) := by
    intro j hj
    rw [logAfter, TcpLayerTopRecoverable.names_append] at hj
    rcases List.mem_append.1 hj with h | h
    · exact h
    · rw [TcpLayerTopTimersTickFrameLog.names_conns h]
      exact matched.in_names
  have onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) L es t t := by
    apply onTime_of_close_abort_step rel0.clock_inv reads0 rows0 related.clock_inv related.host_queue
      readAfter rowsAfter (Nat.le_of_eq ht) (Nat.le_of_eq ((congrArg (fun time : U64 => time.val) update.clock).trans ht))
      ⟨slot0, notClosed, last, matched⟩ initEq keepName keepOther nameBack rfl
    · rintro j held c ⟨atSlot, active, last, agrees⟩
      rcases (TcpLayerTopTimersTickFrame.slot_cases update slot0 j held).1 atSlot with
        ⟨rfl, rfl⟩ | ⟨different, prior⟩
      · exact (active rfl).elim
      · have nameDifferent : slotRecordId j held ≠ n :=
          fun eq => different (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff eq)
        rw [keepOther _ nameDifferent] at last
        exact Or.inr ⟨different, nameDifferent, prior, active, last,
          rmi_other_slot_back nameDifferent logAfter agrees⟩
    · refine Or.inr ⟨[.closeRequested t, .closed t .userClose], proto, ?_, ?_, by simp, ended⟩
      · intro v member rx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> (intro impossible; cases impossible)
      · intro v member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> rfl
    · exact observed.noIcmp
  refine ⟨related, times1, onTime, records, readAfter, rowsAfter, nbAfter, dueAfter, ?_⟩
  intro previous
  exact TcpLayerTopRowsInvPlus.recordsInv_gone previous update.count update.other slot0 update.at_row
    (by change ¬ HasFourTuple .Closed; simp [HasFourTuple]) keepOther
    (fun _ => by
      rw [show slotRecordId nm.row (earlyReleaseRow row before.clock clear report) = n from rfl,
        keepName]
      exact RowEnd.of_released
        (by
          unfold gaveUp
          rw [TcpLayerTopFrame.appendOwn_entries, List.any_append]
          simp [suffix, entries, Entry.discards]) rfl
        (TcpLayerTopTimersTickCloseEnd.nextStart_closed protoSnoc (by decide) (by decide))
        ((begun_of_match matched notClosed).append (TcpLayerTopFrame.appendOwn_entries inc suffix))
        (TcpLayerTopCloseRowEnd.numbered_of_slot rows0 slot0 notClosed rfl))

/-- An early RELEASE closes the selected LISTEN or SYN-SENT row in one native write. -/
theorem call_release_early_records
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {row : conn.Conn Bf Rn}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s nm.row row) (owned : TcpEffect.ownsName row nm.generation)
    (empty : row.send.fin = .None) (early : row.state = .Listen ∨ row.state = .SynSent) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Release nm, data)
      (TcpLayerTopRowsInvPlus.releaseSteps mem s nm data) := by
  open TcpLayerStepClock in
  let clocks : List (CallsEv Msg) := if clockAt now > s.clock then [.clockTick (clockAt now).val] else []
  let L := l ++ clocks
  let before := TcpLayerStepClock.stepped s now
  obtain ⟨clock, sameRows, clockEq, time, rel0, reads0, rows0, nb0, due0, atClock, clockOnTime⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  have ht : before.clock.val = t :=
    (congrArg (fun clock : U64 => clock.val) clockEq).trans time
  have slot0 : SlotSome mem before nm.row row := by
    obtain ⟨count, counted, index, read⟩ := slot
    exact ⟨count, by rw [sameRows]; exact counted, index,
      by rw [sameRows]; exact read⟩
  have notClosed : row.state ≠ .Closed := by
    rcases early with state | state <;> rw [state] <;> exact conn.State.noConfusion
  let n := slotRecordId nm.row row
  have hn : n = tcpNameId nm := by unfold n slotRecordId; rw [owned.1]
  have old := slotInv_of_invs rel0.clock_inv rel0.host_queue rows0 nb0 due0 slot0
  obtain ⟨inc, last, matched⟩ : ∃ inc, (cs n).getLast? = some inc ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) L n row inc := by
    rcases early with listens | synSent
    · obtain ⟨_, c, last, matchedRow, _⟩ := old.slot_wf.listener listens
      exact ⟨c, last, matchedRow⟩
    · obtain ⟨c, last, matchedRow, _⟩ := (old.slot_wf.connected (by simp [HasFourTuple, synSent])).matched
      exact ⟨c, last, matchedRow⟩
  obtain ⟨init, initEq⟩ := List.getLast?_eq_some_iff.mp last
  have member := List.mem_of_getLast? last
  have oldTrace := ((reads0.1 n matched.in_names).2.2.2.2.2.2.2.2 inc member)
  have phaseRead : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent := by
    rw [matched.phase_eq]
    unfold rowPhase
    rcases early with listens | synSent
    · rw [listens]; exact Or.inl rfl
    · rw [synSent]; dsimp only; split
      · exact Or.inr rfl
      · exact Or.inl rfl
  have stillEarly : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false := by
    rcases early with listens | synSent
    · rw [(matched.listen_sync listens).2.2.1]
      exact ⟨rfl, rfl⟩
    · obtain ⟨tw, _, lastAck, _⟩ := matched.state_sync (by simp [HasFourTuple, synSent])
      rw [synSent] at tw lastAck
      exact ⟨lastAck, tw⟩
  have live : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
    rcases early with listens | synSent
    · exact connectionLive_of_listening _ _ _ (matched.listen_sync listens).2.1
    · exact (matched.live_sync (by simp [HasFourTuple, synSent])).1
  have noClose : (entries inc.log).any Entry.closeCall = false := by
    rcases early with listens | synSent
    · apply List.any_eq_false.mpr
      intro e he
      have allowed := (matched.listen_sync listens).2.2.2.2.1 e he
      cases e with
      | user time call =>
        cases call <;> simp [Entry.closeCall]
        change UserCall.isSetting .close = true at allowed
        cases allowed
      | _ => simp [Entry.closeCall]
    · cases logged : (entries inc.log).any Entry.closeCall with
      | false => rfl
      | true => exact (((matched.fin_called_iff (by simp [HasFourTuple, synSent])).2 logged) empty).elim
  let clear := match row.state with | .SynSent => true | _ => false
  let report := clear && decide (0 < row.send_buffer.len.val)
  have queue : if report then 0 < queued inc.agreed (entries inc.log)
      else queued inc.agreed (entries inc.log) = 0 := by
    rcases early with listens | synSent
    · obtain ⟨_, _, _, trace⟩ := oldTrace
      simpa [report, clear, listens]
        using queued_zero_of_listen _ _ _ (userCallsStateOk_of_endpoint trace) (matched.listen_sync listens).2.1
    · have written := matched.written_eq (by simp [HasFourTuple, synSent])
      have sent := (old.pre_sync_clean.2.2 synSent).2.2.1
      have bound : max row.send.max.val (textStart row) = textStart row :=
        Nat.max_eq_right (sent.trans (Nat.le_max_right _ _))
      have length : queued inc.agreed (entries inc.log) = row.send_buffer.len.val := by
        unfold queued
        rw [written, bound]
        omega
      by_cases positive : 0 < row.send_buffer.len.val
      · simp [report, clear, synSent, length, positive]
      · simp [report, clear, synSent, length, positive, Nat.eq_zero_of_not_pos positive]
  let wire : CallsEv Msg := .host (.conn n ⟨none, none, .entry (.wire (.closed t .userClose))⟩)
  let tail := wire :: if report then [.queueReport n t .closing] else []
  let es := .release t n true :: tail
  let next := earlyReleaseRow row before.clock clear report
  let stamped : conn.Conn Bf Rn := { row with now := before.clock }
  obtain ⟨ans, closed, closeRun, _, _, _, closeListen, closeSynSent, _, _⟩ :=
    TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stamped
  have nativeRow : TcpEffect.releasedRow closed = next := by
    rcases early with listens | synSent
    · rw [(closeListen empty listens).2]
      simp [next, earlyReleaseRow, clear, report, listens, TcpEffect.releasedRow, TcpEffect.finWait2State, stamped]
    · rw [(closeSynSent empty synSent).2]
      simp [next, earlyReleaseRow, clear, report, synSent, TcpEffect.releasedRow, TcpEffect.finWait2State, stamped]
  have bump : (if TcpLayerStepClock.effNow s now > row.now then TcpLayerStepClock.effNow s now
      else row.now) = before.clock := by
    rw [← clockEq]
    split
    · rfl
    · have le : row.now.val ≤ before.clock.val := rel0.clock_inv.row_now_le nm.row row slot0
      rename_i notBefore
      have ge : ¬ row.now.val < before.clock.val := notBefore
      exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨out, back, selected, _, liveName, installed⟩ :=
    TcpLayerTopDataSendRoom.named_mut_spec mem laws before nm
  have found : out = some row := by
    obtain ⟨_, _, _, read⟩ := slot0
    exact liveName row read notClosed owned
  subst out
  obtain ⟨nextRows, host, count, read⟩ := (installed row rfl).2 next
  let after : Tcp M Bf Rn Rw Ow :=
    { back (some next) with reports_owed := (back (some next)).reports_owed || next.reports.pending }
  have afterEq : after = { before with
      rows := nextRows
      reports_owed := before.reports_owed || next.reports.pending } := by
    dsimp only [after]
    rw [host]
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem before after nm.row next := by
    rw [afterEq]
    exact {
      clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl, count := count,
      other := fun j different => (read j).trans (ite_eq_right different),
      at_row := (read nm.row).trans (ite_eq_left rfl) }
  have release := TcpEffect.Tcp.host_release_of_close (now := TcpLayerStepClock.effNow s now)
    selected (by rw [bump]; exact closeRun)
  rw [nativeRow, show before = { s with clock := TcpLayerStepClock.effNow s now }
    from TcpLayerStepClock.stepped_eq s now] at release
  rw [TcpLayerStepClock.stepped_eq] at clock
  have native := api_release s now nm data clock release

  have window : row.recv.edge.val - row.recv.next.val ≤ 1073741824 := by
    rcases early with listens | synSent
    · exact (old.pre_sync_clean.2.1 listens).2.2.2
    · exact (old.slot_wf.connected (by simp [HasFourTuple, synSent])).window_limit
  obtain ⟨related, times1, onTime, recordStep⟩ := early_release_frame nm data clear report
    rel0 reads0 rows0 nb0 due0 slot0 notClosed hn ht last matched initEq window
    (fun kept => early.elim old.slot_wf.unconnected_empty.listen fun synSent => by simp [clear, synSent] at kept)
    phaseRead stillEarly live noClose queue update afterEq
  have moved : t = max (callTime now) s.clock.val := by rw [rel.clock_inv.clock_eq]; rfl
  have ticks : clocks = TcpLayerTopRowsInvPlus.movedClock s t := by
    have value := TcpLayerStepClock.clockAt_val now
    by_cases past : TcpLayerStepClock.clockAt now > s.clock
    · have later : s.clock.val < (TcpLayerStepClock.clockAt now).val := past
      have same : (TcpLayerStepClock.clockAt now).val = t := by omega
      simp only [clocks, TcpLayerTopRowsInvPlus.movedClock, past, same, (show s.clock.val < t by omega), ↓reduceIte]
    · have still : ¬ s.clock.val < (TcpLayerStepClock.clockAt now).val := past
      simp only [clocks, TcpLayerTopRowsInvPlus.movedClock, past, (show ¬ s.clock.val < t by omega), ↓reduceIte]
  have named : clocks ++ es = TcpLayerTopRowsInvPlus.releaseSteps mem s nm data t (.Taken, []) := by
    obtain ⟨_, _, _, read⟩ := slot
    rw [TcpLayerTopRowsInvPlus.releaseSteps_early read owned empty early, ticks]
    rcases early with is | is <;>
      simp only [es, tail, wire, hn, report, clear, is, TcpLayerTopRowsInvPlus.closedAtOnce,
        TcpLayerTopRowsInvPlus.onRecord, Bool.false_and, Bool.true_and, Bool.false_eq_true, decide_eq_true_eq,
        ↓reduceIte]
  refine ⟨(.Taken, []), after, clocks ++ es, named, native, ?_, ?_, ?_, ?_⟩
  · simpa only [L, List.append_assoc] using related
  · intro e member time stamp
    rcases List.mem_append.1 member with tick | close
    · exact atClock e tick time stamp
    · change e.time = some time at stamp
      rw [times1 e close] at stamp
      exact (Option.some.inj stamp).symm
  · intro recovery
    simpa only [L, List.append_assoc] using onTime (clockOnTime recovery)

  · obtain ⟨afterCs, postReads, postRows, postBefore, postDue, records⟩ := recordStep
    simpa only [L, List.append_assoc] using
      (show TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs after (L ++ es) from
        ⟨afterCs, postReads, postRows, postBefore, postDue,
          fun old => records (TcpLayerTopRowsInvPlus.recordsInv_of_rows_eq old sameRows)⟩)


end main

end TcpLayerTopCloseCall
