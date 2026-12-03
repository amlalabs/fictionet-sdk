import TcpLayerTopDataGeneralProcHost
import TcpLayerTopTimersTickCloseRow
import TcpLayerTopRowReadsFrame
import TcpLayerTopHandshakeArriveIcmpHelpers
import TcpLayerTopClosePullStep
import TcpLayerTopDataReclaim
import TcpLayerTopCloseArriveReopenRfc
import TcpLayerTopHandshakeSynRecvCloseBlocked
import TcpLayerTopHandshakeSynRecvCloseStep
import TcpLayerTopHandshakeSynRecvBoundLocal
import TcpLayerTopTimersTickReturnListenLog
import TcpLayerTopHandshakeIcmpNoMatch
import TcpLayerTopHandshakeArriveIcmpNoReduce
import TcpLayerTopTimersTickReturnListenSlot
import TcpLayerTopRowPathNative
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopDataHostBurst
import TcpLayerTopDataGeneralGoReadsAppend
import TcpLayerTopHandshakeHostLog
import TcpLayerTopCloseArriveOpenFinRfc
import TcpLayerTopDataGeneralGoReactCongFrames
import TcpLayerTopDataProcTail
import TcpLayerTopRouteFree
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickShared
import TcpLayerTopHandshakeArriveIcmpEndOpening

/-! # TcpLayerTopHandshakeArriveIcmpEnd: the host reads, call frame, closed record, pending reports and kept slots after the error, and the passive opening's settled and listen slots -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd
open TcpLayerScoreboard (ok_inj)

section PassiveHardError

open TcpLayerTopTimersTickReads (extendMany tickTag tickTag_ev)

open TcpLayerTopTimersTickReturnReads (csEnd endIncWith hostReads_append_reincarnate_entries)

private theorem opening_hard_icmp_entries_quiet (t : Nat) (ie : IcmpError Msg)
    (passive reported : Bool) (pair : Lookup.Pair AddressesRoutes.Address)
    (e : Entry Msg) (member : e ∈ openingHardIcmpEntries t ie passive reported) :
    e.time = t ∧ TagOk pair (tickTag pair e) ∧ (tickTag pair e).ev.openCall = none ∧
      (∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) ∧
      (∀ net, (Ev.entry e).Ok net) := by
  cases reported <;> simp [openingHardIcmpEntries] at member
  · rcases member with rfl | rfl <;>
      simp [TagOk, Fits, OpensOk, tickTag, Ev.addressed, Ev.ends, Ev.openCall, Entry.event?, Entry.time, Event.time, Ev.Ok]
  · rcases member with rfl | rfl | rfl <;>
      simp [TagOk, Fits, OpensOk, tickTag, Ev.addressed, Ev.ends, Ev.openCall, Entry.event?, Entry.time, Event.time, Ev.Ok]

/-- Append the hard quote, close and any report to the selected record when
no listener record follows. -/
theorem opening_hard_icmp_host_reads_last {M B E W O Ls : Type} {mem : memory.Memory M B E W O Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (passive : Bool) (role : openedPassively (entries inc.log) = passive)
    (init : List (Inc Msg)) (oldRecords : cs (slotRecordId slot row) = init ++ [inc])
    (blocked : passive = true → ∃ aw, awaitsAt (slotRecordId slot row) (toHostLog l) = some aw ∧
      otherListenerAt cs (toHostLog l) (slotRecordId slot row) aw)
    (ie : IcmpError Msg) (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (hostTime : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := openingHardIcmpEntries t ie passive reported
    let cE := extendMany inc (es.map Ev.entry)
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l ++ (es.map (tickTag inc.pair)).map (HostEv.conn nm)) (csEnd cs nm init cE []) := by
  intro nm reported es cE
  obtain ⟨_, _, _, matched⟩ := active
  have phaseOpen : phase inc.agreed inc.proto = .synSent ∨ phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]
    unfold rowPhase
    rcases opening with ⟨state, sent⟩ | state
    · rw [state]
      exact Or.inl (ite_eq_left sent)
    · rw [state]
      exact Or.inr rfl
  have hrec := reads.1 nm matched.in_names
  have count : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have lengths := congrArg List.length hrec.2.2.2.2.2.1
    rw [oldRecords] at lengths
    simpa [totalOwn] using lengths
  obtain ⟨net, network, oldEvents, endpoint⟩ := hrec.2.2.2.2.2.2.2.2 inc
    (by rw [oldRecords]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have tailRead : cE.proto = inc.proto ++ [.closed t (.hardIcmp passive)] := by
    show proj (entries cE.log) = _
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry,
      TcpLayerTopDataRfc.proj_append]
    change inc.proto ++ proj (openingHardIcmpEntries t ie passive reported) = _
    cases reported <;> rfl
  have terminal : nextStart cE.toConn = (if passive then .listen else .fresh) := by
    unfold nextStart
    rw [show cE.toConn.proto = cE.proto from rfl, tailRead, List.getLast?_concat]
    cases passive <;> rfl
  have endTrace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log ++ es) inc.start.isReopened := by
    obtain ⟨after, _, _, _, _⟩ :=
      opening_hard_icmp_trace (tcpLocalConfigOf config.receive_bytes) key net t ie passive
        matched opening endpoint entryTime hard flight mtu
    cases setting : row.settings.reports <;>
      simpa [es, reported, setting, openingHardIcmpEntries] using after
  have projected : cE.proto = proj (entries inc.log ++ es) := by
    show proj (entries cE.log) = _
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry]
  have endHistory : cE.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, network, ?_, ?_⟩
    · intro event present
      change event ∈ inc.own ++ es.map Ev.entry at present
      rcases List.mem_append.mp present with h | h
      · exact oldEvents event h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (opening_hard_icmp_entries_quiet t ie passive reported inc.pair e he).2.2.2.2 net
    · rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
        TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry]
      exact endTrace
  let endedRow : Inc Msg := extendMany inc
    [.entry (.icmp t ie), .entry (.wire (.closed t (.hardIcmp passive)))]
  have endedHistory : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
      (init ++ [endedRow]) := by
    apply incReopens_append_icmp_close init inc t ie (.hardIcmp passive) (by simp) network
    · rw [← oldRecords]
      exact hrec.2.1
    · rw [← oldRecords]
      exact hrec.2.2.1
    · rw [← oldRecords]
      exact hrec.2.2.2.1
    · rw [← tailRead, projected]
      exact endTrace.2.2.2.2.1
    · intro previous present event last
      have earlier : previous ∈ cs nm := by rw [oldRecords]; exact List.mem_append_left _ present
      have limits := inc_entries_time_le reads matched.in_names earlier hostTime
      have member : event ∈ proj (entries previous.log) := List.mem_of_getLast? last
      obtain ⟨e, he, projection⟩ := List.mem_filterMap.mp member
      rw [TcpLayerTopTimersTickShared.entry_event?_time projection]
      exact limits e he
  have newReopens : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [cE]) := by
    cases setting : row.settings.reports
    · simpa [cE, es, reported, setting, openingHardIcmpEntries, endedRow] using endedHistory
    · have withReport := incReopens_append_quiet init endedRow (.report t (.icmp ie.ipv6 ie.type ie.code))
        rfl endedHistory
      have reportClose : cE = extendLast endedRow (.entry (.report t (.icmp ie.ipv6 ie.type ie.code))) := by
        simp [cE, es, reported, setting, openingHardIcmpEntries, endedRow, extendMany, extendLast,
          List.append_assoc]
      rwa [reportClose]
  let facts := opening_hard_icmp_entries_quiet t ie passive reported inc.pair
  let tags := es.map (tickTag inc.pair)
  have tagsEv : tags.map (·.ev) = es.map Ev.entry := tickTag_ev inc.pair es
  let final := TcpLayerTopTimersTickReads.csAppend cs nm init inc (tags.map (·.ev))
  have finalRecord : final nm = (init ++ [cE]) ++ [] := by
    simp [final, TcpLayerTopTimersTickReads.csAppend, tagsEv, cE]
  have readEvents := opening_hard_icmp_batch_entry_ok final (toHostLog l) nm t
    init [] inc ie passive reported count finalRecord matched.not_ended phaseOpen
    tcp quote hard notTooBig flight role
  have ending := TcpLayerTopTimersTickReads.hostReads_append_entries_checked reads
    matched.in_names oldRecords tags hostTime
    (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact congrArg some (facts e he).1)
    (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (facts e he).2.1)
    (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (facts e he).2.2.1)
    readEvents
    (by
      intro _
      rw [tagsEv]
      cases passive with
      | false => exact Or.inl terminal
      | true =>
        have tagsNotEmpty : tags ≠ [] := by cases reported <;> simp [tags, es, openingHardIcmpEntries]
        exact Or.inr ⟨terminal, tagsNotEmpty, blocked rfl⟩)
    (by
      intro ys hpref _ q heldPair
      refine TcpLayerTopTimersTickReads.tcbs_extendMany_sub init inc (ys.map (·.ev))
        (awaitsAt nm (toHostLog l)) ?_ ?_ q (by rwa [List.length_map])
      · intro event member
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hpref.subset hx)
        exact TcpLayerTopTimersTickReads.isOpen_eq_false_of_openCall (facts e he).2.2.1
      · intro ev hev
        obtain ⟨e, he, hEvent⟩ := List.mem_filterMap.mp hev
        rcases TcpLayerTopTimersTickReads.mem_entries he with fromEntry | ⟨_, _, _, rfl⟩
        · obtain ⟨x, hx, shape⟩ := List.mem_map.mp fromEntry
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp (hpref.subset hx)
          cases shape
          exact (facts e he').2.2.2.1 ev hEvent
        · cases hEvent)
    (by rw [tagsEv]; exact endHistory)
    (by rw [tagsEv]; exact newReopens)
  have finalEq : final = csEnd cs nm init cE [] := by
    funext n
    by_cases own : n = nm
    · subst n
      simpa [csEnd] using finalRecord
    · simp [final, TcpLayerTopTimersTickReads.csAppend, csEnd, own]
  exact finalEq ▸ ending

/-- The selected passive hard error appends its validated quote, typed close
and any queued report. The native binding conflict determines whether a
LISTEN incarnation follows or the ended incarnation remains last. -/
theorem passive_hard_icmp_host_reads {M B E W O Ls : Type} {mem : memory.Memory M B E W O Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive)
    (ie : IcmpError Msg) (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (hostTime : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp true))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := openingHardIcmpEntries t ie true reported
    let cE := extendMany inc (es.map Ev.entry)
    ∃ init next,
      cs nm = init ++ [inc] ∧
      (TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound →
        next = []) ∧
      (¬ TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound →
        next = [TcpLayerTopTimersTickReturnListenLog.listenAfter inc]) ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l ++ (es.map (tickTag inc.pair)).map (HostEv.conn nm)) (csEnd cs nm init cE next) := by
  intro nm reported es cE
  have noRestore := passive_hard_icmp_not_reopened reads rows active opened
  have settle := passive_hard_icmp_binding_conflict reads rows active state opened
  have ⟨_, _, last, matched⟩ := active
  obtain ⟨init, oldRecords⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨noReopen, listens, _, projListen, awaits, _, _⟩ :=
    matched.syn_recv_listen_carried state opened noRestore
  have phaseOpen : phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]
    unfold rowPhase
    rw [state]
  have hrec := reads.1 nm matched.in_names
  have count : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have lengths := congrArg List.length hrec.2.2.2.2.2.1
    rw [oldRecords] at lengths
    simpa [totalOwn] using lengths
  obtain ⟨net, network, oldEvents, endpoint⟩ := hrec.2.2.2.2.2.2.2.2 inc
    (by rw [oldRecords]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have role : openedPassively (entries inc.log) = true := by
    obtain ⟨_, _, _, _, _, _, _, _, _, readback⟩ := matched.settings_sync
    rwa [opened] at readback
  have tailRead : cE.proto = inc.proto ++ [.closed t (.hardIcmp true)] := by
    show proj (entries cE.log) = _
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry,
      TcpLayerTopDataRfc.proj_append]
    change inc.proto ++ proj (openingHardIcmpEntries t ie true reported) = _
    cases reported <;> rfl
  have terminal : nextStart cE.toConn = .listen := by
    unfold nextStart
    rw [show cE.toConn.proto = cE.proto from rfl, tailRead, List.getLast?_concat]
    rfl
  have endHistory : cE.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, network, ?_, ?_⟩
    · intro event present
      change event ∈ inc.own ++ es.map Ev.entry at present
      rcases List.mem_append.mp present with h | h
      · exact oldEvents event h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (opening_hard_icmp_entries_quiet t ie true reported inc.pair e he).2.2.2.2 net
    · rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
        TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry]
      obtain ⟨after, _, _, _, _⟩ :=
        opening_hard_icmp_trace (tcpLocalConfigOf config.receive_bytes) key net t ie true
          matched (Or.inr state) endpoint entryTime hard flight mtu
      change EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
        tcpEndpointConfig inc.agreed (entries inc.log ++ es) inc.start.isReopened
      cases setting : row.settings.reports <;>
        simpa [es, reported, setting, openingHardIcmpEntries] using after
  have oldReopens : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc]) := by
    rw [← oldRecords]
    exact hrec.2.2.2.1
  let facts := opening_hard_icmp_entries_quiet t ie true reported inc.pair
  classical
  by_cases conflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound
  · refine ⟨init, [], oldRecords, fun _ => rfl, fun h => (h conflict).elim, ?_⟩
    exact opening_hard_icmp_host_reads_last reads active
      (Or.inr state) true role init oldRecords (fun _ => settle.mp conflict)
      ie tcp quote hard notTooBig flight hostTime entryTime mtu
  · let d := TcpLayerTopTimersTickReturnListenLog.listenAfter inc
    refine ⟨init, [d], oldRecords, fun h => (conflict h).elim, fun _ => rfl, ?_⟩
    let E : List (Entry Msg) := .icmp t ie :: if reported then [.wire (.closed t (.hardIcmp true))] else []
    let finalEvent : Entry Msg := if reported then .report t (.icmp ie.ipv6 ie.type ie.code)
      else .wire (.closed t (.hardIcmp true))
    have tailEq : E ++ [finalEvent] = es := by
      cases setting : row.settings.reports <;>
        simp [E, finalEvent, es, reported, setting, openingHardIcmpEntries]
    have endedEq : endIncWith inc E finalEvent = cE := by unfold endIncWith; rw [tailEq]
    let final := csEnd cs nm init cE [d]
    have recordFinal : final nm = (init ++ [cE]) ++ [d] := by simp [final, csEnd]
    have readEvents := opening_hard_icmp_batch_entry_ok final (toHostLog l) nm t
      init [d] inc ie true reported count recordFinal matched.not_ended (Or.inr phaseOpen)
      tcp quote hard notTooBig flight role
    have noBlock := fun h => conflict (settle.mpr h)
    have newValid := TcpLayerTopHandshakeSynRecvToListen.validTraceUntimed_nil _ _ _ _ _
      endpoint.2.2.2.2.1
    have localAddress := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local matched state opened noRestore
      net (entries inc.log) (List.Sublist.refl _)
      (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace endpoint)
    have dOk := TcpLayerTopTimersTickReturnListenLog.incOk_listenAfter
      (tcpLocalConfigOf config.receive_bytes) key net matched state opened noRestore network rfl
      newValid localAddress
    have dProj : d.proto = [] := by
      change proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
      simpa using projListen
    have hfol : Follows (init.getLast?.map Inc.toConn) (endIncWith inc E finalEvent).toConn d.toConn := by
      rw [endedEq]
      exact follows_passive_hard_icmp _ inc d t ie (by rw [phaseOpen]; decide)
        (Or.inl ⟨rfl, rfl⟩) reported
    have newReopens := TcpLayerTopHandshakeSynRecvEndNextListenSlot.incReopens_end_next inc cE d init oldReopens
      (matched.syn_recv_not_resumed state) rfl (by simp [d, TcpLayerTopTimersTickReturnListenLog.listenAfter])
      (fun _ _ h => (noReopen h).elim)
    have allMem : ∀ e ∈ E ++ [finalEvent], e ∈ es := by
      rw [tailEq]
      exact fun _ h => h
    have tailMem : ∀ e ∈ E, e ∈ es := fun e he => allMem e (List.mem_append_left _ he)
    have restart := hostReads_append_reincarnate_entries (c_new := d) reads matched.in_names oldRecords
      rfl E finalEvent hostTime
      (fun e he => (facts e (allMem e he)).1)
      (fun e he => (facts e (allMem e he)).2.1)
      (fun e he => (facts e (allMem e he)).2.2.1)
      (fun e he => (facts e (tailMem e he)).2.2.2.1)
      rfl rfl (by rw [dProj]; rfl) hfol
      (by
        intro _
        refine ⟨⟨?_, fun h => (noBlock h).elim⟩, ⟨fun _ => noBlock, fun _ => rfl⟩⟩
        intro h
        cases h)
      (by simpa only [tailEq, endedEq] using readEvents)
      (by
        intro w hmem conflicting
        exact noBlock ⟨w, TcpLayerTopTimersTickShared.stateOf_listening_eq hmem, conflicting⟩)
      (by
        intro q hmem
        exfalso
        have endEq : endIncWith inc E finalEvent =
            TcpLayerTopRecoverable.extendLast (extendMany inc (E.map Ev.entry)) (.entry finalEvent) := by
          simp [endIncWith, extendMany, TcpLayerTopRecoverable.extendLast, List.append_assoc]
        have current := TcpLayerTopTimersTickShared.current_reincarnate_new
          (extendMany inc (E.map Ev.entry)) d (.entry finalEvent) init
        rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, ← endEq,
          ← Nat.add_assoc (total init) inc.own.length E.length] at current
        unfold stateOf at hmem
        rw [current] at hmem
        have projected : proj (entries d.carried) = [] := projListen
        have watches : TcpProtoSpec.HostForm.listens d.carried = true := listens
        simp only [projected, show ended ([] : List Event) = false from rfl,
          show phase d.agreed [] = .start from rfl, beq_self_eq_true, watches,
          Bool.false_eq_true, ↓reduceIte] at hmem
        rw [awaits] at hmem
        cases hmem)
      (endedEq.symm ▸ endHistory) dOk
      (endedEq.symm ▸ newReopens)
    simpa only [tailEq, endedEq] using restart

/-- The hard-error response clears no RTT estimate. -/
theorem opening_hard_icmp_no_rtt_cleared
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (passive reported : Bool) :
    NoRttClearLog (toHostLog ((openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p))) := by
  apply TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared
  intro e he t' impossible
  subst impossible
  cases reported <;> simp [openingHardIcmpEntries] at he

/-- The hard-error response consists of host events and a possible queue
update, all at the arrival clock. -/
theorem opening_hard_icmp_call_frame
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (passive reported : Bool) :
    let es := openingHardIcmpEntries t ie passive reported
    let xs := es.map (tickTag p)
    let logs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    toHostLog logs = xs.map (HostEv.conn nm) ∧
      logs.flatMap CallsEv.below = [.icmp ie] ∧ NoWireClose (toHostLog logs) ∧
      (∀ x ∈ xs, x.ev.isOpen = false) ∧ (∀ x ∈ xs, x.ev.time = some t) ∧
      (∀ e ∈ logs, e.above = [] ∧ e.up = [] ∧ e.down = []) ∧
      (∀ e ∈ logs, e.time = some t) ∧ (∀ st, ∀ e ∈ logs, owedStep st e = some st) := by
  intro es xs logs
  have classification : ∀ e ∈ es, e = .icmp t ie ∨ e = .wire (.closed t (.hardIcmp passive)) ∨
      e = .report t (.icmp ie.ipv6 ie.type ie.code) := by
    intro e he
    change e ∈ openingHardIcmpEntries t ie passive reported at he
    cases reported <;> simp [openingHardIcmpEntries] at he
    · exact he.imp_right Or.inl
    · exact he
  refine ⟨TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm p es, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases reported <;> rfl
  · apply TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close
    intro e he t' impossible
    rcases classification e he with rfl | rfl | rfl <;> cases impossible
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> rfl
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> rfl
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> rfl
  · intro st x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> rfl

/-- A hard error terminates the opening record and preserves its timed ACK
history and any passive listener prefix. -/
theorem opening_hard_icmp_closed_record {M B E W O Ls : Type} {mem : memory.Memory M B E W O Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (passive : Bool)
    (listenProto : passive = true → proj (entries (listenCarried inc.agreed inc.log)) = [])
    (ie : IcmpError Msg) (hard : ie.hard = true) (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := openingHardIcmpEntries t ie passive reported
    let logs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
    let cE := extendMany inc (es.map Ev.entry)
    (∀ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ logs)) cs' →
      nm ∈ names (toHostLog (l ++ logs)) → cE ∈ cs' nm →
      Uniq.AllReopenClean (cs' nm) → Uniq.AllListenStartClean (cs' nm) →
      (∀ e ∈ toHostLog (l ++ logs), ∀ te, e.time = some te →
        te ≤ (tcpHostForm config.receive_bytes key).latest (l ++ logs)) →
      TcpLayerTopTimersTickLogParts.ClosedIncOk config key (l ++ logs) nm cE) ∧
      TcpLayerTopTimersTickFrameRe.IncFacts cE := by
  intro nm reported es logs cE
  obtain ⟨_, _, last, matched⟩ := active
  have oldMember := List.mem_of_getLast? last
  have phaseOpen : phase inc.agreed inc.proto ≠ .start := by
    rw [matched.phase_eq]
    unfold rowPhase
    rcases opening with ⟨state, sent⟩ | state
    · rw [state, ite_eq_left sent]
      decide
    · rw [state]
      change Phase.synReceived ≠ .start
      decide
  obtain ⟨net, network, _, endpoint⟩ :=
    (reads.1 nm matched.in_names).2.2.2.2.2.2.2.2 inc oldMember
  have ent : entries cE.log = entries inc.log ++ es := by
    show entries (extendMany inc (es.map Ev.entry)).log = _
    rw [TcpLayerTopTimersTickReads.extendMany_log, TcpLayerTopDataRfc.entries_append,
      TcpLayerTopTimersTickCloseInc.entries_map_entry]
  have proto : cE.proto = inc.proto ++ [.closed t (.hardIcmp passive)] := by
    show proj (entries cE.log) = _
    rw [ent, TcpLayerTopDataRfc.proj_append]
    change inc.proto ++ proj (openingHardIcmpEntries t ie passive reported) = _
    cases reported <;> rfl
  have terminal : ended cE.proto = true := by
    rw [proto]
    exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  have tailTrace := opening_hard_icmp_trace (tcpLocalConfigOf config.receive_bytes) key net t ie passive
    matched opening endpoint entryTime hard flight mtu
  have closedTrace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
      tcpEndpointConfig cE.agreed (entries cE.log) cE.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig cE.agreed (entries cE.log) cE.start.isReopened := by
    rw [ent]
    change EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
        tcpEndpointConfig inc.agreed (entries inc.log ++ es) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log ++ es) inc.start.isReopened
    obtain ⟨trace, noPending, _, _, _⟩ := tailTrace
    cases setting : row.settings.reports <;>
      simpa [es, reported, setting, openingHardIcmpEntries] using And.intro trace noPending
  have clean : Uniq.AllReopenClean (cs nm) := rows.reopen_no_syn_data nm matched.in_names
  have consistent : Uniq.SynsWsConsistent inc.proto := rows.all_syns_ws nm matched.in_names inc oldMember
  have closedConsistent : Uniq.SynsWsConsistent cE.proto := by
    intro h
    rw [proto, TcpLayerTopTimersTickCloseInc.crossingSyns_snoc_closed] at h
    rw [proto, TcpLayerTopHandshakeReclaim.ourSyns_snoc_closed,
      TcpLayerTopTimersTickCloseInc.peerSyns_snoc_closed]
    exact consistent h
  refine ⟨?_, ?_⟩
  · intro cs' post named present clean' listenClean postTime
    refine ⟨terminal, ⟨net, network, closedTrace.1, ?_, ?_, fun _ => terminal, closedTrace.2,
      fun _ => Or.inr terminal, fun _ => terminal, ?_, ?_⟩, ?_⟩
    · rw [proto]
      exact TcpLayerTopHandshakeReclaim.owedReplies_snoc_closed _ _ _ _
    · rw [proto]
      exact TcpLayerTopHandshakeReclaim.pendingAbort_snoc_closed _ _ _ _
    · exact fun _ _ _ _ _ => Or.inr (Or.inr terminal)
    · exact fun _ _ _ _ _ _ _ => Or.inr terminal
    · intro recoverable
      have ack := Uniq.ackDeadlinesOkCalls_of_recoverable post postTime recoverable named clean'
        listenClean present closedConsistent
      exact ⟨ack, TcpLayerTopHandshakeArriveIcmp.finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls
        closedTrace.1.2.2.2.2.1 terminal ack⟩
  · refine ⟨fun y m h => clean inc oldMember y m h, fun returnListen => ?_, fun h => ?_⟩
    · have passiveClose : passive = true := by
        have matchClose : cE.toConn.proto = inc.proto ++ [.closed t (.hardIcmp passive)] := proto
        unfold TcpProtoSpec.nextStart at returnListen
        rw [matchClose, List.getLast?_concat] at returnListen
        cases passive <;> simp at returnListen ⊢
      have previous := listenProto passiveClose
      have preserved :
          listenCarried cE.agreed cE.log = listenCarried inc.agreed inc.log := by
        rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _]
        apply TcpLayerTopTimersTickReturnListenLog.listenCarried_append_entries
        · exact phaseOpen
        · intro e he u call impossible
          change e ∈ openingHardIcmpEntries t ie passive reported at he
          have casesOf : e = .icmp t ie ∨ e = .wire (.closed t (.hardIcmp passive)) ∨
              e = .report t (.icmp ie.ipv6 ie.type ie.code) := by
            cases setting : row.settings.reports <;>
              simp [reported, setting, openingHardIcmpEntries] at he
            · exact he.imp_right Or.inl
            · exact he
          rcases casesOf with rfl | rfl | rfl <;> cases impossible
        · intro e he
          exact (opening_hard_icmp_entries_quiet t ie passive reported inc.pair e he).2.2.2.1
      rw [← preserved] at previous
      unfold listenCarried at previous
      dsimp only at previous
      rw [TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append] at previous
      exact (List.append_eq_nil_iff.mp previous).1
    · exact closedConsistent h

/-- The old passive opening record is closed and retains its timed ACK and
listener history facts after the exact hard-error response. -/
theorem passive_hard_icmp_closed_record {M B E W O Ls : Type} {mem : memory.Memory M B E W O Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive)
    (ie : IcmpError Msg) (hard : ie.hard = true) (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp true))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := openingHardIcmpEntries t ie true reported
    let logs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
    let cE := extendMany inc (es.map Ev.entry)
    (∀ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ logs)) cs' →
      nm ∈ names (toHostLog (l ++ logs)) → cE ∈ cs' nm →
      Uniq.AllReopenClean (cs' nm) → Uniq.AllListenStartClean (cs' nm) →
      (∀ e ∈ toHostLog (l ++ logs), ∀ te, e.time = some te →
        te ≤ (tcpHostForm config.receive_bytes key).latest (l ++ logs)) →
      TcpLayerTopTimersTickLogParts.ClosedIncOk config key (l ++ logs) nm cE) ∧
      TcpLayerTopTimersTickFrameRe.IncFacts cE := by
  exact opening_hard_icmp_closed_record reads rows active (Or.inr state) true
    (fun _ => active.2.2.2.syn_recv_listen_carried state opened
      (passive_hard_icmp_not_reopened reads rows active opened) |>.2.2.2.1)
    ie hard flight entryTime mtu

/-- The upward queue contains exactly the reports in the hard-error row after
either native settlement outcome. -/
theorem opening_hard_icmp_pending_reports {B E : Type} {l : List (CallsEv Msg)}
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (row after : conn.Conn B E)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg) (passive : Bool)
    (ipv6 : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val)
    (reports : after.reports = (icmpQuoteDisposition row msg v6 .Hard).2.reports) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ next, pendingReports (l ++ logs) = some next ∧ next.Nodup ∧
        ∀ n r, (n, r) ∈ next ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨
          (n = nm ∧ r ∈ rowPendingReports after) := by
  intro reported logs prs old nodup belongs
  have run : pendingReports (l ++ logs) = pendingReportsFrom prs logs := by
    unfold pendingReports at old ⊢
    rw [pendingReportsFrom_append, old]
    rfl
  by_cases enabled : row.settings.reports = .On
  · let rpt : conn.IcmpReport := ⟨true, v6, msg.kind, msg.code⟩
    let replacement : Report := .icmp v6 msg.kind.val msg.code.val
    have updated : after.reports = { row.reports with icmp := rpt, pending := true } := by
      rw [reports]
      simp [icmpQuoteDisposition, enabled, rpt]
    have post : ∀ r, r ∈ rowPendingReports after ↔
        r = replacement ∨ (r ∈ rowPendingReports row ∧ ¬ ∃ v k c, r = .icmp v k c) := by
      intro r
      unfold rowPendingReports
      rw [updated]
      exact rowPendingReports_replace_icmp row rpt rfl r
    have unique : ∀ r1 r2, (nm, r1) ∈ prs → (nm, r2) ∈ prs →
        (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) →
        (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2 := by
      rintro r1 r2 h1 h2 ⟨v1, k1, c1, rfl⟩ ⟨v2, k2, c2, rfl⟩
      exact ((rowPendingReports_icmp row v1 k1 c1).mp (belongs _ |>.mp h1)).2.trans
        ((rowPendingReports_icmp row v2 k2 c2).mp (belongs _ |>.mp h2)).2.symm
    obtain ⟨noDup, member⟩ := upsertReport_icmp_spec prs nm v6 msg.kind.val msg.code.val nodup unique
    refine ⟨upsertReport prs nm replacement, ?_, noDup, ?_⟩
    · rw [run]
      simp [logs, reported, enabled, openingHardIcmpEntries, ipv6, kind, code, replacement,
        TcpLayerTopTimersTickCloseLog.closeEv, pendingReportsFrom, reportsStep]
    · intro n r
      rw [member, post]
      by_cases own : n = nm
      · subst n
        rw [belongs]
        simp [replacement]
      · simp [own]
  · have disabled : row.settings.reports = .Off := by
      cases h : row.settings.reports
      · rfl
      · exact (enabled h).elim
    have same : rowPendingReports after = rowPendingReports row := by
      unfold rowPendingReports
      rw [reports]
      simp [icmpQuoteDisposition, disabled]
    refine ⟨prs, ?_, nodup, ?_⟩
    · rw [run]
      simp [logs, reported, disabled, openingHardIcmpEntries, TcpLayerTopTimersTickCloseLog.closeEv,
        pendingReportsFrom, reportsStep]
    · intro n r
      rw [same]
      by_cases own : n = nm
      · subst n
        simpa using belongs r
      · simp [own]

/-- A selected hard ICMP response accounts for precisely one actual input. -/
theorem opening_hard_icmp_kept
    {receiveBytes : Usize} {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl}
    (kept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (passive reported : Bool)
    (lower : tookBelow tcpReading h [.below b] = [.icmp ie]) :
    let logs := (openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    (tcpHostForm receiveBytes key).Allowed (l ++ logs) →
      Kept (tcpHostForm receiveBytes key) tcpReading (l ++ logs) (h ++ [.below b]) := by
  intro logs allowed
  obtain ⟨_, exactInput, _, _, _, silent, _, _⟩ :=
    opening_hard_icmp_call_frame nm t p ie passive reported
  have above : logs.flatMap CallsEv.above = [] :=
    List.flatMap_eq_nil_iff.mpr (fun e he => (silent e he).1)
  have up : logs.flatMap CallsEv.up = [] :=
    List.flatMap_eq_nil_iff.mpr (fun e he => (silent e he).2.1)
  have down : logs.flatMap CallsEv.down = [] :=
    List.flatMap_eq_nil_iff.mpr (fun e he => (silent e he).2.2)
  refine ⟨allowed, ?_, ?_, ?_, ?_⟩
  · change (l ++ logs).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ [.below b])
    have old : l.flatMap CallsEv.below = tookBelow tcpReading [] h := kept.below
    rw [List.flatMap_append, tookBelow_append, List.nil_append, old, exactInput, lower]
  · change (l ++ logs).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ [.below b])
    have old : l.flatMap CallsEv.above = tookAbove tcpReading [] h := kept.above
    rw [List.flatMap_append, tookAbove_append, List.nil_append, old, above]
    rfl
  · change List.Forall₂ tcpReading.up (ups (h ++ [.below b])) ((l ++ logs).flatMap CallsEv.up)
    rw [List.flatMap_append, ups_append, up]
    exact forall₂_append kept.up List.Forall₂.nil
  · change List.Forall₂ tcpReading.down (downs (h ++ [.below b])) ((l ++ logs).flatMap CallsEv.down)
    rw [List.flatMap_append, downs_append, down]
    exact forall₂_append kept.down List.Forall₂.nil

theorem closed_record_of_post_icmp_readback {config : memory.Config} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg}
    (old : TcpLayerTopTimersTickLogParts.ClosedIncOk config key l nm inc)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs)
    (named : nm ∈ names (toHostLog (l ++ es))) (member : inc ∈ cs nm)
    (clean : Uniq.AllReopenClean (cs nm)) (listen : Uniq.AllListenStartClean (cs nm))
    (consistent : Uniq.SynsWsConsistent inc.proto)
    (time : ∀ e ∈ toHostLog (l ++ es), ∀ te, e.time = some te →
      te ≤ (tcpHostForm config.receive_bytes key).latest (l ++ es)) :
    TcpLayerTopTimersTickLogParts.ClosedIncOk config key (l ++ es) nm inc := by
  refine ⟨old.1, old.2.1, fun recoverable => ?_⟩
  have ack := Uniq.ackDeadlinesOkCalls_of_recoverable reads time recoverable named clean
    listen member consistent
  obtain ⟨_, _, trace, _⟩ := old.2.1
  exact ⟨ack, TcpLayerTopHandshakeArriveIcmp.finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls
    trace.2.2.2.2.1 old.1 ack⟩

/-- A selected passive hard error preserves the outer relation after the
native slot has been settled. The actual lower event is retained. -/
theorem passive_hard_icmp_rel_of_settled_slot {M B E W O Ls : Type}
    {mem : memory.Memory M B E W O Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl} {slot : Usize} {row after : conn.Conn B E} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (timers : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' slot after)
    (reportFlag : s.reports_owed = true → s'.reports_owed = true)
    (adviceFlag : s.advice_owed = true → s'.advice_owed = true)
    (generation : after.generation = row.generation) (ends : after.ends = row.ends)
    (bound : after.bound = row.bound) (reset : after.reset = row.reset)
    (deferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (outcome : (TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound ∧
        after.state = .Closed) ∨
      (¬ TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound ∧
        after.state = .Listen))
    (pending : after.reports.pending = true ↔ rowPendingReports after ≠ [])
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg)
    (ipv6 : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val)
    (reports : after.reports = (icmpQuoteDisposition row msg v6 .Hard).2.reports)
    (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (lower : tookBelow tcpReading h [.below b] = [.icmp ie])
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ s.clock.val)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp s.clock.val ie, .wire (.closed s.clock.val (.hardIcmp true))]))
    (selectedSlot :
      let d := TcpLayerTopTimersTickReturnListenLog.listenAfter inc
      let reported := match row.settings.reports with | .On => true | .Off => false
      let logs := (openingHardIcmpEntries s.clock.val ie true reported).map
        (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
      ∀ cs', (after.state = .Listen → (cs' (slotRecordId slot row)).getLast? = some d) →
        TcpLayerTopTimersTickSlot.SlotInv laws config key cs' (l ++ logs)
          s'.clock s'.reports_owed s'.advice_owed slot after) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (openingHardIcmpEntries s.clock.val ie true reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
    TcpTopRel mem laws config key s' (l ++ logs) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes key).At s.clock.val logs ∧
      OnTime (tcpHostForm config.receive_bytes key) l logs s.clock.val s.clock.val ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ logs) := by
  intro reported logs
  let nm := slotRecordId slot row
  let d := TcpLayerTopTimersTickReturnListenLog.listenAfter inc
  let es := openingHardIcmpEntries s.clock.val ie true reported
  let cE := extendMany inc (es.map Ev.entry)
  have noRestore := passive_hard_icmp_not_reopened reads rows active opened
  have matched := active.2.2.2
  obtain ⟨init, next, prior, wasBlocked, wasFree, finalReads⟩ := passive_hard_icmp_host_reads
    reads rows active state opened ie tcp quote hard notTooBig flight rel.clock_inv.host_time_le
    entryTime mtu
  let final := csEnd cs nm init cE next
  obtain ⟨host, _, noWire, noOpen, tagTime, _, atTime, owed⟩ :=
    opening_hard_icmp_call_frame nm s.clock.val inc.pair ie true reported
  have noWire_nrc := opening_hard_icmp_no_rtt_cleared nm s.clock.val inc.pair ie true reported
  have postReads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ logs)) final := by
    rw [toHostLog_append, host]
    exact finalReads
  have postNamed : nm ∈ names (toHostLog (l ++ logs)) := by
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ matched.in_names
  have latest := TcpLayerTopTimersTickShared.latest_append_const
    (tcpHostForm config.receive_bytes key) rel.clock_inv.clock_eq.symm atTime
  have postTime : ∀ e ∈ toHostLog (l ++ logs), ∀ te, e.time = some te →
      te ≤ (tcpHostForm config.receive_bytes key).latest (l ++ logs) := by
    intro e he te ht
    rw [latest]
    rw [toHostLog_append, host, List.mem_append] at he
    rcases he with he | he
    · exact rel.clock_inv.host_time_le _ he _ ht
    · obtain ⟨tag, present, rfl⟩ := List.mem_map.mp he
      change tag.ev.time = some te at ht
      rw [tagTime tag present] at ht
      exact Nat.le_of_eq (Option.some.inj ht).symm
  obtain ⟨closeRecord, closeFacts⟩ := passive_hard_icmp_closed_record
    reads rows active state opened ie hard flight entryTime mtu
  have newFacts := TcpLayerTopTimersTickReturnListenLog.incFacts_listenAfter matched state opened noRestore
  have finalRecord : final nm = init ++ cE :: next := by simp [final, csEnd]
  have handles : ∀ c ∈ final nm, c ∈ init ∨ c = cE ∨ c = d := by
    intro c hc
    rw [finalRecord, List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl rfl)
    · rcases outcome with ⟨blocked, _⟩ | ⟨free, _⟩
      · rw [wasBlocked blocked] at hc
        cases hc
      · rw [wasFree free, List.mem_singleton] at hc
        exact Or.inr (Or.inr hc)
  have pend := opening_hard_icmp_pending_reports (l := l) nm s.clock.val inc.pair row after
    msg v6 ie true ipv6 kind code reports
  have noUnmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ logs) := by
    apply unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1
    intro e he te feedback equal
    subst e
    have shape : CallsEv.unmatchedIcmp te feedback ∈
        (openingHardIcmpEntries s.clock.val ie true reported).map
          (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair) := he
    cases setting : row.settings.reports <;>
      simp [reported, setting, openingHardIcmpEntries, TcpLayerTopTimersTickCloseLog.closeEv] at shape
  have stateFinal : after.state = .Listen ∨ after.state = .TimeWait ∨ after.state = .Closed :=
    outcome.elim (fun h => Or.inr (Or.inr h.2)) (fun h => Or.inl h.2)
  have freeListen : after.state = .Listen →
      ∀ j other, j ≠ slot → SlotSome mem s j other → other.state = .Listen →
        after.ends.local_port = other.ends.local_port →
        bounds_overlap after.bound other.bound = ok false ∧ bounds_overlap other.bound after.bound = ok false := by
    intro listening
    rw [ends, bound]
    have free : ¬ TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound := by
      rcases outcome with ⟨_, closed⟩ | ⟨free, _⟩
      · rw [closed] at listening
        cases listening
      · exact free
    exact TcpLayerTopHandshakeSynRecvSettle.no_conflict_both s slot row free
  have lastListen : after.state = .Listen → (final nm).getLast? = some d := by
    intro listening
    rcases outcome with ⟨_, closed⟩ | ⟨free, _⟩
    · rw [closed] at listening
      cases listening
    · rw [finalRecord, wasFree free]
      simp [d]
  have slotInv := selectedSlot final lastListen
  have closedPresent : cE ∈ final nm := by
    rw [finalRecord]
    exact List.mem_append_right _ List.mem_cons_self
  have recordClosed := closeRecord final postReads postNamed closedPresent
    (by
      intro c hc
      rcases handles c hc with hc | rfl | rfl
      · exact rows.reopen_no_syn_data nm matched.in_names _ (by rw [prior]; exact List.mem_append_left _ hc)
      · exact closeFacts.1
      · exact newFacts.1)
    (by
      intro c hc
      rcases handles c hc with hc | rfl | rfl
      · exact rows.listen_start_clean nm matched.in_names _ (by rw [prior]; exact List.mem_append_left _ hc)
      · exact closeFacts.2.1
      · exact newFacts.2.1)
    postTime
  have finalLive : after.state ≠ .Closed → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ logs) nm after d := by
    intro notClosed
    have listening : after.state = .Listen :=
      outcome.elim (fun h => (notClosed h.2).elim) And.right
    have listenFacts := slotInv.slot_wf.listener
    obtain ⟨_, lastInc, last, readback, _⟩ := listenFacts listening
    have id : slotRecordId slot after = nm := by unfold slotRecordId; rw [generation]; rfl
    rw [id, lastListen listening] at last
    cases last
    rw [id] at readback
    exact readback
  classical
  let nextInc := if after.state = .Closed then cE else d
  have newInc : TcpLayerTopTimersTickFrameRe.IncFacts nextInc := by
    by_cases closing : after.state = .Closed
    · simpa [nextInc, closing] using closeFacts
    · simpa [nextInc, closing] using newFacts
  have casesFinal : ∀ c ∈ final nm, c ∈ (cs nm).dropLast ∨ c = cE ∨ c = nextInc := by
    intro c hc
    rcases handles c hc with hi | rfl | rfl
    · left
      rwa [prior, List.dropLast_concat]
    · exact Or.inr (Or.inl rfl)
    · rcases outcome with ⟨blocked, closed⟩ | ⟨_, listening⟩
      · rw [finalRecord, wasBlocked blocked, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | hc
        · left
          rwa [prior, List.dropLast_concat]
        · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (by simp [nextInc, listening]))
  have rel' := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_input_records
    (ie := cE) (cn := nextInc) (hdtw := fun _ _ h => (h deferred).elim) rel reads rows timers due active.1 update reportFlag adviceFlag
    generation ends bound reset (by rw [state]; trivial) stateFinal freeListen
    (fun _ h => (h deferred).elim) host noWire noWire_nrc noOpen tagTime atTime owed pend pending
    ⟨postReads, fun n hn => by
      change n ≠ nm at hn
      simp [final, csEnd, hn], casesFinal, closeFacts, newInc,
      slotInv, recordClosed, (fun h => by simpa [nextInc, h] using finalLive h),
      fun h => by simpa [nextInc, h] using recordClosed⟩
    (fun n c old named present clean listen consistent time =>
      closed_record_of_post_icmp_readback old postReads named present clean listen consistent time)
    noUnmatched (opening_hard_icmp_kept rel.kept nm s.clock.val inc.pair ie true reported lower)
  obtain ⟨postRel, readback, postRows, postNotBefore, postDue, otherRecords⟩ := rel'
  have namesBefore : ∀ n, n ∈ names (toHostLog (l ++ logs)) → n ∈ names (toHostLog l) := by
    intro n member
    rw [toHostLog_append, host, TcpLayerTopRecoverable.names_append, List.mem_append] at member
    rcases member with prior | appended
    · exact prior
    · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns appended
      exact matched.in_names
  have proto : cE.proto = inc.proto ++ [.closed s.clock.val (.hardIcmp true)] := by
    show proj (entries cE.log) = _
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry,
      TcpLayerTopDataRfc.proj_append]
    change inc.proto ++ proj (openingHardIcmpEntries s.clock.val ie true reported) = _
    cases reported <;> rfl
  obtain ⟨_, _, _, listenProto, _, _, _⟩ := matched.syn_recv_listen_carried state opened noRestore
  have emptyProto : d.proto = [] := by
    show proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
    rw [List.append_nil]
    exact listenProto
  refine ⟨postRel, TcpLayerTopTimersTickShared.at_of_time_list _ atTime, ?_,
    ⟨final, readback, postRows, postNotBefore, postDue, fun hold =>
      TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hold update active.1 otherRecords
        (fun _ => TcpLayerTopRowsInvPlus.LastRecords.of_not_four (by
          rcases outcome with ⟨_, closed⟩ | ⟨_, listening⟩
          · rw [closed]; exact id
          · rw [listening]; exact id))⟩⟩
  intro recoverable
  obtain ⟨oldDeadlines, _, oldFresh⟩ :=
    TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
      rel.clock_inv reads rows (Nat.le_refl _) recoverable
  have oldMember : inc ∈ cs nm := List.mem_of_getLast? active.2.2.1
  have timedEnd : AckDeadlinesOkCalls (l ++ logs) nm cE.agreed cE.proto ∧
      FinishedAckOkCalls (l ++ logs) nm cE.agreed cE.proto := by
    change AckDeadlinesOkCalls (l ++ logs) nm inc.agreed cE.proto ∧
      FinishedAckOkCalls (l ++ logs) nm inc.agreed cE.proto
    rw [proto]
    apply TcpLayerTopCloseHelpers.ack_and_fin_snoc_close_at_t
      (oldDeadlines nm matched.in_names inc oldMember) (oldFresh slot row inc active)
    · intro e member rx equal
      obtain rfl := List.mem_singleton.mp member
      cases equal
    · intro e member
      obtain rfl := List.mem_singleton.mp member
      rfl
    · simp
    · rw [← proto]
      exact recordClosed.1
  have emptyTimed : AckDeadlinesOkCalls (l ++ logs) nm d.agreed d.proto ∧
      FinishedAckOkCalls (l ++ logs) nm d.agreed d.proto := by
    rw [emptyProto]
    exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
    rel.clock_inv reads rows postRel.clock_inv postRel.host_queue readback postRows
    (fun e member => List.mem_append_left _ member) (by rw [← rel.clock_inv.clock_eq]) ?_ ?_ ?_ noUnmatched
  · rw [← postRel.clock_inv.clock_eq, update.clock]
  · intro j actual current present
    rcases (TcpLayerTopTimersTickFrame.slot_cases update active.1 j actual).mp present.1 with
      ⟨rfl, rfl⟩ | ⟨other, _⟩
    · right
      have listening := outcome.elim (fun blocked => (present.2.1 blocked.2).elim) And.right
      have empty := (present.2.2.2.listen_sync listening).2.2.1
      rw [empty]
      exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
    · left
      have different : slotRecordId j actual ≠ nm :=
        fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
      exact ⟨otherRecords _ different, namesBefore _ present.2.2.2.in_names⟩
  · intro n named current member notOwned
    have ended := (postRows.closed_inc_ended n named current member notOwned).1
    have oldNotOwned : ¬ ActiveRowOwns mem laws s l n current := by
      rintro ⟨_, _, _, _, _, oldMatch⟩
      rw [oldMatch.not_ended] at ended
      cases ended
    by_cases same : n = nm
    · subst n
      change current ∈ final nm at member
      rcases handles current member with old | rfl | rfl
      · exact Or.inl ⟨matched.in_names, by rw [prior]; exact List.mem_append_left _ old, oldNotOwned⟩
      · exact Or.inr timedEnd
      · exact Or.inr emptyTimed
    · exact Or.inl ⟨namesBefore n named, by rwa [← otherRecords n same], oldNotOwned⟩

/-- The restored native listener keeps the slot facts of a passive opening. -/
theorem passive_hard_icmp_listen_slot_inv {M B E W O Ls : Type}
    {mem : memory.Memory M B E W O Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row : conn.Conn B E} {d : Inc Msg}
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (state : row.state = .SynReceived)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (rs : conn.ReopenState) (mask : U8) (clean : rs.from_tw = false ∧ rs.saved = none)
    (last : (cs' (slotRecordId slot row)).getLast? = some d) :
    let noted := (icmpQuoteDisposition row msg v6 .Hard).2
    let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow noted rs with
      incarnation.cold_mask := mask }
    (ro' = false → listener.reports.pending = false) →
    (ao' = false → listener.retrans.negative_advice_owed = false) →
    ColdMaskSound listener →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot row) listener d →
    TcpLayerTopTimersTickSlot.SlotInv laws config key cs' l' clk ro' ao' slot listener := by
  intro noted listener noReport noAdvice sound matched
  have closeReport : noted.reports.close = row.reports.close := by
    change (icmpQuoteDisposition row msg v6 .Hard).2.reports.close = _
    cases setting : row.settings.reports <;> simp [icmpQuoteDisposition, setting]
  exact TcpLayerTopTimersTickReturnListenSlot.slotInv_listenRow_with_mask
    mask old state clean rfl rfl closeReport rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    old.row_now_le noReport noAdvice sound last matched

#print axioms passive_hard_icmp_listen_slot_inv

/-- Read the restored listener against the actual hard-error log suffix. -/
theorem passive_hard_icmp_listen_readback {M B E W O Ls : Type}
    {mem : memory.Memory M B E W O Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg)
    (rs : conn.ReopenState) (mask : U8) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (openingHardIcmpEntries s.clock.val ie true reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
    let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow
      (icmpQuoteDisposition row msg v6 .Hard).2 rs with incarnation.cold_mask := mask }
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ logs) nm listener
      (TcpLayerTopTimersTickReturnListenLog.listenAfter inc) := by
  intro nm reported logs listener
  have matched := active.2.2.2
  have noRestore := passive_hard_icmp_not_reopened reads rows active opened
  obtain ⟨_, _, _, _, oldAwait, _, _⟩ := matched.syn_recv_listen_carried state opened noRestore
  obtain ⟨host, _, _, noOpen, _, _, _, _⟩ :=
    opening_hard_icmp_call_frame nm s.clock.val inc.pair ie true reported
  have named : nm ∈ names (toHostLog (l ++ logs)) := by
    rw [toHostLog_append, host, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ matched.in_names
  have awaits : awaitsAt nm (toHostLog (l ++ logs)) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
    rw [toHostLog_append, host, TcpLayerTopTimersTickLogParts.awaitsAt_append_conns nm nm _ _ noOpen]
    exact oldAwait
  obtain ⟨net, _, _, endpoint⟩ := (reads.1 nm matched.in_names).2.2.2.2.2.2.2.2
    inc (List.mem_of_getLast? active.2.2.1)
  have valid := TcpLayerTopHandshakeSynRecvToListen.validTraceUntimed_nil _ _ _ _ _
    endpoint.2.2.2.2.1
  have localAddress := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local matched state opened noRestore
    net (entries inc.log) (List.Sublist.refl _)
    (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace endpoint)
  exact (passive_hard_icmp_listener_matches (tcpLocalConfigOf config.receive_bytes) key net
    matched (rows.slot_wf slot row active.1) state opened noRestore msg v6 rs mask named awaits rfl
    valid localAddress).1

/-- The blocked listener writeback closes a drained row without dropping its reports. -/
theorem passive_hard_icmp_closed_slot_inv {M B E W O Ls : Type}
    {mem : memory.Memory M B E W O Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row after : conn.Conn B E}
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (tuple : HasFourTuple row.state)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (rs : conn.ReopenState) (mask : U8) :
    let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow
      (icmpQuoteDisposition row msg v6 .Hard).2 rs with incarnation.cold_mask := mask }
    arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener = ok after →
    ColdMaskSound listener →
    (ro' = false → after.reports.pending = false) →
    (ao' = false → after.retrans.negative_advice_owed = false) →
    TcpLayerTopTimersTickSlot.SlotInv laws config key cs' l' clk ro' ao' slot after := by
  intro listener run sound noReport noAdvice
  obtain ⟨closeRs, closed, _, closeRun, shape, deferred, _, notRestored, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener
  have eq := ok_inj (run.symm.trans closeRun)
  subst after
  have cold : ColdMaskSound closed := by
    rw [shape]
    apply TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed (row0 := listener) rfl
    · intro ready
      exact sound.1 (TcpLayerTopTimersTickCloseRow.coldTx_close_row
        (row := listener) ready rfl rfl rfl rfl rfl rfl rfl (le_refl _) rfl)
    · intro ready
      exact sound.2 (TcpLayerTopTimersTickCloseRow.coldRx_close_row
        (row := listener) ready rfl rfl (le_refl _) notRestored rfl rfl rfl rfl rfl)
  have := old.slot_wf.early_rows
  have := old.slot_wf.recv_storage
  have := old.slot_wf.sacked_rows
  have := old.slot_wf.send_storage
  have recvWf := old.slot_wf.recv_ring
  have sendWf := old.slot_wf.send_ring
  have sack := old.slot_wf.sack_board
  rw [shape] at deferred noReport noAdvice cold ⊢
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed_of_challenge_count
    old tuple rfl old.row_now_le noReport noAdvice cold rfl rfl rfl rfl
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared recvWf)
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared sendWf) sack
    (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _) rfl rfl rfl (Nat.zero_le _)
    rfl rfl rfl rfl rfl rfl rfl deferred rfl rfl rfl rfl

end PassiveHardError

end TcpLayerTopHandshakeArriveIcmpEnd
