import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.HardReads.PassiveHardIcmpListenSlotInv
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Lists
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Opening
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Shapes
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Close.NoWireCloseEntries
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Frame.Re.RelOfSlotReincarnateWithRecords
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnate
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

section PassiveHardError

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopTimersTickReads (extendMany tickTag tickTag_ev)

open TcpLayerTopTimersTickReturnReads (csEnd endIncWith hostReads_append_reincarnate_entries)

/-- Append the hard quote, close and any report to an actively opened record:
no listener record follows. -/
theorem opening_hard_icmp_host_reads_last {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (role : (openedPassively (entries inc.log) && !closeRequestedIn inc.proto) = false)
    (init : List (Inc Msg)) (oldRecords : cs (slotRecordId slot row) = init ++ [inc])
    (ie : IcmpError Msg) (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (hostTime : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp false))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := openingHardIcmpEntries t ie false reported
    let cE := extendMany inc (es.map Ev.entry)
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l ++ (es.map (tickTag inc.pair)).map (HostEv.conn nm)) (csEnd cs nm init cE []) (tcpCookieTags cookieKey) := by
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
  have tailRead : cE.proto = inc.proto ++ [.closed t (.hardIcmp false)] := by
    show proj (entries cE.log) = _
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry,
      TcpLayerTopDataRfc.proj_append]
    change inc.proto ++ proj (openingHardIcmpEntries t ie false reported) = _
    cases reported <;> rfl
  have terminal : nextStart cE.toConn = .fresh := by
    unfold nextStart
    rw [show cE.toConn.proto = cE.proto from rfl, tailRead, List.getLast?_concat]
    rfl
  have endTrace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log ++ es) inc.start.isReopened
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) (inc.own.any Ev.isRebuilt) := by
    obtain ⟨after, _, _, _, _⟩ :=
      opening_hard_icmp_trace (tcpLocalConfigOf config.receive_bytes deviceMtu) key net t ie false
        matched opening endpoint entryTime hard flight mtu
    cases setting : row.settings.reports <;>
      simpa [es, reported, setting, openingHardIcmpEntries] using after
  have projected : cE.proto = proj (entries inc.log ++ es) := by
    show proj (entries cE.log) = _
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry]
  have endHistory : cE.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net, network, ?_, ?_⟩
    · intro event present
      change event ∈ inc.own ++ es.map Ev.entry at present
      rcases List.mem_append.mp present with h | h
      · exact oldEvents event h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (opening_hard_icmp_entries_quiet t ie false reported inc.pair e he).2.2.2.2 net
    · rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
        TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry]
      refine endTrace.cookie_eq ?_
      show inc.own.any Ev.isRebuilt = (inc.own ++ es.map Ev.entry).any Ev.isRebuilt
      exact (TcpLayerCookie.any_isRebuilt_append (fun _ m => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; rfl)).symm
  let endedRow : Inc Msg := extendMany inc
    [.entry (.icmp t ie), .entry (.wire (.closed t (.hardIcmp false)))]
  have endedHistory : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      (init ++ [endedRow]) := by
    apply incReopens_append_icmp_close init inc t ie (.hardIcmp false) (by simp) network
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
  have newReopens : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (init ++ [cE]) := by
    cases setting : row.settings.reports
    · simpa [cE, es, reported, setting, openingHardIcmpEntries, endedRow] using endedHistory
    · have withReport := incReopens_append_quiet init endedRow (.report t (.icmp ie.ipv6 ie.type ie.code))
        rfl endedHistory
      have reportClose : cE = extendLast endedRow (.entry (.report t (.icmp ie.ipv6 ie.type ie.code))) := by
        simp [cE, es, reported, setting, openingHardIcmpEntries, endedRow, extendMany, extendLast,
          List.append_assoc]
      rwa [reportClose]
  let facts := opening_hard_icmp_entries_quiet t ie false reported inc.pair
  let tags := es.map (tickTag inc.pair)
  have tagsEv : tags.map (·.ev) = es.map Ev.entry := tickTag_ev inc.pair es
  let final := TcpLayerTopTimersTickReads.csAppend cs nm init inc (tags.map (·.ev))
  have finalRecord : final nm = (init ++ [cE]) ++ [] := by
    simp [final, TcpLayerTopTimersTickReads.csAppend, tagsEv, cE]
  have readEvents := opening_hard_icmp_batch_entry_ok
    (mmsS := (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsSAtOpen)
    (dropSynFin := (tcpLocalConfigOf config.receive_bytes deviceMtu key).dropListenSynFin) final (toHostLog l) nm t
    init [] inc ie false reported count finalRecord matched.not_ended phaseOpen
    tcp quote hard notTooBig flight role
  have ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ es := by
    intro u h
    cases setting : row.settings.reports <;>
      simp [es, reported, setting, openingHardIcmpEntries] at h
  have noReceive : ∀ r m, Entry.received r m ∉ entries (es.map Ev.entry) := by
    intro r m h
    rw [TcpLayerTopTimersTickCloseInc.entries_map_entry] at h
    cases setting : row.settings.reports <;>
      simp [es, reported, setting, openingHardIcmpEntries] at h
  have endHistory' := TcpLayerTopTimersTickReads.incOk_extendMany_tickTags_no_receive
    hrec oldRecords complete ordinary noReceive endHistory
  have ending := TcpLayerTopTimersTickReads.hostReads_append_entries_checked reads
    (notRebuilt := fun x hx en h => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      cases h)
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
      exact terminal)
    (by
      intro ys hpref _ q heldPair
      refine TcpLayerTopTimersTickReads.tcbs_extendMany_sub init inc (ys.map (·.ev))
        (hnoR := fun e he en h => by
          subst h
          have inTags := (List.IsPrefix.map (·.ev) hpref).subset he
          rw [tagsEv] at inTags
          simp at inTags)
        (awaitsAt nm (toHostLog l)) ?_ ?_ q (by rwa [List.length_map])
      · intro event member
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hpref.subset hx)
        exact TcpLayerTopTimersTickReads.isOpen_eq_false_of_openCall (facts e he).2.2.1
      · intro ev hev
        obtain ⟨e, he, hEvent⟩ := List.mem_filterMap.mp hev
        rcases TcpLayerTopTimersTickReads.mem_entries he with fromEntry | fromRebuilt | ⟨_, _, _, rfl⟩
        · obtain ⟨x, hx, shape⟩ := List.mem_map.mp fromEntry
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp (hpref.subset hx)
          cases shape
          exact (facts e he').2.2.2.1 ev hEvent
        · obtain ⟨x, hx, shape⟩ := List.mem_map.mp fromRebuilt
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp (hpref.subset hx)
          cases shape
        · cases hEvent)
    complete
    (by
      intro x hx u h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact ordinary u ((Ev.entry.inj h) ▸ he))
    (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
      rw [tagsEv]
      change (sndState inc.agreed cE.proto).iss = (sndState inc.agreed inc.proto).iss
      rw [tailRead, sndState_snoc_closed]))
    (by simpa only [tagsEv] using endHistory')
    (by rw [tagsEv]; exact newReopens)
  have finalEq : final = csEnd cs nm init cE [] := by
    funext n
    by_cases own : n = nm
    · subst n
      simpa [csEnd] using finalRecord
    · simp [final, TcpLayerTopTimersTickReads.csAppend, csEnd, own]
  exact finalEq ▸ ending

/-- The selected passive hard error appends its validated quote, typed close
and any queued report; a LISTEN incarnation follows. -/
theorem passive_hard_icmp_host_reads {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (notClosed : closeRequestedIn inc.proto = false)
    (ie : IcmpError Msg) (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (hostTime : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp true))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := passiveHardIcmpEntries t ie reported (passiveHardIcmpAbandon row)
    let cE := extendMany inc (es.map Ev.entry)
    ∃ init,
      cs nm = init ++ [inc] ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l ++ (es.map (tickTag inc.pair)).map (HostEv.conn nm))
        (csEnd cs nm init cE [TcpLayerTopTimersTickReturnListenLog.listenAfter inc]) (tcpCookieTags cookieKey) := by
  intro nm reported es cE
  have ⟨_, _, last, matched⟩ := active
  obtain ⟨init, oldRecords⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨noReopen, listens, _, projListen, awaits, _, _⟩ :=
    matched.syn_recv_listen_carried state opened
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
  have role : (openedPassively (entries inc.log) && !closeRequestedIn inc.proto) = true := by
    obtain ⟨_, _, _, _, _, _, _, _, _, readback⟩ := matched.settings_sync
    rw [opened] at readback
    rw [readback, notClosed]
    rfl
  have tailRead : cE.proto = inc.proto ++ [.closed t (.hardIcmp true)] := by
    show proj (entries cE.log) = _
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry,
      TcpLayerTopDataRfc.proj_append]
    change inc.proto ++ proj (passiveHardIcmpEntries t ie reported (passiveHardIcmpAbandon row)) = _
    cases reported <;> cases passiveHardIcmpAbandon row <;> rfl
  have terminal : nextStart cE.toConn = .listen := by
    unfold nextStart
    rw [show cE.toConn.proto = cE.proto from rfl, tailRead, List.getLast?_concat]
    rfl
  have endHistory : cE.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net, network, ?_, ?_⟩
    · intro event present
      change event ∈ inc.own ++ es.map Ev.entry at present
      rcases List.mem_append.mp present with h | h
      · exact oldEvents event h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (passive_hard_icmp_entries_quiet t ie reported (passiveHardIcmpAbandon row)
          inc.pair e he).2.2.2.2 net
    · rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
        TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry]
      refine (passive_hard_icmp_trace_with_abandoned (tcpLocalConfigOf config.receive_bytes deviceMtu) key net
        t ie matched state sendMax endpoint entryTime hard flight mtu).1.cookie_eq ?_
      show inc.own.any Ev.isRebuilt = (inc.own ++ es.map Ev.entry).any Ev.isRebuilt
      exact (TcpLayerCookie.any_isRebuilt_append (fun _ m => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; rfl)).symm
  have oldReopens : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (init ++ [inc]) := by
    rw [← oldRecords]
    exact hrec.2.2.2.1
  let facts := passive_hard_icmp_entries_quiet t ie reported (passiveHardIcmpAbandon row) inc.pair
  let d := TcpLayerTopTimersTickReturnListenLog.listenAfter inc
  refine ⟨init, oldRecords, ?_⟩
  let E : List (Entry Msg) := match passiveHardIcmpAbandon row with
    | none => .icmp t ie :: if reported then [.wire (.closed t (.hardIcmp true))] else []
    | some _ => openingHardIcmpEntries t ie true reported
  let finalEvent : Entry Msg := match passiveHardIcmpAbandon row with
    | none => if reported then .report t (.icmp ie.ipv6 ie.type ie.code)
      else .wire (.closed t (.hardIcmp true))
    | some n => .report t (.abandoned n)
  have tailEq : E ++ [finalEvent] = es := by
    cases hset : row.settings.reports <;> cases hab : passiveHardIcmpAbandon row <;>
      simp [E, finalEvent, es, reported, hset, hab, passiveHardIcmpEntries, openingHardIcmpEntries]
  have endedEq : endIncWith inc E finalEvent = cE := by unfold endIncWith; rw [tailEq]
  let final := csEnd cs nm init cE [d]
  have recordFinal : final nm = (init ++ [cE]) ++ [d] := by simp [final, csEnd]
  have readEvents := passive_hard_icmp_batch_entry_ok
    (mmsS := (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsSAtOpen)
    (dropSynFin := (tcpLocalConfigOf config.receive_bytes deviceMtu key).dropListenSynFin) final (toHostLog l) nm t
    init [d] inc ie reported (passiveHardIcmpAbandon row) count recordFinal matched.not_ended
    (Or.inr phaseOpen) tcp quote hard notTooBig flight role
  have newValid := TcpLayerTopHandshakeSynRecvToListen.validTraceUntimed_nil _ _ _ _ _
    endpoint.2.2.2.2.1
  have localAddress := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local matched state opened
    net (entries inc.log) (List.Sublist.refl _)
    (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace endpoint)
  have dOk := TcpLayerTopTimersTickReturnListenLog.incOk_listenAfter
    (tcpLocalConfigOf config.receive_bytes deviceMtu) key net matched state opened network rfl
    newValid localAddress
  have dProj : d.proto = [] := by
    change proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
    simpa using projListen
  have hfol : Follows (init.getLast?.map Inc.toConn) (endIncWith inc E finalEvent).toConn d.toConn := by
    rw [endedEq]
    exact follows_passive_hard_icmp _ inc d t ie (by rw [phaseOpen]; decide)
      (Or.inl ⟨rfl, rfl⟩) reported (passiveHardIcmpAbandon row)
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
    (fun e he => (facts e (allMem e he)).2.2.2.1)
    rfl rfl (by rw [dProj]; rfl) hfol (fun _ => rfl)
    (by simpa only [tailEq, endedEq] using readEvents)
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
    rows.handOffs_complete
    (by
      intro u member
      rw [tailEq] at member
      cases setting : row.settings.reports <;> cases abandonment : passiveHardIcmpAbandon row <;>
        simp [es, reported, setting, abandonment, passiveHardIcmpEntries, openingHardIcmpEntries] at member)
    (endedEq.symm ▸ endHistory) dOk
    (endedEq.symm ▸ newReopens)
  simpa only [tailEq, endedEq] using restart

/-- A hard error terminates the opening record and preserves its timed ACK
history and any passive listener prefix. -/
theorem opening_hard_icmp_closed_record {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (passive : Bool)
    (listenProto : passive = true → proj (entries (listenCarried inc.agreed inc.log)) = [])
    (ie : IcmpError Msg) (hard : ie.hard = true) (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := openingHardIcmpEntries t ie passive reported
    let logs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
    let cE := extendMany inc (es.map Ev.entry)
    (∀ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ logs)) cs' (tcpCookieTags cookieKey) →
      nm ∈ names (toHostLog (l ++ logs)) → cE ∈ cs' nm →
      Uniq.AllReopenClean (cs' nm) → Uniq.AllListenStartClean (cs' nm) →
      (∀ e ∈ toHostLog (l ++ logs), ∀ te, e.time = some te →
        te ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ logs)) →
      TcpLayerTopTimersTickLogParts.ClosedIncOk config key cookieKey deviceMtu (l ++ logs) nm cE) ∧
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
  have tailTrace := opening_hard_icmp_trace (tcpLocalConfigOf config.receive_bytes deviceMtu) key net t ie passive
    matched opening endpoint entryTime hard flight mtu
  have closedPending : NoPendingEndpointObligations tcpEndpointConfig cE.agreed
      (entries cE.log) cE.start.isReopened (cE.own.any Ev.isRebuilt) := by
    rw [ent]
    change NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ es) inc.start.isReopened (cE.own.any Ev.isRebuilt)
    rw [show cE.own.any Ev.isRebuilt = inc.own.any Ev.isRebuilt by
      simp [cE, extendMany, List.any_append, Ev.isRebuilt]]
    obtain ⟨_, noPending, _, _, _⟩ := tailTrace
    cases setting : row.settings.reports <;>
      simpa [es, reported, setting, openingHardIcmpEntries] using noPending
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
    refine ⟨terminal, ⟨net, network, ?_, ?_, fun _ => terminal, closedPending,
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
      obtain ⟨_, _, _, trace⟩ := (post.1 nm named).incOk cE present
      exact ⟨ack, TcpLayerTopHandshakeArriveIcmp.finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls
        trace.2.2.2.2.1 terminal ack⟩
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
theorem passive_hard_icmp_closed_record {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (ie : IcmpError Msg) (hard : ie.hard = true) (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp true))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := passiveHardIcmpEntries t ie reported (passiveHardIcmpAbandon row)
    let logs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
    let cE := extendMany inc (es.map Ev.entry)
    (∀ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ logs)) cs' (tcpCookieTags cookieKey) →
      nm ∈ names (toHostLog (l ++ logs)) → cE ∈ cs' nm →
      Uniq.AllReopenClean (cs' nm) → Uniq.AllListenStartClean (cs' nm) →
      (∀ e ∈ toHostLog (l ++ logs), ∀ te, e.time = some te →
        te ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ logs)) →
      TcpLayerTopTimersTickLogParts.ClosedIncOk config key cookieKey deviceMtu (l ++ logs) nm cE) ∧
      TcpLayerTopTimersTickFrameRe.IncFacts cE := by
  intro nm reported es logs cE
  have matched := active.2.2.2
  have oldMember : inc ∈ cs nm := List.mem_of_getLast? active.2.2.1
  obtain ⟨net, network, _, endpoint⟩ := (reads.1 nm matched.in_names).2.2.2.2.2.2.2.2 inc oldMember
  have phaseOpen : phase inc.agreed inc.proto ≠ .start := by
    rw [matched.phase_eq]; simp [rowPhase, state]
  have ent : entries cE.log = entries inc.log ++ es := by
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry]
  have proto : cE.proto = inc.proto ++ [.closed t (.hardIcmp true)] := by
    show proj (entries cE.log) = _
    rw [ent, TcpLayerTopDataRfc.proj_append]
    change inc.proto ++ proj (passiveHardIcmpEntries t ie reported (passiveHardIcmpAbandon row)) = _
    cases reported <;> cases passiveHardIcmpAbandon row <;> rfl
  have terminal : ended cE.proto = true := by
    rw [proto]; exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  obtain ⟨_, noPend, _, _, _⟩ := passive_hard_icmp_trace_with_abandoned
    (tcpLocalConfigOf config.receive_bytes deviceMtu) key net t ie matched state sendMax endpoint
    entryTime hard flight mtu
  have closedPending : NoPendingEndpointObligations tcpEndpointConfig cE.agreed
      (entries cE.log) cE.start.isReopened (cE.own.any Ev.isRebuilt) := by
    rw [ent]; exact (by exact_flag noPend)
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
    refine ⟨terminal, ⟨net, network, ?_, ?_, fun _ => terminal, closedPending,
      fun _ => Or.inr terminal, fun _ => terminal, ?_, ?_⟩, ?_⟩
    · rw [proto]; exact TcpLayerTopHandshakeReclaim.owedReplies_snoc_closed _ _ _ _
    · rw [proto]; exact TcpLayerTopHandshakeReclaim.pendingAbort_snoc_closed _ _ _ _
    · exact fun _ _ _ _ _ => Or.inr (Or.inr terminal)
    · exact fun _ _ _ _ _ _ _ => Or.inr terminal
    · intro recoverable
      have ack := Uniq.ackDeadlinesOkCalls_of_recoverable post postTime recoverable named clean'
        listenClean present closedConsistent
      obtain ⟨_, _, _, trace⟩ := (post.1 nm named).incOk cE present
      exact ⟨ack, TcpLayerTopHandshakeArriveIcmp.finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls
        trace.2.2.2.2.1 terminal ack⟩
  · refine ⟨fun y m h => clean inc oldMember y m h, fun _ => ?_, fun h => closedConsistent h⟩
    have previous := (matched.syn_recv_listen_carried state opened).2.2.2.1
    have preserved : listenCarried cE.agreed cE.log = listenCarried inc.agreed inc.log := by
      rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _]
      apply TcpLayerTopTimersTickReturnListenLog.listenCarried_append_entries _ _ _ phaseOpen
      · intro e he _ _ impossible
        unfold es passiveHardIcmpEntries at he
        rcases List.mem_append.mp he with h1 | h2
        · cases hrep : reported <;> simp [openingHardIcmpEntries, hrep] at h1 <;>
            rcases h1 with rfl | rfl | rfl <;> cases impossible
        · cases hab : passiveHardIcmpAbandon row <;> simp [hab] at h2
          subst h2; cases impossible
      · intro e he
        exact (passive_hard_icmp_entries_quiet t ie reported (passiveHardIcmpAbandon row)
          inc.pair e he).2.2.2.1
    rw [← preserved] at previous
    unfold listenCarried at previous
    dsimp only at previous
    rw [TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append] at previous
    exact (List.append_eq_nil_iff.mp previous).1

/-- A selected passive hard error preserves the outer relation after the
native slot is written back in LISTEN. The actual lower event is retained. -/
theorem passive_hard_icmp_rel_of_settled_slot {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl} {slot : Usize} {row after : conn.Conn B E} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (timers : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive)
    (noFin : row.incarnation.send.fin = .None)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' slot after)
    (reportFlag : s.reports_owed = true → s'.reports_owed = true)
    (adviceFlag : s.advice_owed = true → s'.advice_owed = true)
    (generation : after.generation = row.generation) (ends : after.ends = row.ends)
    (bound : after.bound = row.bound) (reset : after.reset = row.reset)
    (deferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (listening : after.state = .Listen)
    (pending : after.reports.pending = true ↔ rowPendingReports after ≠ [])
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg)
    (ipv6 : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val)
    (reports : after.reports = TcpLayerPassiveBackToListen.abandonedReports
      (TcpEffect.icmpDisposition row msg v6 .Hard).2.reports (UScalar.cast .U64 row.send_buffer.len))
    (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (lower : tookBelow tcpReading h [.below b] = [.icmp ie])
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ s.clock.val)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp s.clock.val ie, .wire (.closed s.clock.val (.hardIcmp true))]))
    (selectedSlot :
      let d := TcpLayerTopTimersTickReturnListenLog.listenAfter inc
      let reported := match row.settings.reports with | .On => true | .Off => false
      let logs := (passiveHardIcmpEntries s.clock.val ie reported (passiveHardIcmpAbandon row)).map
        (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
      ∀ cs', (after.state = .Listen → (cs' (slotRecordId slot row)).getLast? = some d) →
        TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs' (l ++ logs)
          s'.clock s'.reports_owed s'.advice_owed slot after) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (passiveHardIcmpEntries s.clock.val ie reported (passiveHardIcmpAbandon row)).map
      (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ logs) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val logs ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l logs s.clock.val s.clock.val ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ logs) := by
  intro reported logs
  let nm := slotRecordId slot row
  let d := TcpLayerTopTimersTickReturnListenLog.listenAfter inc
  let es := passiveHardIcmpEntries s.clock.val ie reported (passiveHardIcmpAbandon row)
  let cE := extendMany inc (es.map Ev.entry)
  have matched := active.2.2.2
  have notClosed : closeRequestedIn inc.proto = false := by
    rw [TcpLayerTopInv.closeRequestedIn_of_row matched (by rw [state]; trivial)
      (rel.no_wire_close_entries reads matched (List.mem_of_getLast? active.2.2.1))]
    unfold TcpLayerReturnsToListen.noFin
    rw [noFin]
    rfl
  obtain ⟨init, prior, finalReads⟩ := passive_hard_icmp_host_reads
    reads rows active state opened sendMax notClosed ie tcp quote hard notTooBig flight
    rel.clock_inv.host_time_le entryTime mtu
  let final := csEnd cs nm init cE [d]
  obtain ⟨host, _, noWire, noOpen, tagTime, _, atTime, owed⟩ :=
    passive_hard_icmp_call_frame nm s.clock.val inc.pair ie reported (passiveHardIcmpAbandon row)
  have noWire_nrc := passive_hard_icmp_no_rtt_cleared nm s.clock.val inc.pair ie reported
    (passiveHardIcmpAbandon row)
  have postReads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ logs)) final (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, host]
    exact finalReads
  have postNamed : nm ∈ names (toHostLog (l ++ logs)) := by
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ matched.in_names
  have latest := TcpLayerTopTimersTickShared.latest_append_const
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) rel.clock_inv.clock_eq.symm atTime
  have postTime : ∀ e ∈ toHostLog (l ++ logs), ∀ te, e.time = some te →
      te ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ logs) := by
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
    reads rows active state opened sendMax ie hard flight entryTime mtu
  have newFacts := TcpLayerTopTimersTickReturnListenLog.incFacts_listenAfter matched state opened
  have finalRecord : final nm = init ++ cE :: [d] := by simp [final, csEnd]
  have handles : ∀ c ∈ final nm, c ∈ init ∨ c = cE ∨ c = d := by
    intro c hc
    rw [finalRecord, List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl rfl)
    · rw [List.mem_singleton] at hc
      exact Or.inr (Or.inr hc)
  have pend : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ next, pendingReports (l ++ logs) = some next ∧ next.Nodup ∧
        ∀ n r, (n, r) ∈ next ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨
          (n = nm ∧ r ∈ rowPendingReports after) := by
    intro prs old nodup belongs
    obtain ⟨prs0, old0, nodup0, _, match0⟩ := rel.host_queue.pending_reports_match
    obtain rfl : prs = prs0 := Option.some.inj (old.symm.trans old0)
    exact passive_hard_icmp_pending_reports nm s.clock.val inc.pair row after msg v6 ie
      ipv6 kind code reports prs old nodup
      (TcpLayerTopCloseReports.noDupSlot_of_pending_match nodup0 match0) belongs
  have noUnmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ logs) (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1
    intro e he te feedback equal
    subst e
    have shape : CallsEv.unmatchedIcmp te feedback ∈
        (passiveHardIcmpEntries s.clock.val ie reported (passiveHardIcmpAbandon row)).map
          (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair) := he
    cases setting : row.settings.reports <;> cases hab : passiveHardIcmpAbandon row <;>
      simp [reported, setting, hab, passiveHardIcmpEntries, openingHardIcmpEntries,
        TcpLayerTopTimersTickCloseLog.closeEv] at shape
  have stateFinal : after.state = .Listen ∨ after.state = .TimeWait ∨ after.state = .Closed :=
    Or.inl listening
  have lastListen : after.state = .Listen → (final nm).getLast? = some d := by
    intro _
    rw [finalRecord]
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
  have finalLive : after.state ≠ .Closed → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ logs) nm after d := by
    intro _
    have listenFacts := slotInv.slot_wf.listener
    obtain ⟨_, lastInc, last, readback, _⟩ := listenFacts listening
    have id : slotRecordId slot after = nm := by unfold slotRecordId; rw [generation]; rfl
    rw [id, lastListen listening] at last
    cases last
    rw [id] at readback
    exact readback
  have notClosed {α : Prop} : after.state = .Closed → α := fun closed => by
    rw [listening] at closed; cases closed
  have casesFinal : ∀ c ∈ final nm, c ∈ (cs nm).dropLast ∨ c = cE ∨ c = d := by
    intro c hc
    rcases handles c hc with hi | rfl | rfl
    · left
      rwa [prior, List.dropLast_concat]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have history : TcpLayerTopTimersTickFrameRe.ReincarnationHistory
      (toHostLog l) (toHostLog logs) cs final nm := by
    apply TcpLayerTopTimersTickFrameRe.ReincarnationHistory.of_extension
      reads matched.in_names prior
      (after := show final nm = (init ++ [cE]) ++ [d] by
        simp [final, csEnd])
      (other := fun n hn => by
        change n ≠ nm at hn
        simp [final, csEnd, hn])
    · cases setting : row.settings.reports <;> cases hab : passiveHardIcmpAbandon row <;>
        simp [es, reported, setting, hab, passiveHardIcmpEntries, openingHardIcmpEntries]
    · exact recordClosed.1
    · intro n x u member bad
      rw [host] at member
      obtain ⟨tag, present, eq⟩ := List.mem_map.mp member
      obtain rfl := (HostEv.conn.inj eq).2
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp present
      have eq := Ev.entry.inj bad
      subst e
      cases setting : row.settings.reports <;> cases hab : passiveHardIcmpAbandon row <;>
        simp [reported, setting, hab, passiveHardIcmpEntries, openingHardIcmpEntries] at he
  have rel' := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_input_records
    (ie := cE) (cn := d) (hdtw := fun _ _ h => (h deferred).elim) rel reads rows timers due active.1 update reportFlag adviceFlag
    generation ends bound reset (by rw [state]; trivial) stateFinal
    (fun _ h => (h deferred).elim) host noWire noWire_nrc noOpen tagTime atTime owed pend pending
    history
    ⟨postReads, fun n hn => by
      change n ≠ nm at hn
      simp [final, csEnd, hn], casesFinal, closeFacts, newFacts,
      slotInv, recordClosed, finalLive, notClosed⟩
    (fun n c old named present clean listen consistent time =>
      closed_record_of_post_icmp_readback old postReads named present clean listen consistent time)
    noUnmatched (pathLimitOk_append rel.kept.allowed.2.2.2.2.2.2
      (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _))
    (passive_hard_icmp_kept rel.kept nm s.clock.val inc.pair ie reported
      (passiveHardIcmpAbandon row) lower)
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
    change inc.proto ++ proj (passiveHardIcmpEntries s.clock.val ie reported (passiveHardIcmpAbandon row)) = _
    cases reported <;> cases passiveHardIcmpAbandon row <;> rfl
  obtain ⟨_, _, _, listenProto, _, _, _⟩ := matched.syn_recv_listen_carried state opened
  have emptyProto : d.proto = [] := by
    show proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
    rw [List.append_nil]
    exact listenProto
  refine ⟨postRel, TcpLayerTopTimersTickShared.at_of_time_list _ atTime, ?_,
    ⟨final, readback, postRows, postNotBefore, postDue, fun hold =>
      TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hold update active.1 otherRecords
        (fun _ => TcpLayerTopRowsInvPlus.LastRecords.of_not_four (by
          rw [listening]; exact id))⟩⟩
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
    (pathLimitOk_append (TcpLayerTopRecoverable.pathLimitOk_of_recoverable recoverable)
      (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _))
  · rw [← postRel.clock_inv.clock_eq, update.clock]
  · intro j actual current present
    rcases (TcpLayerTopTimersTickFrame.slot_cases update active.1 j actual).mp present.1 with
      ⟨rfl, rfl⟩ | ⟨other, _⟩
    · right
      have empty := (present.2.2.2.listen_sync listening).2.2.1
      rw [empty]
      exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
    · left
      have different : slotRecordId j actual ≠ nm :=
        fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
      exact ⟨otherRecords _ different, namesBefore _ present.2.2.2.in_names⟩
  · intro n named current member notOwned
    have ended := (postRows.closed_inc_ended n named current member notOwned).1
    have oldNotOwned : ¬ ActiveRowOwns deviceMtu mem laws s l n current := by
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

/-- Read the restored listener against the actual hard-error log suffix. -/
theorem passive_hard_icmp_listen_readback {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg)
    (rs : conn.ReopenState) (mask : U8) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (passiveHardIcmpEntries s.clock.val ie reported (passiveHardIcmpAbandon row)).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
    let noted := (TcpEffect.icmpDisposition row msg v6 .Hard).2
    let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow noted rs with
      reports := TcpLayerPassiveBackToListen.abandonedReports noted.reports
        (UScalar.cast .U64 noted.send_buffer.len),
      incarnation.cold_mask := mask }
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ logs) nm listener
      (TcpLayerTopTimersTickReturnListenLog.listenAfter inc) := by
  intro nm reported logs noted listener
  have matched := active.2.2.2
  obtain ⟨_, _, _, _, oldAwait, _, _⟩ := matched.syn_recv_listen_carried state opened
  obtain ⟨host, _, _, noOpen, _, _, _, _⟩ :=
    passive_hard_icmp_call_frame nm s.clock.val inc.pair ie reported (passiveHardIcmpAbandon row)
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
  have localAddress := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local matched state opened
    net (entries inc.log) (List.Sublist.refl _)
    (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace endpoint)
  exact (passive_hard_icmp_listener_matches (tcpLocalConfigOf config.receive_bytes deviceMtu) key net
    matched (rows.slot_wf slot row active.1) state opened msg v6 rs mask named awaits rfl
    valid localAddress).1

end PassiveHardError
end TcpLayerTopHandshakeArriveIcmpEnd
