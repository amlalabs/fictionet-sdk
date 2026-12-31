import RfcFormTcpCalls.LastRules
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

/-! # The host log's records after a hard ICMP error on an opening row -/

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
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp false))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := openingHardIcmpEntries t ie false reported
    let cE := extendMany inc (es.map Ev.entry)
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
  have endTrace : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log ++ es) inc.start.isReopened
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) (inc.own.any Ev.isRebuilt) := by
    obtain ⟨after, _, _, _, _⟩ :=
      opening_hard_icmp_trace (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net t ie false
        matched opening endpoint entryTime hard flight mtu
    cases setting : row.settings.reports <;>
      simpa [es, reported, setting, openingHardIcmpEntries] using after
  have projected : cE.proto = proj (entries inc.log ++ es) := by
    show proj (entries cE.log) = _
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry]
  have endHistory : cE.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key 0 tcpEndpointConfig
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
  have endedHistory : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key 0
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
  have newReopens : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key 0 (init ++ [cE]) := by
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
    (mmsS := (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen)
    (dropSynFin := (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.dropListenSynFin) final (toHostLog l) nm t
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
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp true))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := passiveHardIcmpEntries t ie reported (passiveHardIcmpAbandon row)
    let cE := extendMany inc (es.map Ev.entry)
    ∃ init,
      cs nm = init ++ [inc] ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
  have endHistory : cE.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key 0 tcpEndpointConfig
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
      refine (passive_hard_icmp_trace_with_abandoned (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net
        t ie matched state sendMax endpoint entryTime hard flight mtu).1.cookie_eq ?_
      show inc.own.any Ev.isRebuilt = (inc.own ++ es.map Ev.entry).any Ev.isRebuilt
      exact (TcpLayerCookie.any_isRebuilt_append (fun _ m => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; rfl)).symm
  have oldReopens : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key 0 (init ++ [inc]) := by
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
    (mmsS := (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen)
    (dropSynFin := (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.dropListenSynFin) final (toHostLog l) nm t
    init [d] inc ie reported (passiveHardIcmpAbandon row) count recordFinal matched.not_ended
    (Or.inr phaseOpen) tcp quote hard notTooBig flight role
  have newValid := TcpLayerTopHandshakeSynRecvToListen.validTraceUntimed_nil _ _ _ _ _
    endpoint.2.2.2.2.1
  have localAddress := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local matched state opened
    net (entries inc.log) (List.Sublist.refl _)
    (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace endpoint)
  have dOk := TcpLayerTopTimersTickReturnListenLog.incOk_listenAfter
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net matched state opened network rfl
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

end PassiveHardError
end TcpLayerTopHandshakeArriveIcmpEnd
