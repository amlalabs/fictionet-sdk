import TcpLayer.Top.Join.WaitersHeld
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.HardReads.PassiveHardIcmpHostReads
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

/-- A hard error terminates the opening record and preserves its timed ACK
history and any passive listener prefix. -/
theorem opening_hard_icmp_closed_record {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (passive : Bool)
    (listenProto : passive = true → proj (entries (listenCarried inc.agreed inc.log)) = [])
    (ie : IcmpError Msg) (hard : ie.hard = true) (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := openingHardIcmpEntries t ie passive reported
    let logs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
    let cE := extendMany inc (es.map Ev.entry)
    (∀ cs',
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ logs)) cs' (tcpCookieTags cookieKey) →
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
  have tailTrace := opening_hard_icmp_trace (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net t ie passive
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
    rw [proto, TcpLayerTopHandshakeReclaim.ourSyns_snoc_closed]
    exact consistent h
  refine ⟨?_, ?_⟩
  · intro cs' post named present clean' listenClean postTime
    refine TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended terminal network ?_ ?_ closedPending ?_
    · rw [proto]
      exact TcpLayerTopHandshakeReclaim.owedReplies_snoc_closed _ _ _ _
    · rw [proto]
      exact TcpLayerTopHandshakeReclaim.pendingAbort_snoc_closed _ _ _ _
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
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (ie : IcmpError Msg) (hard : ie.hard = true) (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ t)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp true))])) :
    let nm := slotRecordId slot row
    let reported := match row.settings.reports with | .On => true | .Off => false
    let es := passiveHardIcmpEntries t ie reported (passiveHardIcmpAbandon row)
    let logs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
    let cE := extendMany inc (es.map Ev.entry)
    (∀ cs',
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ logs)) cs' (tcpCookieTags cookieKey) →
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
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net t ie matched state sendMax endpoint
    entryTime hard flight mtu
  have closedPending : NoPendingEndpointObligations tcpEndpointConfig cE.agreed
      (entries cE.log) cE.start.isReopened (cE.own.any Ev.isRebuilt) := by
    rw [ent]; exact (by exact_flag noPend)
  have clean : Uniq.AllReopenClean (cs nm) := rows.reopen_no_syn_data nm matched.in_names
  have consistent : Uniq.SynsWsConsistent inc.proto := rows.all_syns_ws nm matched.in_names inc oldMember
  have closedConsistent : Uniq.SynsWsConsistent cE.proto := by
    intro h
    rw [proto, TcpLayerTopTimersTickCloseInc.crossingSyns_snoc_closed] at h
    rw [proto, TcpLayerTopHandshakeReclaim.ourSyns_snoc_closed]
    exact consistent h
  refine ⟨?_, ?_⟩
  · intro cs' post named present clean' listenClean postTime
    refine TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended terminal network ?_ ?_ closedPending ?_
    · rw [proto]; exact TcpLayerTopHandshakeReclaim.owedReplies_snoc_closed _ _ _ _
    · rw [proto]; exact TcpLayerTopHandshakeReclaim.pendingAbort_snoc_closed _ _ _ _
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
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl} {slot : Usize} {row after : conn.Conn B E} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp s.clock.val ie, .wire (.closed s.clock.val (.hardIcmp true))]))
    (selectedSlot :
      let d := TcpLayerTopTimersTickReturnListenLog.listenAfter inc
      let reported := match row.settings.reports with | .On => true | .Off => false
      let logs := (passiveHardIcmpEntries s.clock.val ie reported (passiveHardIcmpAbandon row)).map
        (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
      ∀ cs', (after.state = .Listen → (cs' (slotRecordId slot row)).getLast? = some d) →
        TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId slot row)) key cookieKey deviceMtu cs' (l ++ logs)
          s'.clock s'.reports_owed s'.advice_owed slot after) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (passiveHardIcmpEntries s.clock.val ie reported (passiveHardIcmpAbandon row)).map
      (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ logs) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val logs ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l logs s.clock.val s.clock.val ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ logs) ∧
      TcpLayerTopJoin.ClearsWaits mem s s' logs := by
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
  obtain ⟨host, _, noWire, noOpen, tagTime, silent, atTime, owed⟩ :=
    passive_hard_icmp_call_frame nm s.clock.val inc.pair ie reported (passiveHardIcmpAbandon row)
  have postReads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
  have noUnmatched : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
  obtain ⟨_, _, _, listenProto, _, _, _⟩ := matched.syn_recv_listen_carried state opened
  have emptyProto : d.proto = [] := by
    show proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
    rw [List.append_nil]
    exact listenProto
  have sized : ∀ e ∈ logs, e.sizeQuiet = true := fun e member => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _
  have rel' := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_input_records
    (none_ := quiet_keeps_none sized)
    (unanswered := by generalize reported = told, passiveHardIcmpAbandon row = left; cases told <;> cases left <;> rfl)
    (ie := cE) (cn := d)
    (hplaces := (slotInv.slot_wf.stored.held (LetGo.not_of_state listening)).trans
      ((rows.slot_wf slot row active.1).stored.held (LetGo.not_of_state state)).symm)
    (timer := .none (passiveHardIcmpEntries_noTimer _ _ _ _ _))
    (paws := have used := rows.paws_used.of_last matched.in_names prior; ⟨used, used⟩)
    (sends := ⟨TcpLayerTopTimersTickReads.sendsCover_extendMany
      (rows.sends_covered.of_last matched.in_names prior)
      (passiveHardIcmpEntries_quiet s.clock.val ie reported (passiveHardIcmpAbandon row)),
      by rw [emptyProto]; exact TcpProtoSpec.HostCalls.SendsCover.nil⟩)
    (firsts := ⟨TcpLayerTopTimersTickReads.takesFirst_extendMany
      (rows.first_values.of_last matched.in_names prior)
      (passiveHardIcmpEntries_sends s.clock.val ie reported (passiveHardIcmpAbandon row)),
      by rw [emptyProto]; exact .nil⟩)
    (hdtw := fun _ _ h => (h deferred).elim) rel reads rows timers due active.1 update reportFlag adviceFlag
    generation ends bound reset (by rw [state]; trivial) stateFinal
    (fun _ h => (h deferred).elim) host noWire noOpen tagTime atTime owed pend pending
    history
    ⟨postReads, fun n hn => by
      change n ≠ nm at hn
      simp [final, csEnd, hn], casesFinal, closeFacts, newFacts,
      slotInv, recordClosed, finalLive, notClosed⟩
    (fun n c old named present clean listen consistent time =>
      closed_record_of_post_icmp_readback old postReads named present clean listen consistent time)
    noUnmatched (lastRulesOk_append rel.kept.allowed.2.2.2.2.2.2 sized
      (fun x hx => CallsEv.callQuiet_of_above_nil (silent x hx).1))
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
  have cleared : TcpLayerTopJoin.ClearsWaits mem s s' logs := by
    obtain ⟨count, counted, inside, read⟩ := active.1
    refine .of_slot ⟨count, counted, inside, read⟩
      ⟨count, update.count.trans counted, inside, update.at_row⟩ update.other ?_
    intro id _ _
    rw [id]
    let ended : Entry Msg := .wire (.closed s.clock.val (.hardIcmp true))
    have member : ended ∈ es := by
      change ended ∈ openingHardIcmpEntries s.clock.val ie true reported ++ _
      refine List.mem_append_left _ ?_
      cases reported <;> simp [ended, openingHardIcmpEntries]
    exact ⟨TcpLayerTopTimersTickReads.tickTag inc.pair ended,
      List.mem_map.mpr ⟨ended, member, rfl⟩, .refused _⟩
  refine ⟨postRel, TcpLayerTopTimersTickShared.at_of_time_list _ atTime, ?_,
    ⟨final, readback, postRows, postNotBefore, postDue, fun hold =>
      TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hold update active.1 otherRecords
        (fun _ => TcpLayerTopRowsInvPlus.LastRecords.of_not_four (by
          rw [listening]; exact id))⟩, cleared⟩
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
    (lastRulesOk_append (TcpLayerTopRecoverable.lastRulesOk_of_recoverable recoverable)
      (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _)
      (fun x hx => CallsEv.callQuiet_of_above_nil (silent x hx).1))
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
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
  exact (passive_hard_icmp_listener_matches (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net
    matched (rows.slot_wf slot row active.1) state opened msg v6 rs mask named awaits rfl
    valid localAddress).1

end PassiveHardError
end TcpLayerTopHandshakeArriveIcmpEnd
