import RfcFormTcpCalls.LastRules
import FictionetLayerTcp
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Close.NoWireCloseEntries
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
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Data.General.Proc.Host.ActiveRowIncOld
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.HardReads.PassiveHardIcmpListenReadback
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.HardReads.PassiveHardIcmpListenSlotInv
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Opening
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Frame.Re.RelOfSlotReincarnateWithRecords
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeArriveIcmpEnd: the active opening: the closed slot and the native step -/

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

/-- The row written by an active hard close is a well-formed closed slot. -/
theorem active_hard_icmp_slot_inv {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row after : conn.Conn B E}
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
    (tuple : HasFourTuple row.state) (reset : row.reset = .None)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (rs : conn.ReopenState) (mask : U8)
    (shape : after = { synSentAbortedRow (TcpEffect.icmpDisposition row msg v6 .Hard).2 rs with
        incarnation.cold_mask := mask })
    (report : ro' = false → after.reports.pending = false)
    (advice : ao' = false → after.retrans.negative_advice_owed = false)
    (sound : ColdMaskSound after) (deferred : (mask.val &&& conn.COLD_DEFERRED.val) = 0) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs' l' clk ro' ao' slot after := by
  have recv := old.slot_wf.recv_ring
  have send := old.slot_wf.send_ring
  have sack := old.slot_wf.sack_board
  apply TcpLayerTopTimersTickCloseSlot.slotInv_closed
    (hka_intvl := by rw [shape]; rfl) (hka_probes := by rw [shape]; rfl)
    (hflight := by rw [shape]; rfl) (hfin_none := by rw [shape]; rfl)
    (hiss_kept := by rw [shape]; rfl)
    (hinitial := by rw [shape]; exact old.slot_wf.initial_none)
    (hhandoff := by rw [shape]; rfl) (hempty := by rw [shape]; rfl) (recv_size := by rw [shape]; rfl)
    (send_size := by rw [shape]; rfl) (orphaned := by rw [shape]; exact id) old tuple
    (by rw [shape]; rfl) (by rw [shape]; exact old.row_now_le) report advice sound
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; exact recv)
    (by rw [shape]; exact send.cleared)
    (by rw [shape]; exact sack)
    (by rw [shape]; exact TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _)
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; change false = (match row.reset with
      | .None => false | .Owed .. => true); rw [reset])
    (by rw [shape]; rfl) (by rw [shape]; exact deferred) (by rw [shape]; rfl)
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)

/-- An active hard opening error ends the selected connection record while
keeping its earlier incarnations and any report emitted by the close. -/
theorem active_hard_icmp_rel_of_closed_slot {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl} {slot : Usize} {row after : conn.Conn B E} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (timers : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (back : TcpLayerReturnsToListen.returnsToListen row = false)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' slot after)
    (reportFlag : s.reports_owed = true → s'.reports_owed = true)
    (adviceFlag : s.advice_owed = true → s'.advice_owed = true)
    (generation : after.generation = row.generation) (ends : after.ends = row.ends)
    (bound : after.bound = row.bound) (reset : after.reset = row.reset)
    (places : TcpLayerTopStart.placesOf laws after = TcpLayerTopStart.placesOf laws row)
    (closed : after.state = .Closed)
    (kept : after.recv_buffer = row.recv_buffer ∧
      after.incarnation.recv.fin = row.incarnation.recv.fin ∧ after.orphaned = row.orphaned ∧
      after.incarnation.ended = some .ConnectionRefused)
    (pending : after.reports.pending = true ↔ rowPendingReports after ≠ [])
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg)
    (ipv6 : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val)
    (reports : after.reports = (TcpEffect.icmpDisposition row msg v6 .Hard).2.reports)
    (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (lower : tookBelow tcpReading h [.below b] = [.icmp ie])
    (entryTime : ∀ e ∈ entries inc.log, e.time ≤ s.clock.val)
    (mtu : IcmpPathMtuOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp s.clock.val ie, .wire (.closed s.clock.val (.hardIcmp false))]))
    (selectedSlot :
      let reported := match row.settings.reports with | .On => true | .Off => false
      let logs := (openingHardIcmpEntries s.clock.val ie false reported).map
        (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
      ∀ cs', TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId slot row)) key cookieKey deviceMtu cs' (l ++ logs)
        s'.clock s'.reports_owed s'.advice_owed slot after) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (openingHardIcmpEntries s.clock.val ie false reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ logs) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val logs ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l logs s.clock.val s.clock.val ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ logs) := by
  intro reported logs
  let nm := slotRecordId slot row
  let es := openingHardIcmpEntries s.clock.val ie false reported
  let cE := extendMany inc (es.map Ev.entry)
  have matched := active.2.2.2
  obtain ⟨init, oldRecord⟩ := List.getLast?_eq_some_iff.mp active.2.2.1
  have live : HasFourTuple row.state := by
    rcases opening with ⟨state, _⟩ | state <;> rw [state] <;> trivial
  have role : (openedPassively (entries inc.log) && !closeRequestedIn inc.proto) = false := by
    rw [TcpLayerTopInv.hard_icmp_role_of_row matched live
      (rel.no_wire_close_entries reads matched (List.mem_of_getLast? active.2.2.1))]
    exact back
  have finalReads := opening_hard_icmp_host_reads_last reads rows.handOffs_complete active opening role init oldRecord
    ie tcp quote hard notTooBig flight rel.clock_inv.host_time_le entryTime mtu
  let final := csEnd cs nm init cE []
  obtain ⟨host, _, noWire, noOpen, tagTime, silent, atTime, owed⟩ :=
    opening_hard_icmp_call_frame nm s.clock.val inc.pair ie false reported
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
    intro e present te time
    rw [latest]
    rw [toHostLog_append, host, List.mem_append] at present
    rcases present with old | new
    · exact rel.clock_inv.host_time_le _ old _ time
    · obtain ⟨tag, member, rfl⟩ := List.mem_map.mp new
      change tag.ev.time = some te at time
      rw [tagTime tag member] at time
      exact Nat.le_of_eq (Option.some.inj time).symm
  obtain ⟨closeRecord, closeFacts⟩ := opening_hard_icmp_closed_record
    reads rows active opening false (fun h => by cases h) ie hard flight entryTime mtu
  have finalRecord : final nm = init ++ [cE] := by simp [final, csEnd]
  have underlying : ∀ c ∈ final nm, c ∈ (cs nm).dropLast ∨ c = cE := by
    intro c member
    rw [finalRecord, List.mem_append, List.mem_singleton] at member
    rw [oldRecord, List.dropLast_concat]
    exact member
  have closedPresent : cE ∈ final nm := by simp [finalRecord]
  have recordClosed := closeRecord final postReads postNamed closedPresent
    (by
      intro c member
      rcases underlying c member with prior | rfl
      · exact rows.reopen_no_syn_data nm matched.in_names c (List.dropLast_subset _ prior)
      · exact closeFacts.1)
    (by
      intro c member
      rcases underlying c member with prior | rfl
      · exact rows.listen_start_clean nm matched.in_names c (List.dropLast_subset _ prior)
      · exact closeFacts.2.1)
    postTime
  have pend := opening_hard_icmp_pending_reports (l := l) nm s.clock.val inc.pair row after
    msg v6 ie false ipv6 kind code reports
  have noUnmatchedEvent : ∀ e ∈ logs, ∀ te error, e ≠ CallsEv.unmatchedIcmp te error := by
    intro e member te error equal
    subst e
    have shape : CallsEv.unmatchedIcmp te error ∈ es.map
        (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair) := member
    cases setting : row.settings.reports <;>
      simp [es, reported, setting, openingHardIcmpEntries, TcpLayerTopTimersTickCloseLog.closeEv] at shape
  have noUnmatched := unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 noUnmatchedEvent
  have tuple : HasFourTuple row.state := by
    rcases opening with ⟨state, _⟩ | state <;> rw [state] <;> trivial
  have history : TcpLayerTopTimersTickFrameRe.ReincarnationHistory
      (toHostLog l) (toHostLog logs) cs final nm := by
    apply TcpLayerTopTimersTickFrameRe.ReincarnationHistory.of_extension
      reads matched.in_names oldRecord
      (after := show final nm = (init ++ [cE]) ++ [] by
        simp [final, csEnd])
      (other := fun n hn => by
        change n ≠ nm at hn
        simp [final, csEnd, hn])
    · cases setting : row.settings.reports <;>
        simp [es, reported, setting, openingHardIcmpEntries]
    · exact recordClosed.1
    · intro n x u member bad
      rw [host] at member
      obtain ⟨tag, present, eq⟩ := List.mem_map.mp member
      obtain rfl := (HostEv.conn.inj eq).2
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp present
      have eq := Ev.entry.inj bad
      subst e
      cases setting : row.settings.reports <;>
        simp [reported, setting, openingHardIcmpEntries] at he
  have covers := TcpLayerTopTimersTickReads.sendsCover_extendMany
    (rows.sends_covered.of_last matched.in_names oldRecord)
    (openingHardIcmpEntries_quiet s.clock.val ie false reported)
  have firsts := TcpLayerTopTimersTickReads.takesFirst_extendMany
    (rows.first_values.of_last matched.in_names oldRecord)
    (openingHardIcmpEntries_sends s.clock.val ie false reported)
  have sized : ∀ e ∈ logs, e.sizeQuiet = true := fun e member => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _
  have rel' := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_input_records
    (none_ := quiet_keeps_none sized)
    (unanswered := by generalize reported = told; cases told <;> rfl)
    (ie := cE) (cn := cE)
    (paws := have used := rows.paws_used.of_last matched.in_names oldRecord; ⟨used, used⟩)
    (sends := ⟨covers, covers⟩)
    (firsts := ⟨firsts, firsts⟩) (hplaces := places)
    (timer := .none (openingHardIcmpEntries_timer _ _ _ _ _))
    (hdtw := fun _ live _ => (live closed).elim) rel reads rows timers due active.1 update reportFlag adviceFlag
    generation ends bound reset tuple (Or.inr (Or.inr closed))
    (fun live => (live closed).elim) host noWire noOpen tagTime atTime owed pend pending
    history
    ⟨postReads, fun n hn => by
      change n ≠ nm at hn
      simp [final, csEnd, hn],
      fun c hc => (underlying c hc).imp_right Or.inl, closeFacts, closeFacts, selectedSlot final,
      recordClosed, fun live => (live closed).elim, fun _ => recordClosed⟩
    (fun n c old named present clean listen consistent time =>
      closed_record_of_post_icmp_readback old postReads named present clean listen consistent time)
    noUnmatched (lastRulesOk_append rel.kept.allowed.2.2.2.2.2.2 sized
      (fun x hx => CallsEv.callQuiet_of_above_nil (silent x hx).1))
    (opening_hard_icmp_kept rel.kept nm s.clock.val inc.pair ie false reported lower)
  obtain ⟨postRel, readback, postRows, postNotBefore, postDue, otherRecords⟩ := rel'
  have namesBefore : ∀ n, n ∈ names (toHostLog (l ++ logs)) → n ∈ names (toHostLog l) := by
    intro n member
    rw [toHostLog_append, host, TcpLayerTopRecoverable.names_append, List.mem_append] at member
    rcases member with prior | appended
    · exact prior
    · have eq := TcpLayerTopTimersTickFrameLog.names_conns appended
      rw [eq]
      exact matched.in_names
  have proto : cE.proto = inc.proto ++ [.closed s.clock.val (.hardIcmp false)] := by
    show proj (entries cE.log) = _
    rw [show cE.log = inc.log ++ es.map Ev.entry from TcpLayerTopTimersTickReads.extendMany_log _ _,
      TcpLayerTopDataRfc.entries_append, TcpLayerTopTimersTickCloseInc.entries_map_entry,
      TcpLayerTopDataRfc.proj_append]
    change inc.proto ++ proj (openingHardIcmpEntries s.clock.val ie false reported) = _
    cases reported <;> rfl
  refine ⟨postRel, TcpLayerTopTimersTickShared.at_of_time_list _ atTime, ?_,
    ⟨final, readback, postRows, postNotBefore, postDue, fun hold =>
      TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hold update active.1 otherRecords
        (fun _ => TcpLayerTopRowsInvPlus.LastRecords.of_closed closed)
        (fun _ => by
          rw [TcpLayerTopCloseRowEnd.recordId_same generation]
          change RowEnd _ after (final nm)
          rw [finalRecord]
          refine TcpLayerTopCloseRowEnd.rowEnd_of_slot_deleted (es := es) (t := s.clock.val)
            (cause := .hardIcmp false) reads rows active.1 active.2.1 oldRecord matched rfl
            (by
              rw [show cE.log = inc.log ++ es.map Ev.entry from
                  TcpLayerTopTimersTickReads.extendMany_log _ _,
                TcpLayerTopDataRfc.entries_append,
                TcpLayerTopTimersTickCloseInc.entries_map_entry])
            matched.not_ended proto
            ⟨[.icmp s.clock.val ie], _, _, rfl, rfl, by cases reported <;> rfl⟩ ?_ ?_ ?_ ?_ kept.1 kept.2.1 kept.2.2.1 generation (by decide)
            (by decide) (by rw [kept.2.2.2]; exact ⟨_, rfl, Or.inl rfl⟩)
          all_goals
            cases reported <;> simp [es, openingHardIcmpEntries, proj, receivedStream, Entry.event?,
              Entry.discards])⟩⟩
  refine TcpLayerTopCloseHelpers.onTime_of_close_abort_step
    (sized := sized_of_quiet (fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _))
    (quiet := fun e he => CallsEv.callQuiet_of_above_nil (silent e he).1)
    rel.clock_inv reads rows postRel.clock_inv
    postRel.host_queue readback postRows (Nat.le_refl _) (by rw [update.clock])
    active oldRecord finalRecord otherRecords namesBefore rfl ?_ ?_ noUnmatchedEvent
  · intro j r c present
    rcases (TcpLayerTopTimersTickFrame.slot_cases update active.1 j r).mp present.1 with
      ⟨rfl, rfl⟩ | ⟨different, prior⟩
    · exact (present.2.1 closed).elim
    · have another : slotRecordId j r ≠ nm := by
        intro equal
        exact different (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff equal)
      have last := present.2.2.1
      rw [otherRecords _ another] at last
      exact Or.inr ⟨different, another, prior, present.2.1, last,
        TcpLayerTopDataGeneralProcHost.activeRowInc_old rows prior present.2.1 last⟩
  · refine Or.inr ⟨[.closed s.clock.val (.hardIcmp false)], proto, ?_, ?_, ?_, ?_⟩
    · intro e he rx hEq
      rw [List.mem_singleton.mp he] at hEq
      cases hEq
    · intro e he
      rw [List.mem_singleton.mp he]
      rfl
    · simp
    · rw [proto]
      exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _

/-- An active hard quote writes its native close and reports at the host clock. -/
theorem active_hard_icmp_native_step {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl} {slot : Usize} {row after : conn.Conn B E} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (timers : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (back : TcpLayerReturnsToListen.returnsToListen row = false)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' slot after)
    (reportFlag : s.reports_owed = true → s'.reports_owed = true)
    (adviceFlag : s.advice_owed = true → s'.advice_owed = true)
    (postReport : after.reports.pending = true → s'.reports_owed = true)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg)
    (hardRead : icmp.reading msg v6 = ok .Hard)
    (version : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val)
    (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some (endsToPair row.ends))
    (quotedSeq : U32) (pos : U64) (quotedSequence : ie.quotedSeq = some (UInt32.ofNat quotedSeq.val))
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max)
    (lower : tookBelow tcpReading h [.below b] = [.icmp ie])
    (rs : conn.ReopenState) (mask : U8)
    (shape : after = { synSentAbortedRow (TcpEffect.icmpDisposition row msg v6 .Hard).2 rs with
      incarnation.cold_mask := mask })
    (sound : ColdMaskSound after) (deferred : (mask.val &&& conn.COLD_DEFERRED.val) = 0) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (openingHardIcmpEntries s.clock.val ie false reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ logs) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val logs ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l logs s.clock.val s.clock.val ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ logs) := by
  have tuple : HasFourTuple row.state := by
    rcases opening with ⟨state, _⟩ | state <;> rw [state] <;> trivial
  have reset := rows.live_no_reset slot row active.1 active.2.1
  have matched := active.2.2.2
  have present : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? active.2.2.1
  have entryTime := inc_entries_time_le reads matched.in_names present rel.clock_inv.host_time_le
  obtain ⟨pair, hard, notTooBig, flight, mtu⟩ :=
    opening_hard_icmp_model_inputs reads rows active tuple msg v6 ie hardRead version kind code
      quote quotedSeq pos quotedSequence position inFlight
  have reports : after.reports = (TcpEffect.icmpDisposition row msg v6 .Hard).2.reports := by
    rw [shape]
    rfl
  obtain ⟨_, _, _, before, _⟩ := rel.host_queue.pending_reports_match
  have pending : after.reports.pending = true ↔ rowPendingReports after ≠ [] := by
    cases setting : row.settings.reports with
    | Off =>
      have kept : after.reports = row.reports := by
        rw [reports]
        simp [TcpEffect.icmpDisposition, setting]
      unfold rowPendingReports
      rw [kept]
      exact before slot row active.1
    | On =>
      let tag : conn.IcmpReport := ⟨true, v6, msg.kind, msg.code⟩
      have added : after.reports = { row.reports with icmp := tag, pending := true } := by
        rw [reports]
        simp [TcpEffect.icmpDisposition, setting, tag]
      have nonempty : rowPendingReports after ≠ [] := by
        intro empty
        have member : Report.icmp v6 msg.kind.val msg.code.val ∈ rowPendingReports after := by
          unfold rowPendingReports
          rw [added]
          exact (rowPendingReports_replace_icmp row tag rfl _).mpr (Or.inl rfl)
        rw [empty] at member
        exact List.not_mem_nil member
      rw [show after.reports.pending = true from congrArg conn.Reports.pending added]
      exact ⟨fun _ => nonempty, fun _ => rfl⟩
  have reportSound : s'.reports_owed = false → after.reports.pending = false := by
    intro flag
    cases hp : after.reports.pending
    · rfl
    · rw [flag] at postReport
      cases postReport hp
  have adviceSound : s'.advice_owed = false → after.retrans.negative_advice_owed = false := by
    intro flag
    have beforeOff : s.advice_owed = false := by
      cases old : s.advice_owed
      · rfl
      · rw [flag] at adviceFlag
        cases adviceFlag old
    rw [shape]
    exact rel.host_queue.advice_owed_sound beforeOff slot row active.1
  apply active_hard_icmp_rel_of_closed_slot rel reads rows timers due active opening back
    update reportFlag adviceFlag (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    ⟨by rw [shape]; rfl, by rw [shape]; rfl, by rw [shape]; rfl, by rw [shape]; rfl⟩ pending msg v6 ie version kind code reports
    tcp pair hard notTooBig flight lower entryTime (mtu s.clock.val false)
  dsimp only
  intro cs'
  rw [update.clock]
  exact active_hard_icmp_slot_inv
    (TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows timers due active.1)
    tuple reset msg v6 rs mask shape reportSound adviceSound sound deferred

end PassiveHardError

end TcpLayerTopHandshakeArriveIcmpEnd
