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
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.ReopenCarriedTransport
import TcpLayer.Lemmas.Close.Pull.Step.RelPullNothing
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Blocked
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec

/-! # Phase 1 (`Handshake`): ICMP `SynSent` Hard-Abort (`arrive_icmp_abort_syn_sent`) & Top `arrive_icmp_plus`

Completes the ICMP error arrival obligation (`ArriveObl` for `.Upward (.Error p e)`):
* `arrive_icmp_abort_syn_sent`: Case 5 (hard ICMP in `SynSent`, in-flight → `user.Conn.abort`,
  appending `[.host (.conn nm .icmp), .host (.conn nm (.wire (.closed t .abort)))]`).
* `arrive_icmp_records`: the arrival obligation at a named witness (`ArriveOblRecords`)
  dispatching every path of `Tcp.report` and `icmp.Conn.icmp_error`, each reached state
  a records step from the witness; `arrive_icmp_plus` is it over `TcpTopInvPlus`.
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeArriveIcmpEndShapes`: the shape of a hard ICMP close on a passive or active opening and its binding conflicts
- `TcpLayerTopHandshakeArriveIcmpEndLists`: withPrefix after a snoc and IncReopens after appended quiet entries
- `TcpLayerTopHandshakeArriveIcmpEndOpening`: the trace, batch entries and IncReopens of a hard ICMP error on an opening row
- `TcpLayerTopHandshakeArriveIcmpEndHardReads`: the host reads, call frame, closed record, pending reports and kept slots after the error, and the passive opening's settled and listen slots
- `TcpLayerTopHandshakeArriveIcmpEndActiveSlot`: the active opening: the closed slot and the native step
- `TcpLayerTopHandshakeArriveIcmpEndClosed`: the cold mask and the SYN observers after a closed entry
- `TcpLayerTopHandshakeArriveIcmpEndAbortSynSent`: case 5: a hard ICMP error in SYN-SENT in flight (user.Conn.abort)
- `TcpLayerTopHandshakeArriveIcmpEndReport`: the clocked ICMP report and the quoted Path MTU header
- `TcpLayerTopHandshakeArriveIcmpEndPathEffect`: the native effect of a selected TooBig and the congestion record after the path reduction
- `TcpLayerTopHandshakeArriveIcmpEndPathCong`: loss episode, congestion history and counters, cong_sync and CUBIC bounds after the path reduction
- `TcpLayerTopHandshakeArriveIcmpEndPathEcn`: the ECN observers, window, ecn_sync and karn_sync after the path reduction
- `TcpLayerTopHandshakeArriveIcmpEndPathChecks`: OnTime, kept, frame, lifecycle, queue and the due, row and not-before checks after the path reduction
- `TcpLayerTopHandshakeArriveIcmpEndPathRecords`: the row records of the path cut and the branch without a reduction
- `TcpLayerTopHandshakeArriveIcmpEndTooBig`: arrive_icmp_too_big_records
- `TcpLayerTopHandshakeArriveIcmpEndRecords`: arrive_icmp_records and arrive_icmp_plus
-/

/-! # TcpLayerTopHandshakeArriveIcmpEnd: the shape of a hard ICMP close on a passive or active opening and its binding conflicts -/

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


open TcpLayerTopRecoverable

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

open TcpLayerScoreboard (ok_inj)

/-- A passive hard error restores the ordinary LISTEN record and refreshes its cold mask. -/
theorem hard_icmp_close_passive_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (opened : row.incarnation.opened = .Passive) :
    ∃ rs mask, conn.ReopenState.NONE = rs ∧ rs.from_tw = false ∧ rs.saved = none ∧
      let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow row rs with
        incarnation.cold_mask := mask }
      icmp.Conn.hard_icmp_close bR bM eR eM row = ok (true, listener) ∧
      ColdMaskSound listener ∧ (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold icmp.Conn.hard_icmp_close
  rw [opened]
  simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
  have same : ({ row with incarnation.opened := .Passive } : conn.Conn B E) = row := by
    rw [← opened]
  rw [same]
  obtain ⟨rs, listener, noneRun, run, shape, deferred, _, fromTw, saved⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM row
  rw [run, bind_ok]
  obtain ⟨mask, refresh, kept⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM listener
  rw [refresh, bind_ok]
  have sound := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound bR bM eR eM
    listener mask refresh
  refine ⟨rs, mask, noneRun, fromTw, saved, ?_, ?_, kept.trans deferred⟩
  · rw [shape]
    rfl
  · rw [shape] at sound
    exact sound

/-- A matched SYN-SENT row has an active last OPEN. -/
theorem syn_sent_opened_active {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc) (sent : row.state = .SynSent) :
    row.opened = .Active := by
  have tuple : HasFourTuple row.state := by rw [sent]; trivial
  have notListening := (matched.live_sync tuple).2 sent
  obtain ⟨_, _, _, _, _, _, _, _, _, openRole⟩ := matched.settings_sync
  change listens inc.log = _ at openRole
  rw [notListening] at openRole
  cases opened : row.opened
  case Active => rfl
  case Passive =>
    rw [opened] at openRole
    cases openRole

#print axioms syn_sent_opened_active

/-- Read the native abort and listener refresh for a passive hard error. -/
theorem icmp_opening_hard_passive_result {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (pos : U64)
    (kind : icmp.reading msg v6 = ok .Hard)
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max)
    (opening : row.state = .SynReceived) (passive : row.incarnation.opened = .Passive) :
    let marked := (icmpQuoteDisposition row msg v6 .Hard).2
    ∃ rs mask,
      icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl =
        ok (.Abort, marked) ∧
      conn.ReopenState.NONE = rs ∧ rs.from_tw = false ∧ rs.saved = none ∧
      let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow marked rs with
        incarnation.cold_mask := mask }
      icmp.Conn.hard_icmp_close bR bM eR eM marked = ok (true, listener) ∧
      ColdMaskSound listener ∧ (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  intro marked
  have received := icmp_quote_handled_without_path_reduction bR bM eR eM row msg v6 quotedSeq
    total ihl .Hard pos kind (Or.inl rfl) position inFlight
  have abort : (icmpQuoteDisposition row msg v6 .Hard).1 = .Abort := by
    simp [icmpQuoteDisposition, opening]
  have disposition : icmpQuoteDisposition row msg v6 .Hard = (.Abort, marked) :=
    Prod.ext abort rfl
  have markedPassive : marked.incarnation.opened = .Passive := passive
  obtain ⟨rs, mask, noneRun, empty, saved, closed, sound, deferred⟩ :=
    hard_icmp_close_passive_shape bR bM eR eM marked markedPassive
  exact ⟨rs, mask, received.trans (congrArg ok disposition), noneRun, empty, saved,
    closed, sound, deferred⟩

#print axioms icmp_opening_hard_passive_result

/-- The host keeps the restored listener if its binding is free, and otherwise
closes that same row in place while preserving its pending reports. -/
theorem settle_hard_icmp_listener_spec {M B E W O : Type}
    {mem : memory.Memory M B E W O}
    (laws : TcpStorageLaws mem) (s : Tcp M B E W O) (slot : Usize)
    (row : conn.Conn B E) (rs : conn.ReopenState) (mask : U8)
    (hslot : SlotSome mem s slot
      { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow row rs with
        incarnation.cold_mask := mask }) :
    (TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound ∧
      ∃ back closed,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot =
          ok (some { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow row rs with
            incarnation.cold_mask := mask }, back) ∧
        Tcp.settle_listen mem s slot = ok (true, { s with rows := back (some closed) }) ∧
        arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow row rs with
            incarnation.cold_mask := mask } = ok closed ∧
        closed.state = .Closed ∧ closed.settings = row.settings ∧ closed.reports = row.reports) ∨
    (¬ TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound ∧
      Tcp.settle_listen mem s slot = ok (false, s)) := by
  let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow row rs with
    incarnation.cold_mask := mask }
  classical
  by_cases conflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot
      row.ends.local_port row.bound
  · obtain ⟨_, closed, _, run, shape, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst listener
    obtain ⟨back, hmut, hsettle⟩ :=
      TcpLayerTopHandshakeSynRecvSettle.settle_listen_close_spec
        laws s slot listener closed hslot conflict run
    refine Or.inl ⟨conflict, back, closed, hmut, hsettle, run, ?_, ?_, ?_⟩ <;> rw [shape] <;> rfl
  · exact Or.inr ⟨conflict, TcpLayerTopHandshakeSynRecvSettle.settle_listen_keep_spec
      laws s slot listener hslot conflict⟩

/-- The passive close leaves the LISTEN history intact. A binding conflict
selects the fresh closed continuation without carrying the old listener history. -/
theorem follows_passive_hard_icmp {M : Type}
    (before : Option (Conn M)) (c d : Inc M) (t : Nat) (ie : IcmpError M)
    (phaseReady : phase c.agreed c.proto ≠ .start)
    (next : (d.start = .listen ∧ d.carried = listenCarried c.agreed c.log) ∨
      (d.start = .fresh ∧ d.carried = []))
    (reported : Bool := false) :
    let tail : List (Entry M) := [.icmp t ie, .wire (.closed t (.hardIcmp true))] ++
      if reported then [.report t (.icmp ie.ipv6 ie.type ie.code)] else []
    Follows before (TcpLayerTopTimersTickReads.extendMany c (tail.map Ev.entry)).toConn d.toConn := by
  intro tail
  let closed := TcpLayerTopTimersTickReads.extendMany c (tail.map Ev.entry)
  have hlog : closed.log = c.log ++ tail.map Ev.entry :=
    TcpLayerTopTimersTickReads.extendMany_log c _
  have hproto : closed.proto = c.proto ++ [.closed t (.hardIcmp true)] := by
    show proj (entries closed.log) = _
    rw [hlog, TcpLayerTopDataRfc.entries_append,
      TcpLayerTopTimersTickCloseInc.entries_map_entry, TcpLayerTopDataRfc.proj_append]
    cases reported <;> rfl
  have carried : listenCarried c.agreed closed.log = listenCarried c.agreed c.log := by
    rw [hlog]
    apply TcpLayerTopTimersTickReturnListenLog.listenCarried_append_entries _ _ _ phaseReady
    · intro e he t' call bad
      cases reported <;> simp only [tail, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      · rcases he with rfl | rfl <;> cases bad
      · rcases he with rfl | rfl | rfl <;> cases bad
    · intro e he ev hev
      have notPacket {e : Entry M} :
          e = .icmp t ie ∨ e = .wire (.closed t (.hardIcmp true)) ∨
            e = .report t (.icmp ie.ipv6 ie.type ie.code) →
          e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r) := by
        rintro (rfl | rfl | rfl) seen <;> simp [Entry.event?] at seen
        subst ev
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      apply notPacket ?_ hev
      cases reported <;> simp only [tail, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      · exact he.imp_right Or.inl
      · exact he
  have terminal : nextStart closed.toConn before = .listen := by
    unfold nextStart
    have toProto : closed.toConn.proto = closed.proto := rfl
    rw [toProto, hproto, List.getLast?_concat]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · show ended closed.proto = true
    rw [hproto]
    exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  · change d.start = nextStart closed.toConn before ∨
      (nextStart closed.toConn before = .listen ∧ d.start = .fresh)
    rw [terminal]
    rcases next with ⟨hd, _⟩ | ⟨hd, _⟩
    · exact Or.inl hd
    · exact Or.inr ⟨rfl, hd⟩
  · rcases next with ⟨hd, hcarried⟩ | ⟨hd, hcarried⟩
    · change d.toConn.carried = _ at hcarried
      simp only [Inc.toConn, hd]
      exact hcarried.trans carried.symm
    · simpa only [Inc.toConn, hd] using hcarried

/-- At the typed close the host reads the actual quoted error from the old
incarnation even when the record has a new listener after it. -/
theorem hard_icmp_close_host_event {M : Type}
    (cs : Nat → List (Inc M)) (log : List (HostEv M)) (nm t : Nat)
    (init next : List (Inc M)) (inc : Inc M) (ie : IcmpError M) (passive : Bool)
    (tail : List (Ev M)) (tailNonempty : tail ≠ [])
    (hcount : (subLog nm log).length = totalOwn (init ++ [inc]))
    (hcs : cs nm = (init ++ [{ inc with own := inc.own ++ .entry (.icmp t ie) :: tail }]) ++ next)
    (htcp : ie.protocol = 6) (hquote : icmpQuotedPair ie = some inc.pair)
    (hhard : ie.hard = true) (hnotTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (hflight : ie.seqInFlight inc.agreed inc.proto = true)
    (hrole : openedPassively (entries inc.log) = passive)
    (hclose : CloseOk inc.agreed inc.proto t (.hardIcmp passive)) :
    HardIcmpCloseOk cs
      (log ++ [.conn nm ⟨some inc.pair, none, .entry (.icmp t ie)⟩]) nm t passive := by
  let tagged : Tagged M := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let grown : Inc M := { inc with own := inc.own ++ tagged.ev :: tail }
  have count : (subLog nm (log ++ [.conn nm tagged])).length =
      totalOwn init + inc.own.length + 1 := by
    rw [subLog_snoc_eq, List.length_append, hcount, totalOwn_append, totalOwn_cons,
      totalOwn_nil]
    simp
  have hln : 0 < tail.length := List.length_pos_iff.mpr tailNonempty
  have hcur : current (cs nm) (subLog nm (log ++ [.conn nm tagged])).length =
      some (grown, inc.log ++ [tagged.ev]) := by
    rw [hcs, count]
    change current ((init ++ [grown]) ++ next) (totalOwn init + inc.own.length + 1) = _
    rw [current_append_left (init ++ [grown]) next (by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil]
      simp [grown]
      omega)]
    rw [current_append_right init [grown] (by simp) (by omega)]
    have dropInit : totalOwn init + inc.own.length + 1 - totalOwn init =
        inc.own.length + 1 := by omega
    rw [dropInit]
    simp [current, grown, List.take_append, List.append_assoc]
    change inc.carried ++ (inc.own.take (inc.own.length + 1) ++ [tagged.ev]) =
      (inc.carried ++ inc.own) ++ [tagged.ev]
    rw [List.take_of_length_le (by omega), List.append_assoc]
  have readback : entries (inc.log ++ [tagged.ev]) = entries inc.log ++ [.icmp t ie] :=
    TcpLayerTopTimersTickRfc.entries_snoc_entry inc.log _
  have projected : proj (entries (inc.log ++ [tagged.ev])) = inc.proto := by
    rw [readback, TcpLayerTopDataRfc.proj_append]
    exact List.append_nil _
  refine ⟨tagged, ie, grown, inc.log ++ [tagged.ev], ?_, rfl, hcur,
    htcp, hquote, hhard, hnotTooBig, ?_, ?_, ?_⟩
  · rw [subLog_snoc_eq, List.getLast?_concat]
  · rw [projected]
    exact hflight
  · rw [readback]
    unfold openedPassively at hrole ⊢
    simpa [lastCall_append, lastCall] using hrole
  · rw [projected]
    exact hclose

/-- Match the refreshed native listener to the restored old listener history.
The ICMP handler's report update leaves the listener settings and slot facts
used here intact. -/
theorem passive_hard_icmp_listener_matches {M B E W O Secret : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {l l' : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn B E} {inc : Inc Msg} {last : Option (Inc Msg)}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (hrow : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hwf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm row)
    (hstate : row.state = .SynReceived) (hopened : row.opened = .Passive)
    (hnoRestore : row.reopen.from_tw = false)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (rs : conn.ReopenState) (mask : U8)
    (hnames : nm ∈ names (toHostLog l'))
    (hawait : awaitsAt nm (toHostLog l') =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩)
    (timestamps : (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew)
    (hvalid : ValidTraceUntimed cfgOf secret net 0 inc.agreed [])
    (hlocal : ∀ a, boundToAddr row.bound = some a → net.localAddress = a) :
    let noted := (icmpQuoteDisposition row msg v6 .Hard).2
    let listening := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow noted rs with
      incarnation.cold_mask := mask }
    let d := TcpLayerTopTimersTickReturnListenLog.listenAfter inc
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm listening d ∧
      TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config (some d) l' nm listening := by
  intro noted listening d
  have base := TcpLayerTopHandshakeSynRecvEndNextListen.listenRow_match_of (d := d)
    hrow hstate hopened hnoRestore rfl rfl rfl rfl rs hnames hawait
    cfgOf secret net timestamps hvalid hlocal
  have wf := TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_slotWf rs hstate hwf base
  let reports : conn.Reports := match row.settings.reports with
    | .On => { row.reports with
        icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
        pending := true }
    | .Off => row.reports
  have same : noted = { row with changed := true, reports := reports } := by
    dsimp only [noted, icmpQuoteDisposition]
    rw [hstate]
    rfl
  have observed := TcpLayerTopHandshakeSynRecvEndNextListenSlot.rmi_cold_changed mask true base
  have wf' := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_listen_cold mask true rfl wf
  rw [show listening =
      { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow row rs with
        incarnation.cold_mask := mask, changed := true, reports := noted.reports } from by
    simp only [listening, same, TcpLayerTopHandshakeSynRecvEndNextListen.listenRow]]
  have kept := TcpLayerTopClosePullStep.rmi_reports
    (rs := noted.reports) rfl observed rfl
  refine ⟨kept, ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _, hli, _⟩ := wf'
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, ?_, ?_, ?_⟩
  · intro h
    cases h
  · intro _
    obtain ⟨wake, d', hlast, _, gen⟩ := hli rfl
    cases hlast
    exact ⟨wake, _, rfl, kept, gen⟩
  · exact False.elim

private theorem passive_open_is_first {M : Type} {nm t : Nat}
    {bound : Option AddressesRoutes.Address} {tag : Tagged M}
    (event : tag.ev = .entry (.user t (.openPassive bound))) :
    ∀ (log : List (HostEv M)),
      (∀ (i n : Nat) (x : Tagged M), log[i]? = some (HostEv.conn n x) →
        (∃ ti la, x.ev = .entry (.user ti (.openPassive la))) →
        ∀ j < i, ∀ (x' : Tagged M), log[j]? ≠ some (HostEv.conn n x')) →
      ∀ k, (subLog nm log)[k]? = some tag → k = 0 := by
  intro log
  induction log with
  | nil => intro _ k atTag; simp [subLog] at atTag
  | cons first rest ih =>
    intro opens k atTag
    have restOpens : ∀ (i n : Nat) (x : Tagged M), rest[i]? = some (HostEv.conn n x) →
        (∃ ti la, x.ev = .entry (.user ti (.openPassive la))) →
        ∀ j < i, ∀ (x' : Tagged M), rest[j]? ≠ some (HostEv.conn n x') := by
      intro i n x atOpen openCall j earlier x' atPrior
      exact opens (i + 1) n x atOpen openCall (j + 1) (by omega) x' atPrior
    cases first with
    | conn n x =>
      by_cases same : n = nm
      · subst n
        cases k with
        | zero => rfl
        | succ k =>
          have inRest : tag ∈ subLog nm rest := by
            apply List.mem_iff_getElem?.mpr
            exact ⟨k, by simpa [subLog] using atTag⟩
          obtain ⟨i, atOpen⟩ := List.mem_iff_getElem?.mp (mem_conn_of_mem_subLog inRest)
          exact False.elim (opens (i + 1) nm tag atOpen ⟨t, bound, event⟩ 0
            (by omega) x rfl)
      · exact ih restOpens k (by simpa [subLog, same] using atTag)
    | _ => exact ih restOpens k (by simpa [subLog] using atTag)

private theorem linked_last_passive_case {M : Type} (before : Option (Conn M))
    (init : List (Inc M)) (older inc : Inc M)
    (linked : Linked before ((init ++ [older, inc]).map Inc.toConn)) :
    ∃ beforeOlder, Follows beforeOlder older.toConn inc.toConn := by
  induction init generalizing before with
  | nil => exact ⟨before, linked.1⟩
  | cons first rest ih =>
    cases rest with
    | nil => exact ih (some first.toConn) linked.2
    | cons second rest =>
      exact ih (some first.toConn) linked.2

/-- A TIME-WAIT reopen has no passive OPEN in its carried settings and SYN or
in its own events. The record's passive OPEN, if any, is its first host event. -/
theorem reopened_settings_opened_active {M Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cs : Nat → List (Inc M)} {log : List (HostEv M)} {nm : Nat}
    {init : List (Inc M)} {older inc : Inc M}
    (reads : HostReads cfgOf secret tolPpm cfg log cs)
    (named : nm ∈ names log) (record : cs nm = init ++ [older, inc])
    (reopened : inc.start = .reopened) :
    openedPassively (entries inc.log) = false := by
  have hrec := reads.1 nm named
  rw [record] at hrec
  obtain ⟨_, follows⟩ := linked_last_passive_case none init older inc hrec.2.1
  have carried : ∃ x y m, older.log.getLast? = some (.entry (.received x m)) ∧
      inc.carried = reopenCarried older.log y m := by
    have fields := follows.2.2
    change inc.toConn.start = .reopened at reopened
    rw [reopened] at fields
    obtain ⟨x, y, m, last, _, carried⟩ := fields
    exact ⟨x, y, m, last, carried⟩
  obtain ⟨_, y, m, _, carried⟩ := carried
  have oldNonempty : 1 ≤ (((init ++ [older]).map (·.own))).flatten.length := by
    have found : (init ++ [older, inc])[init.length]? = some older := by simp
    have owns := foldl_own_length_pos_of_ended hrec.1 hrec.2.1 found follows.1
    rw [show init ++ [older, inc] = (init ++ [older]) ++ [inc] by simp,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
      foldl_own_length_eq, Nat.zero_add] at owns
    exact owns
  have noPassive : ∀ t bound, Entry.user t (.openPassive bound) ∉ entries inc.log := by
    intro t bound member
    change Entry.user t (.openPassive bound) ∈ entries (inc.carried ++ inc.own) at member
    rw [TcpLayerTopDataRfc.entries_append, List.mem_append] at member
    rcases member with fromCarry | fromOwn
    · rw [carried] at fromCarry
      rcases TcpLayerTopCloseArriveReopenRfc.reopenCarried_entry _ y m fromCarry with quiet | bad
      · cases quiet
      · cases bad
    · have memOwn : Ev.entry (.user t (.openPassive bound)) ∈ inc.own := by
        rcases TcpLayerTopTimersTickReads.mem_entries fromOwn with present | ⟨_, _, _, bad⟩
        · exact present
        · cases bad
      obtain ⟨i, atOwn⟩ := List.mem_iff_getElem?.mp memOwn
      let earlier := (((init ++ [older]).map (·.own))).flatten.length
      have atLog : ((subLog nm log).map Tagged.ev)[earlier + i]? =
          some (.entry (.user t (.openPassive bound))) := by
        rw [hrec.2.2.2.2.2.1, show init ++ [older, inc] = (init ++ [older]) ++ [inc] by simp]
        rw [List.map_append, List.flatten_append]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        change ((((init ++ [older]).map (·.own))).flatten ++ inc.own)[earlier + i]? = _
        rw [List.getElem?_append_right (show earlier ≤ earlier + i by omega),
          show earlier + i - earlier = i by omega]
        exact atOwn
      rw [List.getElem?_map] at atLog
      obtain ⟨x, atTag, event⟩ := Option.map_eq_some_iff.mp atLog
      have first := passive_open_is_first event log reads.2.2.1.1 _ atTag
      change 1 ≤ earlier at oldNonempty
      omega
  apply Bool.eq_false_iff.mpr
  intro opened
  unfold openedPassively at opened
  have found := beq_iff_eq.mp opened
  unfold lastCall at found
  rw [List.head?_eq_getElem?] at found
  have fromFilter := List.mem_of_getElem? found
  obtain ⟨e, he, observed⟩ := List.mem_filterMap.mp fromFilter
  rw [List.mem_reverse] at he
  cases e with
  | user t call =>
    cases call with
    | openPassive bound => exact noPassive t bound he
    | _ => cases observed
  | _ => cases observed

/-- A passive opening row is never a saved TIME-WAIT reopen. -/
theorem passive_hard_icmp_not_reopened {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (opened : row.opened = .Passive) :
    row.reopen.from_tw = false := by
  apply Bool.eq_false_iff.mpr
  intro reopening
  obtain ⟨_, start, _, init, older, _, record, _⟩ := rows.reopen_saved_sync slot row inc active reopening
  obtain ⟨_, _, _, matched⟩ := active
  have role := reopened_settings_opened_active reads matched.in_names record start
  obtain ⟨_, _, _, _, _, _, _, _, _, raw⟩ := matched.settings_sync
  rw [opened] at raw
  exact Bool.false_ne_true (role.symm.trans raw)

/-- The native settle scan and the host rule select the same outcome for a
passively opened row whose hard ICMP close returns it to LISTEN. -/
theorem passive_hard_icmp_binding_conflict {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (state : row.state = .SynReceived) (opened : row.opened = .Passive) :
    let nm := slotRecordId slot row
    TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound ↔
      ∃ aw, awaitsAt nm (toHostLog l) = some aw ∧ otherListenerAt cs (toHostLog l) nm aw := by
  have notReopened := passive_hard_icmp_not_reopened reads rows active opened
  obtain ⟨slotAt, _, _, matched⟩ := active
  obtain ⟨_, _, _, _, awaits, _, _⟩ := matched.syn_recv_listen_carried state opened notReopened
  constructor
  · intro conflict
    exact TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict reads rows conflict awaits
  · intro blocked
    classical
    by_contra noConflict
    exact TcpLayerTopHandshakeSynRecvListenRules.not_blocked_of_rows reads rows slotAt state
      (TcpLayerTopHandshakeSynRecvSettle.no_conflict_both s slot row noConflict) awaits blocked

/-- Writing the restored row leaves exactly the old competitors for the
listener binding. The native settlement reads the row that was written. -/
theorem passive_hard_icmp_writeback_conflict {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {s : Tcp M B E W O} {slot : Usize} {row listener : conn.Conn B E}
    {back : Option (conn.Conn B E) → W}
    (old : SlotSome mem s slot row)
    (write : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot = ok (some row, back))
    (port : listener.ends.local_port = row.ends.local_port)
    (bound : listener.bound = row.bound) :
    let written := { s with rows := back (some listener) }
    SlotSome mem written slot listener ∧
      (TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem written slot
        listener.ends.local_port listener.bound ↔
        TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s slot row.ends.local_port row.bound) := by
  intro written
  obtain ⟨count, readback⟩ := laws.rows.2.1 s.rows slot row back write listener
  obtain ⟨n, hcount, hslot, _⟩ := old
  have sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count written.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := count
  have exactly : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row written.rows slot =
      ok (some listener) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some listener)) slot = _
    rw [readback slot]
    simp
  refine ⟨⟨n, sameCount.trans hcount, hslot, exactly⟩, ?_⟩
  have sameCompetitor (j : Usize) (r : conn.Conn B E) (other : j ≠ slot) :
      SlotSome mem written j r ↔ SlotSome mem s j r := by
    have sameRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row written.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some listener)) j = _
      rw [readback j]
      simp [other]
    unfold SlotSome
    rw [sameCount, sameRow]
  rw [port, bound]
  constructor <;> rintro ⟨j, r, other, found, state, same, overlap⟩
  · exact ⟨j, r, other, (sameCompetitor j r other).mp found, state, same, overlap⟩
  · exact ⟨j, r, other, (sameCompetitor j r other).mpr found, state, same, overlap⟩

end TcpLayerTopHandshakeArriveIcmpEnd
