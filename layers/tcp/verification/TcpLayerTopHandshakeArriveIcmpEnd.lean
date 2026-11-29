import TcpLayerTopDataGeneralProcHost
import TcpLayerTopTimersTickCloseRow
import TcpLayerTopRowReadsFrame
import TcpLayerTopHandshakeArriveIcmp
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
import TcpLayerTopDataGeneralGoReactCong
import TcpLayerTopDataProcTail
import TcpLayerTopRouteFree
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickShared

/-! # Phase 1 (`Handshake`): ICMP `SynSent` Hard-Abort (`arrive_icmp_abort_syn_sent`) & Top `arrive_icmp_plus`

Completes the ICMP error arrival obligation (`ArriveObl` for `.Upward (.Error p e)`):
* `arrive_icmp_abort_syn_sent`: Case 5 (hard ICMP in `SynSent`, in-flight → `user.Conn.abort`,
  appending `[.host (.conn nm .icmp), .host (.conn nm (.wire (.closed t .abort)))]`).
* `arrive_icmp_records`: the arrival obligation at a named witness (`ArriveOblRecords`)
  dispatching every path of `Tcp.report` and `icmp.Conn.icmp_error`, each reached state
  a records step from the witness; `arrive_icmp_plus` is it over `TcpTopInvPlus`.
-/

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
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows slot =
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
    (write : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows slot = ok (some row, back))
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
  have sameCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count written.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := count
  have exactly : mem.fictionet_corelayerRowsSelf_RowsConnInst.row written.rows slot =
      ok (some listener) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some listener)) slot = _
    rw [readback slot]
    simp
  refine ⟨⟨n, sameCount.trans hcount, hslot, exactly⟩, ?_⟩
  have sameCompetitor (j : Usize) (r : conn.Conn B E) (other : j ≠ slot) :
      SlotSome mem written j r ↔ SlotSome mem s j r := by
    have sameRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row written.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some listener)) j = _
      rw [readback j]
      simp [other]
    unfold SlotSome
    rw [sameCount, sameRow]
  rw [port, bound]
  constructor <;> rintro ⟨j, r, other, found, state, same, overlap⟩
  · exact ⟨j, r, other, (sameCompetitor j r other).mp found, state, same, overlap⟩
  · exact ⟨j, r, other, (sameCompetitor j r other).mpr found, state, same, overlap⟩

/-- The ended opening trace includes the new ICMP report exactly when the
native error handler has reports enabled. -/
theorem opening_hard_icmp_trace {B E Secret : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (t : Nat)
    (ie : IcmpError Msg) (passive : Bool)
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (trace : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (times : ∀ e ∈ entries inc.log, e.time ≤ t)
    (hard : ie.hard = true) (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (mtu : IcmpPathMtuOk (cfgOf secret) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))])) :
    let tail : List (Entry Msg) := [.icmp t ie, .wire (.closed t (.hardIcmp passive))] ++
      match row.settings.reports with
      | .On => [.report t (.icmp ie.ipv6 ie.type ie.code)]
      | .Off => []
    let tr := entries inc.log ++ tail
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed tr inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed tr inc.start.isReopened ∧
      ended (proj tr) = true ∧ owedReplies inc.agreed (proj tr) = [] ∧
      pendingAbort inc.agreed (proj tr) = false := by
  have state : row.state = .SynSent ∨ row.state = .SynReceived := opening.imp_left And.left
  have tuple : HasFourTuple row.state := by
    rcases state with st | st <;> rw [st] <;> trivial
  have phaseOpen : phase inc.agreed inc.proto = .synSent ∨ phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]
    unfold rowPhase
    rcases opening with ⟨st, sent⟩ | st
    · rw [st]
      exact Or.inl (ite_eq_left sent)
    · rw [st]
      exact Or.inr rfl
  have wait : timeWait inc.agreed inc.proto = false := by
    have readback := (matched.state_sync tuple).1
    rcases state with st | st <;> rwa [st] at readback
  have lastAck : TcpProtoSpec.lastAck inc.agreed inc.proto = false := by
    have readback := (matched.state_sync tuple).2.2.1
    rcases state with st | st <;> rwa [st] at readback
  obtain ⟨closed, clear, ended, replies, abort, _, _⟩ :=
    endpointTraceUntimed_snoc_hard_icmp_close cfgOf secret net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened t ie passive trace matched.no_pending_obl
      times hard flight matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
      matched.no_abort_call phaseOpen lastAck wait mtu
  cases reportSetting : row.settings.reports
  · exact ⟨closed, clear, ended, replies, abort⟩
  · have noPending := TcpLayerTopDataReclaim.noPending_snoc_nonSoftIcmp
      matched.no_pending_obl t ie (icmp_hard_implies_not_soft hard)
    have report := TcpLayerTopRecoverable.endpointTraceUntimed_and_noPending_snoc_report_hardIcmp
      net inc.agreed (entries inc.log) inc.start.isReopened t ie passive
      (by simpa only [List.append_assoc, List.singleton_append] using closed)
      noPending times (icmp_hard_implies_not_quench hard) flight
    have rightProjection :
        proj (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive)),
          .report t (.icmp ie.ipv6 ie.type ie.code)]) =
          proj (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))]) := by
      rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using report.1
    · simpa only [List.append_assoc, List.singleton_append] using report.2
    · exact rightProjection.symm ▸ ended
    · exact rightProjection.symm ▸ replies
    · exact rightProjection.symm ▸ abort

/-- The events of one hard ICMP response, in host order. -/
def openingHardIcmpEntries (t : Nat) (ie : IcmpError Msg) (passive reported : Bool) :
    List (Entry Msg) :=
  [.icmp t ie, .wire (.closed t (.hardIcmp passive))] ++
    if reported then [.report t (.icmp ie.ipv6 ie.type ie.code)] else []

/-- Every event of the hard ICMP response has its actual host readback in the
batch, including the quoted tuple and the close's adjacent ICMP. -/
theorem opening_hard_icmp_batch_entry_ok
    (cs : Nat → List (Inc Msg)) (log : List (HostEv Msg)) (nm t : Nat)
    (init next : List (Inc Msg)) (inc : Inc Msg) (ie : IcmpError Msg) (passive reported : Bool)
    (count : (subLog nm log).length = totalOwn (init ++ [inc]))
    (records : cs nm = (init ++ [TcpLayerTopTimersTickReads.extendMany inc
      ((openingHardIcmpEntries t ie passive reported).map Ev.entry)]) ++ next)
    (notEnded : ended inc.proto = false)
    (phaseOpen : phase inc.agreed inc.proto = .synSent ∨ phase inc.agreed inc.proto = .synReceived)
    (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (role : openedPassively (entries inc.log) = passive) :
    let tags := (openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickReads.tickTag inc.pair)
    ∀ j x, tags[j]? = some x →
      EvOk cs (log ++ (tags.take j).map (HostEv.conn nm)) (.conn nm x) := by
  intro tags j x atTag
  let errorTag : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let closeTag : Tagged Msg := ⟨some inc.pair, none, .entry (.wire (.closed t (.hardIcmp passive)))⟩
  let reportTag : Tagged Msg := ⟨none, none, .entry (.report t (.icmp ie.ipv6 ie.type ie.code))⟩
  let rest : List (Ev Msg) := Ev.entry (.wire (.closed t (.hardIcmp passive))) ::
    if reported then [.entry (.report t (.icmp ie.ipv6 ie.type ie.code))] else []
  let grown : Inc Msg := { inc with own := inc.own ++ errorTag.ev :: rest }
  have grow : cs nm = (init ++ [grown]) ++ next := by
    cases reported <;> exact records
  have tagsEq : tags = errorTag :: closeTag :: if reported then [reportTag] else [] := by
    cases reported <;> rfl
  have start : phase inc.agreed inc.proto ≠ .start := by
    rcases phaseOpen with h | h <;> rw [h] <;> decide
  have before : current (cs nm) (subLog nm log).length = some (grown, inc.log) := by
    rw [count, grow]
    have offset : totalOwn (init ++ [inc]) = totalOwn init + inc.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
    rw [offset, current_append_left (init ++ [grown]) next (by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil]
      simp [grown])]
    rw [current_append_right init [grown] (by simp) (by omega)]
    rw [Nat.add_sub_cancel_left]
    simp [current, grown, List.take_append_of_le_length]
    rfl
  cases j with
  | zero =>
    have tag : x = errorTag := by rw [tagsEq] at atTag; exact (Option.some.inj atTag).symm
    subst x
    have holds : Holds cs log nm (.tcb inc.pair) := by
      unfold Holds recordAt stateOf
      rw [before]
      simp only [grown, show proj (entries inc.log) = inc.proto from rfl,
        notEnded, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne start]
    exact ⟨inc.pair, tcp, quote, by simpa only [List.take_zero, List.map_nil, List.append_nil] using holds,
      fun _ h => (Option.some.inj h).symm⟩
  | succ j =>
    cases j with
    | zero =>
      have tag : x = closeTag := by rw [tagsEq] at atTag; exact (Option.some.inj atTag).symm
      subst x
      have earlier : (tags.take 1).map (HostEv.conn nm) = [.conn nm errorTag] := by rw [tagsEq]; rfl
      rw [earlier]
      exact hard_icmp_close_host_event cs log nm t init next inc ie passive rest
        (by simp [rest]) count grow tcp quote hard notTooBig flight role phaseOpen
    | succ j =>
      cases reported with
      | false => rw [tagsEq] at atTag; simp at atTag
      | true =>
        cases j with
        | zero =>
          have tag : x = reportTag := by rw [tagsEq] at atTag; exact (Option.some.inj atTag).symm
          subst x
          exact trivial
        | succ j => rw [tagsEq] at atTag; simp at atTag

private theorem withPrefix_snoc (xs : List Event) (e : Event) :
    withPrefix (xs ++ [e]) = withPrefix xs ++ [(xs, e)] := by
  have hgo : ∀ (pre ys : List Event),
      withPrefixAux pre (ys ++ [e]) = withPrefixAux pre ys ++ [(pre ++ ys, e)] := by
    intro pre ys
    induction ys generalizing pre with
    | nil => simp [withPrefixAux]
    | cons y rest ih =>
      simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.cons_eq_cons, true_and]
      rfl
  simpa [withPrefix] using hgo [] xs

private theorem sndState_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (cause : CloseCause) :
    (sndState a (p ++ [.closed t cause])).iss = (sndState a p).iss := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

private theorem incReopens_append_quiet {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (inc : Inc M) (entry : Entry M) (quiet : entry.event? = none)
    (old : IncReopens cfgOf secret tolPpm (init ++ [inc])) :
    IncReopens cfgOf secret tolPpm (init ++ [extendLast inc (.entry entry)]) := by
  let after := extendLast inc (.entry entry)
  have protocol : after.proto = inc.proto := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry entry]))) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    simp [entries, proj, List.filterMap_append, quiet]
    rfl
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at old ⊢
      refine ⟨fun reopened net atNet => ?_, trivial⟩
      have prior := old.1 reopened net atNet
      change ReopenOkUntimed cfgOf secret net tolPpm a.agreed a.proto after.agreed after.proto _
      rwa [protocol]
    | cons b tail =>
      simp only [List.cons_append, IncReopens] at old ⊢
      refine ⟨fun reopened net atNet => ?_, ih old.2⟩
      have prior := old.1 reopened net atNet
      rw [List.map_append, List.map_singleton] at prior ⊢
      have resumed : proj (entries (resumedOwn (tail.map Inc.toConn ++ [after.toConn]))) =
          proj (entries (resumedOwn (tail.map Inc.toConn ++ [inc.toConn]))) := by
        cases tail with
        | nil =>
          cases begins : inc.start with
          | resumed _ =>
            simp only [List.map_nil, List.nil_append, resumedOwn, after, extendLast, Inc.toConn,
              begins, Start.isResumed, ↓reduceIte]
            rw [TcpLayerTopRecoverable.entries_append]
            simp [entries, proj, List.filterMap_append, quiet]
          | _ => simp [resumedOwn, after, extendLast, Inc.toConn, begins, Start.isResumed]
        | cons _ _ => rfl
      rwa [resumed]

private theorem incReopens_append_icmp_close {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {net : Network} (init : List (Inc M)) (inc : Inc M) (t : Nat) (ie : IcmpError M) (cause : CloseCause)
    (notListenTimeout : cause ≠ .toListenTimeout)
    (hnet : network inc.pair = some net)
    (hL : Linked none ((init ++ [inc]).map Inc.toConn))
    (hP : PairsLinked (init ++ [inc]))
    (hRe : IncReopens cfgOf secret tolPpm (init ++ [inc]))
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed (inc.proto ++ [.closed t cause]))
    (ht_ge : ∀ r ∈ init, ∀ last, r.proto.getLast? = some last → last.time ≤ t) :
    IncReopens cfgOf secret tolPpm
      (init ++ [{ inc with own := inc.own ++ [.entry (.icmp t ie), .entry (.wire (.closed t cause))] }]) := by
  let e1 : Ev M := .entry (.icmp t ie)
  let e2 : Ev M := .entry (.wire (.closed t cause))
  let inc1 : Inc M := extendLast inc e1
  let inc2 : Inc M := extendLast inc1 e2
  have hinc2_eq : inc2 = { inc with own := inc.own ++ [e1, e2] } := by
    simp [inc2, inc1, extendLast, List.append_assoc]
  rw [← hinc2_eq]
  have hproto1 : inc1.proto = inc.proto := by
    show proj (entries (inc.carried ++ (inc.own ++ [e1]))) = proj (entries (inc.carried ++ inc.own))
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    simp [entries, proj, List.filterMap_append, Entry.event?, e1]
  have hproto2 : inc2.proto = inc.proto ++ [.closed t cause] := by
    show proj (entries (inc1.carried ++ (inc1.own ++ [e2]))) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    have hp1 : proj (entries (inc1.carried ++ inc1.own)) = inc.proto := hproto1
    simp only [entries, proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      Entry.event?, e2]
    exact congrArg (· ++ [.closed t cause]) hp1
  have hRe1 : IncReopens cfgOf secret tolPpm (init ++ [inc1]) :=
    incReopens_append_quiet init inc (.icmp t ie) rfl hRe
  have hL1 : Linked none ((init ++ [inc1]).map Inc.toConn) := by
    rw [List.map_append] at hL ⊢
    exact linked_congr_last inc.toConn inc1.toConn rfl rfl rfl none _ hL
  have hP1 : PairsLinked (init ++ [inc1]) :=
    pairsLinked_congr_last inc inc1 rfl rfl (by simp [inc1, extendLast]) init hP
  refine incReopens_extendLast (pre := init) (c := inc1) (e := e2) hnet hL1 hP1 hRe1
    (by rw [show extendLast inc1 e2 = inc2 from rfl, hproto2]; exact hvalid')
    (by rw [show extendLast inc1 e2 = inc2 from rfl, hproto2, hproto1]; exact sndState_snoc_closed _ _ _ _)
    (fun z hz => by
      rw [show extendLast inc1 e2 = inc2 from rfl, hproto2] at hz
      simp at hz)
    (fun z hz => by
      rw [show extendLast inc1 e2 = inc2 from rfl, hproto2] at hz
      simp [notListenTimeout] at hz)
    (fun r hr last hlast ev hev => by
      have hev_eq : ev = .closed t cause := by
        simpa [e2, entries, proj, Entry.event?] using hev
      subst hev_eq
      exact ht_ge r hr last hlast)

/-- Read the validated quote against the selected opening record. -/
theorem opening_hard_icmp_model_inputs {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (tuple : HasFourTuple row.state)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg)
    (hardRead : icmp.reading msg v6 = ok .Hard)
    (version : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val)
    (quote : icmpQuotedPair ie = some (endsToPair row.ends))
    (quotedSeq : U32) (pos : U64) (quotedSequence : ie.quotedSeq = some (UInt32.ofNat quotedSeq.val))
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max) :
    icmpQuotedPair ie = some inc.pair ∧ ie.hard = true ∧ (ie.ipv6 = true ∨ ie.code ≠ 4) ∧
      ie.seqInFlight inc.agreed inc.proto = true ∧
      ∀ t passive, IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
        (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))]) := by
  have matched := active.2.2.2
  have present : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? active.2.2.1
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc present
  obtain ⟨hard, notTooBig, feedback⟩ := hard_icmp_quote_facts ie msg v6 hardRead version kind code
  have wf := (rows.slot_wf slot row active.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
  have sent : row.send.iss.val < row.send.max.val := by
    have lower := wf.2.1
    have before : row.send.una.val ≤ pos.val := inFlight.1
    have after : pos.val < row.send.max.val := inFlight.2
    omega
  obtain ⟨iss, una, nxt, _, _⟩ := matched.snd_sync tuple sent
  have cyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have limit : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have flight : ie.seqInFlight inc.agreed inc.proto = true :=
    seqInFlight_of_lift_seq (by rw [iss]; rfl) una nxt quotedSequence
      (by have := wf.1; have := wf.2.1; omega)
      (by have := wf.2.2.1; have := wf.2.2.2.1; have := wf.2.2.2.2.1; omega)
      wf.2.2.2.2.2.1 position inFlight.1 inFlight.2
  refine ⟨by rw [← matched.pair_eq tuple]; exact quote, hard, notTooBig, flight, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, ⟨_, path⟩, _⟩ := trace
  intro t passive
  exact hard_icmp_close_preserves_path_limits t ie passive path (feedback inc.agreed inc.proto)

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
theorem opening_hard_icmp_host_reads_last {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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
theorem passive_hard_icmp_host_reads {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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
theorem opening_hard_icmp_closed_record {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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
theorem passive_hard_icmp_closed_record {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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

private theorem closed_record_of_post_icmp_readback {config : memory.Config} {key : Std.Array U8 32#usize}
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
theorem passive_hard_icmp_rel_of_settled_slot {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, listenFacts, _⟩ := slotInv.slot_wf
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
    (ie := cE) (cn := nextInc) rel reads rows timers due active.1 update reportFlag adviceFlag
    generation ends bound reset (by rw [state]; trivial) stateFinal freeListen
    (fun _ h => (h deferred).elim) host noWire noOpen tagTime atTime owed pend pending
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
theorem passive_hard_icmp_listen_slot_inv {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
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
private theorem passive_hard_icmp_listen_readback {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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
private theorem passive_hard_icmp_closed_slot_inv {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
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
  obtain ⟨recvWf, sendWf, _, _, _, _, sack, _⟩ := old.slot_wf
  rw [shape] at deferred noReport noAdvice cold ⊢
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed_of_challenge_count
    old tuple rfl old.row_now_le noReport noAdvice cold rfl rfl rfl rfl
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared recvWf)
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared sendWf) sack
    (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _) rfl rfl rfl (Nat.zero_le _)
    rfl rfl rfl rfl rfl rfl rfl deferred rfl rfl rfl rfl

/-- The row written by an active hard close is a well-formed closed slot. -/
theorem active_hard_icmp_slot_inv {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row after : conn.Conn B E}
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (tuple : HasFourTuple row.state) (reset : row.reset = .None)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (rs : conn.ReopenState) (mask : U8)
    (shape : after = { synSentAbortedRow (icmpQuoteDisposition row msg v6 .Hard).2 rs with
        incarnation.cold_mask := mask })
    (report : ro' = false → after.reports.pending = false)
    (advice : ao' = false → after.retrans.negative_advice_owed = false)
    (sound : ColdMaskSound after) (deferred : (mask.val &&& conn.COLD_DEFERRED.val) = 0) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cs' l' clk ro' ao' slot after := by
  obtain ⟨recv, send, _, _, _, _, sack, _⟩ := old.slot_wf
  apply TcpLayerTopTimersTickCloseSlot.slotInv_closed old tuple
    (by rw [shape]; rfl) (by rw [shape]; exact old.row_now_le) report advice sound
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; exact TcpLayerTopTimersTickCloseRow.ringWf_cleared recv)
    (by rw [shape]; exact TcpLayerTopTimersTickCloseRow.ringWf_cleared send)
    (by rw [shape]; exact sack)
    (by rw [shape]; exact TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _)
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; change false = (match row.reset with
      | .None => false | .Owed .. => true); rw [reset])
    (by rw [shape]; rfl) (by rw [shape]; exact deferred) (by rw [shape]; rfl)
    (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)

/-- An active hard opening error ends the selected connection record while
keeping its earlier incarnations and any report emitted by the close. -/
theorem active_hard_icmp_rel_of_closed_slot {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl} {slot : Usize} {row after : conn.Conn B E} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (timers : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (opened : row.opened = .Active)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' slot after)
    (reportFlag : s.reports_owed = true → s'.reports_owed = true)
    (adviceFlag : s.advice_owed = true → s'.advice_owed = true)
    (generation : after.generation = row.generation) (ends : after.ends = row.ends)
    (bound : after.bound = row.bound) (reset : after.reset = row.reset)
    (closed : after.state = .Closed)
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
      (entries inc.log ++ [.icmp s.clock.val ie, .wire (.closed s.clock.val (.hardIcmp false))]))
    (selectedSlot :
      let reported := match row.settings.reports with | .On => true | .Off => false
      let logs := (openingHardIcmpEntries s.clock.val ie false reported).map
        (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
      ∀ cs', TcpLayerTopTimersTickSlot.SlotInv laws config key cs' (l ++ logs)
        s'.clock s'.reports_owed s'.advice_owed slot after) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (openingHardIcmpEntries s.clock.val ie false reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
    TcpTopRel mem laws config key s' (l ++ logs) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes key).At s.clock.val logs ∧
      OnTime (tcpHostForm config.receive_bytes key) l logs s.clock.val s.clock.val ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ logs) := by
  intro reported logs
  let nm := slotRecordId slot row
  let es := openingHardIcmpEntries s.clock.val ie false reported
  let cE := extendMany inc (es.map Ev.entry)
  have matched := active.2.2.2
  obtain ⟨init, oldRecord⟩ := List.getLast?_eq_some_iff.mp active.2.2.1
  have role : openedPassively (entries inc.log) = false := by
    obtain ⟨_, _, _, _, _, _, _, _, _, readback⟩ := matched.settings_sync
    rwa [opened] at readback
  have finalReads := opening_hard_icmp_host_reads_last reads active opening false role init oldRecord
    (fun h => by cases h) ie tcp quote hard notTooBig flight rel.clock_inv.host_time_le entryTime mtu
  let final := csEnd cs nm init cE []
  obtain ⟨host, _, noWire, noOpen, tagTime, _, atTime, owed⟩ :=
    opening_hard_icmp_call_frame nm s.clock.val inc.pair ie false reported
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
  have rel' := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_input_records
    (ie := cE) (cn := cE) rel reads rows timers due active.1 update reportFlag adviceFlag
    generation ends bound reset tuple (Or.inr (Or.inr closed))
    (fun listen => by rw [closed] at listen; cases listen)
    (fun live => (live closed).elim) host noWire noOpen tagTime atTime owed pend pending
    ⟨postReads, fun n hn => by
      change n ≠ nm at hn
      simp [final, csEnd, hn],
      fun c hc => (underlying c hc).imp_right Or.inl, closeFacts, closeFacts, selectedSlot final,
      recordClosed, fun live => (live closed).elim, fun _ => recordClosed⟩
    (fun n c old named present clean listen consistent time =>
      closed_record_of_post_icmp_readback old postReads named present clean listen consistent time)
    noUnmatched (opening_hard_icmp_kept rel.kept nm s.clock.val inc.pair ie false reported lower)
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
        (fun _ => TcpLayerTopRowsInvPlus.LastRecords.of_closed closed)⟩⟩
  refine TcpLayerTopCloseHelpers.onTime_of_close_abort_step rel.clock_inv reads rows postRel.clock_inv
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
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl} {slot : Usize} {row after : conn.Conn B E} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (timers : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (active : ActiveRowInc mem laws s cs l slot row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    (opened : row.opened = .Active)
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
    (shape : after = { synSentAbortedRow (icmpQuoteDisposition row msg v6 .Hard).2 rs with
      incarnation.cold_mask := mask })
    (sound : ColdMaskSound after) (deferred : (mask.val &&& conn.COLD_DEFERRED.val) = 0) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (openingHardIcmpEntries s.clock.val ie false reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row) inc.pair)
    TcpTopRel mem laws config key s' (l ++ logs) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes key).At s.clock.val logs ∧
      OnTime (tcpHostForm config.receive_bytes key) l logs s.clock.val s.clock.val ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ logs) := by
  have tuple : HasFourTuple row.state := by
    rcases opening with ⟨state, _⟩ | state <;> rw [state] <;> trivial
  have reset := rows.live_no_reset slot row active.1 active.2.1
  have matched := active.2.2.2
  have present : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? active.2.2.1
  have entryTime := inc_entries_time_le reads matched.in_names present rel.clock_inv.host_time_le
  obtain ⟨pair, hard, notTooBig, flight, mtu⟩ :=
    opening_hard_icmp_model_inputs reads rows active tuple msg v6 ie hardRead version kind code
      quote quotedSeq pos quotedSequence position inFlight
  have reports : after.reports = (icmpQuoteDisposition row msg v6 .Hard).2.reports := by
    rw [shape]
    rfl
  obtain ⟨_, _, _, before, _⟩ := rel.host_queue.pending_reports_match
  have pending : after.reports.pending = true ↔ rowPendingReports after ≠ [] := by
    cases setting : row.settings.reports with
    | Off =>
      have kept : after.reports = row.reports := by
        rw [reports]
        simp [icmpQuoteDisposition, setting]
      unfold rowPendingReports
      rw [kept]
      exact before slot row active.1
    | On =>
      let tag : conn.IcmpReport := ⟨true, v6, msg.kind, msg.code⟩
      have added : after.reports = { row.reports with icmp := tag, pending := true } := by
        rw [reports]
        simp [icmpQuoteDisposition, setting, tag]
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
  apply active_hard_icmp_rel_of_closed_slot rel reads rows timers due active opening opened
    update reportFlag adviceFlag (by rw [shape]; rfl) (by rw [shape]; rfl) (by rw [shape]; rfl)
    (by rw [shape]; rfl) (by rw [shape]; rfl) pending msg v6 ie version kind code reports
    tcp pair hard notTooBig flight lower entryTime (mtu s.clock.val false)
  dsimp only
  intro cs'
  rw [update.clock]
  exact active_hard_icmp_slot_inv
    (TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows timers due active.1)
    tuple reset msg v6 rs mask shape reportSound adviceSound sound deferred

end PassiveHardError

private theorem cold_mask_clear_deferred_bits (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) = (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) = (cm.val &&& conn.COLD_RX.val) := by
  have hand_val : ∀ a b : U8, (a.val &&& b.val) = (a.bv &&& b.bv).toNat := fun a b => by
    change a.bv.toNat &&& b.bv.toNat = (a.bv &&& b.bv).toNat
    rw [BitVec.toNat_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [hand_val]
    change ((cm.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_DEFERRED.bv).toNat = 0
    rw [BitVec.and_assoc]
    have h0 : ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_DEFERRED.bv = 0#8 := by
      simp only [conn.COLD_DEFERRED, conn.COLD_IW]; decide
    rw [h0, BitVec.and_zero]; rfl
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_TX.bv).toNat = (cm.bv &&& conn.COLD_TX.bv).toNat
    rw [BitVec.and_assoc]
    have h1 : ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_IW, conn.COLD_TX]; decide
    rw [h1]
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_RX.bv).toNat = (cm.bv &&& conn.COLD_RX.bv).toNat
    rw [BitVec.and_assoc]
    have h2 : ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_IW, conn.COLD_RX]; decide
    rw [h2]

private theorem txs_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    txs (p ++ [.closed t cause]) = txs p := by
  unfold txs; rw [List.filterMap_append]; simp [Event.tx?]

private theorem rxs_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    rxs (p ++ [.closed t cause]) = rxs p := by
  unfold rxs; rw [List.filterMap_append]; simp [Event.rx?]

private theorem ourSyns_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    ourSyns (p ++ [.closed t cause]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_closed]

private theorem peerSyns_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    peerSyns (p ++ [.closed t cause]) = peerSyns p := by
  have hfs : ∀ {α β : Type} (f : α → Option β) (xs : List α) (e : α), f e = none →
      (xs ++ [e]).findSome? f = xs.findSome? f := by
    intro _ _ f xs e he; induction xs with
    | nil => simp [he]
    | cons a rest ih => simp only [List.cons_append, List.findSome?_cons]; cases f a <;> simp [ih]
  unfold peerSyns
  rw [rxs_snoc_closed, withPrefix_snoc, hfs _ _ _ rfl]

private theorem crossingSyns_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    crossingSyns (p ++ [.closed t cause]) = crossingSyns p := by
  unfold crossingSyns
  rw [ourSyns_snoc_closed, rxs_snoc_closed]

/-! ## Case 5: Hard ICMP in `SynSent`, in-flight (`user.Conn.abort`) -/

theorem arrive_icmp_abort_syn_sent {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row : conn.Conn Bf Rn) (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (quoted_seq : U32) (pos : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hnsyn : row.send.max ≠ row.send.iss)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hqseq : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hkind_eq : msg.kind.val = (tcpErroredOf e).type)
    (hcode_eq : msg.code.val = (tcpErroredOf e).code)
    (hhard_msg :
      (v6 = false ∧ msg.kind.val = 3 ∧ (msg.code.val = 2 ∨ msg.code.val = 3)) ∨
      (v6 = true ∧ msg.kind.val = 1 ∧ (msg.code.val = 1 ∨ msg.code.val = 4)))
    (hlift : seq.lift_seq row.send.una quoted_seq = ok pos)
    (huna_le : row.send.una.val ≤ pos.val)
    (hpos_lt : pos.val < row.send.max.val)
    (rs : conn.ReopenState) (hftwf : rs.from_tw = false)
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = if row.reports.pending then true else s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        if j = at_ then ok (some (synSentAbortedRow row rs))
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    ArriveObl mem laws config key s l h now (.Upward (.Error p e)) := by
  let row2 : conn.Conn Bf Rn :=
    synSentAbortedRow row rs
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
  have hne_cl : row.state ≠ .Closed := by rw [hst]; intro hc; cases hc
  have hwf_i := hrows.slot_wf at_ row hslot
  have hf_i := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ := hf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrst_none : row.reset = conn.Reset.None := hrows.live_no_reset at_ row hslot hne_cl
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hgl : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last; exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hgl, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let x1 : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let x2 : Tagged Msg := ⟨none, none, .entry (.wire (.closed t .abort))⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let ev2 : CallsEv Msg := .host (.conn nm x2)
  let es : List (CallsEv Msg) := [ev1, ev2]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev, x2.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1, .conn nm x2] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie, .wire (.closed t .abort)] := by
    show entries (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    rfl
  have hinc'_proto : inc'.proto = inc.proto ++ [.closed t .abort] := by
    show proj (entries inc'.log) = _
    rw [hinc'_ent, proj_append2_icmp_closed]; rfl
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    inc_entries_time_le hreads hrm.in_names hinc_mem hht_le
  have hhard_ie : ie.hard = true := by
    unfold IcmpError.hard
    rw [← hv6_eq, ← hkind_eq, ← hcode_eq]
    rcases hhard_msg with ⟨hv6, hk3, hc23⟩ | ⟨hv6, hk1, hc14⟩
    · rw [hv6, hk3]; rcases hc23 with hc | hc <;> simp [hc]
    · rw [hv6, hk1]; rcases hc14 with hc | hc <;> simp [hc]
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by
    have h1 := hf_i.2.1; have hne_v : row.send.max.val ≠ row.send.iss.val := fun hv => hnsyn (UScalar.eq_of_val_eq hv)
    omega
  obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hiss_lt_max
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have hinf : ie.seqInFlight inc.agreed inc.proto = true :=
    seqInFlight_of_lift_seq (by rw [hiss_eq]; rfl) huna_eq hnxt_eq hqseq
      (by have := hf_i.1; have := hf_i.2.1; omega)
      (by have := hf_i.2.2.1; have := hf_i.2.2.2.1; have := hf_i.2.2.2.2.1; omega)
      hf_i.2.2.2.2.2.1 hlift huna_le hpos_lt
  have hphase_ss : phase inc.agreed inc.proto = .synSent := by
    rw [hrm.phase_eq]; simp [rowPhase, hst, hiss_lt_max]
  have hnla : lastAck inc.agreed inc.proto = false := by
    have := (hrm.state_sync hft).2.2.1; simp [hst] at this; exact this
  have hntw : timeWait inc.agreed inc.proto = false := by
    have := (hrm.state_sync hft).1; simp [hst] at this; exact this
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t .abort)]) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ⟨_, oldPmtu⟩, _⟩ := htrace
    have noFeedback : ∀ limit, ie.pathMtuFeedback inc.agreed (proj (entries inc.log)) limit = none := by
      intro limit
      apply icmpPathMtuFeedback_none_of_non_mtu
      · rw [← hv6_eq, ← hkind_eq]
        rcases hhard_msg with ⟨v4, _, _⟩ | ⟨_, v6kind, _⟩
        · simp [v4]
        · simp [v6kind]
      · rw [← hv6_eq, ← hkind_eq, ← hcode_eq]
        rcases hhard_msg with ⟨_, _, code⟩ | ⟨v6, _, _⟩
        · rcases code with code | code <;> simp [code]
        · simp [v6]
    apply icmpPathMtuOk_append_icmp oldPmtu t ie [.wire (.closed t .abort)]
    · intro i ti err; cases i <;> simp [List.getElem?_cons_succ]
    · dsimp only
      rw [noFeedback]
      intro ti limit
      simp
  obtain ⟨htrace', hno', hend', howed', hpab', hret', hact'⟩ :=
    endpointTraceUntimed_snoc_icmp_closed_abort
      (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened t ie htrace hrm.no_pending_obl hent_le
      hhard_ie hinf hrm.not_ended hrm.not_awaiting_rst hphase_ss hnla hntw pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun z hz => ?_, by rw [hinc'_ent]; exact htrace'⟩
    rw [List.mem_append, List.mem_cons, List.mem_singleton] at hz
    rcases hz with h0 | rfl | rfl
    · exact hev_ok z h0
    · trivial
    · trivial
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hrec_nm.2.2.2.2.2.1
    rw [hcs_nm] at hlen; simpa [totalOwn] using hlen
  have hrec_self_tcbs : (recordAt cs (toHostLog l) nm).tcbs = [inc.pair] := by
    unfold recordAt; rw [hcs_nm, htot]
    have hcur : current (init ++ [inc]) (totalOwn (init ++ [inc])) = some (inc, inc.log) := by
      rw [current_append_right init [inc] (by simp) (by rw [totalOwn_append]; omega)]
      simp [current, totalOwn_append, totalOwn_cons, totalOwn_nil, Conn.log]
    unfold stateOf; rw [hcur]
    have hne : ended (proj (entries inc.log)) = false := hrm.not_ended
    have hph : phase inc.agreed (proj (entries inc.log)) = .synSent := hphase_ss
    simp [hne, hph]
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hev1 : EvOk cs (toHostLog l) (.conn nm x1) := by
    refine ⟨inc.pair, hproto6, by rwa [← hpair_eq], ?_, fun _ h => Option.some.inj h.symm⟩
    unfold Holds; exact hrec_self_tcbs
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    refine incReopens_append_icmp_close init inc t ie .abort (by decide) hnet
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hinc'_proto, show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact htrace'.2.2.2.2.1)
      (fun r0 hr0 last hlast => ?_)
    have hr0_mem : r0 ∈ cs nm := by rw [hcs_nm]; exact List.mem_append_left _ hr0
    have hent_r0 := inc_entries_time_le hreads hrm.in_names hr0_mem hht_le
    have hlast_mem : last ∈ r0.proto := List.mem_of_getLast? hlast
    have hmem_e : ∃ e0 ∈ entries r0.log, e0.time = last.time := by
      have hgo : ∀ (tr0 : List (Entry Msg)) (ev0 : Event), ev0 ∈ proj tr0 → ∃ e0 ∈ tr0, e0.time = ev0.time := by
        intro tr0; induction tr0 with
        | nil => intro _ h0; simp [proj] at h0
        | cons a rest ih =>
          intro ev0 h0; simp only [proj, List.filterMap_cons] at h0
          cases ha : a.event? with
          | none => rw [ha] at h0; obtain ⟨e0, he0, ht0⟩ := ih ev0 h0; exact ⟨e0, List.mem_cons_of_mem _ he0, ht0⟩
          | some av =>
            rw [ha] at h0; rcases List.mem_cons.mp h0 with rfl | hr
            · refine ⟨a, List.mem_cons_self, ?_⟩
              cases a with
              | wire _ | sent _ _ | received _ _ =>
                simp [Entry.event?] at ha
                subst ha
                rfl
              | user _ uc =>
                cases uc with
                | close => simp [Entry.event?] at ha; subst ha; rfl
                | _ => simp [Entry.event?] at ha
              | _ => simp [Entry.event?] at ha
            · obtain ⟨e0, he0, ht0⟩ := ih ev0 hr; exact ⟨e0, List.mem_cons_of_mem _ he0, ht0⟩
      exact hgo (entries r0.log) last hlast_mem
    obtain ⟨e0, he0, ht0⟩ := hmem_e
    rw [← ht0]; exact hent_r0 e0 he0
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' := by
    rw [hthl]
    refine hostReads_append2_existing_conn hreads nm x1 x2 init inc hrm.in_names hcs_nm
      (fun _ => by
        show nextStart inc'.toConn = .fresh
        unfold nextStart; rw [show inc'.toConn.proto = inc'.proto from rfl, hinc'_proto]; simp)
      hreop'
      (by unfold TagOk Fits; refine ⟨fun _ h => Option.some.inj h.symm, fun _ => rfl,
            fun _ _ _ h => by simp [x1, Ev.ends] at h, by simp [x1, Ev.openCall, OpensOk]⟩)
      (by unfold TagOk Fits; refine ⟨fun _ h => by simp [x2] at h, fun h => by simp [x2, Ev.addressed] at h,
            fun _ _ _ h => by simp [x2, Ev.ends] at h, by simp [x2, Ev.openCall, OpensOk]⟩)
      hinc'_ok hev1 (fun _ _ => trivial) rfl rfl
      (fun a ha ta tb hta htb => by
        simp only [x1, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun a ha ta tb hta htb => by
        simp only [x2, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun t1 t2 h1 h2 => by
        simp only [x1, x2, Ev.time, Entry.time, Option.some.injEq] at h1 h2; subst h1; subst h2; exact Nat.le_refl _)
      (fun nm' p0 hne hp1 => by
        have hst1 : (stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1) (awaitsAt nm (toHostLog l))).tcbs = [inc.pair] := by
          rw [htot]; unfold stateOf
          rw [current_append_right init [inc'] (by simp) (by rw [totalOwn_append]; omega)]
          have hsub1 : totalOwn (init ++ [inc]) + 1 - totalOwn init = inc.own.length + 1 := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
          simp only [current, hsub1]
          have htk : (inc.own ++ [x1.ev, x2.ev]).take (inc.own.length + 1) = inc.own ++ [x1.ev] := by
            rw [List.take_append]; simp
          rw [show inc'.own = inc.own ++ [x1.ev, x2.ev] from rfl, htk]
          have hp_eq : proj (entries (inc.carried ++ (inc.own ++ [x1.ev]))) = inc.proto := by
            rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
            simp only [entries, proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
              Entry.event?, x1, List.append_nil]; rfl
          have hl_eq : listens (inc.carried ++ (inc.own ++ [x1.ev])) = listens inc.log := by
            unfold HostForm.listens
            rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
            unfold lastCall; rw [List.reverse_append, List.filterMap_append]; rfl
          simp [inc', hp_eq, hrm.not_ended, hphase_ss]
        rw [hst1] at hp1
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p0 (Ne.symm hne)
        rw [List.take_length] at hu
        exact hu (by rw [hrec_self_tcbs]; exact hp1))
      (fun nm' p0 _ hp2 => by
        have hst2 : (stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 2) (awaitsAt nm (toHostLog l))).tcbs = [] := by
          rw [htot]; unfold stateOf
          rw [current_append_right init [inc'] (by simp) (by rw [totalOwn_append]; omega)]
          have hsub2 : totalOwn (init ++ [inc]) + 2 - totalOwn init = inc'.own.length := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; simp [inc']; omega
          simp only [current, hsub2, List.take_length]
          have hend_c : ended (proj (entries (inc'.carried ++ inc'.own))) = true := by
            show ended inc'.proto = true; rw [hinc'_proto]; exact ResetProgress.ended_append _ _ |>.trans (by simp)
          simp [hend_c]
        rw [hst2] at hp2; simp at hp2)
  have hlat_eq : r.latest (l ++ es) = t := latest_append_const l es now (by simp [es]) (by
    intro e0 he0; simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> rfl)
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_append2 hRel.clock_inv.non_decreasing rfl rfl hle_lat
  have howed_eq : owedState (l ++ es) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ es) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have noUnmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ es) := by
    apply unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
    intro ev member time error eq
    subst ev
    simp [es, ev1, ev2, x1, x2] at member
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    obtain ⟨_, h2, h3, -⟩ := hRel.kept.allowed
    refine ⟨⟨⟨cs', hreads'⟩, by rwa [howed_eq], by rwa [hrep_eq], hnd', noUnmatched,
      hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, x2, xs, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading, ie]
    · rw [List.flatMap_append, hRel.kept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, x2, xs, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ es).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by
        simp [es, ev1, ev2, x1, x2, xs, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ es).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by
        simp [es, ev1, ev2, x1, x2, xs, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down])
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := fun n => by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; simp only [names, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h0 | rfl | rfl)
      · exact h0
      · exact hrm.in_names
      · exact hrm.in_names
    · exact Or.inl
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (at_ = j ∧ row2 = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, ha, _⟩ := hslot; exact ⟨n, hcnt_eq.trans hn, ha, by rw [hrow_eq at_]; simp [row2]⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := fun n => by
    have hsp : toHostLog l ++ [HostEv.conn nm x1, HostEv.conn nm x2] =
        (toHostLog l ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
    rw [hthl, hsp]
    by_cases hnn : n = nm
    · subst n; rw [awaitsAt_snoc_non_open _ _ x2 rfl, awaitsAt_snoc_non_open _ _ x1 rfl]
    · rw [awaitsAt_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrm_other : ∀ n rj c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n rj c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n rj c0 := fun n rj c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      syn_recv_listen_carried := by
        intro hs hp ht
        dsimp only
        rw [haw_eq]
        exact hm.syn_recv_listen_carried hs hp ht
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq]; exact a4, a5, by rw [hsub_ne n hne]; exact a6⟩ }
  have hrm_other_back : ∀ n rj c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n rj c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n rj c0 := fun n rj c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      syn_recv_listen_carried := by
        intro hs hp ht
        have carried := hm.syn_recv_listen_carried hs hp ht
        dsimp only at carried ⊢
        rw [haw_eq] at carried
        exact carried
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩ }
  have hact_other : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ es) j rj c0 →
      j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0 := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · exact absurd rfl hne
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hcm_bits := cold_mask_clear_deferred_bits row.cold_mask
  have hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) :=
    { key_eq := hf_k.trans hRel.clock_inv.key_eq
      non_decreasing := hnd'
      clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff]
      host_time_le := fun e0 he0 ta hta => by
        rw [hthl, List.mem_append, List.mem_cons, List.mem_singleton] at he0
        rw [hf_clk, ← ht_eq_eff]
        rcases he0 with h0 | rfl | rfl
        · exact hht_le e0 h0 ta hta
        · simp only [HostEv.time, x1, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta]
        · simp only [HostEv.time, x2, Ev.time, Entry.time, Event.time, Option.some.injEq] at hta; rw [← hta]
      owed_cap_pos := by rw [hf_o]; exact hRel.clock_inv.owed_cap_pos
      owed_cap_ok := by rw [hf_o]; exact hRel.clock_inv.owed_cap_ok
      owed_len_le := by rw [hf_o, hf_ol]; exact hRel.clock_inv.owed_len_le
      owed_start_lt := by rw [hf_o, hf_os]; exact hRel.clock_inv.owed_start_lt
      turn_bound := fun n hn hpos => by rw [hf_t]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hpos
      deferred_clock := fun hne => by rw [hf_da, hf_clk]; exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
      row_now_le := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
      row_ecn_hold_clock := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact EcnHoldClock.of_closed rfl
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le }
  have hQ' : HostQueueInv mem laws s' (l ++ es) :=
    { owed_match := by
        rw [howed_eq]
        obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
        refine ⟨ost, h1, by rw [hf_ol]; exact h2,
          fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            rw [hrst_none] at hrst; cases hrst
          · exact ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst, hm⟩
        · intro j rj ends0 sq tos hop tsp tsv tse hsj hrst
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [show row2.reset = row.reset from rfl, hrst_none] at hrst; cases hrst
          · exact h6 j rj ends0 sq tos hop tsp tsv tse hsj hrst
      deferred_rows_sync := fun ⟨j, rj, hsj, hst', hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd rfl hst'
        · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst', hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd rfl hne
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
      deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
      reports_owed_sound := fun hf j rj hsj => by
        rw [hf_ro] at hf
        have hpend_f : row.reports.pending = false := by
          cases hp0 : row.reports.pending <;> simp [hp0] at hf ⊢
        have hro_f : s.reports_owed = false := by simpa [hpend_f] using hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hpend_f
        · exact hRel.host_queue.reports_owed_sound hro_f j rj hsj
      advice_owed_sound := fun hf j rj hsj => by
        rw [hf_ao] at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.advice_owed_sound hf at_ row hslot
        · exact hRel.host_queue.advice_owed_sound hf j rj hsj
      pending_reports_match := by
        rw [hrep_eq]
        obtain ⟨prs, hp1, hp2, hp3, hp4⟩ := hRel.host_queue.pending_reports_match
        refine ⟨prs, hp1, hp2, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hp3 at_ row hslot
          · exact hp3 j rj hsj
        · intro n rep0; rw [hp4 n rep0]; constructor
          · rintro ⟨j, rj, hsj, hid, hmem⟩
            by_cases hja : j = at_
            · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              exact ⟨at_, row2, (hslot_cases at_ row2).mpr (Or.inl ⟨rfl, rfl⟩), hid, hmem⟩
            · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hmem⟩
          · rintro ⟨j, rj, hsj, hid, hmem⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨at_, row, hslot, hid, hmem⟩
            · exact ⟨j, rj, hsj, hid, hmem⟩ }
  have hlistenClean : ∀ n ∈ names (toHostLog (l ++ es)),
      Uniq.AllListenStartClean (cs' n) := by
    intro n named c0 member next
    have oldNamed := (hnames_iff n).mp named
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hrows.listen_start_clean nm oldNamed c0
          (by rw [hcs_nm]; exact List.mem_append_left _ previous) next
      · simp [nextStart, hinc'_proto] at next
    · simp only [cs', same, ↓reduceIte] at member
      exact hrows.listen_start_clean n oldNamed c0 member next
  have hRows' : RowsInv mem laws config key s' cs' (l ++ es) :=
    { count_ok := by obtain ⟨n, hn, hle⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans hn, hle⟩
      listen_start_clean := hlistenClean
      gen_mono := fun j rj g hsj hmem => by
        rw [hnames_iff] at hmem
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.gen_mono at_ row g hslot hmem
        · exact hrows.gen_mono j rj g hsj hmem
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · obtain ⟨htx, hrx⟩ := hrows.cold_mask_sound at_ row hslot
          constructor
          · intro h1
            rw [show row2.cold_mask = row.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) from rfl, hcm_bits.2.1]
            apply htx
            simp only [coldTx, row2, synSentAbortedRow, Bool.or_eq_true] at h1 ⊢
            rcases h1 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · simp at h
            · simp at h
            · exact Or.inr h
          · intro h2
            rw [show row2.cold_mask = row.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) from rfl, hcm_bits.2.2]
            apply hrx
            simp only [coldRx, row2, synSentAbortedRow, Bool.or_eq_true] at h2 ⊢
            rcases h2 with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
            · exfalso; exact absurd h (by simp [hftwf])
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
        · exact hrows.cold_mask_sound j rj hsj
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd rfl hne
        · exact hrows.live_no_reset j rj hsj hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd rfl hne
        · exact hrows.live_no_close_report j rj hsj hne
      est_fin_none := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · intro established; cases established
        · exact hrows.est_fin_none j rj hsj
      est_recv_fin := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · intro established; cases established
        · exact hrows.est_recv_fin j rj hsj
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.rx_shift_eq at_ row hslot
        · exact hrows.rx_shift_eq j rj hsj
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.retrans_limits_wf at_ row hslot
        · exact hrows.retrans_limits_wf j rj hsj
      syn_una_iss_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim hft0
        · exact hrows.syn_una_iss_sync j rj hsj hft0
      ts_offset_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim hft0
        · exact hrows.ts_offset_sync j rj hsj hft0
      receive_shift_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim hft0
        · exact hrows.receive_shift_sync j rj hsj hft0
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · refine ⟨fun _ => hf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (fun h => by cases h), (fun h => by cases h)⟩
        · exact hrows.pre_sync_clean j rj hsj
      send_max_le_buf := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim hft0
        · exact hrows.send_max_le_buf j rj hsj hft0
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
          · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
      all_syns_ws := fun n hn c0 hc0 hnc => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
          · have hcs_eq : crossingSyns inc'.proto = crossingSyns inc.proto := by
              rw [hinc'_proto]; exact crossingSyns_snoc_closed inc.proto t .abort
            have hos_eq : ourSyns inc'.proto = ourSyns inc.proto := by
              rw [hinc'_proto]; exact ourSyns_snoc_closed inc.proto t .abort
            have hps_eq : peerSyns inc'.proto = peerSyns inc.proto := by
              rw [hinc'_proto]; exact peerSyns_snoc_closed inc.proto t .abort
            rw [hcs_eq] at hnc; rw [hos_eq, hps_eq]
            exact hrows.all_syns_ws nm hn inc hinc_mem hnc
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n hn c0 hc0 hnc
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · refine ⟨?_, ?_, hwf_i.2.2.1, hwf_i.2.2.2.1, hwf_i.2.2.2.2.1, hwf_i.2.2.2.2.2.1,
            hwf_i.2.2.2.2.2.2.1, ?_,
            hwf_i.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.1,
            hwf_i.2.2.2.2.2.2.2.2.2.2.1, hwf_i.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, (fun h => by cases h), (fun h => False.elim h)⟩
          · -- RingWf row2.recv.buffer (start = 0, len = 0)
            exact ⟨hwf_i.1.1, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩
          · -- RingWf row2.send.buffer (start = 0, len = 0)
            exact ⟨hwf_i.2.1.1, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩
          · -- RunsInv row2.recv.early (len = 0)
            refine ⟨Nat.zero_le _, by simp [TcpLayerSackInv.boardOf, SackRecovery.Apart, row2, synSentAbortedRow],
              by simp [TcpLayerSackInv.boardOf, row2, synSentAbortedRow]⟩
          · -- row2.state = .Closed
            intro _
            refine ⟨by simp [row2, synSentAbortedRow, hrst_none], by simp [row2, synSentAbortedRow, conn.Timers.NONE], hcm_bits.1⟩
        · have hwf := hrows.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hl; obtain ⟨hw, c0, hgl, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨hw, c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
          · intro hft0
            obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, c0, hgl, hm, hgp⟩ :=
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
            exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        rw [hnames_iff] at hn
        have hht' : ∀ e0 ∈ toHostLog (l ++ es), ∀ ta, e0.time = some ta → ta ≤ t := fun e0 he0 ta hta => by
          have := hClk'.host_time_le e0 he0 ta hta; rwa [hf_clk, ← ht_eq_eff] at this
        have hCl' : Uniq.AllReopenClean (cs' n) := fun c1 hc1 y m hcar => by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc1
            rcases hc1 with hi | rfl
            · exact hrows.reopen_no_syn_data nm hn c1 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
            · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
          · simp only [cs', hnn, ↓reduceIte] at hc1; exact hrows.reopen_no_syn_data n hn c1 hc1 y m hcar
        by_cases hself : n = nm ∧ c0 = inc'
        · obtain ⟨rfl, rfl⟩ := hself
          have hend_inc' : ended inc'.proto = true := by
            rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact hend'
          refine ⟨hend_inc', ⟨net, hnet, by rw [hinc'_ent]; exact htrace',
              by rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact howed',
              by rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact hpab',
              fun _ => hend_inc', by rw [hinc'_ent]; exact hno',
              fun _ => Or.inr hend_inc', fun _ => hend_inc',
              by rw [hinc'_ent]; exact hret', by rw [hinc'_ent]; exact hact'⟩, fun hrec' => ?_⟩
          rw [hlat_eq] at hrec'
          have hws' : Uniq.SynsWsConsistent inc'.proto := fun hnc => by
            have hcs_eq : crossingSyns inc'.proto = crossingSyns inc.proto := by
              rw [hinc'_proto]; exact crossingSyns_snoc_closed inc.proto t .abort
            have hos_eq : ourSyns inc'.proto = ourSyns inc.proto := by
              rw [hinc'_proto]; exact ourSyns_snoc_closed inc.proto t .abort
            have hps_eq : peerSyns inc'.proto = peerSyns inc.proto := by
              rw [hinc'_proto]; exact peerSyns_snoc_closed inc.proto t .abort
            rw [hcs_eq] at hnc; rw [hos_eq, hps_eq]
            exact hrows.all_syns_ws nm hn inc hinc_mem hnc
          have hack' := Uniq.ackDeadlinesOkCalls_of_recoverable hreads' hht' hrec' ((hnames_iff nm).mpr hn) hCl'
            (hlistenClean nm ((hnames_iff nm).mpr hn)) hc0 hws'
          have hval' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc'.agreed inc'.proto := by
            rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact htrace'.2.2.2.2.1
          exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls hval' hend_inc' hack'⟩
        · have hc0_old : c0 ∈ cs n := by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hi | rfl
              · rw [hcs_nm]; exact List.mem_append_left _ hi
              · exact False.elim (hself ⟨rfl, rfl⟩)
            · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
          have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
            rintro ⟨j, rj, hsj, hne_j, hid, hm_j⟩
            by_cases hja : j = at_
            · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              subst hid
              simp only [cs', show slotRecordId at_ row = nm from rfl, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hi | rfl
              · have hlink := hrec_nm.2.1; rw [hcs_nm, List.map_append, List.map_singleton] at hlink
                have hend_init : ∀ (bef : Option (Conn Msg)) (xs0 : List (Conn Msg)) (z : Conn Msg),
                    Linked bef (xs0 ++ [z]) → ∀ a ∈ xs0, ended a.proto = true := by
                  intro bef xs0 z hl
                  induction xs0 generalizing bef with
                  | nil => intro _ ha; cases ha
                  | cons u us ih =>
                    cases us with
                    | nil => simp only [List.cons_append, List.nil_append, Linked] at hl; intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hl.1.1
                    | cons v vs => simp only [List.cons_append, Linked] at hl; intro a ha; rcases List.mem_cons.mp ha with rfl | hr; exact hl.1.1; exact ih (some u) hl.2 a hr
                have he := hend_init none (init.map Inc.toConn) inc.toConn hlink c0.toConn (List.mem_map.mpr ⟨c0, hi, rfl⟩)
                exact absurd he (by simp [Inc.toConn, hm_j.not_ended])
              · exact hself ⟨rfl, rfl⟩
            · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_j, hid,
                hrm_other _ _ _ (hid ▸ hslot_ne_nm j rj hja hsj) hm_j⟩
          obtain ⟨hend, hrest, _⟩ := hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
          refine ⟨hend, hrest, fun hrec' => ?_⟩
          rw [hlat_eq] at hrec'
          have hack' := Uniq.ackDeadlinesOkCalls_of_recoverable hreads' hht' hrec' ((hnames_iff n).mpr hn) hCl'
            (hlistenClean n ((hnames_iff n).mpr hn)) hc0
            (hrows.all_syns_ws n hn c0 hc0_old)
          obtain ⟨net0, _, htr0, _⟩ := hrest
          exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls htr0.2.2.2.2.1 hend hack'⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · exact False.elim hft1
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact False.elim hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · cases hl1
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · cases hl2
          · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        obtain ⟨hja, ha0⟩ := hact_other j rj c0 ha
        have hne_id := hslot_ne_nm j rj hja ha0.1
        obtain ⟨s1, s2, s3, pre, prev, hcs_eq, history, saved, savedSeat⟩ :=
          hrows.reopen_saved_sync j rj c0 ha0 hftw
        exact ⟨s1, s2, s3, pre, prev, by simp [cs', hne_id, hcs_eq],
          by simpa [cs', hne_id] using history, saved, savedSeat⟩ }
  have hNb' : NotBeforeInv mem laws s' cs' (l ++ es) :=
    { rto_floor := fun j rj c0 ha hne => hnb.rto_floor j rj c0 (hact_other j rj c0 ha).2 hne
      persist_at_una := fun j rj c0 ha =>
        (hnb.persist_at_una j rj c0 (hact_other j rj c0 ha).2).clock_mono
          (by rw [hf_clk]; exact hclk_le)
      persist_floor := fun j rj c0 ha hne => hnb.persist_floor j rj c0 (hact_other j rj c0 ha).2 hne
      time_wait_exact := fun j rj c0 ha htw => hnb.time_wait_exact j rj c0 (hact_other j rj c0 ha).2 htw
      time_wait_only := fun j rj hsj hntw => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact ⟨by simp [row2, synSentAbortedRow, conn.Timers.NONE], rfl⟩
        · exact hnb.time_wait_only j rj hsj hntw
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd rfl hne
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd (by simp [row2, synSentAbortedRow, conn.Timers.NONE]) hne
        · exact hnb.idle_positive_and_eligible j rj hsj hne
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · refine ⟨by simp [row2, synSentAbortedRow, conn.Timers.NONE], fun _ => rfl,
            fun _ => ⟨rfl, rfl, rfl⟩,
            fun _ => ⟨by simp [row2, synSentAbortedRow, keepAliveDeadline],
              by simp [row2, synSentAbortedRow, userTimeoutDeadline]⟩⟩
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · simp [row2, synSentAbortedRow, conn.Timers.NONE]
        · exact hnb.timers_wake_eq j rj hsj }
  have hDue' : DueInv mem laws s' cs' (l ++ es) :=
    { owed_conn_replies := fun j rj c0 ha hne => hdue.owed_conn_replies j rj c0 (hact_other j rj c0 ha).2 hne
      fin_queued_ready := fun j rj c0 ha h1 h2 h3 =>
        hdue.fin_queued_ready j rj c0 (hact_other j rj c0 ha).2 h1 h2 h3
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        exact (hdue.active_open_syn_due j rj c0 (hact_other j rj c0 ha).2 hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by omega)⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx (hact_other j rj c0 ha).2 hidx hna hno
        refine ⟨a1, a2, a3, ?_⟩
        rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
        · exact Or.inl d1
        · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
        · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rw [hf_clk]
        obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 (hact_other j rj c0 ha).2 heo
        exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        exact (hdue.unacked_retransmit_armed j rj c0 (hact_other j rj c0 ha).2 hlt).imp id
          (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rw [hf_clk]
        obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b (hact_other j rj c0 ha).2 hpw hlen
        exact ⟨fun hu => (h1 hu).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
               fun hu => (h2 hu).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hdue.fin_queued_progress j rj c0 (hact_other j rj c0 ha).2 hq with d1 | d2 | d3 | d4
        · exact Or.inl d1
        · exact Or.inr (Or.inl d2)
        · exact Or.inr (Or.inr (Or.inl d3))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hdue.unsent_progress j rj c0 (hact_other j rj c0 ha).2 hft0 hns hlen huna with d1 | d2 | d3
        · exact Or.inl d1
        · exact Or.inr (Or.inl d2)
        · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [show row2.reset = row.reset from rfl, hrst_none] at hnr; exact absurd rfl hnr
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        obtain ⟨hp1, hp2⟩ := hdue.pending_report_pullable j rj c0 (hact_other j rj c0 ha).2 hnp
        refine ⟨hp1, ?_⟩
        rw [hf_ro]; cases row.reports.pending <;> simp [hp2] }
  have hRel' : TcpTopRel mem laws config key s' (l ++ es) (h ++ xs) :=
    { kept := hKept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hreads', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hthl]
        exact hRel.no_wire_close.append
          ((NoWireClose.conn (by intro _ equal; cases equal)).append
            (NoWireClose.conn (by intro _ equal; cases equal)))
      open_first := by
        rw [hthl]
        exact hRel.open_first.append
          ((NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)).append
            (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))) }
  have hAt : r.At t es := fun e0 he0 ta hta => by
    simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> (simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev1, ev2, x1, x2,
      CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact hta.symm)
  have hOT : OnTime r l es t t := by
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows (by rw [ht_eq_eff]; exact hclk_le) hrec
    -- Every `needsAck` arrival in `inc.proto` is ALREADY acked (by `DueInv.ack_deadline_armed`, since `row.state = .SynSent`)!
    have hinc'_ack_fin : AckDeadlinesOkCalls (l ++ es) nm inc'.agreed inc'.proto ∧
        FinishedAckOkCalls (l ++ es) nm inc'.agreed inc'.proto := by
      have hact_self : ActiveRowInc mem laws s cs l at_ row inc := ⟨hslot, hne_cl, hinc_last, hrm⟩
      have hno_unacked : ∀ idx rx, inc.proto[idx]? = some (.received rx) →
          needsAck inc.agreed (inc.proto.take idx) rx = true →
          ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
            acksRx inc.agreed (inc.proto.take idx) rx tx = true := by
        intro idx rx hi hna
        by_contra hno
        have hno' : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
            acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
          intro k tx hik hk
          cases ha : acksRx inc.agreed (inc.proto.take idx) rx tx with
          | false => rfl
          | true => exact False.elim (hno ⟨k, tx, hik, hk, ha⟩)
        exact absurd hst (hdue.ack_deadline_armed at_ row inc idx rx hact_self hi hna hno').2.2.1
      have hval' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc'.agreed inc'.proto := by
        rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact htrace'.2.2.2.2.1
      have hack_inc' : AckDeadlinesOkCalls (l ++ es) nm inc'.agreed inc'.proto := by
        rw [hinc'_proto]
        intro idx j rx hij hi hna ⟨e0, hj, hge⟩
        have hilt : idx < inc.proto.length := by
          have hl : idx < (inc.proto ++ [Event.closed t .abort]).length := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hl
          by_contra hge_i
          have heq : idx = inc.proto.length := by omega
          subst heq; simp at hi
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hna ⊢
        by_cases hjlt : j < inc.proto.length
        · rw [List.getElem?_append_left hjlt] at hj
          rcases hack_l nm hrm.in_names inc hinc_mem idx j rx hij hi hna ⟨e0, hj, hge⟩ with
            ⟨k, tx, hik, hkj, hk, hkt, hacks⟩ | hdef
          · exact Or.inl ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hk, hkt, hacks⟩
          · exact Or.inr (ackDeferredBelow_append_right hdef)
        · have hjlen : j < inc.proto.length + 1 := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
          have hjeq : j = inc.proto.length := by omega
          subst hjeq; simp at hj; subst hj
          rcases hlive_l at_ row inc hact_self idx rx hi hna with
            ⟨k, tx, hik, hk, htm, hacks⟩ | hlt_t | hdef
          · have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
            rcases htm with hkt | hdef
            · exact Or.inl ⟨k, tx, hik, hklt, by rw [List.getElem?_append_left hklt]; exact hk, hkt, hacks⟩
            · exact Or.inr (ackDeferredBelow_append_right hdef)
          · simp [Event.time] at hge; omega
          · exact Or.inr (ackDeferredBelow_append_right hdef)
      exact ⟨hack_inc', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls hval'
        (by rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact hend') hack_inc'⟩
    refine recoverable_of_rel_at hClk' hQ' hreads' hRows' (t := t)
      (by rw [hf_clk, ht_eq_eff]) ?_ ?_ ?_ noUnmatched
    · intro n hn c0 hc0
      rw [hnames_iff] at hn
      by_cases hnn : n = nm
      · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hi | rfl
        · exact ackDeadlinesOkCalls_append_right (hack_l nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi))
        · exact hinc'_ack_fin.1
      · simp only [cs', hnn, ↓reduceIte] at hc0
        exact ackDeadlinesOkCalls_append_right (hack_l n hn c0 hc0)
    · intro n hn c0 hc0 hna'
      have hend := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
      rw [hnames_iff] at hn
      by_cases hself : n = nm ∧ c0 = inc'
      · obtain ⟨rfl, rfl⟩ := hself; exact hinc'_ack_fin.2
      · have hc0_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hi
            · exact False.elim (hself ⟨rfl, rfl⟩)
          · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
        have hna_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hm⟩; rw [hm.not_ended] at hend; cases hend
        exact finishedAckOkCalls_append_right (hfin_l n hn c0 hc0_old hna_old)
    · intro j rj c0 ha idx rx hidx hna
      obtain ⟨_, ha0⟩ := hact_other j rj c0 ha
      rcases hlive_l j rj c0 ha0 idx rx hidx hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
      · exact Or.inl ⟨k, tx, hik, hk, htm.imp id ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  exact ⟨.Done, s', harr, trivial, Or.inl ⟨es, hRel', hAt, hOT, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩

#print axioms arrive_icmp_abort_syn_sent

/-! ## Top-level ICMP Arrival Obligation (`arrive_icmp_records`, `arrive_icmp_plus`) -/

/-- Compose the native call's clock step with the selected ICMP report step. -/
theorem arrive_icmp_clocked_report {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (rel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (timers : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (clock : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (effective : eff.val = max s.clock.val now.val)
    (report : Tcp.report mem { s with clock := eff } e = ok s')
    (reportStep :
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let clockedLog := l ++ [CallsEv.clockTick t]
      TcpTopRel mem laws config key { s with clock := eff } clockedLog h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog clockedLog) cs →
      RowsInv mem laws config key { s with clock := eff } cs clockedLog →
      NotBeforeInv mem laws { s with clock := eff } cs clockedLog →
      DueInv mem laws { s with clock := eff } cs clockedLog →
        ∃ es, TcpTopRel mem laws config key s' (clockedLog ++ es)
            (h ++ [.below (.Upward (.Error p e))]) ∧
          r.At t es ∧ OnTime r clockedLog es t t ∧
          TcpLayerTopRowsInvPlus.RecordsStep mem laws config key { s with clock := eff } cs s'
            (clockedLog ++ es)) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now
      (.Upward (.Error p e)) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have advance : (if now > s.clock then { s with clock := now } else s) =
      { s with clock := eff } := by
    by_cases moves : now > s.clock
    · have earlier : s.clock.val < now.val := moves
      have eq : now = eff := UScalar.eq_of_val_eq (by omega)
      rw [ite_eq_left moves, eq]
    · have earlier : now.val ≤ s.clock.val := Nat.le_of_not_gt moves
      have eq : s.clock = eff := UScalar.eq_of_val_eq (by omega)
      simp only [moves, ↓reduceIte, ← eq]
  obtain ⟨clockRel, atTick, onTick, clockReads, clockRows, clockTimers, clockDue⟩ :=
    TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now []
      (by simp [tookBelow]) (by simp [tookAbove]) rfl rfl rel reads rows timers due
  simp only [List.append_nil, advance] at clockRel clockRows clockTimers clockDue
  obtain ⟨es, final, atReport, onReport, records⟩ :=
    reportStep clockRel clockReads clockRows clockTimers clockDue
  have ran : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s') := by
    simp only [tcpTakes,
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive,
      clock, bind_ok, uncurry_apply_pair]
    rw [report, bind_ok]
  have logs : l ++ ([.clockTick t] ++ es) = (l ++ [.clockTick t]) ++ es := by simp
  refine ⟨.Done, s', ran, trivial, Or.inl ⟨[.clockTick t] ++ es, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [logs]
    exact final
  · obtain ⟨cs', reads', rows', timers', due', step⟩ := records
    rw [logs]
    exact ⟨cs', reads', rows', timers', due', fun hold =>
      step (TcpLayerTopRowsInvPlus.recordsInv_of_rows_eq hold rfl)⟩
  · intro event present stamped he
    rcases List.mem_append.mp present with tick | localReport
    · exact atTick event tick stamped he
    · exact atReport event localReport stamped he
  · intro recoverable
    rw [← List.append_assoc]
    exact onReport (onTick recoverable)
  · intro held
    cases held
  · intro x up
    cases up

#print axioms arrive_icmp_clocked_report

/-- Read the length and header size passed to native IPv4 path MTU processing. -/
private theorem quoted_path_mtu_header (orig : Slice U8) (v6 : Bool) (long : 4 ≤ orig.val.length) :
    ∃ total ihl : U16,
      (if v6 then ok (0#u16, 0#u16)
       else
         if Slice.len orig >= 4#usize then do
           let i3 ← Slice.index_usize orig 2#usize
           let i4 ← lift (core.convert.num.FromU16U8.from i3)
           let i5 ← i4 <<< 8#i32
           let i6 ← Slice.index_usize orig 3#usize
           let i7 ← lift (core.convert.num.FromU16U8.from i6)
           let i8 ← lift (i5 ||| i7)
           let i9 ← Slice.index_usize orig 0#usize
           let i10 ← lift (i9 &&& 15#u8)
           let i11 ← lift (core.convert.num.FromU16U8.from i10)
           let i12 ← i11 * 4#u16
           ok (i8, i12)
         else ok (0#u16, 0#u16)) = ok (total, ihl) ∧
      (v6 = false →
        total.val = be16At (tcpOcts orig.val) 2 ∧
        ihl.val = 4 * (byteAt (tcpOcts orig.val) 0 % 16)) := by
  cases v6 with
  | true => exact ⟨0#u16, 0#u16, rfl, by intro impossible; cases impossible⟩
  | false =>
    have enough : Slice.len orig ≥ 4#usize := by
      change (4#usize).val ≤ (Slice.len orig).val
      rw [Slice.len_val, Slice.length]
      exact long
    simp only [Bool.false_eq_true, ↓reduceIte, enough, true_implies]
    obtain ⟨hi, hiRun, hiVal⟩ :=
      ok_of_spec (Slice.index_usize_spec orig 2#usize (by simp [Slice.length]; omega))
    obtain ⟨lo, loRun, loVal⟩ :=
      ok_of_spec (Slice.index_usize_spec orig 3#usize (by simp [Slice.length]; omega))
    obtain ⟨first, firstRun, firstVal⟩ :=
      ok_of_spec (Slice.index_usize_spec orig 0#usize (by simp [Slice.length]; omega))
    obtain ⟨total, totalRun, totalVal⟩ := quoted_be16_val hi lo
    simp only [lift, bind_ok] at totalRun
    obtain ⟨shift, shiftRun, totalShape⟩ := TcpLayerScoreboard.bind_ok_inv totalRun
    have mask : (first &&& 15#u8).val = first.val % 16 := by
      rw [UScalar.val_and]
      change (first.val &&& (2 ^ 4 - 1)) = first.val % 16
      rw [Nat.and_two_pow_sub_one_eq_mod]
    have mask16 : (core.convert.num.FromU16U8.from (first &&& 15#u8)).val = first.val % 16 := by
      unfold core.convert.num.FromU16U8.from
      change ((BitVec.setWidth 16 (first &&& 15#u8).bv).toNat) = _
      rw [BitVec.toNat_setWidth]
      change ((first &&& 15#u8).val % 2 ^ 16) = _
      rw [mask, Nat.mod_eq_of_lt (by have := Nat.mod_lt first.val (by decide : 0 < 16); omega)]
    obtain ⟨ihl, ihlRun, ihlVal⟩ := ok_of_spec
      (UScalar.mul_spec (x := core.convert.num.FromU16U8.from (first &&& 15#u8))
        (y := 4#u16) (by rw [mask16]; have := Nat.mod_lt first.val (by decide : 0 < 16); scalar_tac))
    refine ⟨total, ihl, ?_, ?_, ?_⟩
    · rw [hiRun, bind_ok, lift, bind_ok, shiftRun, bind_ok, loRun, bind_ok,
        lift, bind_ok, lift, bind_ok]
      have shape := ok_inj totalShape
      rw [shape, firstRun, bind_ok, lift, bind_ok, lift, bind_ok, ihlRun, bind_ok]
    · change hi = orig.val[2] at hiVal
      change lo = orig.val[3] at loVal
      rw [be16At, show (2 : Nat) + 1 = 3 from rfl,
        byteAt_tcpOcts (by omega : 2 < orig.val.length), byteAt_tcpOcts (by omega : 3 < orig.val.length)]
      change total.val = orig.val[2].val * 256 + orig.val[3].val
      simpa only [hiVal, loVal] using totalVal
    · change first = orig.val[0] at firstVal
      rw [byteAt_tcpOcts (by omega : 0 < orig.val.length), ← firstVal, ihlVal, mask16]
      change first.val % 16 * 4 = 4 * (first.val % 16)
      exact Nat.mul_comm _ _

/-- Read the selected native PMTU write and separate it from the optional congestion window rescale. -/
private theorem selected_too_big_native_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row reduced after : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (path : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (capped : if reduced.congestion.mss < row.congestion.mss ∧
        reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64 then
        ∃ cwnd : U64,
          cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val ∧
            after = { reduced with incarnation.congestion := { reduced.congestion with cwnd := cwnd } }
        else after = reduced) :
    (reduced = row ∨ ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
      PathMtuWrite row reduced reported.val
        (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
        (match row.agreed.stamps with | .Off => 0 | .On => 12)) ∧
    after.reports = row.reports ∧ after.state = row.state ∧ after.ends = row.ends ∧
    after.send = row.send ∧ after.soft_error = row.soft_error ∧
    after.agreed = reduced.agreed ∧ after.send_cold = reduced.send_cold ∧
    after.congestion.mss = reduced.congestion.mss ∧ (row.owes = true → after.owes = true) ∧
    (row.state ≠ .SynReceived → after.congestion.cwnd.val ≤ row.congestion.cwnd.val) ∧
    after.congestion.ssthresh = row.congestion.ssthresh ∧
    after.congestion.mss.val ≤ row.congestion.mss.val := by
  obtain ⟨computed, run, observed⟩ := path_mtu_exact_spec bR bM eR eM row mtu total ihl
  have same := ok_inj (run.symm.trans path)
  subst computed
  have stable : reduced.reports = row.reports ∧ reduced.state = row.state ∧
      reduced.ends = row.ends ∧ reduced.send = row.send ∧ reduced.soft_error = row.soft_error ∧
      (row.owes = true → reduced.owes = true) ∧
      reduced.congestion.cwnd.val ≤ row.congestion.cwnd.val ∧
      reduced.congestion.ssthresh = row.congestion.ssthresh ∧
      reduced.congestion.mss.val ≤ row.congestion.mss.val := by
    rcases observed with rfl | ⟨_, _, write⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _, rfl, Nat.le_refl _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, mssBound, _, _, keepOwed, window, shape⟩ := write
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, window.cwnd_le, ?_, ?_⟩ <;> rw [shape]
      · exact keepOwed
      · exact mssBound
  obtain ⟨reports, state, ends, send, soft, owes, window, threshold, mssBound⟩ := stable
  refine ⟨observed, ?_⟩
  split at capped
  · rename_i adjusted
    obtain ⟨cwnd, scaled, rfl⟩ := capped
    have smaller : reduced.congestion.mss.val < row.congestion.mss.val := adjusted.1
    have positive : 0 < row.congestion.mss.val := Nat.zero_lt_of_lt smaller
    have shrunk (_notSyn : row.state ≠ .SynReceived) : cwnd.val ≤ row.congestion.cwnd.val := by
      calc
        cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val /
            row.congestion.mss.val := scaled
        _ ≤ reduced.congestion.cwnd.val * row.congestion.mss.val /
            row.congestion.mss.val :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_of_lt smaller))
        _ ≤ row.congestion.cwnd.val := by
          rwa [Nat.mul_comm, Nat.mul_div_cancel_left _ positive]
    exact ⟨reports, state, ends, send, soft, rfl, rfl, rfl, owes, shrunk, threshold, mssBound⟩
  · subst after
    exact ⟨reports, state, ends, send, soft, rfl, rfl, rfl, owes,
      (fun _ => window), threshold, mssBound⟩

private theorem path_reduction_no_congestion_before_established {M Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    {t limit : Nat} {ie : IcmpError M}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (preEstablished : established a (proj tr) ≠ true) :
    congestionNow (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) = none := by
  have pending : established a (proj tr) = false := Bool.eq_false_iff.mpr preEstablished
  have noneBefore := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
    trace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pending tr.length
  rw [List.take_length] at noneBefore
  rw [show tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)] =
    (tr ++ [.icmp t ie]) ++ [.wire (.pathMtuReduced t limit)] by simp [List.append_assoc]]
  rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intros; intro h; cases h)
      (by intros; intro h; cases h),
    TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intros; intro h; cases h)
      (by intros; intro h; cases h)]
  exact noneBefore

#print axioms path_reduction_no_congestion_before_established

private theorem congestion_record_after_path_reduction {M : Type}
    (cfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry M))
    (t limit : Nat) (ie : IcmpError M) (previous current : CongestionVars)
    (before : congestionNow tr = some previous)
    (window : current.cwnd ≤ previous.cwnd) (threshold : current.ssthresh ≤ previous.ssthresh)
    (smssCapOk : current.smss ≤ smssCap cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]))
    (smss : current.smss ≤ previous.smss) :
    CongestionRecordOk cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) current := by
  let afterIcmp := tr ++ [Entry.icmp t ie]
  let reduction : Entry M := .wire (.pathMtuReduced t limit)
  have shape : tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)] = afterIcmp ++ [reduction] := by
    simp [afterIcmp, reduction, List.append_assoc]
  have previousAt : congestionNow (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) = some previous := by
    rw [shape, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (fun time fields h => by
        change Entry.wire (.pathMtuReduced t limit) = Entry.congestion time fields at h
        cases h)
      (fun time fields h => by
        change Entry.wire (.pathMtuReduced t limit) = Entry.idleRestart time fields at h
        cases h)]
    exact (TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong tr (.icmp t ie)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans before
  have trigger : lastTrigger (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) =
      some (afterIcmp.length, reduction) := by
    rw [shape]
    exact TcpLayerTopDataProcTail.lastTrigger_append_head_react afterIcmp reduction [] rfl
      (fun _ h => by cases h)
  have tail : (tr ++ [Entry.icmp t ie, Entry.wire (.pathMtuReduced t limit)]).drop
      (afterIcmp.length + 1) = [] := by
    rw [shape]
    exact TcpLayerTopDataProcTail.drop_append_head_react afterIcmp reduction []
  refine ⟨?_, smssCapOk, ?_⟩
  · unfold CongestionStepOk
    rw [previousAt]
    refine ⟨Or.inl threshold, ?_⟩
    rw [trigger]
    dsimp only
    rw [tail]
    exact ⟨window, threshold⟩
  · intro old known
    have same := Option.some.inj (known.symm.trans previousAt)
    subst old
    exact Or.inl smss

private theorem path_reduction_congestion_trace {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t limit : Nat) (ie : IcmpError M)
    (previous current : CongestionVars)
    (before : congestionNow tr = some previous)
    (window : current.cwnd ≤ previous.cwnd)
    (time : ∀ entry ∈ tr, entry.time ≤ t)
    (record : CongestionRecordOk (cfgOf secret) net a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) current)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) reopened)
    (pending : NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) reopened) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      ((tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) ++ [.congestion t current]) reopened ∧
    NoPendingEndpointObligations cfg a
      ((tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) ++ [.congestion t current]) reopened := by
  let path : List (Entry M) := tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]
  have pathLength : path.length = tr.length + 2 := by simp [path]
  have afterIcmp : path = (tr ++ [.icmp t ie]) ++ [.wire (.pathMtuReduced t limit)] := by
    simp [path, List.append_assoc]
  have lastWire : path[tr.length + 1]? = some (.wire (.pathMtuReduced t limit)) := by
    rw [afterIcmp, List.getElem?_append_right (by simp)]
    simp
  have earlierBurst (j : Nat) (x : Rx) (m : RecvMore)
      (received : path[j]? = some (.received x m)) : reactionEnd path j < path.length := by
    have index := (List.getElem?_eq_some_iff.mp received).1
    have earlier : j < tr.length + 1 := by
      by_contra late
      have same : j = tr.length + 1 := by omega
      rw [same, lastWire] at received
      cases received
    have stop := TcpLayerTopDataRfcReactTrace.reactionEnd_le_of_nonReaction earlier lastWire rfl
    omega
  have prior : congestionNow path = some previous := by
    rw [afterIcmp, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)]
    exact (TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong tr (.icmp t ie)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans before
  refine ⟨?_, TcpLayerTopDataGeneralGoReactCong.noPending_snoc_reaction pending rfl⟩
  rcases pending with ⟨reset, close, _, report, closeCall, r2, _, _, _, _, userTo, _⟩
  apply TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
    (e := .congestion t current)
  · exact Or.inr (Or.inl ⟨t, current, rfl⟩)
  · exact trace
  · intro entry member
    change entry ∈ path at member
    rcases List.mem_append.mp member with member | member
    · exact time entry member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact Nat.le_refl _
  · intro i last
    exact ⟨fun x m found action => False.elim (by have := reset i x m found action; omega),
      fun time cause found finished => False.elim (by have := close i time cause found finished; omega)⟩
  · intro i time ic last found soft flight enabled
    have := report i time ic found soft flight enabled
    omega
  · intro i time last found y earliest retries bound reached unanswered
    have := r2 i time found y earliest retries bound reached unanswered
    omega
  · exact closeCall
  · exact userTo
  · intro i time last found _
    have pathClosed : path[i]? = some (.wire (.closed time .timeout)) := found
    change i + 1 = path.length at last
    have tailIndex : i = tr.length + 1 := by omega
    rw [tailIndex, lastWire] at pathClosed
    cases pathClosed
  · intro time sample impossible
    cases impossible
  · intro time vars same
    cases same
    exact record
  · intro time vars same i j seg more rx info _ _ _ found endAt _ _
    exact False.elim (Nat.ne_of_lt (earlierBurst j rx info found) endAt)
  · intro time vars same i x m _ _ _ _ _ _ old known
    cases same
    have eq := Option.some.inj (known.symm.trans prior)
    subst old
    exact Nat.le_trans window (Nat.le_add_right _ _)
  · intro time vars same i j seg more rx info _ _ _ k _ _ _ _ _ x m found endAt _ _
    exact False.elim (Nat.ne_of_lt (earlierBurst j x m found) endAt)
  · intro time ipv6 kind code impossible
    cases impossible
  · intro time kind impossible
    cases impossible

private theorem path_reduction_protocol_fields {M : Type}
    (a : Agreed) (tr tail : List (Entry M)) (t limit : Nat) (ie : IcmpError M)
    (neutral : proj tail = []) :
    let p := proj tr
    let q := proj (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)] ++ tail)
    sndState a q = sndState a p ∧
      receiveState a q = receiveState a p ∧
      ourSyns q = ourSyns p ∧ peerSyns q = peerSyns p ∧
      ourFinAcked a q = ourFinAcked a p ∧ peerFinSeq a q = peerFinSeq a p ∧
      lastAck a q = lastAck a p ∧ timeWait a q = timeWait a p ∧
      ended q = ended p ∧ owedReplies a q = owedReplies a p ∧ pendingAbort a q = false ∧
      phase a q = phase a p := by
  let event : Event := .pathMtuReduced t limit
  have projection : proj (tr ++ [.icmp t ie, .wire event] ++ tail) = proj tr ++ [event] := by
    change tail.filterMap Entry.event? = [] at neutral
    unfold proj
    rw [List.filterMap_append, List.filterMap_append, neutral, List.append_nil]
    rfl
  have quiet : TcpProtoSpec.Progress.Quiet event := ⟨rfl, rfl⟩
  dsimp only
  rw [projection]
  refine ⟨TcpProtoSpec.Progress.sndState_quiet quiet _ _,
    TcpProtoSpec.Progress.receiveState_quiet quiet _ _,
    TcpProtoSpec.Progress.ourSyns_quiet quiet _, TcpProtoSpec.Progress.peerSyns_quiet quiet _,
    TcpProtoSpec.Progress.ourFinAcked_quiet quiet _ _, TcpProtoSpec.Progress.peerFinSeq_quiet quiet _ _,
    TcpProtoSpec.Progress.lastAck_quiet quiet _ _, TcpProtoSpec.Progress.timeWait_quiet quiet _ _,
    ?_, ?_, TcpProtoSpec.SendStream.pendingAbort_notSent _ event rfl, ?_⟩
  · rw [TcpProtoSpec.ResetProgress.ended_append]
    exact Bool.or_false _
  · rw [TcpProtoSpec.ResetProgress.owedReplies_append]
    rfl
  · unfold phase established
    rw [TcpProtoSpec.Progress.peerSyn_quiet quiet, TcpProtoSpec.Progress.sndState_quiet quiet,
      TcpProtoSpec.Progress.ourFinSeq_quiet quiet, TcpProtoSpec.Progress.ourSyns_quiet quiet]

private theorem path_reduction_loss_episode {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) (error : IcmpError M)
    (current : CongestionVars) :
    lossEpisode a (tr ++ [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current]) =
      lossEpisode a tr := by
  rw [show tr ++ [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current] =
      ((tr ++ [.icmp t error]) ++ [.wire (.pathMtuReduced t limit)]) ++ [.congestion t current] by
    simp only [List.append_assoc, List.cons_append, List.nil_append]]
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

/-- Path feedback records no avoidance growth. A strictly smaller window ends
the repair budget, and an unchanged window carries the previous budget. -/
theorem path_reduction_congestion_history {B E : Type}
    {row after : conn.Conn B E} {old next : Inc Msg} {t limit : Nat}
    {error : IcmpError Msg} {previous current : CongestionVars}
    (history : rowCongestionHistory row old)
    (log : entries next.log = entries old.log ++
      [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current])
    (agreement : next.agreed = old.agreed)
    (oldRecord : congestionNow (entries old.log) = some previous)
    (oldWindow : previous.cwnd = row.congestion.cwnd.val)
    (newWindow : current.cwnd = after.congestion.cwnd.val)
    (window : after.congestion.cwnd.val ≤ row.congestion.cwnd.val)
    (threshold : after.congestion.ssthresh.val ≤ row.congestion.ssthresh.val)
    (send : after.send = row.send) (state : after.state = row.state)
    (round : after.congestion.round_end = row.congestion.round_end)
    (lossStart : after.send_cold.prev_loss_start = row.send_cold.prev_loss_start)
    (lossEnd : after.send_cold.prev_loss_end = row.send_cold.prev_loss_end) :
    rowCongestionHistory after next := by
  obtain ⟨oldLoss, avoidance, repair⟩ := history
  let suffix : List (Entry Msg) :=
    [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current]
  let trace := entries old.log
  let feedback := (trace ++ [Entry.icmp t error]) ++ [Entry.wire (.pathMtuReduced t limit)]
  have whole : trace ++ suffix = feedback ++ [.congestion t current] := by
    simp only [feedback, suffix, List.append_assoc, List.cons_append, List.nil_append]
  have previousRead : congestionNow feedback = some previous := by
    unfold feedback
    rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h),
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h)]
    exact oldRecord
  have beforeCongestion : (trace ++ suffix).take (trace.length + 2) = feedback := by
    have index : trace.length + 2 = feedback.length := by simp [feedback]
    rw [whole, index, List.take_left' rfl]
  have nonincrease : current.cwnd ≤ previous.cwnd := by
    rwa [newWindow, oldWindow]
  refine ⟨?_, ?_, ?_⟩
  · unfold rowPreviousLoss
    rw [agreement, log, path_reduction_loss_episode, send, lossStart, lossEnd]
    exact oldLoss
  · unfold rowAvoidanceHistory at avoidance ⊢
    simp only [agreement, log, ← show suffix =
      [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current] from rfl, send, round]
    intro i tx more _ sent stream y lower upper occupied
    have oldIndex : i < trace.length := by
      by_contra outside
      change ¬ i < (entries old.log).length at outside
      rw [List.getElem?_append_right (by omega)] at sent
      have mem := List.mem_of_getElem? sent
      simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h <;> cases h
    rw [List.getElem?_append_left oldIndex] at sent
    rw [List.take_append_of_le_length (Nat.le_of_lt oldIndex)] at stream
    have bound := avoidance i tx more oldIndex sent stream y lower upper occupied
    dsimp only at bound ⊢
    constructor <;> intro h
    all_goals
      first
      | refine Eq.trans ?_ (bound.1 h)
      | refine Nat.le_trans ?_ ((bound.2 h).trans
          (TcpLayerTopTimersTickRtoRmiLog.maxSmssInRange_append_ge trace suffix i))
        apply Nat.le_of_eq
      simp only [List.length_append]
      apply repairHist_sum_append
      · intro k before
        rw [List.getElem?_append_left before, List.take_append_of_le_length (Nat.le_of_lt before)]
      · intro k lower upper
        change trace.length ≤ k at lower
        change k < trace.length + suffix.length at upper
        rw [List.getElem?_append_right lower]
        have short : suffix.length = 3 := rfl
        have index : k - trace.length = 0 ∨ k - trace.length = 1 ∨ k - trace.length = 2 := by omega
        rcases index with first | second | last
        · rw [first]
          rfl
        · rw [second]
          rfl
        · have atCongestion : k = trace.length + 2 := by omega
          rw [last, atCongestion, beforeCongestion, previousRead]
          change (if _ then current.cwnd - previous.cwnd else 0) = 0
          rw [Nat.sub_eq_zero_of_le nonincrease, ite_self]
  · have noRepair (j : Nat) (x : Rx) (m : RecvMore) (found : suffix[j]? = some (.received x m)) :
        repairs old.agreed ((trace ++ suffix).take (trace.length + j)) x = false := by
      have mem := List.mem_of_getElem? found
      simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h <;> cases h
    by_cases cut : current.cwnd < previous.cwnd
    · exact rowRepairHistory_of_cut suffix log agreement (.icmp t error) rfl rfl 2 t current previous rfl
        (beforeCongestion.symm ▸ previousRead) cut noRepair
    · refine rowRepairHistory_append suffix repair log agreement threshold ?_ (Or.inl (congrArg UScalar.val round))
        (by rw [send]) (by rw [send]) (by rw [state]; exact id) noRepair ?_
      · rw [← oldWindow, ← newWindow]
        exact Nat.le_of_not_gt cut
      · intro j time cv pc found prior
        match j with
        | 0 => simp [suffix] at found
        | 1 => simp [suffix] at found
        | 2 =>
          simp only [suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.congestion.injEq] at found
          obtain ⟨_, rfl⟩ := found
          rw [beforeCongestion, previousRead] at prior
          obtain rfl := Option.some.inj prior
          exact nonincrease
        | j + 3 => simp [suffix] at found

#print axioms path_reduction_congestion_history

/-- Pure feedback and its congestion record leave the loss, ACK and timeout
counters alone. The path event is itself a non-reaction trigger. -/
private theorem path_reduction_congestion_counters {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) (error : IcmpError M)
    (current : CongestionVars) :
    let after := tr ++ [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current]
    dupAcks a after = dupAcks a tr ∧
      inRecovery a after = inRecovery a tr ∧
      rtoRecoveryPoint a after = rtoRecoveryPoint a tr := by
  let path : Entry M := .wire (.pathMtuReduced t limit)
  let feedback := (tr ++ [Entry.icmp t error]) ++ [path]
  have whole : tr ++ [.icmp t error, path, .congestion t current] = feedback ++ [.congestion t current] := by
    simp only [feedback, List.append_assoc, List.cons_append, List.nil_append]
  have notFast : fastRetransmitRecord a feedback = false := by
    have trigger := lastTrigger_of_getLast
      (tr := feedback) (e := path) (by simp [feedback]) (show path.isReaction = false from rfl)
    unfold fastRetransmitRecord
    rw [trigger]
  dsimp only
  change dupAcks a (tr ++ [.icmp t error, path, .congestion t current]) = _ ∧
    inRecovery a (tr ++ [.icmp t error, path, .congestion t current]) = _ ∧
    rtoRecoveryPoint a (tr ++ [.icmp t error, path, .congestion t current]) = _
  rw [whole]
  refine ⟨?_, ?_, ?_⟩
  · unfold dupAcks feedback
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion, notFast, Bool.or_false]
    unfold inRecovery feedback
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · unfold rtoRecoveryPoint feedback
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl

/-- The native path write changes only path and segment limits, the congestion
window, and readiness. Its log appends the selected path event and the exact
congestion record while retaining the earlier loss and send history. -/
theorem path_reduction_cong_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {error : IcmpError Msg} {t limit : Nat} {current : CongestionVars}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (matched : RowMatchesInc lwB lwE l nm row old)
    (shape : after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss } })
    (log : entries next.log = entries old.log ++
      [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current])
    (agreement : next.agreed = old.agreed)
    (record : current.cwnd = after.congestion.cwnd.val ∧
      current.ssthresh = after.congestion.ssthresh.val ∧ current.smss = after.congestion.mss.val)
    (window : after.congestion.cwnd.val ≤ row.congestion.cwnd.val)
    (segment : after.congestion.mss.val ≤ row.congestion.mss.val)
    (fits : row.agreed.send_mss.val ≤ row.congestion.mss.val →
      after.agreed.send_mss.val ≤ after.congestion.mss.val) :
    TcpLayerTopFrame.Fld.holds lwB lwE l' nm after next .cong_sync := by
  change HasFourTuple after.state → established next.agreed next.proto = true → _
  intro four connected
  have oldFour : HasFourTuple row.state := by simpa only [shape] using four
  have quiet : TcpProtoSpec.Progress.Quiet (.pathMtuReduced t limit) := ⟨rfl, rfl⟩
  have protocol : next.proto = old.proto ++ [.pathMtuReduced t limit] := by
    change proj (entries next.log) = proj (entries old.log) ++ _
    rw [log, TcpLayerTopDataRfc.proj_append]
    rfl
  have oldConnected : established old.agreed old.proto = true := by
    rw [agreement, protocol] at connected
    unfold established at connected
    rw [TcpProtoSpec.Progress.peerSyn_quiet quiet, TcpProtoSpec.Progress.sndState_quiet quiet] at connected
    exact connected
  obtain ⟨⟨previous, prior, previousWindow, _, _⟩, oldFits, oldLimit, dupLarge, dupSmall,
    recovery, recoveryEpisode, episode, rtoPoint, ackWindow, ackValue, history⟩ :=
    matched.cong_sync oldFour oldConnected
  let suffix : List (Entry Msg) :=
    [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current]
  have noSent : ∀ e ∈ suffix, ∀ tx more, e ≠ .sent tx more := by
    intro e mem tx more found
    subst e
    simp [suffix] at mem
  have counters := path_reduction_congestion_counters old.agreed (entries old.log) t limit error current
  have loss := path_reduction_loss_episode old.agreed (entries old.log) t limit error current
  have receives : rxs next.proto = rxs old.proto := by
    rw [protocol]
    exact TcpProtoSpec.Progress.rxs_quiet quiet _
  have currentRead : congestionNow (entries next.log) = some current := by
    rw [log, show entries old.log ++ suffix =
        (entries old.log ++ [.icmp t error, .wire (.pathMtuReduced t limit)]) ++ [.congestion t current] by
      simp only [suffix, List.append_assoc, List.cons_append, List.nil_append]]
    exact TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _
  refine ⟨⟨current, currentRead, record⟩, fits oldFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have network : after.ends = row.ends := by rw [shape]
    have stamped : after.agreed.stamps = row.agreed.stamps := by rw [shape]
    rw [agreement, network, stamped]
    exact Nat.le_trans segment oldLimit
  · simpa only [shape, agreement, log, counters.1] using dupLarge
  · simpa only [shape, agreement, log, counters.1] using dupSmall
  · simpa only [shape, agreement, log, counters.2.1, loss] using recovery
  · simpa only [agreement, log, counters.2.1, loss] using recoveryEpisode
  · intro ep found
    rw [agreement, log, loss] at found
    obtain ⟨recover, flight, una, maximum, budget, last, count⟩ := episode ep found
    rw [shape, agreement, log]
    exact ⟨recover, flight, una, maximum, budget, round_part_append (es := suffix) noSent
      last count (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
  · simpa only [shape, agreement, log, counters.2.2] using rtoPoint
  · simpa only [shape, receives] using ackWindow
  · simpa only [shape, receives] using ackValue
  · exact path_reduction_congestion_history history log agreement prior previousWindow record.1 window
      (by rw [shape]) (by rw [shape]) (by rw [shape])
      (by rw [shape]) (by rw [shape]) (by rw [shape])

#print axioms path_reduction_cong_sync

private theorem cubic_bounds_after_path_report {M : Type}
    (a : Agreed) (tr : List (Entry M)) (icmpAt reportAt : Nat) (err : IcmpError M)
    (path : Event) (prior recorded : CongestionVars)
    (read : congestionNow tr = some prior) (cwnd : recorded.cwnd = prior.cwnd) :
    cubicCaBounds a (((tr ++ [.icmp icmpAt err]) ++ [.wire path]) ++
      [.congestion reportAt recorded]) = cubicCaBounds a tr := by
  have pathRead : congestionNow ((tr ++ [.icmp icmpAt err]) ++ [.wire path]) = some prior := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong
        (tr ++ [.icmp icmpAt err]) (.wire path) (fun _ _ => nofun) (fun _ _ => nofun),
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong
        tr (.icmp icmpAt err) (fun _ _ => nofun) (fun _ _ => nofun)]
    exact read
  have reportKept : cubicCaBounds a (((tr ++ [.icmp icmpAt err]) ++ [.wire path]) ++
      [.congestion reportAt recorded]) = cubicCaBounds a ((tr ++ [.icmp icmpAt err]) ++ [.wire path]) := by
    unfold cubicCaBounds
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [pathRead, cwnd, Nat.lt_irrefl, ↓reduceIte]
  rw [reportKept, cubicCaBounds_snoc_quiet a (tr ++ [.icmp icmpAt err]) (.wire path)
      (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun),
    cubicCaBounds_snoc_quiet a tr (.icmp icmpAt err)
      (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun)]

/-- Path feedback is neither a new send nor a congestion signal. Even when it
shrinks the native congestion window, it leaves ECN's last reduction alone. -/
theorem path_reduction_ecn_observers {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) (error : IcmpError M)
    (current : Option CongestionVars) :
    let after := tr ++ [.icmp t error, .wire (.pathMtuReduced t limit)] ++
      current.toList.map (Entry.congestion t)
    lastReductionOffset a after = lastReductionOffset a tr ∧
      sentNew a after = sentNew a tr ∧ ackedStreamOffset a (proj after) = ackedStreamOffset a (proj tr) ∧
      reducedThisWindow a after = reducedThisWindow a tr := by
  let event : Event := .pathMtuReduced t limit
  let path : Entry M := .wire event
  let feedback := (tr ++ [Entry.icmp t error]) ++ [path]
  have whole : tr ++ [.icmp t error, path] = feedback := by
    simp only [feedback, List.append_assoc, List.cons_append, List.nil_append]
  have offset : lastReductionOffset a feedback = lastReductionOffset a tr := by
    unfold feedback
    rw [lro_snoc_other a _ path (show True from trivial), lro_snoc_other a _ (.icmp t error) trivial]
  have sent : sentNew a feedback = sentNew a tr := by
    unfold feedback
    rw [sentNew_snoc_other a _ path (by intro _ _ h; change Entry.wire _ = _ at h; cases h),
      sentNew_snoc_other a _ (.icmp t error) (by intro _ _ h; cases h)]
  have projection : proj feedback = proj tr ++ [event] := by
    unfold feedback
    rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append]
    change (proj tr ++ []) ++ [event] = proj tr ++ [event]
    rw [List.append_nil]
  have acked : ackedStreamOffset a (proj feedback) = ackedStreamOffset a (proj tr) := by
    rw [projection]
    unfold ackedStreamOffset
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [sndStep, event]
    have unchanged : lt32 (sndState a (proj tr)).una (sndState a (proj tr)).una = false := by
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold TcpProtoSpec.Before.lt32
      simp [UInt32.sub_self]
    simp [unchanged]
  dsimp only
  change _ = _ ∧ _ = _ ∧ _ = _ ∧
    reducedThisWindow a ((tr ++ [.icmp t error, path]) ++ current.toList.map (Entry.congestion t)) = _
  rw [whole]
  have suffixOffset :
      lastReductionOffset a (feedback ++ current.toList.map (Entry.congestion t)) =
        lastReductionOffset a tr := by
    cases current with
    | none => simpa using offset
    | some record =>
      change lastReductionOffset a (feedback ++ [.congestion t record]) = _
      have trigger := lastTrigger_of_getLast
        (tr := feedback) (e := path) (by simp [feedback]) (show path.isReaction = false from rfl)
      have signal : congestionSignal a feedback = false := by
        unfold congestionSignal
        rw [trigger]
      unfold lastReductionOffset
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, signal, Bool.and_false, trigger, path, event]
      split <;> exact offset
  have suffixSent : sentNew a (feedback ++ current.toList.map (Entry.congestion t)) = sentNew a tr := by
    cases current with
    | none => simpa using sent
    | some record =>
      change sentNew a (feedback ++ [.congestion t record]) = _
      rw [sentNew_snoc_other a _ (.congestion t record) (by intro _ _ h; cases h)]
      exact sent
  have suffixAcked :
      ackedStreamOffset a (proj (feedback ++ current.toList.map (Entry.congestion t))) =
        ackedStreamOffset a (proj tr) := by
    cases current with
    | none => simpa using acked
    | some record =>
      change ackedStreamOffset a (proj (feedback ++ [.congestion t record])) = _
      rw [TcpLayerTopDataRfc.proj_append]
      change ackedStreamOffset a (proj feedback ++ []) = _
      rwa [List.append_nil]
  refine ⟨suffixOffset, suffixSent, suffixAcked, ?_⟩
  unfold reducedThisWindow
  rw [suffixOffset, suffixSent, suffixAcked]

/-- The actual path suffix preserves the reduction bit, the window offsets
and the marker's cover (`MarkerCovers`) when the selected row keeps its state,
send positions, negotiated ECN and ECN state. -/
theorem path_reduction_ecn_window {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {t limit : Nat} {error : IcmpError Msg} {current : Option CongestionVars}
    (matched : RowMatchesInc lwB lwE l nm row old)
    (four : HasFourTuple row.state)
    (log : entries next.log = entries old.log ++ [.icmp t error, .wire (.pathMtuReduced t limit)] ++
      current.toList.map (Entry.congestion t))
    (agreement : next.agreed = old.agreed)
    (send : after.send = row.send) (ecn : after.ecn = row.ecn)
    (state : after.state = row.state) (negotiated : after.agreed.ecn = row.agreed.ecn) :
    ((after.send.una.val < after.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd after.send).val ≤ after.ecn.reduced_until.val) →
      reducedThisWindow next.agreed (entries next.log) = true) ∧
    ((after.send.una.val < after.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd after.send).val ≤ after.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset next.agreed (entries next.log) = some off ∧
        (after.send.una.val < after.ecn.reduced_until.val →
          sentNew next.agreed (entries next.log) ≤ off ∨
          ackedStreamOffset next.agreed next.proto +
            (after.ecn.reduced_until.val - after.send.una.val) ≤ off) ∧
        ((TcpLayerTier1.eceDataEnd after.send).val ≤ after.ecn.reduced_until.val →
          sentNew next.agreed (entries next.log) ≤ off)) ∧
    after.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling after.send ∧
    TcpLayerTopInv.MarkerCovers (after.agreed.ecn = .On ∨ after.state = .SynSent) next.agreed
      (entries next.log) (TcpLayerTier1.eceDataEnd after.send).val after.send.iss.val
      after.ecn.reduced_until.val := by
  obtain ⟨_, _, _, _, _, _, reduced, _, offsets⟩ := matched.ecn_sync four
  obtain ⟨readOffset, readSends, readAcks, readReduced⟩ :=
    path_reduction_ecn_observers old.agreed (entries old.log) t limit error current
  refine ⟨?_, reductionWindow_keep offsets ?_ ?_ ?_ (by rw [send]) (by rw [send]) (by rw [ecn])
    (by rw [send]) (fun g => by rwa [state, negotiated] at g) (by rw [send])⟩
  · rw [send, ecn, agreement, log, readReduced]
    exact reduced
  · rwa [agreement, log]
  · rwa [agreement, log]
  · change ackedStreamOffset next.agreed (proj (entries next.log)) = _
    rwa [agreement, log]

#print axioms path_reduction_ecn_observers
#print axioms path_reduction_ecn_window

/-- Path feedback keeps the negotiated ECN state, pending CWR, and the
original pacing deadlines, including an optional native congestion record. -/
theorem path_reduction_ecn_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {t limit : Nat} {error : IcmpError Msg} {current : Option CongestionVars}
    (matched : RowMatchesInc lwB lwE l nm row old)
    (log : entries next.log = entries old.log ++ [.icmp t error, .wire (.pathMtuReduced t limit)] ++
      current.toList.map (Entry.congestion t))
    (agreement : next.agreed = old.agreed)
    (state : after.state = row.state) (send : after.send = row.send) (ecn : after.ecn = row.ecn)
    (negotiated : after.agreed.ecn = row.agreed.ecn) (timers : after.timers = row.timers) :
    TcpLayerTopFrame.Fld.holds lwB lwE l' nm after next .ecn_sync := by
  change HasFourTuple after.state → _
  intro four
  have oldFour : HasFourTuple row.state := by rwa [state] at four
  obtain ⟨ect, mark, required, echo, cwr, pending, _, pacing, _, _⟩ := matched.ecn_sync oldFour
  obtain ⟨window, offsets, bound⟩ :=
    path_reduction_ecn_window matched oldFour log agreement send ecn state negotiated
  let event : Event := .pathMtuReduced t limit
  let suffix : List (Entry Msg) :=
    [.icmp t error, .wire event] ++ current.toList.map (Entry.congestion t)
  have extended : entries next.log = entries old.log ++ suffix := by
    simpa only [suffix, event, List.append_assoc] using log
  have protocol : next.proto = old.proto ++ [event] := by
    change proj (entries next.log) = proj (entries old.log) ++ [event]
    rw [extended, TcpLayerTopDataRfc.proj_append]
    cases current <;> rfl
  have quiet : TcpProtoSpec.Progress.Quiet event := ⟨rfl, rfl⟩
  have tx : txs next.proto = txs old.proto := by
    rw [protocol]
    exact TcpProtoSpec.Progress.txs_quiet quiet _
  have rx : rxs next.proto = rxs old.proto := by
    rw [protocol]
    exact TcpProtoSpec.Progress.rxs_quiet quiet _
  have syn : peerSyns next.proto = peerSyns old.proto := by
    rw [protocol]
    exact TcpProtoSpec.Progress.peerSyns_quiet quiet _
  have cwrRead : cwrPending next.agreed next.proto = cwrPending old.agreed old.proto := by
    rw [agreement, protocol]
    unfold cwrPending
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
    rfl
  have firstSyn : peerSyn next.proto = peerSyn old.proto := by
    unfold peerSyn; rw [rx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, window, ?_, offsets, bound⟩
  · simpa only [ectEver, tx, negotiated] using ect
  · simpa only [ecnMayMark, tx, syn, negotiated] using mark
  · simpa only [ecnRequired, tx, syn, firstSyn, negotiated] using required
  · simpa only [eceOn, rx, ecn] using echo
  · simpa only [cwrRead, ecn] using cwr
  · simpa only [cwrRead, ectEver, tx, ecn] using pending
  · intro notTimeWait
    dsimp only
    intro i x m received process marked markable notReduced c currentRecord small noExpiry
    rw [state] at notTimeWait
    rw [agreement] at notReduced ⊢
    rw [extended] at markable notReduced currentRecord received noExpiry ⊢
    have earlier : i < (entries old.log).length := by
      by_contra outside
      rw [List.getElem?_append_right (by omega)] at received
      have member := List.mem_of_getElem? received
      cases current <;> simp [suffix] at member
    rw [List.getElem?_append_left earlier] at received
    rw [List.take_append_of_le_length (Nat.le_of_lt earlier)] at markable notReduced currentRecord
    have oldNoExpiry : ∀ j, i < j → j < (entries old.log).length → ∀ entry,
        (entries old.log)[j]? = some entry →
        (entry.ecnHoldExpiry? = none) := by
      intro j afterReceive within entry found
      exact noExpiry j afterReceive (by rw [List.length_append]; omega) entry
        (by rwa [List.getElem?_append_left within])
    have unchanged :
        rtoAtReaction tcpEndpointConfig.rto old.agreed (entries old.log ++ suffix) i =
          rtoAtReaction tcpEndpointConfig.rto old.agreed (entries old.log) i := by
      change rtoAtReaction tcpEndpointConfig.rto old.agreed
        (entries old.log ++ Entry.icmp t error ::
          (Entry.wire event :: current.toList.map (Entry.congestion t))) i = _
      exact TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ _ rfl earlier
    rw [unchanged, ecn, timers]
    exact pacing notTimeWait i x m received process marked markable notReduced c currentRecord small oldNoExpiry

#print axioms path_reduction_ecn_sync

private theorem path_reduction_karn_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {suffix : List (Entry Msg)}
    (matched : RowMatchesInc lwB lwE l nm row old)
    (state : after.state = row.state) (karn : after.karn = row.karn)
    (una : after.send.una = row.send.una) (max : after.send.max = row.send.max)
    (stamps : after.agreed.stamps = row.agreed.stamps)
    (log : entries next.log = entries old.log ++ suffix) (agreement : next.agreed = old.agreed)
    (noSends : ∀ entry ∈ suffix, ∀ send more, entry ≠ .sent send more) :
    TcpLayerTopFrame.Fld.karn_sync.holds lwB lwE l' nm after next := by
  have sentOnceKept (prior tail : List (Entry Msg))
      (quiet : ∀ entry ∈ tail, ∀ send more, entry ≠ .sent send more)
      (i : Nat) (oldIndex : i < prior.length) (send : Tx) :
      sentOnce old.agreed (prior ++ tail) i send ↔
        sentOnce old.agreed prior i send := by
    induction tail generalizing prior with
    | nil => simp
    | cons entry tail ih =>
      have extended : i < (prior ++ [entry]).length := by simp; omega
      rw [show prior ++ entry :: tail = (prior ++ [entry]) ++ tail by simp]
      exact (ih _ (fun other member => quiet other (by simp [member])) extended).trans
        (TcpLayerTopRowRecovery.sentOnce_snoc_iff (quiet entry (by simp)) oldIndex)
  simp only [TcpLayerTopFrame.Fld.holds, state, karn, una, max, stamps, log, agreement]
  intro four
  obtain ⟨active, inactive⟩ := matched.karn_sync four
  have once (i : Nat) (oldIndex : i < (entries old.log).length)
      (send : Tx) :=
    sentOnceKept (entries old.log) suffix noSends i oldIndex send
  refine ⟨?_, ?_⟩
  · intro enabled
    obtain ⟨una, max, i, send, more, before, read, time, stream, single, occupies⟩ :=
      active enabled
    refine ⟨una, max, i, send, more, by simp; omega,
      by rwa [List.getElem?_append_left before], time,
      by rwa [List.take_append_of_le_length (Nat.le_of_lt before)],
      (once i before send).mpr single, occupies⟩
  · intro off disabled i send more inside read stream single y una max covers
    have before : i < (entries old.log).length := by
      by_contra outside
      rw [List.getElem?_append_right (Nat.le_of_not_gt outside)] at read
      exact noSends _ (List.mem_of_getElem? read) send more rfl
    rw [List.getElem?_append_left before] at read
    rw [List.take_append_of_le_length (Nat.le_of_lt before)] at stream
    rcases inactive off disabled i send more before read stream
        ((once i before send).mp single) y una max covers with
      ⟨k, time, sample, after, within, sampleRead⟩ |
      ⟨k, entry, after, within, cancelRead, cancels⟩
    · exact Or.inl ⟨k, time, sample, after, by simp; omega,
        by rwa [List.getElem?_append_left within]⟩
    · refine Or.inr ⟨k, entry, after, by simp; omega,
        by rwa [List.getElem?_append_left within], ?_⟩
      cases entry with
      | sent => rw [List.take_append_of_le_length (Nat.le_of_lt within)]; exact cancels
      | _ => exact cancels

/-- A path reduction adds a timed protocol event without introducing an ACK
obligation or changing which incarnation is live. -/
private theorem onTime_path_reduction {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h finalHistory : List LayerEv} {cs : Nat → List (Inc Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {last next : Inc Msg}
    {init : List (Inc Msg)} {t limit : Nat}
    (old : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (active : ActiveRowInc mem laws s cs l slot row last)
    (selected : cs (slotRecordId slot row) = init ++ [last])
    (projected : next.proto = last.proto ++ [.pathMtuReduced t limit])
    (agreed : next.agreed = last.agreed)
    (oldClock : s.clock.val ≤ t) (newClock : after.clock.val ≤ t)
    (retainedNames : ∀ n ∈ names (toHostLog (l ++ es)), n ∈ names (toHostLog l))
    (post : TcpTopRel mem laws config key after (l ++ es) finalHistory)
    (nextReads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) (Function.update cs (slotRecordId slot row) (init ++ [next])))
    (nextRows : RowsInv mem laws config key after
      (Function.update cs (slotRecordId slot row) (init ++ [next])) (l ++ es)) :
    OnTime (tcpHostForm config.receive_bytes key) l es t t := by
  intro recoverable
  let nm := slotRecordId slot row
  have lastName : nm ∈ names (toHostLog l) := active.2.2.2.in_names
  have lastMember : last ∈ cs nm := List.mem_of_getLast? active.2.2.1
  have nextLive : ended next.proto = false := by
    rw [projected, TcpProtoSpec.ResetProgress.ended_append, active.2.2.2.not_ended]
    rfl
  obtain ⟨deadlines, _, live⟩ :=
    ackDeadlines_and_live_of_rel_recoverable old.clock_inv reads rows oldClock recoverable
  have oldLive := live slot row last active
  have nextDeadlines : AckDeadlinesOkCalls (l ++ es) nm next.agreed next.proto := by
    rw [agreed, projected]
    exact TcpLayerTopCloseHelpers.ackDeadlines_snoc_nonrx_at_t
      (deadlines nm lastName last lastMember) oldLive
      (by intro event member rx equal
          rw [List.mem_singleton] at member
          subst event
          cases equal)
      (by intro event member
          rw [List.mem_singleton] at member
          subst event
          rfl)
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step
    recoverable old.clock_inv reads rows post.clock_inv post.host_queue nextReads nextRows
    (fun event member => List.mem_append_left _ member) ?_ ?_ ?_ ?_
    post.kept.allowed.2.2.2.2.1
  · rw [← old.clock_inv.clock_eq]
    exact oldClock
  · rw [← post.clock_inv.clock_eq]
    exact newClock
  · intro i row' inc' active'
    by_cases same : slotRecordId i row' = slotRecordId slot row
    · have lastEq := active'.2.2.1
      rw [same, Function.update_self,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at lastEq
      have incEq := Option.some.inj lastEq
      subst inc'
      right
      rw [same]
      refine ⟨nextDeadlines, ?_⟩
      rw [agreed, projected]
      intro idx rx found requires due
      have before : idx < last.proto.length := by
        by_contra outside
        rw [List.getElem?_append_right (Nat.le_of_not_lt outside)] at found
        have member := List.mem_of_getElem? found
        simp at member
      rw [List.getElem?_append_left before] at found
      rw [List.take_append_of_le_length (Nat.le_of_lt before)] at requires ⊢
      rcases oldLive idx rx found requires with ⟨k, tx, ordered, read, timely, ack⟩ | early | deferred
      · rcases timely with timely | deferred
        · have within := (List.getElem?_eq_some_iff.mp read).1
          exact Or.inl ⟨k, tx, ordered, by simp; omega,
            by rwa [List.getElem?_append_left within], timely, ack⟩
        · exact Or.inr (ackDeferredBelow_append_right deferred)
      · exact (Nat.not_lt_of_ge due early).elim
      · exact Or.inr (ackDeferredBelow_append_right deferred)
    · exact Or.inl ⟨Function.update_of_ne same _ _, retainedNames _ active'.2.2.2.in_names⟩
  · intro n named inc member unowned
    have closed := (nextRows.closed_inc_ended n named inc member unowned).1
    have oldMember : inc ∈ cs n := by
      by_cases same : n = slotRecordId slot row
      · subst n
        rw [Function.update_self, List.mem_append, List.mem_singleton] at member
        rcases member with prior | rfl
        · rw [selected]
          exact List.mem_append_left _ prior
        · rw [nextLive] at closed
          cases closed
      · rwa [Function.update_of_ne same] at member
    left
    refine ⟨retainedNames n named, oldMember, ?_⟩
    rintro ⟨_, _, _, _, _, matched⟩
    rw [matched.not_ended] at closed
    cases closed

#print axioms onTime_path_reduction

private theorem state_at_end_of_live_record {M : Type}
    (init : List (Inc M)) (last : Inc M) (aw : Option (Lookup.Awaits Address))
    (live : ended last.proto = false) (started : phase last.agreed last.proto ≠ .start) :
    stateOf (init ++ [last]) (totalOwn init + last.own.length) aw = ⟨[last.pair], []⟩ := by
  unfold stateOf
  rw [current_append_right init [last] (by simp) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have logLive : ended (proj (entries (last.carried ++ last.own))) = false := live
  have logStarted : phase last.agreed (proj (entries (last.carried ++ last.own))) ≠ .start := started
  simp [current, logLive, logStarted]

private theorem emptyOptionNotSome {α : Type} {value : α}
    (impossible : (none : Option α) = some value) : False := by
  cases impossible

private theorem kept_after_path_reduction {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (old : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (p : U8) (error : fictionet_interface_datagrams.Errored (Slice U8))
    (recordId time limit : Nat) (pair : Lookup.Pair Address) (current : Option CongestionVars) :
    let tags : List (Tagged Msg) :=
      [⟨some pair, none, .entry (.icmp time (tcpErroredOf error))⟩,
        ⟨none, none, .entry (.wire (.pathMtuReduced time limit))⟩] ++
        (current.toList.map (Entry.congestion time)).map (fun entry => ⟨none, none, .entry entry⟩)
    let batch : List (CallsEv Msg) := .clockTick time :: tags.map (fun tag => .host (.conn recordId tag))
    (tcpHostForm receiveBytes key).Allowed (l ++ batch) →
      Kept (tcpHostForm receiveBytes key) tcpReading (l ++ batch) (h ++ [.below (.Upward (.Error p error))]) := by
  intro tags batch allowed
  refine ⟨allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, old.below, tookBelow_append, List.nil_append]
    cases current <;> simp [batch, tags, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below,
      Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
  · rw [List.flatMap_append, old.above, tookAbove_append, List.nil_append]
    cases current <;> simp [batch, tags, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above,
      Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
  · change List.Forall₂ tcpReading.up (ups (h ++ [.below (.Upward (.Error p error))]))
      ((l ++ batch).flatMap CallsEv.up)
    rw [ups_append, List.flatMap_append]
    exact forall₂_append old.up (by
      cases current <;> simp [batch, tags, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
        TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
  · change List.Forall₂ tcpReading.down (downs (h ++ [.below (.Upward (.Error p error))]))
      ((l ++ batch).flatMap CallsEv.down)
    rw [downs_append, List.flatMap_append]
    exact forall₂_append old.down (by
      cases current <;> simp [batch, tags, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down,
        Tagged.down, TcpProtoSpec.Ev.down])

private theorem path_reduction_uncapped_frame {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (eff : U64) (at_ : Usize)
    (row actual reduced : conn.Conn Bf Rn)
    (put : Option (conn.Conn Bf Rn) → Rw) (actualRead : actual = reduced)
    (frame :
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count (put (some actual)) =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row (put (some actual)) j =
        if j = at_ then ok (some actual)
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    let clocked : Tcp M Bf Rn Rw Ow := { s with clock := eff }
    let final : Tcp M Bf Rn Rw Ow :=
      if row.reports.pending then { clocked with rows := put (some actual), reports_owed := true }
      else { clocked with rows := put (some actual) }
    final.owed = s.owed ∧ final.owed_start = s.owed_start ∧ final.owed_len = s.owed_len ∧
      final.key = s.key ∧ final.turn = s.turn ∧ final.prepared = s.prepared ∧ final.built = s.built ∧
      (final.reports_owed = true ∨ final.reports_owed = s.reports_owed) ∧
      final.advice_owed = s.advice_owed ∧
      final.deferred_mask = s.deferred_mask ∧ final.deferred_at = s.deferred_at ∧ final.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count final.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row final.rows j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  intro clocked final
  have addressed j :
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row (put (some actual)) j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    rw [← actualRead]
    exact frame.2 j
  cases h : row.reports.pending
  · have finalRead : final = { clocked with rows := put (some actual) } := by
      simp only [final, h, Bool.false_eq_true, ↓reduceIte]
    rw [finalRead]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, frame.1, addressed⟩
  · have finalRead : final = { clocked with rows := put (some actual), reports_owed := true } := by
      simp only [final, h, ↓reduceIte]
    rw [finalRead]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, frame.1, addressed⟩

private theorem path_reduction_keeps_lifecycle (error : IcmpError Msg)
    (recordId time limit : Nat) (pair : Lookup.Pair Address) (current : Option CongestionVars) :
    let tags : List (Tagged Msg) :=
      [⟨some pair, none, .entry (.icmp time error)⟩,
        ⟨none, none, .entry (.wire (.pathMtuReduced time limit))⟩] ++
        (current.toList.map (Entry.congestion time)).map (fun entry => ⟨none, none, .entry entry⟩)
    let log := tags.map (HostEv.conn recordId)
    NoWireClose log ∧ NoActiveOpen log := by
  intro tags log
  constructor
  · apply NoWireClose.taggedList
    intro tag member t impossible
    cases current <;> simp [tags] at member
    · rcases member with rfl | rfl <;> cases impossible
    · rcases member with rfl | rfl | rfl <;> cases impossible
  · apply NoActiveOpen.taggedList
    intro tag member t address bound peer impossible
    cases current <;> simp [tags] at member
    · rcases member with rfl | rfl <;> cases impossible
    · rcases member with rfl | rfl | rfl <;> cases impossible

private theorem path_reduction_queue {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {l clockLog batch calls : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (oldQueue : HostQueueInv mem laws s l)
    (step : TcpLayerTopFrameHost.SlotStep mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (hslot : SlotSome mem s at_ row) (newSlot : SlotSome mem final at_ row1)
    (clockSlot : ∀ j c, SlotSome mem sClock j c ↔ SlotSome mem s j c)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss } })
    (owedRead : final.owed = s.owed) (owedLen : final.owed_len = s.owed_len)
    (owedStart : final.owed_start = s.owed_start)
    (deferredMask : final.deferred_mask = s.deferred_mask)
    (deferredAt : final.deferred_at = s.deferred_at)
    (finalAdvice : final.advice_owed = s.advice_owed)
    (finalReportsOff : final.reports_owed = false → s.reports_owed = false)
    (owedLog : owedState (l ++ calls) = owedState l)
    (reportLog : pendingReports (l ++ calls) = pendingReports l) :
    HostQueueInv mem laws final (l ++ calls) := by
  have recordRead := TcpLayerTopFrameHost.recordId_eq step
  refine
    { owed_match := ?_
      deferred_rows_sync := ?_
      deferred_row_logged := ?_
      deferred_owed_imp := by rw [deferredMask, owedLen]; exact oldQueue.deferred_owed_imp
      deferred_mask_bits := by rw [deferredMask]; exact oldQueue.deferred_mask_bits
      deferred_at_far := by rw [deferredMask, deferredAt]; exact oldQueue.deferred_at_far
      reports_owed_sound := ?_
      advice_owed_sound := ?_
      pending_reports_match := ?_ }
  · obtain ⟨pending, logRead, lengthRead, ringRead, distinct, aborts, resetBack⟩ :=
      oldQueue.owed_match
    refine ⟨pending, owedLog.trans logRead, by rw [owedLen]; exact lengthRead,
      ?_, distinct, ?_, ?_⟩
    · rw [owedRead, owedLen, owedStart]
      exact ringRead
    · intro id entry inQueue
      obtain ⟨j, c, ends, sequence, tos, hop, stamp, value, echo, slot, idRead,
        resetRead, itemMatch⟩ := aborts id entry inQueue
      rcases TcpLayerTopFrameHost.slot_before step j c ((clockSlot j c).mpr slot) with
        ⟨jRead, cRead⟩ | ⟨_, other⟩
      · subst j
        rw [cRead] at idRead resetRead
        exact ⟨at_, row1, ends, sequence, tos, hop, stamp, value, echo, newSlot,
          recordRead.trans idRead, by rw [rowShape]; exact resetRead, itemMatch⟩
      · exact ⟨j, c, ends, sequence, tos, hop, stamp, value, echo, other,
          idRead, resetRead, itemMatch⟩
    · intro j c ends sequence tos hop stamp value echo slot resetRead
      rcases TcpLayerTopFrameHost.slot_after step j c slot with
        ⟨jRead, cRead⟩ | ⟨_, old⟩
      · subst j
        rw [cRead, recordRead]
        rw [cRead, rowShape] at resetRead
        exact resetBack at_ row ends sequence tos hop stamp value echo hslot resetRead
      · exact resetBack j c ends sequence tos hop stamp value echo
          ((clockSlot j c).mp old) resetRead
  · rintro ⟨j, c, slot, live, deferred⟩
    rw [deferredMask]
    apply oldQueue.deferred_rows_sync
    rcases TcpLayerTopFrameHost.slot_after step j c slot with
      ⟨_, cRead⟩ | ⟨_, old⟩
    · rw [cRead, rowShape] at live deferred
      exact ⟨at_, row, hslot, live, deferred⟩
    · exact ⟨j, c, (clockSlot j c).mp old, live, deferred⟩
  · intro j c slot live deferred
    rw [deferredAt]
    apply List.mem_append_left
    rcases TcpLayerTopFrameHost.slot_after step j c slot with
      ⟨jRead, cRead⟩ | ⟨_, old⟩
    · subst j
      rw [cRead, rowShape] at live deferred
      rw [cRead, recordRead]
      exact oldQueue.deferred_row_logged at_ row hslot live deferred
    · exact oldQueue.deferred_row_logged j c ((clockSlot j c).mp old) live deferred
  · intro off j c slot
    have older := oldQueue.reports_owed_sound (finalReportsOff off)
    rcases TcpLayerTopFrameHost.slot_after step j c slot with
      ⟨_, cRead⟩ | ⟨_, old⟩
    · rw [cRead, rowShape]
      exact older at_ row hslot
    · exact older j c ((clockSlot j c).mp old)
  · intro off j c slot
    rw [finalAdvice] at off
    have older := oldQueue.advice_owed_sound off
    rcases TcpLayerTopFrameHost.slot_after step j c slot with
      ⟨_, cRead⟩ | ⟨_, old⟩
    · rw [cRead, rowShape]
      exact older at_ row hslot
    · exact older j c ((clockSlot j c).mp old)
  · obtain ⟨pending, logRead, distinct, sound, lookup⟩ :=
      oldQueue.pending_reports_match
    refine ⟨pending, reportLog.trans logRead, distinct, ?_, ?_⟩
    · intro j c slot
      rcases TcpLayerTopFrameHost.slot_after step j c slot with
        ⟨_, cRead⟩ | ⟨_, old⟩
      · rw [cRead, rowShape]
        exact sound at_ row hslot
      · exact sound j c ((clockSlot j c).mp old)
    · intro id report
      rw [lookup]
      constructor
      · rintro ⟨j, c, slot, idRead, member⟩
        rcases TcpLayerTopFrameHost.slot_before step j c ((clockSlot j c).mpr slot) with
          ⟨jRead, cRead⟩ | ⟨_, other⟩
        · subst j
          rw [cRead] at idRead member
          exact ⟨at_, row1, newSlot, recordRead.trans idRead,
            by rw [rowShape]; exact member⟩
        · exact ⟨j, c, other, idRead, member⟩
      · rintro ⟨j, c, slot, idRead, member⟩
        rcases TcpLayerTopFrameHost.slot_after step j c slot with
          ⟨jRead, cRead⟩ | ⟨_, old⟩
        · subst j
          rw [cRead, recordRead] at idRead
          rw [cRead, rowShape] at member
          exact ⟨at_, row, hslot, idRead, member⟩
        · exact ⟨j, c, (clockSlot j c).mp old, idRead, member⟩

private theorem no_new_ack_after_path_reduction {inc next : Inc Msg} {time mtu : Nat}
    (protocol : next.proto = inc.proto ++ [.pathMtuReduced time mtu])
    (agreement : next.agreed = inc.agreed) : TcpLayerTopFrameHostDue.NoNewAck inc next := by
  intro idx rx received needs unanswered
  rw [protocol] at received
  rw [protocol, agreement] at needs unanswered
  by_cases before : idx < inc.proto.length
  · rw [List.getElem?_append_left before] at received
    rw [List.take_append_of_le_length (Nat.le_of_lt before)] at needs unanswered
    refine ⟨received, needs, fun k tx after sent => unanswered k tx after ?_⟩
    have bound := (List.getElem?_eq_some_iff.mp sent).1
    rwa [List.getElem?_append_left bound]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt before)] at received
    cases offset : idx - inc.proto.length <;> simp [offset] at received

private theorem path_reduction_due_checks {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {clockLog batch : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (step : TcpLayerTopFrameHost.SlotStep mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (pathDue : DueInv mem laws sClock cs clockLog)
    (oldActive : ActiveRowInc mem laws sClock cs clockLog at_ row incPath)
    (selectedPath : SlotSome mem sClock at_ row)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss } })
    (keepsOwes : row.owes = true → row1.owes = true)
    (repliesRead : owedReplies next.agreed next.proto = owedReplies incPath.agreed incPath.proto)
    (sndRead : sndState next.agreed next.proto = sndState incPath.agreed incPath.proto)
    (dueAck : TcpLayerTopFrameHostDue.NoNewAck incPath next) :
    TcpLayerTopFrameHostDue.ChangedDue mem laws final csNext (clockLog ++ batch) at_ row1 next := by
  have recordRead := TcpLayerTopFrameHost.recordId_eq step
  have readyAfter (ready : RowReadyOrDeferred row) : RowReadyOrDeferred row1 := by
    rcases ready with owed | deferred
    · exact Or.inl (keepsOwes owed)
    · exact Or.inr (by rw [rowShape]; exact deferred)
  have clockFloor (before : seq.FAR.val ≤ sClock.clock.val + max 1000 row.rtt.rto.val) :
      seq.FAR.val ≤ final.clock.val + max 1000 row1.rtt.rto.val := by
    rw [rowShape]
    exact Nat.le_trans before (Nat.add_le_add_right step.clk_le _)
  have clockProgress (before : RtoProgressClock row sClock.clock) :
      RtoProgressClock row1 final.clock := by
    rw [rowShape]
    exact before.clock_mono step.clk_le
  have dueProgress {armed : Prop}
      (before : RowReadyOrDeferred row ∨ armed ∨ RtoProgressClock row sClock.clock) :
      RowReadyOrDeferred row1 ∨ armed ∨ RtoProgressClock row1 final.clock := by
    exact before.imp readyAfter (fun rest => rest.imp_right clockProgress)
  have timerRead : row1.timers = row.timers := by rw [rowShape]
  have sendRead : row1.send = row.send := by rw [rowShape]
  refine
    { owed_conn_replies := fun _ pending => ?_
      active_open_syn_due := fun _ state unsent => ?_
      ack_deadline_armed := fun idx rx _ seen needs unanswered => ?_
      unacked_rto_armed := fun time _ onFlight => ?_
      unacked_retransmit_armed := fun _ outstanding => ?_
      zwp_armed := fun window _ read hasData => ?_
      fin_queued_progress := fun _ queued => ?_
      fin_queued_ready := fun _ queued matched hasData => ?_
      unsent_progress := fun _ four notSyn hasData matched => ?_
      pending_reset_tracked := fun pending => ?_ }
  · rw [repliesRead] at pending
    exact readyAfter (pathDue.owed_conn_replies at_ row incPath oldActive pending)
  · rw [rowShape] at state unsent
    rw [sendRead, timerRead]
    rcases pathDue.active_open_syn_due at_ row incPath oldActive state unsent with
      ready | ⟨flight, armed | saturated⟩
    · exact Or.inl (readyAfter ready)
    · exact Or.inr ⟨flight, Or.inl armed⟩
    · exact Or.inr ⟨flight, Or.inr (clockFloor saturated)⟩
  · obtain ⟨seenOld, needsOld, unansweredOld⟩ := dueAck idx rx seen needs unanswered
    obtain ⟨notClosed, notListen, notSyn, deadline⟩ :=
      pathDue.ack_deadline_armed at_ row incPath idx rx oldActive
        seenOld needsOld unansweredOld
    refine ⟨by rw [rowShape]; exact notClosed, by rw [rowShape]; exact notListen,
      by rw [rowShape]; exact notSyn, ?_⟩
    rcases deadline with ⟨ack, owed⟩ | ⟨ack, deferred, reason⟩ | timer
    · exact Or.inl ⟨by rw [rowShape]; exact ack, keepsOwes owed⟩
    · refine Or.inr (Or.inl ⟨by rw [rowShape]; exact ack,
        by rw [rowShape]; exact deferred, ?_⟩)
      rcases reason with logged | passed
      · exact Or.inl (by rw [recordRead]; exact
          ackDeferredBelow_mono (fun _ found => List.mem_append_left _ found) logged)
      · exact Or.inr (Nat.le_trans passed step.clk_le)
    · exact Or.inr (Or.inr (by rw [rowShape]; exact timer))
  · rw [TcpLayerTopFrameHostDue.earliestOutstanding_congr sndRead] at onFlight
    obtain ⟨less, armed⟩ := pathDue.unacked_rto_armed at_ row incPath time oldActive onFlight
    refine ⟨by rw [rowShape]; exact less, ?_⟩
    rcases armed with ready | armed | far
    · exact Or.inl (readyAfter ready)
    · exact Or.inr (Or.inl (by rw [rowShape]; exact armed))
    · exact Or.inr (Or.inr (clockProgress far))
  · rw [sendRead] at outstanding
    rcases pathDue.unacked_retransmit_armed at_ row incPath oldActive outstanding with
      armed | far | ⟨queued, ready⟩ | listen
    · exact Or.inl (by rw [timerRead]; exact armed)
    · exact Or.inr (Or.inl (clockProgress far))
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [sendRead]; exact queued, readyAfter ready⟩))
    · exact Or.inr (Or.inr (Or.inr (by rw [rowShape]; exact listen)))
  · rw [TcpLayerTopFrameHostDue.peerAckWindow_congr sndRead] at read
    rw [rowShape] at hasData
    obtain ⟨persist, retransmit⟩ :=
      pathDue.zwp_armed at_ row incPath window oldActive read hasData
    constructor
    · intro same
      rw [sendRead] at same
      rw [sendRead, timerRead]
      rcases persist same with ready | timer | armed | far
      · exact Or.inl (readyAfter ready)
      · exact Or.inr (Or.inl timer)
      · exact Or.inr (Or.inr (Or.inl armed))
      · exact Or.inr (Or.inr (Or.inr (clockProgress far)))
    · intro ahead
      rw [rowShape] at ahead
      rw [timerRead]
      exact dueProgress (retransmit ahead)
  · rw [rowShape] at queued
    rcases pathDue.fin_queued_progress at_ row incPath oldActive queued with
      ready | flight | timer | saturated
    · exact Or.inl (readyAfter ready)
    · exact Or.inr (Or.inl (by rw [rowShape]; exact flight))
    · exact Or.inr (Or.inr (Or.inl (by rw [rowShape]; exact timer)))
    · exact Or.inr (Or.inr (Or.inr (clockFloor saturated)))
  · apply readyAfter
    rw [rowShape] at queued matched hasData
    exact pathDue.fin_queued_ready at_ row incPath oldActive queued matched hasData
  · rw [rowShape] at four notSyn hasData matched
    rcases pathDue.unsent_progress at_ row incPath oldActive four notSyn hasData matched with
      ready | timer | saturated
    · exact Or.inl (readyAfter ready)
    · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs timer (by rw [timerRead])
        (by rw [rowShape])))
    · exact Or.inr (Or.inr (clockFloor saturated))
  · apply keepsOwes
    rw [rowShape] at pending
    exact pathDue.pending_reset_tracked at_ row selectedPath pending

private theorem path_reduction_row_checks {M Bf Rn Rw Ow : Type}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {clockLog batch : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (step : TcpLayerTopFrameHost.SlotStep mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (pathRows : RowsInv mem laws config key sClock cs clockLog)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss } })
    (hft : HasFourTuple row.state) (selectedLive : row.state ≠ .Closed)
    (nextSyns : ourSyns next.proto = ourSyns incPath.proto ∧
      peerSyns next.proto = peerSyns incPath.proto ∧ crossingSyns next.proto = crossingSyns incPath.proto)
    (congestionWellFormed : CongestionWf row1.congestion row1.cc.cubic)
    (postMatch : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (clockLog ++ batch) (slotRecordId at_ row) row1 next) :
    TcpLayerTopFrameHostRows.ChangedRows mem laws config key final csNext
      (clockLog ++ batch) at_ row1 next := by
  have selectedPath := step.slot
  have matchedPath := step.match0
  have newLive : row1.state ≠ .Closed := by rw [rowShape]; exact selectedLive
  refine
    { cold_mask_sound := ?_
      live_no_reset := ?_
      live_no_close_report := ?_
      est_fin_none := ?_
      est_recv_fin := ?_
      rx_shift_eq := ?_
      retrans_limits_wf := ?_
      syn_una_iss_sync := ?_
      ts_offset_sync := ?_
      receive_shift_sync := ?_
      pre_sync_clean := ?_
      send_max_le_buf := ?_
      reopen_no_syn_data := ?_
      listen_start_clean := fun starts =>
        (TcpLayerTopFrameHostRows.nextStart_ne_listen _ postMatch.not_ended starts).elim
      all_syns_ws := ?_
      slot_wf := ?_
      closed_inc_ended := ?_
      reopen_saved_sync := ?_ }
  · rw [rowShape]; exact pathRows.cold_mask_sound at_ row selectedPath
  · rw [rowShape]; exact pathRows.live_no_reset at_ row selectedPath
  · rw [rowShape]; exact pathRows.live_no_close_report at_ row selectedPath
  · rw [rowShape]; exact pathRows.est_fin_none at_ row selectedPath
  · rw [rowShape]; exact pathRows.est_recv_fin at_ row selectedPath
  · rw [rowShape]; exact pathRows.rx_shift_eq at_ row selectedPath
  · rw [rowShape]; exact pathRows.retrans_limits_wf at_ row selectedPath
  · rw [rowShape]; exact pathRows.syn_una_iss_sync at_ row selectedPath
  · rw [rowShape]; exact pathRows.ts_offset_sync at_ row selectedPath
  · rw [rowShape]; exact pathRows.receive_shift_sync at_ row selectedPath
  · rw [rowShape]; exact pathRows.pre_sync_clean at_ row selectedPath
  · rw [rowShape]; exact pathRows.send_max_le_buf at_ row selectedPath
  · intro segment metadata carriedRead
    exact pathRows.reopen_no_syn_data _ matchedPath.in_names incPath
      (TcpLayerTopFrameHost.inc_mem step) segment metadata
      (by rw [← step.start_eq, ← step.carried_eq]; exact carriedRead)
  · rw [nextSyns.1, nextSyns.2.1, nextSyns.2.2]
    exact pathRows.all_syns_ws _ matchedPath.in_names incPath
      (TcpLayerTopFrameHost.inc_mem step)
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      _, _, nativeFour⟩ := pathRows.slot_wf at_ row selectedPath
    have nextLast := TcpLayerTopFrameHost.getLast_at step
    have idRead := TcpLayerTopFrameHost.recordId_eq step
    have shapeCong := congestionWellFormed
    rw [rowShape] at shapeCong ⊢
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      fun closed => (selectedLive closed).elim, ?_, ?_⟩
    · intro listen
      have impossible := hft
      rw [listen] at impossible
      exact impossible.elim
    · intro four
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
        f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, _,
        f27, f28, f29, _, _, _, gen⟩ := nativeFour four
      rw [rowShape] at nextLast idRead postMatch
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14,
        f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, shapeCong,
        f27, f28, f29, next, nextLast, by rw [idRead]; exact postMatch, gen⟩
  · intro unowned
    exact (unowned ⟨at_, row1, TcpLayerTopFrameHost.slot_at step, newLive,
      rfl, TcpLayerTopFrameHost.recordId_eq step ▸ postMatch⟩).elim
  · intro _ reopened
    have wasReopened : row.reopen.from_tw = true := by
      rw [rowShape] at reopened
      exact reopened
    obtain ⟨state, start, saved, pre, previous, savedRead, history, body, bodySeat⟩ :=
      pathRows.reopen_saved_sync at_ row incPath
        (TcpLayerTopFrameHost.active_before step selectedLive) wasReopened
    have earlierRecords : init = pre ++ [previous] := by
      have same : init ++ [incPath] = (pre ++ [previous]) ++ [incPath] := by
        rw [← step.cs_nm, history]
        simp
      exact List.append_cancel_right same
    have recordId := TcpLayerTopFrameHost.recordId_eq step
    refine ⟨by rw [rowShape]; exact state,
      by rw [step.start_eq]; exact start,
      saved, pre, previous, by rw [rowShape]; exact savedRead, ?_, ?_, by rw [rowShape]; exact bodySeat⟩
    · rw [recordId, step.cs'_nm, earlierRecords, List.append_assoc]
      rfl
    · obtain ⟨nag, cubic, r2, user, alive, interval, reports, tos, ttl, _⟩ :=
        postMatch.settings_sync
      obtain ⟨nag0, cubic0, r20, user0, alive0, interval0, reports0, tos0, ttl0, _⟩ :=
        matchedPath.settings_sync
      rw [rowShape] at nag cubic r2 user alive interval reports tos ttl
      rw [rowShape]
      unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
      dsimp only at body ⊢
      rw [step.pair_eq, nag.trans nag0.symm, cubic.trans cubic0.symm,
        r2.trans r20.symm, user.trans user0.symm, alive.trans alive0.symm,
        Iff.intro (fun _ => interval0) (fun _ => interval),
        reports.trans reports0.symm, tos.trans tos0.symm, ttl.trans ttl0.symm]
      exact body

private theorem path_reduction_not_before_checks {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {clockLog batch : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (step : TcpLayerTopFrameHost.SlotStep mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (pathNotBefore : NotBeforeInv mem laws sClock cs clockLog)
    (oldActive : ActiveRowInc mem laws sClock cs clockLog at_ row incPath)
    (livePath : row.state ≠ .TimeWait)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss } }) :
    TcpLayerTopFrameHostDue.ChangedNotBefore mem laws final csNext
      (clockLog ++ batch) at_ row1 next := by
  have selectedPath := step.slot
  refine
    { rto_floor := fun _ => ?_
      persist_floor := fun _ => ?_
      persist_at_una := fun _ => ?_
      time_wait_exact := fun _ => ?_
      time_wait_only := ?_
      user_timeout_valid := ?_
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := ?_
      timers_wake_eq := ?_ }
  · rw [rowShape]; exact pathNotBefore.rto_floor at_ row incPath oldActive
  · rw [rowShape]; exact pathNotBefore.persist_floor at_ row incPath oldActive
  · rw [rowShape]
    exact (pathNotBefore.persist_at_una at_ row incPath oldActive).clock_mono step.clk_le
  · intro waited
    rw [rowShape] at waited
    exact (livePath waited).elim
  · rw [rowShape]; exact pathNotBefore.time_wait_only at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.user_timeout_valid at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.idle_positive_and_eligible at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.idle_deadlines_exact at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.rtt_min_floor at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.timers_wake_eq at_ row selectedPath

set_option warningAsError false in
/-- SCAFFOLD (CLAUDE-reverse-ecn Round 16): `RowReads.iss_guard` across a path MTU cut. At
SND.UNA = ISS the cut follows `PathMtuWindow` (at most one SMSS stays so; above one SMSS becomes
`min cwnd (initialWindow cmss)`), the data end and marker are kept. NEEDS `0 < cmss` (icmp.rs
`room > ip + 20 + options`): false as stated for `cmss = 0`.
Witness: tests/falsify_rest.rs `iss_guard`. -/
theorem issGuard_of_path_cut {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {pmss smss cmss cwnd : U64} {owes : Bool}
    (old : TcpLayerTopRowReads.IssGuard row)
    (ha_shape : after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.send_cold := { row.send_cold with path_mss := pmss },
      incarnation.congestion := { row.congestion with cwnd := cwnd, mss := cmss } })
    (hwin : row.state = .SynReceived ∨ row.send.una = row.send.iss → PathMtuWindow row cmss cwnd)
    (hcmle : cmss.val ≤ row.congestion.mss.val) :
    TcpLayerTopRowReads.IssGuard after := by
  sorry

/-- The row records across the native path-MTU cut of a matched ICMP `TooBig`: the
row's path MSS, send MSS, congestion window and congestion MSS change, `owes` may be
set, and the log gains `.wire (.pathMtuReduced t n)`, given the learned path of the
new row against the new log. -/
theorem rowRecords_of_path_cut {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row after : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t n : Nat} {pmss smss cmss cwnd : U64} {owes : Bool}
    (hr0 : TcpLayerTopRowsInvPlus.RowRecords lwE row inc)
    (ha_shape : after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.send_cold := { row.send_cold with path_mss := pmss },
      incarnation.congestion := { row.congestion with cwnd := cwnd, mss := cmss } })
    (hmss : row.agreed.send_mss = row.congestion.mss → smss = cmss)
    (hag' : inc'.agreed = inc.agreed)
    (hent' : entries inc'.log = entries inc.log ++ [.wire (.pathMtuReduced t n)])
    (hpath' : TcpLayerTopRowPath.RowPathCong after inc')
    (hwin : row.state = .SynReceived ∨ row.send.una = row.send.iss → PathMtuWindow row cmss cwnd)
    (hcmle : cmss.val ≤ row.congestion.mss.val)
    (hcwle : cwnd.val ≤ row.congestion.cwnd.val) :
    TcpLayerTopRowsInvPlus.RowRecords lwE after inc' := by
  set e : Entry Msg := .wire (.pathMtuReduced t n)
  set ev : Event := .pathMtuReduced t n
  have hproto' : inc'.proto = inc.proto ++ [ev] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [ev]
    rw [hent']; unfold proj; rw [List.filterMap_append]; rfl
  have hq_ev : TcpProtoSpec.Progress.Quiet ev := ⟨rfl, rfl⟩
  obtain ⟨hrec0, hrd0, -, hsack0⟩ := hr0
  have hsnd_eq : sndState inc.agreed inc'.proto = sndState inc.agreed inc.proto := by
    rw [hproto']; exact TcpProtoSpec.Progress.sndState_quiet hq_ev inc.proto inc.agreed
  have heo_eq : earliestOutstanding inc.agreed inc'.proto = earliestOutstanding inc.agreed inc.proto := by
    unfold earliestOutstanding; rw [hsnd_eq]
  have htxs_eq : txs inc'.proto = txs inc.proto := by
    rw [hproto']; exact TcpProtoSpec.Progress.txs_quiet hq_ev inc.proto
  have hos_eq : ourSyns inc'.proto = ourSyns inc.proto := by
    rw [hproto']; exact TcpProtoSpec.Progress.ourSyns_quiet hq_ev inc.proto
  have hps_eq : peerSyn inc'.proto = peerSyn inc.proto := by
    rw [hproto']; exact TcpProtoSpec.Progress.peerSyn_quiet hq_ev inc.proto
  have hest_eq : established inc.agreed inc'.proto = established inc.agreed inc.proto := by
    unfold established; rw [hps_eq, hsnd_eq]
  have hdef_eq : deferredRtoOrigin inc.agreed (entries inc'.log) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    rw [hent']
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have herp_eq : earliestRtoPosition inc.agreed (entries inc'.log) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    show (earliestOutstanding inc.agreed inc'.proto).or
      ((deferredRtoOrigin inc.agreed (entries inc'.log)).map (·.seq)) = _
    rw [heo_eq, hdef_eq]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `RowRecovery after inc'`
    refine
      { newreno_sync := fun hf hsyn => by
          rw [ha_shape] at hf hsyn ⊢
          have hnr_eq : newRenoRecoveryEnd inc.agreed (entries inc'.log) =
              newRenoRecoveryEnd inc.agreed (entries inc.log) := by
            rw [hent']; unfold newRenoRecoveryEnd
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hag', hnr_eq]
          exact hrec0.newreno_sync hf hsyn
        limited_sync := fun hf hest hep hdup => by
          rw [ha_shape] at hf ⊢
          rw [hag', hest_eq] at hest
          have hle_eq : lossEpisode inc.agreed (entries inc'.log) = lossEpisode inc.agreed (entries inc.log) := by
            rw [hent']; unfold lossEpisode
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hda_eq : dupAcks inc.agreed (entries inc'.log) = dupAcks inc.agreed (entries inc.log) := by
            rw [hent']; unfold dupAcks
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hls_eq : limitedSent inc.agreed (entries inc'.log) = limitedSent inc.agreed (entries inc.log) := by
            rw [hent']; unfold limitedSent
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hag', hle_eq] at hep
          rw [hag', hda_eq] at hdup
          rw [hag', hls_eq]
          exact hrec0.limited_sync hf hest hep hdup
        retrans_origin_sync := fun hf hflight => by
          rw [ha_shape] at hf hflight ⊢
          obtain ⟨hpos, hsince, hcnt⟩ := hrec0.retrans_origin_sync hf hflight
          have hq_after : sndState inc.agreed (proj (entries inc.log ++ [e])) =
              sndState inc.agreed inc.proto := by
            rw [← hent']; exact hsnd_eq
          have hstalled_eq : stalledSince inc.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) =
              if outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val)
              then stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)
              else none := by
            rw [hent']
            unfold stalledSince
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [e]
            change (if outstanding (sndState inc.agreed (proj (entries inc.log ++ [e])))
                (UInt32.ofNat row.send.una.val)
              then stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)
              else none) = _
            rw [hq_after]; rfl
          have hss_eq : ordinaryRtoStallSince inc.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) =
              ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
            unfold ordinaryRtoStallSince
            rw [hdef_eq, hstalled_eq]
            cases hd0 : deferredRtoOrigin inc.agreed (entries inc.log) with
            | some o =>
              cases hfo : (o.seq == UInt32.ofNat row.send.una.val)
              · simp only [Option.filter, hfo, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.none_or]
                have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true := by
                  cases heo0 : earliestOutstanding inc.agreed (proj (entries inc.log)) with
                  | none =>
                    simp only [earliestRtoPosition, heo0, hd0, Option.none_or, Option.map_some,
                      Option.some.injEq] at hpos
                    rw [beq_iff_eq.mpr hpos] at hfo; cases hfo
                  | some z =>
                    simp only [earliestRtoPosition, heo0, Option.some_or, Option.some.injEq] at hpos
                    subst z
                    exact TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding heo0
                simp only [hout, ↓reduceIte]
              · simp [Option.filter, hfo]
            | none =>
              simp only [Option.filter, Option.map_none, Option.none_or]
              have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true := by
                cases heo0 : earliestOutstanding inc.agreed (proj (entries inc.log)) with
                | none => simp [earliestRtoPosition, heo0, hd0] at hpos
                | some z =>
                  simp only [earliestRtoPosition, heo0, Option.some_or, Option.some.injEq] at hpos
                  subst z
                  exact TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding heo0
              simp only [hout, ↓reduceIte]
          have hrt_eq : retransmissionTimeouts inc.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) =
              retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
            rw [hent', retransmissionTimeouts_snoc_other inc.agreed (entries inc.log) _ e
              (fun _ => nofun) (fun _ _ => nofun), ← hent', herp_eq, hpos]; simp
          rw [hag', herp_eq, hss_eq, hrt_eq]
          exact ⟨hpos, hsince, hcnt⟩
        rto_sync := fun hf hsyn rp hrp => by
          rw [ha_shape] at hf hsyn ⊢
          have hrp_eq : rtoRecoveryPoint inc.agreed (entries inc'.log) =
              rtoRecoveryPoint inc.agreed (entries inc.log) := by
            rw [hent']; unfold rtoRecoveryPoint
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hag', hrp_eq] at hrp
          exact hrec0.rto_sync hf hsyn rp hrp
        handoff_sync := fun hf hidle => by
          rw [ha_shape] at hf hidle ⊢
          obtain ⟨hdef_h, hnone_h⟩ := hrec0.handoff_sync hf hidle
          rw [hag', hdef_eq, herp_eq]
          refine ⟨fun held => ?_, hnone_h⟩
          obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hdef_h held
          have hrt_eq : retransmissionTimeouts inc.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) =
              retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
            rw [hent', retransmissionTimeouts_snoc_other inc.agreed (entries inc.log) _ e
              (fun _ => nofun) (fun _ _ => nofun), ← hent', herp_eq, hpos]; simp
          rw [hrt_eq]
          exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
        syn_resent_timeout := fun hst hsyns => by
          rw [ha_shape] at hst ⊢
          rw [hos_eq] at hsyns
          exact hrec0.syn_resent_timeout hst hsyns
        karn_before := TcpLayerTopRowRecovery.karnBefore_snoc hrec0.karn_before
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) hag' hent' (fun _ _ => nofun)
        rto_est_sync := TcpLayerTopRowRecovery.rtoEst_of_same hrec0.rto_est_sync
          (by rw [ha_shape]; exact id) (by rw [ha_shape])
          (by
            have hrto_eq : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc'.log) =
                rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
              rw [hent']
              unfold rtoAfter
              rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
              dsimp only [rtoStep, e]
              have hest_after :
                  established inc.agreed (proj (entries inc.log ++ [Entry.wire (.pathMtuReduced t n)])) =
                    established inc.agreed (proj (entries inc.log)) := by
                change established inc.agreed (proj (entries inc.log ++ [e])) = established inc.agreed inc.proto
                rw [← hent']; exact hest_eq
              rw [hest_after, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
              simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hag', hrto_eq])
        last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_same hrec0.last_send_sync
          (by rw [ha_shape]; exact id) (by rw [ha_shape])
          (by unfold TcpLayerTopRowRecovery.lastTextSendAt; change ((txs inc'.proto).filter _).getLast?.map _ = _; rw [htxs_eq]; rfl)
        karn_after := TcpLayerTopRowRecovery.karnAfter_snoc hrec0.karn_after
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) hag' hent' (fun _ _ => nofun)
        deferred_origin := fun f => by
          have hd2 : deferredRtoOrigin inc.agreed (entries inc.log ++ [e]) =
              deferredRtoOrigin inc.agreed (entries inc.log) := by
            rw [← hent']; exact hdef_eq
          have hs2 : sndState inc.agreed (proj (entries inc.log ++ [e])) =
              sndState inc.agreed (proj (entries inc.log)) := by
            rw [← hent']; exact hsnd_eq
          subst ha_shape
          have o0 := hrec0.deferred_origin f
          refine
            { unheld_deferred := fun h1 h2 h3 h4 h5 h6 => o0.unheld_deferred h1 h2 h3 h4 h5 h6
              flight_no_handoff := fun hfl => o0.flight_no_handoff hfl
              non_live_no_handoff := fun hnl => o0.non_live_no_handoff hnl
              fin_acked_no_handoff := fun hfw => o0.fin_acked_no_handoff hfw
              syn_prefix_sync := ?_
              idle_probe_sync := fun h4 huna hd o ho => by
                rw [hag', hdef_eq] at ho
                exact o0.idle_probe_sync h4 huna hd o ho }
          rw [hag', hent']
          intro pre hpre o ho
          rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
          · exact o0.syn_prefix_sync pre hp o ho
          · rw [hd2] at ho
            rw [hs2]
            exact o0.syn_prefix_sync _ (List.prefix_refl _) o ho
        una_since_far := TcpLayerTopRowRecovery.UnaSinceFar.of_same hrec0.una_since_far
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
        flight_cover := TcpLayerTopRowRecovery.flightCover_of_same hrec0.flight_cover
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape]) hag' ⟨[e], hent'⟩
        resent_sync := hrec0.resent_sync.of_same (by rw [ha_shape]; exact id) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (fun y => by
            rw [hag', hent']
            dsimp only [e]
            exact TcpLayerTopRowRecovery.timerResentPosition_snoc_other _ _ _ _
              (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
              (fun _ _ h => by cases h))
          (fun _ => by rw [hag', hsnd_eq]) }
  · -- 2. `RowReads after inc'`
    refine TcpLayerTopRowReads.RowReads.frame hrd0 ([.agreed, .congestion] ++ TcpLayerTopRowReads.unreadParts)
      (by parts_by [ha_shape, TcpLayerUser.connSynTimestampOffer])
      []
      (by xparts_by [ha_shape])
      TcpLayerTopRowReads.RObs.all
      (fun o ho => by
        have hq := TcpLayerTopRowReads.RObs.kept_of_quietEv (ev := ev) hag' hproto' hq_ev
          (fun _ _ h => by rw [show ev = Event.pathMtuReduced t n from rfl] at h; cases h)
        cases o
        case challenge => exact TcpLayerTopRowReads.RObs.challenge_of_append hag' _ hent'
        case reduction =>
          exact TcpLayerTopRowReads.RObs.reduction_of_append hag' _ hent' (fun x hx => by
            obtain rfl := List.mem_singleton.mp hx
            exact True.intro)
        all_goals exact hq _ (by decide))
      TcpLayerTopRowReads.allStates
      (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case ecn_off_quiet =>
      exact TcpLayerTopRowReads.ecnOffQuiet_of_same hrd0.ecn_off_quiet (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
    case ecn_may_mark =>
      exact TcpLayerTopRowReads.ecnMayMark_of_mono hrd0.ecn_may_mark (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]; exact id) (fun hm => by
        rw [hproto']
        unfold ecnMayMark
        rw [TcpProtoSpec.Progress.txs_quiet hq_ev, TcpProtoSpec.Progress.peerSyns_quiet hq_ev]
        exact hm)
    case syn_sent =>
      have hold_ss := hrd0.syn_sent
      exact TcpLayerTopRowReads.synSent_of_same hold_ss
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (fun ho => by
            rw [hag', hproto']
            unfold owedReplies
            rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [TcpProtoSpec.owedStep, ev]
            exact ho)
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (fun hb t0 => by
            have hz := hb t0
            unfold bytesSent at hz ⊢
            rw [htxs_eq]; exact hz)
          (by rw [ha_shape]) (by rw [ha_shape])
          (fun ho => TcpLayerTopRowReads.ourSynIss_of_same ho (by rw [ha_shape]) (by rw [ha_shape]) htxs_eq)
          (by rw [ha_shape]) (by rw [ha_shape])
          (fun hr => by rw [ha_shape]; exact hr)
          (fun hh => by rw [ha_shape]; exact hh)
          (fun hn => by rw [ha_shape]; exact hn)
          (fun _ h => by rw [ha_shape]; exact h)
    case awaited_fresh =>
      have hold_af := hrd0.awaited_fresh
      exact TcpLayerTopRowReads.awaitedFresh_of_same hold_af
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by unfold TcpLayerUser.connSynTimestampOffer; rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [hproto']; unfold passiveOpen; rw [TcpProtoSpec.Progress.peerSyn_quiet hq_ev])
          (fun t0 => by unfold bytesSent; rw [htxs_eq])
          (by
            rw [hag', hproto']
            unfold tsState
            rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
            rfl)
          hos_eq
    case awaited_open =>
      have hold := hrd0.awaited_open
      exact TcpLayerTopRowReads.awaitedOpen_of_same hold
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (TcpLayerTopRowReads.awaitedLogOk_of_eq
            (by rw [hproto']; simp [rxs, List.filterMap_append, Event.rx?, ev]) htxs_eq)
    case shift_off =>
      have hold := hrd0.shift_off
      exact TcpLayerTopRowReads.shiftOff_of_same hold
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
    case syn_recv_fresh =>
      have hold := hrd0.syn_recv_fresh
      -- the path-MTU write lowers the send MSS and the congestion MSS together, and
      -- `lowered_before_data` keeps the window within the new initial window
      subst ha_shape
      intro st
      have h := hold st
      have cap := (hwin (Or.inl st)).synRecv_cap hcmle (Or.inl st) h.iw_cap
      exact ⟨(hmss h.mss_eq.symm).symm, h.not_fast, h.prev_loss_zero, cap.1, h.early_far⟩
    case syn_recv_lost =>
      have hold := hrd0.syn_recv_lost
      intro st
      -- RFC 5681 section 3.1: a one-SMSS window stays at one SMSS
      have st0 : row.state = .SynReceived := by rw [ha_shape] at st; exact st
      have h0 := hold st0
      have cap := (hwin (Or.inl st0)).synRecv_cap hcmle (Or.inl st0) (hrd0.syn_recv_fresh st0).iw_cap
      have hlost_eq : synLost inc'.proto = synLost inc.proto :=
        TcpLayerTopRowReads.synLost_congr hos_eq
          (by rw [hproto']; simp [rxs, List.filterMap_append, Event.rx?, ev])
      rw [hlost_eq, hos_eq]
      subst ha_shape
      exact ⟨h0.1, fun hl => cap.2 (h0.2 hl)⟩
    case fw1_syn_cong =>
      have hold := hrd0.fw1_syn_cong
      intro st hu
      -- RFC 5681 section 3.1: at SND.UNA = ISS `lowered_before_data` lowers SMSS and the
      -- window together (`icmp.rs` `path_mtu`)
      have st0 : row.state = .FinWait1 ∨ row.state = .Closing := by rw [ha_shape] at st; exact st
      have hu0 : row.send.una = row.send.iss := by rw [ha_shape] at hu; exact hu
      obtain ⟨h0, hl0⟩ := hold st0 hu0
      have cap := (hwin (Or.inr hu0)).synRecv_cap hcmle (Or.inr hu0) h0.iw_cap
      have hlost_eq : synLost inc'.proto = synLost inc.proto :=
        TcpLayerTopRowReads.synLost_congr hos_eq
          (by rw [hproto']; simp [rxs, List.filterMap_append, Event.rx?, ev])
      rw [hlost_eq, hos_eq]
      subst ha_shape
      exact ⟨⟨(hmss h0.mss_eq.symm).symm, h0.not_fast, h0.prev_loss_zero, cap.1⟩,
        fun hl => cap.2 (hl0 hl)⟩
    case fast_una_le =>
      have o := hrd0.fast_una_le
      rw [ha_shape]; exact TcpLayerTopRowReads.fastUnaLe_of_kept o rfl rfl rfl rfl
    case cwnd_le_largest =>
      have o := hrd0.cwnd_le_largest
      rw [ha_shape]; exact TcpLayerTopRowReads.cwndLeLargest_of_lower o rfl hcwle rfl
    case iss_guard =>
      exact issGuard_of_path_cut hrd0.iss_guard ha_shape hwin hcmle
  · -- 3. `RowPathCong after inc'`
    exact hpath'
  · -- 4. `RowSackCong lwE after inc'`
    exact TcpLayerTopRowSack.RowSackCong.of_append hsack0
      (by rw [ha_shape]; exact id) (by rw [ha_shape]) hag' hent'
      (fun x hx _ => by obtain rfl := List.mem_singleton.mp hx; nofun)
      (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; nofun)
      (by rw [ha_shape]) (Nat.le_of_eq (by rw [ha_shape])) (by rw [ha_shape])

/-- The ICMP Packet Too Big branch of `arrive_icmp_records` whose path MSS does not
drop below the configured cap (no congestion reduction): the row's facts from
`pmtu_no_reduce_row_facts` show the window was not rescaled, so the written row is
the path-MTU row and `arrive_icmp_path_mtu_no_reduce_records` applies. Split out of
`arrive_icmp_records`, which sits at its heartbeat limit. -/
private theorem arrive_icmp_no_reduce_branch
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l lPath : List (CallsEv Msg)} {h : List LayerEv} {incPath : Inc Msg}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row reduced row1 : conn.Conn Bf Rn)
    (row_mut_back : Option (conn.Conn Bf Rn) → Rw)
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (mtu : U32) (quoted_seq : U32) (pos : U64) (total ihl : U16)
    (hRel : TcpTopRel mem laws config key s l h)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hrec : TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (heff : eff.val = max s.clock.val now.val)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done,
      if row.reports.pending then
        { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with
          rows := row_mut_back (some row1), reports_owed := true }
      else { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with rows := row_mut_back (some row1) }))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hqseq : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hv6_net : v6 = quotedNetworkIpv6 row.ends.network)
    (hmsg : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (hbounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (hlift : seq.lift_seq row.send.una quoted_seq = ok pos)
    (huna_le : row.send.una ≤ pos)
    (hpos_lt : pos < row.send.max)
    (htotal_read : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      total.val = be16At (tcpErroredOf e).originalHeader 2)
    (hihl_read : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      ihl.val = 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16))
    (hpmtu_run : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath config.receive_bytes key (TcpLayerTopRowPath.rowIpVersion row) [] -
          fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath config.receive_bytes key (TcpLayerTopRowPath.rowIpVersion row) [] -
          fixedHeaderLen)))
    (capped : if reduced.congestion.mss < row.congestion.mss ∧
        reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64 then
      ∃ cwnd : U64,
        cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val ∧
        row1 = { reduced with incarnation.congestion := { reduced.congestion with cwnd := cwnd } }
      else row1 = reduced)
    (hback : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (row_mut_back (some row1)) =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row (row_mut_back (some row1)) j =
        if j = at_ then ok (some row1) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (matchedPath : RowMatchesInc (bufLaw laws) (runsLaw laws) lPath (slotRecordId at_ row) row incPath)
    (pathCong : TcpLayerTopRowPath.RowPathCong row incPath)
    (livePath : row.state ≠ .TimeWait) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now (.Upward (.Error p e)) := by
  have hf_i := (hrows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have noScale :=
    (TcpLayerTopHandshakeArriveIcmpNoReduce.pmtu_no_reduce_row_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      config.receive_bytes key matchedPath pathCong hft livePath mtu total ihl
      hpmtu_run noCut).2.2.1
  have uncapped := noScale (hrows.syn_una_iss_sync at_ row hslot hft).1
    hf_i.2.1 (Nat.lt_of_le_of_lt huna_le hpos_lt) hf_i.2.2.2.2.1
  have row1Read : row1 = reduced := by
    simpa only [ite_eq_right uncapped] using capped
  exact TcpLayerTopHandshakeArriveIcmpNoReduce.arrive_icmp_path_mtu_no_reduce_records
    now eff p e at_ row reduced msg v6 mtu quoted_seq pos total ihl hRel.kept hRel.clock_inv
    hRel.host_queue hRel.no_wire_close hRel.open_first hreads hrows hnb hdue
    (fun inc last => ((hrec at_ row hslot).last inc last).2.2.1) heff
    harr hslot hft hproto6 hqpair hqseq hv6_eq hv6_net hmsg hbounds reading hlift huna_le hpos_lt
    htotal_read hihl_read hpmtu_run noCut
    (path_reduction_uncapped_frame mem s eff at_ row row1 reduced
      row_mut_back row1Read hback)

set_option maxHeartbeats 600000 in
theorem arrive_icmp_records {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hRel : TcpTopRel mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (hreadsW : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnbW : NotBeforeInv mem laws s cs l) (hdueW : DueInv mem laws s cs l)
    (hrec : TcpLayerTopRowsInvPlus.RecordsInv laws s cs) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now (.Upward (.Error p e)) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have harr_of : ∀ s', Tcp.report mem s1 e = ok s' →
      (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s') := fun s' hrep => by
    simp only [tcpTakes,
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive,
      hclk, bind_ok, uncurry_apply_pair, s1]
    rw [hrep, bind_ok]
  have hnoop : Tcp.report mem s1 e = ok s1 →
      ((tcpErroredOf e).protocol = 6 →
        ∀ pair, icmpQuotedPair (tcpErroredOf e) = some pair →
          ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
            pair ∉ (held cs (toHostLog l)).tcbs) →
      TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now
        (.Upward (.Error p e)) := by
    intro hrep unmatched
    have harr := harr_of s1 hrep
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .unmatchedIcmp t (tcpErroredOf e)
    obtain ⟨hRel', hAt, hOT, hwit⟩ := step_noop_event_with (xs := [.below (.Upward (.Error p e))])
      now eff ev hRel heff
      rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h0 => by simp [ev] at h0)
      (append_unmatched_tcp_error _ _ hRel.kept.allowed.2.2.2.2.1 unmatched)
      (by simp [ev, CallsEv.below, tookBelow, tcpReading])
      (by simp [ev, CallsEv.above, tookAbove])
      (by simp [ev, CallsEv.up, ups])
      (by simp [ev, CallsEv.down, downs]) hreadsW hrows hnbW hdueW
    exact TcpLayerTopRowsInvPlus.arriveOblRecords_of_rowsKept
      ⟨.Done, s1, harr, trivial, Or.inl ⟨[ev], ⟨hRel', rfl, hwit⟩, hAt, hOT, (fun h0 => by cases h0),
        (fun _ h0 => by cases h0)⟩⟩
  by_cases hpr : e.protocol != 6#u8
  · refine hnoop (by unfold Tcp.report; simp only [hpr, ↓reduceIte]) ?_
    intro hproto
    have hsix : e.protocol = 6#u8 := UScalar.eq_of_val_eq (by simpa [tcpErroredOf] using hproto)
    simp [hsix] at hpr
  · have hpr6 : e.protocol = 6#u8 := UScalar.eq_of_val_eq (by simp at hpr; exact hpr)
    have hproto6 : (tcpErroredOf e).protocol = 6 := by simp [tcpErroredOf, hpr6]
    obtain ⟨bs, hbs, hbs_shape, hbs_read, hbs_bounds⟩ := errored_bytes_spec e
    by_cases hlen2 : Slice.len bs < 2#usize
    · refine hnoop (by unfold Tcp.report; simp only [hpr, Bool.false_eq_true, ↓reduceIte, hbs, bind_ok, hlen2]) ?_
      intro _ _ pair
      have hlt : (Slice.len bs).val < 2 := hlen2
      have hshort : ¬ 2 ≤ (tcpErroredOf e).control.bytes.length := by
        rw [← hbs_read]
        simpa [tcpOcts, Slice.len_val, Slice.length] using Nat.not_le_of_lt hlt
      simp [icmpQuotedPair, hshort] at pair
    · have hbs_ge2 : 2 ≤ bs.val.length := by
        have : ¬ (Slice.len bs).val < (2#usize).val := hlen2
        rw [Slice.len_val, Slice.length] at this; simp at this; omega
      obtain ⟨quoted, hquoted, hq_val⟩ := errored_quoted_spec e
      by_cases hlen8 : Slice.len quoted < 8#usize
      · have hshort : (tcpErroredOf e).quoted.length < 8 := by
          obtain ⟨quote, hquote, hquote_read⟩ := errored_quoted_readback e
          have heq := ok_inj (hquote.symm.trans hquoted)
          rw [heq] at hquote_read
          rw [← hquote_read]
          have hlt : (Slice.len quoted).val < 8 := hlen8
          simpa [Slice.len_val, Slice.length, tcpOcts] using hlt
        have report := fun s' => report_discards_incomplete_tcp_quote mem s' e hshort
        refine TcpLayerTopRowsInvPlus.arriveOblRecords_of_rowsKept
          (arrive_icmp_unmatched_with now p e hRel ?_ (fun _ => (report _).1) hreadsW hrows hnbW hdueW)
        apply append_unmatched_tcp_error _ _ hRel.kept.allowed.2.2.2.2.1
        intro _ _ pair
        rw [(report s).2] at pair
        cases pair
      · have hq_ge8 : 8 ≤ quoted.val.length := by
          have : ¬ (Slice.len quoted).val < (8#usize).val := hlen8
          rw [Slice.len_val, Slice.length] at this; simp at this; omega
        obtain ⟨orig, horig, horig_read, horig_full⟩ := errored_original_header_spec_full e
        obtain ⟨oqe, hqe, hqe_short, hqe_family, hqe_spec⟩ := TcpLayerTopHandshakeIcmpSpecs.quoted_ends_spec orig
        cases hoqe : oqe with
        | none =>
          rw [hoqe] at hqe
          refine hnoop (by unfold Tcp.report; simp only [hpr, Bool.false_eq_true, ↓reduceIte, hbs, bind_ok, hlen2, hquoted, hlen8, horig, hqe]) ?_
          intro _ _ pair
          have hshort := hqe_short hoqe
          have hprojected : (tcpErroredOf e).originalHeader.length <
              if byteAt (tcpErroredOf e).originalHeader 0 / 16 = 6 then 40 else 20 := by
            rw [← horig_read]
            simpa [tcpOcts] using hshort
          rw [icmp_quote_pair_of_short_original _ hprojected] at pair
          cases pair
        | some sd =>
          rcases sd with ⟨src, dst⟩
          rw [hoqe] at hqe
          obtain ⟨net, hnet, hquoteFamily⟩ := hqe_family src dst hoqe
          · have hv6_res := errored_ipv6_spec e
            let v6 : Bool := (tcpErroredOf e).ipv6
            let b : Bool := quotedNetworkIpv6 net
            by_cases hv6b : v6 != b
            · refine hnoop (by
                unfold Tcp.report
                cases net <;>
                  simp only [v6, b, quotedNetworkIpv6, hpr, Bool.false_eq_true, ↓reduceIte, hbs, bind_ok, hlen2, hquoted, hlen8,
                    horig, hqe, uncurry_apply_pair, hnet, hv6_res, hv6b] at hv6b ⊢
                all_goals rw [ite_eq_left hv6b]) ?_
              intro _ _ pair
              have hbad : (tcpErroredOf e).ipv6 ≠
                  decide (byteAt (tcpErroredOf e).originalHeader 0 / 16 = 6) := by
                rw [← horig_read, hquoteFamily]
                exact bne_iff_ne.mp hv6b
              simp [icmpQuotedPair, hbad] at pair
            · have hv6_eq_b : v6 = b := by simp at hv6b; exact hv6b
              obtain ⟨b0, hb0, hv0⟩ := ok_of_spec (Slice.index_usize_spec quoted 0#usize (by simp [Slice.length]; omega))
              obtain ⟨b1, hb1, hv1⟩ := ok_of_spec (Slice.index_usize_spec quoted 1#usize (by simp [Slice.length]; omega))
              obtain ⟨b2, hb2, hv2⟩ := ok_of_spec (Slice.index_usize_spec quoted 2#usize (by simp [Slice.length]; omega))
              obtain ⟨b3, hb3, hv3⟩ := ok_of_spec (Slice.index_usize_spec quoted 3#usize (by simp [Slice.length]; omega))
              obtain ⟨b4, hb4, hv4⟩ := ok_of_spec (Slice.index_usize_spec quoted 4#usize (by simp [Slice.length]; omega))
              obtain ⟨b5, hb5, hv5⟩ := ok_of_spec (Slice.index_usize_spec quoted 5#usize (by simp [Slice.length]; omega))
              obtain ⟨b6, hb6, hv6_⟩ := ok_of_spec (Slice.index_usize_spec quoted 6#usize (by simp [Slice.length]; omega))
              obtain ⟨b7, hb7, hv7⟩ := ok_of_spec (Slice.index_usize_spec quoted 7#usize (by simp [Slice.length]; omega))
              obtain ⟨i7, hi7_eq, hi7_val⟩ := quoted_be16_val b0 b1
              obtain ⟨i13, hi13_eq, hi13_val⟩ := quoted_be16_val b2 b3
              obtain ⟨qseq, hqseq_eq, hqseq_val⟩ := quoted_be32_val b4 b5 b6 b7
              let ends : conn.Ends := { network := net, local_port := i7, remote_port := i13 }
              obtain ⟨cnt, hcnt, _⟩ := hrows.count_ok
              obtain ⟨o2, hconn, hconn_some, hnone⟩ := connection_spec laws.rows s1 cnt hcnt ends
              obtain ⟨hqe_len, hqe_v4, hqe_v6⟩ := hqe_spec src dst net hoqe hnet
              obtain ⟨qtl, qihl, hqt_eq, quotedPathHeader⟩ :=
                quoted_path_mtu_header orig v6 (by omega)
              have hrep_prefix : Tcp.report mem s1 e =
                  (match o2 with
                  | none => ok s1
                  | some at_ => do
                    let message ← fictionet_interface_datagrams.ErroredSharedASliceU8.message e
                    let (o3, row_mut_back) ← mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s1.rows at_
                    match o3 with
                    | none => ok { s1 with rows := row_mut_back none }
                    | some row => do
                      let (effect, row1) ← icmp.Conn.icmp_error_with_quote
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst
                        row message v6 qseq qtl qihl
                      let abort ← match effect with | .Kept => ok false | .Abort => ok true
                      let (row2, returnedToListen) ←
                        if abort then do
                          let (returned, row) ← icmp.Conn.hard_icmp_close
                            mem.coreconvertAsRefSelf_BufferSliceU8Inst
                            mem.coreconvertAsMutSelf_BufferSliceU8Inst
                            mem.coreconvertAsRefSelf_RunsSliceRunInst
                            mem.coreconvertAsMutSelf_RunsSliceRunInst
                            row1
                          ok (row, returned)
                        else ok (row1, false)
                      let s2 := { s1 with rows := row_mut_back (some row2) }
                      let settled ←
                        if returnedToListen then do
                          let (_, s3) ← Tcp.settle_listen mem s2 at_
                          ok s3
                        else ok s2
                      if row2.reports.pending then ok { settled with reports_owed := true }
                      else ok settled) := by
                unfold Tcp.report
                simp only [lift, bind_ok] at hi7_eq hi13_eq hqseq_eq hqt_eq
                obtain ⟨v1, h1, hi7_eq⟩ := TcpLayerScoreboard.bind_ok_inv hi7_eq
                obtain rfl := ok_inj hi7_eq
                obtain ⟨v2, h2, hi13_eq⟩ := TcpLayerScoreboard.bind_ok_inv hi13_eq
                obtain rfl := ok_inj hi13_eq
                obtain ⟨v3, h3, hqseq_eq⟩ := TcpLayerScoreboard.bind_ok_inv hqseq_eq
                obtain ⟨v4, h4, hqseq_eq⟩ := TcpLayerScoreboard.bind_ok_inv hqseq_eq
                obtain ⟨v5, h5, hqseq_eq⟩ := TcpLayerScoreboard.bind_ok_inv hqseq_eq
                obtain rfl := ok_inj hqseq_eq
                cases net <;>
                · simp only [v6, b, quotedNetworkIpv6, ends, hpr, Bool.false_eq_true, ↓reduceIte, hbs, bind_ok, hlen2, hquoted, hlen8,
                    horig, hqe, uncurry_apply_pair, hnet, hv6_res, hv6b] at hv6b hconn hqt_eq ⊢
                  simp only [hv6b, Bool.false_eq_true, ↓reduceIte, hqt_eq, bind_ok, uncurry_apply_pair,
                    hb0, lift, h1, hb1, hb2, h2, hb3, hb4, h3, hb5, h4, hb6, h5, hb7, hconn]
                  cases o2 <;> rfl
              have hcontrol : 2 ≤ (tcpErroredOf e).control.bytes.length := by
                rw [← hbs_read]
                simpa [tcpOcts] using hbs_ge2
              obtain ⟨hqpair, hqseq_spec⟩ := icmp_quoted_pair_and_seq e quoted orig src dst net v6 i7 i13 qseq
                hcontrol hq_ge8 hq_val horig_full hqe_len hqe_v4 hqe_v6 rfl
                hv6_eq_b (hv6_eq_b.trans hquoteFamily.symm)
                (by rw [hi7_val, hv0, hv1]; rfl) (by rw [hi13_val, hv2, hv3]; rfl)
                (by rw [hqseq_val, hv4, hv5, hv6_, hv7]; rfl)
              cases o2 with
              | none =>
                exact hnoop hrep_prefix (fun _ pair hq cs hr => by rw [hqpair] at hq; cases hq; exact TcpLayerTopHandshakeIcmpNoMatch.icmp_unmatched_of_no_connection hRel hRel.open_first (fun j r hs => hnone rfl j r hs) cs hr)
              | some at_ =>
                dsimp only at hrep_prefix
                obtain ⟨row, hslot1, hft, hends_eq⟩ := hconn_some at_ rfl
                have hslot : SlotSome mem s at_ row := hslot1
                have sentSyn : row.send.una.val < row.send.max.val →
                    row.state = .SynSent → row.send.max ≠ row.send.iss := by
                  intro inFlight state maxEq
                  have unaEq := (hrows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl state)
                  rw [unaEq, maxEq] at inFlight
                  exact (Nat.lt_irrefl _ inFlight).elim
                obtain ⟨msg, hmsg, hmsg_eq⟩ := errored_message_spec e
                obtain ⟨hkind_eq, hcode_eq⟩ := hmsg_eq (hbs_bounds hbs_ge2)
                have hqpair_row : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends) := by
                  rw [hends_eq]; exact hqpair
                have ⟨n_cnt, hcnt', hat_lt, hrow_at⟩ := hslot
                obtain ⟨o3, row_mut_back, ho3_eq, hrmut⟩ := laws.rows.1 s.rows at_
                have ho3_some : o3 = some row := ok_inj (ho3_eq.symm.trans hrow_at)
                subst ho3_some
                have hback_of : ∀ r_new : conn.Conn Bf Rn,
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.count (row_mut_back (some r_new)) =
                      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
                    ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row (row_mut_back (some r_new)) j =
                      if j = at_ then ok (some r_new) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
                  fun r_new => laws.rows.2.1 s.rows at_ row row_mut_back hrmut r_new
                have hwf_i := hrows.slot_wf at_ row hslot
                have hf_i := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
                have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
                have huna_lt : row.send.una.val < 2 ^ 62 := by
                  have := hf_i.2.2.1; have := hf_i.2.2.2.1; have := hf_i.2.2.2.2.1; omega
                obtain ⟨said, eff_i, row1, hreading, hicmp, hcases⟩ := icmp_error_with_quote_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row msg v6 qseq qtl qihl huna_lt
                rw [hmsg, bind_ok, show s1.rows = s.rows from rfl, hrmut, bind_ok] at hrep_prefix
                simp only [uncurry_apply_pair, hicmp, bind_ok] at hrep_prefix
                rcases hcases with ⟨heffect, hrow1, hignored⟩ | hcases
                · simp only [heffect, hrow1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hrep_prefix
                  let s' : Tcp M Bf Rn Rw Ow :=
                    if row.reports.pending then { s1 with rows := row_mut_back (some row), reports_owed := true }
                    else { s1 with rows := row_mut_back (some row) }
                  have hrep_ok : Tcp.report mem s1 e = ok s' := by
                    dsimp only [s']; cases hp : row.reports.pending <;> simpa only [hp, Bool.false_eq_true, ↓reduceIte] using hrep_prefix
                  refine arrive_icmp_matched_quiet now eff p e at_ row msg v6 row.changed row.soft_error
                    hRel hreadsW hrows hnbW hdueW heff (harr_of s' hrep_ok) hslot hft hproto6 hqpair_row rfl hkind_eq hcode_eq hreading ?_ ?_
                  · rcases hignored with hquench | ⟨pos, hlift, houtside⟩
                    · exact Or.inl ⟨hquench, rfl, rfl⟩
                    · exact Or.inr (Or.inl ⟨qseq, pos, hqseq_spec, hlift, houtside, rfl, rfl⟩)
                  · have rowFrame : ({ row with changed := row.changed, incarnation.soft_error := row.soft_error } :
                        conn.Conn Bf Rn) = row := by cases row; rfl
                    refine ⟨by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                      by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                      by dsimp [s']; split <;> rfl, by dsimp [s']; split; exact Or.inl rfl; exact Or.inr rfl,
                      by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                      by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> exact (hback_of row).1, fun j => ?_⟩
                    rw [rowFrame]
                    dsimp [s']; split <;> exact (hback_of row).2 j
                · rcases hcases with ⟨pos, hlift, huna_le, hpos_lt, hcases⟩
                  by_cases ordinary : said = .Hard ∨ said = .Soft
                  · have disposition : (eff_i, row1) = icmpQuoteDisposition row msg v6 said := by
                      rcases ordinary with hs | hs <;> simpa only [hs] using hcases
                    by_cases opensHard : said = .Hard ∧ (row.state = .SynSent ∨ row.state = .SynReceived)
                    · have hardReading : icmp.reading msg v6 = ok .Hard := opensHard.1 ▸ hreading
                      have openState := opensHard.2
                      by_cases opened : row.opened = .Active
                      · have reset := hrows.live_no_reset at_ row hslot (by
                          rcases openState with state | state <;> rw [state] <;> intro impossible <;> cases impossible)
                        obtain ⟨rs, mask, nativeReport, nativeClose, _, sound, deferred⟩ :=
                          icmp_opening_hard_active_result
                            mem.coreconvertAsRefSelf_BufferSliceU8Inst
                            mem.coreconvertAsMutSelf_BufferSliceU8Inst
                            mem.coreconvertAsRefSelf_RunsSliceRunInst
                            mem.coreconvertAsMutSelf_RunsSliceRunInst
                            row msg v6 qseq qtl qihl pos hardReading hlift ⟨huna_le, hpos_lt⟩
                            openState opened reset
                        obtain ⟨abort, marked⟩ := Prod.mk.inj (ok_inj (hicmp.symm.trans nativeReport))
                        let closed : conn.Conn Bf Rn :=
                          { synSentAbortedRow (icmpQuoteDisposition row msg v6 .Hard).2 rs with
                            incarnation.cold_mask := mask }
                        let writeback : Tcp M Bf Rn Rw Ow := { s1 with rows := row_mut_back (some closed) }
                        let final : Tcp M Bf Rn Rw Ow :=
                          if closed.reports.pending then { writeback with reports_owed := true } else writeback
                        have reportRun : Tcp.report mem s1 e = ok final := by
                          simp only [abort, marked, bind_ok, uncurry_apply_pair, ↓reduceIte,
                            Bool.false_eq_true, nativeClose] at hrep_prefix
                          rw [hrep_prefix]
                          change (if closed.reports.pending = true then
                            ok { writeback with reports_owed := true } else ok writeback) = ok final
                          by_cases pending : closed.reports.pending = true <;>
                            simp only [final, pending, Bool.false_eq_true, ↓reduceIte]
                        have write := hback_of closed
                        have update : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 final at_ closed := by
                          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          all_goals dsimp [final, writeback]; split
                          all_goals first
                            | rfl
                            | exact write.1
                            | intro j different; simpa only [different, ↓reduceIte] using write.2 j
                            | simpa only [↓reduceIte] using write.2 at_
                        have reportFlag : s1.reports_owed = true → final.reports_owed = true := by
                          intro flag
                          dsimp [final, writeback]
                          split <;> first | rfl | exact flag
                        have adviceFlag : s1.advice_owed = true → final.advice_owed = true := by
                          intro flag
                          dsimp [final, writeback]
                          split <;> exact flag
                        have selectedReport : closed.reports.pending = true → final.reports_owed = true := by
                          intro pending
                          simp [final, writeback, pending]
                        have opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
                            row.state = .SynReceived := by
                          rcases openState with sent | received
                          · have una := (hrows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl sent)
                            refine Or.inl ⟨sent, ?_⟩
                            rw [← una]
                            exact Nat.lt_of_le_of_lt huna_le hpos_lt
                          · exact Or.inr received
                        apply arrive_icmp_clocked_report now eff p e hRel hreadsW hrows hnbW hdueW hclk heff
                          reportRun
                        dsimp only
                        intro clockedRel clockedReads clockedRows clockedTimers clockedDue
                        have clockedSlot : SlotSome mem s1 at_ row := hslot
                        obtain ⟨clockedInc, last, rowMatch, _⟩ :=
                          slot_tcb_inc clockedRows clockedSlot hft
                        have active : ActiveRowInc mem laws s1 cs _ at_ row clockedInc :=
                          ⟨clockedSlot, fun hclosed => by rw [hclosed] at hft; exact hft, last, rowMatch⟩
                        obtain ⟨relation, eventsAt, timely, records⟩ := active_hard_icmp_native_step (b := .Upward (.Error p e))
                          clockedRel clockedReads clockedRows clockedTimers clockedDue active opening opened
                          update reportFlag adviceFlag selectedReport msg v6 (tcpErroredOf e)
                          hardReading rfl hkind_eq.symm hcode_eq.symm hproto6 hqpair_row qseq pos hqseq_spec
                          hlift ⟨huna_le, hpos_lt⟩ rfl rs mask rfl sound deferred
                        have atClock : s1.clock.val = (tcpHostForm config.receive_bytes key).clock l now := by
                          change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
                          rw [heff, hRel.clock_inv.clock_eq, Nat.max_comm]
                        exact ⟨_, relation, atClock ▸ eventsAt, atClock ▸ timely, records⟩
                      · have passive : row.opened = .Passive := by
                          cases role : row.opened
                          · exact (opened role).elim
                          · rfl
                        obtain ⟨oldInc, _, oldMatch, _⟩ := slot_tcb_inc hrows hslot hft
                        have received : row.state = .SynReceived := by
                          rcases openState with sent | received
                          · exact (opened (syn_sent_opened_active oldMatch sent)).elim
                          · exact received
                        obtain ⟨rs, mask, nativeReport, _, clean, saved, nativeClose, sound, deferred⟩ :=
                          icmp_opening_hard_passive_result
                            mem.coreconvertAsRefSelf_BufferSliceU8Inst
                            mem.coreconvertAsMutSelf_BufferSliceU8Inst
                            mem.coreconvertAsRefSelf_RunsSliceRunInst
                            mem.coreconvertAsMutSelf_RunsSliceRunInst
                            row msg v6 qseq qtl qihl pos hardReading hlift ⟨huna_le, hpos_lt⟩
                            received passive
                        obtain ⟨abort, marked⟩ := Prod.mk.inj (ok_inj (hicmp.symm.trans nativeReport))
                        let noted := (icmpQuoteDisposition row msg v6 .Hard).2
                        let listener : conn.Conn Bf Rn :=
                          { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow noted rs with
                            incarnation.cold_mask := mask }
                        let writeback : Tcp M Bf Rn Rw Ow :=
                          { s1 with rows := row_mut_back (some listener) }
                        obtain ⟨midSlot, conflictIff⟩ :=
                          passive_hard_icmp_writeback_conflict (laws := laws) (s := s1)
                            (listener := listener) hslot hrmut rfl rfl
                        have settled := settle_hard_icmp_listener_spec laws writeback at_ noted rs mask midSlot
                        have reportAfter (conflict : Bool) (s2 : Tcp M Bf Rn Rw Ow)
                            (run : Tcp.settle_listen mem writeback at_ = ok (conflict, s2)) :
                            Tcp.report mem s1 e = ok
                              (if listener.reports.pending then { s2 with reports_owed := true } else s2) := by
                          simp only [abort, marked, bind_ok, uncurry_apply_pair, ↓reduceIte,
                            nativeClose] at hrep_prefix
                          rw [hrep_prefix]
                          change (do
                            let settled ← (do let (_, t) ← Tcp.settle_listen mem writeback at_; ok t)
                            if listener.reports.pending then ok { settled with reports_owed := true }
                            else ok settled) = _
                          rw [run]
                          simp only [bind_ok, uncurry_apply_pair]
                          cases pending : listener.reports.pending <;> simp [pending]
                        have finish (conflict : Bool) (s2 : Tcp M Bf Rn Rw Ow) (after : conn.Conn Bf Rn)
                            (run : Tcp.settle_listen mem writeback at_ = ok (conflict, s2))
                            (written : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s2 at_ after)
                            (flags : s2.reports_owed = s1.reports_owed ∧ s2.advice_owed = s1.advice_owed)
                            (frame : after.generation = row.generation ∧ after.ends = row.ends ∧
                              after.bound = row.bound ∧ after.reset = row.reset ∧
                              (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
                              after.reports = listener.reports ∧
                              after.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
                            (outcome : (TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s1 at_
                                row.ends.local_port row.bound ∧ after.state = .Closed) ∨
                              (¬ TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s1 at_
                                row.ends.local_port row.bound ∧ after.state = .Listen))
                            (shape : after = listener ∨
                              arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                                mem.coreconvertAsRefSelf_RunsSliceRunInst
                                mem.coreconvertAsMutSelf_RunsSliceRunInst listener = ok after) :
                            TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now
                              (.Upward (.Error p e)) := by
                          let final := if listener.reports.pending then { s2 with reports_owed := true } else s2
                          obtain ⟨generation, ends, bound, reset, afterDeferred, afterReports, advice⟩ := frame
                          have update : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 final at_ after := by
                            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                            all_goals dsimp [final]; split
                            all_goals first
                              | exact written.clock | exact written.owed | exact written.owed_start
                              | exact written.owed_len | exact written.key_eq | exact written.turn
                              | exact written.deferred_mask | exact written.deferred_at
                              | exact written.count | exact written.other | exact written.at_row
                          have reportFlag : s1.reports_owed = true → final.reports_owed = true := by
                            intro owed
                            dsimp [final]
                            split <;> first | rfl | exact flags.1.trans owed
                          have adviceFlag : s1.advice_owed = true → final.advice_owed = true := by
                            intro owed
                            dsimp [final]
                            split <;> exact flags.2.trans owed
                          have noReport : final.reports_owed = false → after.reports.pending = false := by
                            intro off
                            rw [afterReports]
                            cases state : listener.reports.pending
                            · rfl
                            · simp [final, state] at off
                          apply arrive_icmp_clocked_report now eff p e hRel hreadsW hrows hnbW hdueW hclk heff
                            (reportAfter conflict s2 run)
                          dsimp only
                          intro clockedRel reads rows timers due
                          have clockedSlot : SlotSome mem s1 at_ row := hslot
                          obtain ⟨inc, last, matched, _⟩ := slot_tcb_inc rows clockedSlot hft
                          have active : ActiveRowInc mem laws s1 cs _ at_ row inc :=
                            ⟨clockedSlot, fun hclosed => by rw [hclosed] at hft; exact hft, last, matched⟩
                          have noAdvice : final.advice_owed = false → after.retrans.negative_advice_owed = false := by
                            intro off
                            have beforeOff : s1.advice_owed = false := by
                              cases old : s1.advice_owed
                              · rfl
                              · rw [off] at adviceFlag
                                cases adviceFlag old
                            rw [advice]
                            exact clockedRel.host_queue.advice_owed_sound beforeOff at_ row clockedSlot
                          have reports : after.reports = (icmpQuoteDisposition row msg v6 .Hard).2.reports :=
                            afterReports
                          obtain ⟨_, _, _, pendingBefore, _⟩ := clockedRel.host_queue.pending_reports_match
                          have pending : after.reports.pending = true ↔ rowPendingReports after ≠ [] := by
                            cases setting : row.settings.reports
                            case Off =>
                              have kept : after.reports = row.reports := by
                                rw [reports]
                                simp [icmpQuoteDisposition, setting]
                              unfold rowPendingReports
                              rw [kept]
                              exact pendingBefore at_ row clockedSlot
                            case On =>
                              let tag : conn.IcmpReport := ⟨true, v6, msg.kind, msg.code⟩
                              have added : after.reports = { row.reports with icmp := tag, pending := true } := by
                                rw [reports]
                                simp [icmpQuoteDisposition, setting, tag]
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
                          have entryTime := inc_entries_time_le reads matched.in_names
                            (List.mem_of_getLast? last) clockedRel.clock_inv.host_time_le
                          obtain ⟨pair, hard, notTooBig, flight, mtu⟩ :=
                            opening_hard_icmp_model_inputs reads rows active hft msg v6 (tcpErroredOf e)
                              hardReading rfl hkind_eq.symm hcode_eq.symm hqpair_row qseq pos hqseq_spec
                              hlift ⟨huna_le, hpos_lt⟩
                          have beforeSlot := TcpLayerTopTimersTickSlot.slotInv_of_invs
                            clockedRel.clock_inv clockedRel.host_queue rows timers due clockedSlot
                          obtain ⟨relation, eventsAt, timely, records⟩ :=
                            passive_hard_icmp_rel_of_settled_slot (b := .Upward (.Error p e))
                              clockedRel reads rows timers due active received passive update reportFlag adviceFlag
                              generation ends bound reset afterDeferred outcome pending msg v6 (tcpErroredOf e)
                              rfl hkind_eq.symm hcode_eq.symm reports hproto6 pair hard notTooBig flight rfl
                              entryTime (mtu s1.clock.val true) (by
                                dsimp only
                                intro cs' lastListen
                                rw [update.clock]
                                rcases shape with rfl | closeRun
                                · exact passive_hard_icmp_listen_slot_inv beforeSlot received msg v6 rs mask
                                    ⟨clean, saved⟩ (lastListen rfl) noReport noAdvice sound
                                    (passive_hard_icmp_listen_readback reads rows active received passive
                                      msg v6 (tcpErroredOf e) rs mask)
                                · exact passive_hard_icmp_closed_slot_inv beforeSlot hft msg v6 rs mask
                                    closeRun sound noReport noAdvice)
                          have atClock : s1.clock.val = (tcpHostForm config.receive_bytes key).clock l now := by
                            change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
                            rw [heff, hRel.clock_inv.clock_eq, Nat.max_comm]
                          exact ⟨_, relation, atClock ▸ eventsAt, atClock ▸ timely, records⟩
                        have written := hback_of listener
                        rcases settled with ⟨blocked, back, closed, closeMut, settle, closeRun, state, _, reports⟩ |
                          ⟨free, settle⟩
                        · let final : Tcp M Bf Rn Rw Ow := { writeback with rows := back (some closed) }
                          have readback := laws.rows.2.1 writeback.rows at_ listener back closeMut closed
                          have update : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 final at_ closed := by
                            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, readback.1.trans written.1, ?_, ?_⟩
                            · intro j other
                              have same := readback.2 j
                              simp only [other, ↓reduceIte] at same
                              exact same.trans (by simpa only [other, ↓reduceIte] using written.2 j)
                            · simpa only [↓reduceIte] using readback.2 at_
                          refine finish true final closed settle update ⟨rfl, rfl⟩ ?_
                            (Or.inl ⟨conflictIff.mp blocked, state⟩) (Or.inr closeRun)
                          obtain ⟨_, selected, _, run, shape, deferred, _⟩ :=
                            TcpLayerTopTimersTickRow.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
                              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                              mem.coreconvertAsMutSelf_RunsSliceRunInst listener
                          have same := ok_inj (closeRun.symm.trans run)
                          rw [same, shape]
                          exact ⟨rfl, rfl, rfl, rfl, by rwa [shape] at deferred, rfl, rfl⟩
                        · have update : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 writeback at_ listener := by
                            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, written.1, ?_, ?_⟩
                            · intro j other
                              simpa only [other, ↓reduceIte] using written.2 j
                            · simpa only [↓reduceIte] using written.2 at_
                          exact finish false writeback listener settle update ⟨rfl, rfl⟩
                            ⟨rfl, rfl, rfl, rfl, deferred, rfl, rfl⟩
                            (Or.inr ⟨fun h => free (conflictIff.mpr h), rfl⟩) (Or.inl rfl)
                    · let notice := { row.reports with
                          icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
                          pending := true }
                      let reports := match row.settings.reports with
                        | .Off => row.reports
                        | .On => notice
                      have kept : (eff_i, row1) = (icmp.Effect.Kept,
                          { row with changed := true, reports := reports, incarnation.soft_error := some msg }) := by
                        rw [disposition, icmp_quote_disposition_kept row msg v6 said ordinary opensHard]
                        unfold icmpQuoteDisposition reports notice
                        cases row.settings.reports <;> rfl
                      obtain ⟨heffect, hrow1⟩ := Prod.mk.inj kept
                      have ordinaryNotTooBig : ∀ mtu, said ≠ .TooBig mtu := by
                        intro mtu
                        rcases ordinary with hs | hs <;> simp [hs]
                      have hnq : !(!v6 && msg.kind.val == 4) = true := by
                        obtain ⟨read, hr, nq, _, _⟩ := icmp_reading_spec msg v6
                        have same : read = said := ok_inj (hr.symm.trans hreading)
                        subst read
                        exact nq (by rcases ordinary with hs | hs <;> simp [hs])
                      have keptRun (r : conn.Conn Bf Rn) (shape : row1 = r) :
                          Tcp.report mem s1 e = ok (if r.reports.pending then
                            { s1 with rows := row_mut_back (some r), reports_owed := true }
                            else { s1 with rows := row_mut_back (some r) }) := by
                        simp only [heffect, shape, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hrep_prefix
                        cases hp : r.reports.pending <;>
                          simpa only [hp, Bool.false_eq_true, ↓reduceIte] using hrep_prefix
                      cases settings : row.settings.reports
                      · let r : conn.Conn Bf Rn := { row with changed := true, incarnation.soft_error := some msg }
                        let s' : Tcp M Bf Rn Rw Ow := if r.reports.pending then
                          { s1 with rows := row_mut_back (some r), reports_owed := true }
                          else { s1 with rows := row_mut_back (some r) }
                        have shape : row1 = r := by simpa only [reports, settings, notice] using hrow1
                        refine arrive_icmp_matched_quiet now eff p e at_ row msg v6 true (some msg)
                          hRel hreadsW hrows hnbW hdueW heff (harr_of s' (keptRun r shape)) hslot hft hproto6 hqpair_row rfl hkind_eq hcode_eq
                          hreading (Or.inr (Or.inr (Or.inl ⟨ordinary, settings, rfl, rfl⟩))) ?_
                        refine ⟨by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                          by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                          by dsimp [s']; split <;> rfl, by dsimp [s']; split; exact Or.inl rfl; exact Or.inr rfl,
                          by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                          by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> exact (hback_of r).1,
                          fun j => by dsimp [s']; split <;> exact (hback_of r).2 j⟩
                      · let r : conn.Conn Bf Rn :=
                          { row with changed := true, reports := notice, incarnation.soft_error := some msg }
                        let s' : Tcp M Bf Rn Rw Ow := { s1 with rows := row_mut_back (some r), reports_owed := true }
                        have shape : row1 = r := by simpa only [reports, settings, notice] using hrow1
                        have hrep : Tcp.report mem s1 e = ok s' := keptRun r shape
                        refine arrive_icmp_report_on now eff p e at_ row msg v6 (qseq, pos) (qseq, pos) hRel hreadsW hrows hnbW hdueW heff
                          (harr_of s' hrep) hslot hft
                          (sentSyn (Nat.lt_of_le_of_lt huna_le hpos_lt)) hproto6 hqpair_row hqseq_spec rfl hkind_eq
                          hcode_eq hreading ordinaryNotTooBig hnq hlift huna_le hpos_lt
                          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                            (hback_of r).1, (hback_of r).2⟩
                  · cases said with
                    | Quench => simp at hcases
                    | Hard => exact (ordinary (Or.inl rfl)).elim
                    | Soft => exact (ordinary (Or.inr rfl)).elim
                    | TooBig mtu =>
                      obtain ⟨effectKept, reduced, path, _, capped⟩ := hcases
                      have legacyQuote (ipv4 : v6 = false) :
                          qtl.val = be16At (tcpErroredOf e).originalHeader 2 ∧
                          qihl.val = 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16) := by
                        rw [← horig_read]
                        exact quotedPathHeader ipv4
                      have selectedIPv4 (ipv4 : v6 = false) :
                          quotedNetworkIpv6 row.ends.network = false := by
                        rw [hends_eq]
                        change b = false
                        exact hv6_eq_b.symm.trans ipv4
                      have legacySelection (ipv4 : v6 = false) (zero : mtu = 0#u32) :=
                        path_mtu_legacy_plateau _ _ _ _ (selectedIPv4 ipv4) (zero ▸ path)
                      have nativeEffect := selected_too_big_native_effect _ _ _ _ path capped
                      have keepsOwes := nativeEffect.2.2.2.2.2.2.2.2.2.1
                      let final : Tcp M Bf Rn Rw Ow :=
                        if row.reports.pending then
                          { s1 with rows := row_mut_back (some row1), reports_owed := true }
                        else { s1 with rows := row_mut_back (some row1) }
                      have reportRun : Tcp.report mem s1 e = ok final := by
                        simp only [effectKept, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
                          ↓reduceIte, nativeEffect.2.1] at hrep_prefix
                        cases pending : row.reports.pending <;>
                          simpa only [final, pending, Bool.false_eq_true, ↓reduceIte] using hrep_prefix
                      have selectedFamily : quotedNetworkIpv6 row.ends.network = v6 := by
                        rw [hends_eq]
                        change b = v6
                        exact hv6_eq_b.symm
                      have cappedPath (inc : Inc Msg) (matched : TcpLayerTopRowPath.RowPathCong reduced inc) :
                          TcpLayerTopRowPath.RowPathCong row1 inc := by
                        split at capped
                        · obtain ⟨_, _, rfl⟩ := capped
                          exact matched.of_same (TcpLayerTopRowPath.RowPathCong.same_state rfl)
                            rfl rfl rfl rfl (fun _ => rfl)
                        · rwa [capped]
                      have originalComplete : 4 ≤ (tcpErroredOf e).originalHeader.length := by
                        rw [← horig_read]
                        simpa only [tcpOcts, List.length_map] using Nat.le_trans (by decide : 4 ≤ 20) hqe_len
                      have quoteBounds : e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length := by
                        by_contra invalid
                        rw [hq_val, ite_eq_right invalid] at hq_ge8
                        simp at hq_ge8
                      have controlBounds :
                          e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length := by
                        exact ⟨(horig_full hqe_len).1.trans quoteBounds.1, quoteBounds.2⟩
                      by_cases below : if v6 then mtu < icmp.MTU_MIN_V6
                          else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4
                      · have unchanged := path_mtu_below_floor
                          mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst
                          row mtu qtl qihl
                          (by rw [selectedFamily]; exact below)
                        have reducedEq : reduced = row := ok_inj (path.symm.trans unchanged)
                        have rowEq : row1 = row := by
                          rw [reducedEq] at capped
                          simpa using capped
                        have notSoft : (tcpErroredOf e).soft = false := by
                          obtain ⟨said, read, _, _, isMtu⟩ := icmp_reading_spec msg v6
                          have kind := isMtu mtu (ok_inj (read.symm.trans hreading))
                          rcases kind with ⟨hv6, kind⟩ | ⟨hv6, kind, code⟩
                          · simp [IcmpError.soft, hv6, ← hkind_eq, kind]
                          · simp [IcmpError.soft, hv6, ← hkind_eq, ← hcode_eq, kind, code]
                        have noFeedback : ∀ a pre limit, (tcpErroredOf e).pathMtuFeedback a pre limit = none := by
                          intro a pre limit
                          have native := icmp_reading_mtu_wire e msg v6 mtu hmsg controlBounds hreading
                          cases family : v6
                          · have rejected : mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4 := by
                              simpa only [family, Bool.false_eq_true, ↓reduceIte] using below
                            have wire : be16At (tcpErroredOf e).control.bytes 6 = mtu.val := by
                              simpa only [family, Bool.false_eq_true, ↓reduceIte] using native.symm
                            apply icmpPathMtuFeedback_ipv4_explicit_none _ _ _ _ family
                            · rw [wire]
                              intro value
                              exact rejected.1 (UScalar.eq_of_val_eq value)
                            · left
                              rw [wire]
                              have belowNative := rejected.2
                              change mtu.val < icmp.MTU_MIN_V4.val at belowNative
                              rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide] at belowNative
                              exact belowNative
                          · have rejected : mtu < icmp.MTU_MIN_V6 := by simpa only [family, ↓reduceIte] using below
                            have wire : be32At (tcpErroredOf e).control.bytes 4 = mtu.val := by
                              simpa only [family, ↓reduceIte] using native.symm
                            apply icmpPathMtuFeedback_ipv6_none _ _ _ _ family
                            left
                            rw [wire]
                            change mtu.val < icmp.MTU_MIN_V6.val at rejected
                            rw [show icmp.MTU_MIN_V6.val = 1280 by unfold icmp.MTU_MIN_V6; decide] at rejected
                            exact rejected
                        refine arrive_icmp_matched_quiet now eff p e at_ row msg v6 row.changed row.soft_error
                          hRel hreadsW hrows hnbW hdueW heff (harr_of final reportRun) hslot hft hproto6 hqpair_row rfl hkind_eq hcode_eq hreading
                          (Or.inr (Or.inr (Or.inr ⟨notSoft, noFeedback, rfl, rfl⟩))) ?_
                        have rowFrame : ({ row with changed := row.changed, incarnation.soft_error := row.soft_error } :
                            conn.Conn Bf Rn) = row := by cases row; rfl
                        dsimp only [final]
                        rw [rowEq, rowFrame]
                        split
                        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl,
                            (hback_of row).1, (hback_of row).2⟩
                        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, rfl,
                            (hback_of row).1, (hback_of row).2⟩
                      · obtain ⟨incPath, clockedRel, pathReads, pathRows, pathNotBefore, pathDue,
                            activePath, pathCong, livePath, atTime, onTime⟩ :=
                          TcpLayerTopRowsInvPlusSteps.clock_step_selected_path now hRel hreadsW ⟨hrows, hrec⟩
                            hnbW hdueW hslot hft ⟨huna_le, hpos_lt⟩
                        obtain ⟨selectedPath, _, lastPath, matchedPath⟩ := activePath
                        have recorded := List.mem_of_getLast? lastPath
                        have record := pathReads.1 (slotRecordId at_ row) matchedPath.in_names
                        obtain ⟨net, networkRead, eventOk, trace⟩ := record.2.2.2.2.2.2.2.2 incPath recorded
                        have sent : row.send.iss.val < row.send.max.val :=
                          Nat.lt_of_le_of_lt hf_i.2.1 (Nat.lt_of_le_of_lt huna_le hpos_lt)
                        obtain ⟨issRead, unaRead, nextRead, _, _⟩ := matchedPath.snd_sync hft sent
                        have cycle : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
                        have flight : (tcpErroredOf e).seqInFlight incPath.agreed incPath.proto = true :=
                          seqInFlight_of_lift_seq (by rw [issRead]; rfl) unaRead nextRead hqseq_spec
                            (by have := hf_i.1; have := hf_i.2.1; omega)
                            (by have := hf_i.2.2.1; have := hf_i.2.2.2.1; have := hf_i.2.2.2.2.1; omega)
                            hf_i.2.2.2.2.2.1 hlift huna_le hpos_lt
                        let t := (tcpHostForm config.receive_bytes key).clock l now
                        have timeRead : t = eff.val := by
                          rw [heff, hRel.clock_inv.clock_eq]
                          exact Nat.max_comm _ _
                        have clockRead :
                            (if now > s.clock then { s with clock := now } else s).clock.val = eff.val := by
                          rw [heff]
                          split
                          · rename_i advanced
                            change s.clock.val < now.val at advanced
                            exact (Nat.max_eq_right (Nat.le_of_lt advanced)).symm
                          · rename_i held
                            change ¬ s.clock.val < now.val at held
                            exact (Nat.max_eq_left (Nat.le_of_not_gt held)).symm
                        have started : phase incPath.agreed incPath.proto ≠ .start := by
                          rw [matchedPath.phase_eq]
                          cases state : row.state <;>
                            simp [rowPhase, state, HasFourTuple, sent] at hft ⊢
                        have logTime : ∀ event ∈ toHostLog (l ++ [.clockTick t]), ∀ time,
                            event.time = some time → time ≤ t := by
                          intro event member time read
                          rw [timeRead, ← clockRead]
                          exact clockedRel.clock_inv.host_time_le event member time read
                        have traceTime : ∀ entry ∈ entries incPath.log, entry.time ≤ t :=
                          inc_entries_time_le pathReads matchedPath.in_names recorded logTime
                        have nativePath := TcpLayerTopRowPathNative.path_mtu_row_path
                          mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst
                          mtu qtl qihl path pathCong hft livePath
                        have networkFamily : net.version = if v6 then .v6 else .v4 := by
                          have rowVersion : net.version = TcpLayerTopRowPath.rowIpVersion row := by
                            rw [← matchedPath.pair_eq hft] at networkRead
                            unfold endsToPair at networkRead
                            cases family : row.ends.network <;>
                              simp only [family, network, Option.some.injEq] at networkRead <;>
                              subst net <;> simp [TcpLayerTopRowPath.rowIpVersion, family, Network.version]
                          rw [rowVersion, ← selectedFamily]
                          cases family : row.ends.network <;>
                            simp [TcpLayerTopRowPath.rowIpVersion, quotedNetworkIpv6, family]
                        have noPending := matchedPath.no_pending_obl
                        have lastAckLive : lastAck incPath.agreed incPath.proto = true →
                            ourFinAcked incPath.agreed incPath.proto = false := by
                          intro last
                          have lastRead := (matchedPath.state_sync hft).2.2.1
                          have ackRead := (matchedPath.state_sync hft).2.2.2
                          rw [last] at lastRead
                          cases state : row.state <;> simp only [state] at lastRead ackRead
                          all_goals first | exact ackRead | cases lastRead
                        have noTimeWait : timeWait incPath.agreed incPath.proto = false := by
                          rw [(matchedPath.state_sync hft).1]
                          cases state : row.state <;> first | rfl | exact (livePath state).elim
                        have timeWaitLive (waiting : timeWait incPath.agreed incPath.proto = true) :
                            t < twAnchor incPath.agreed incPath.proto + 2 * mslMs := by
                          rw [noTimeWait] at waiting
                          cases waiting
                        let pathCap := TcpLayerTopRowPath.cfgPath config.receive_bytes key
                          (TcpLayerTopRowPath.rowIpVersion row) [] - fixedHeaderLen
                        have explicitTrace
                            (nonzero : mtu ≠ 0#u32)
                            (cut : min reduced.send_cold.path_mss.val pathCap <
                              min row.send_cold.path_mss.val pathCap) :=
                          TcpLayerTopRowPathNative.explicit_reduction_trace_of_path_cut
                            config.receive_bytes key matchedPath pathCong hft livePath networkRead
                            t e msg v6 mtu qtl qihl nonzero path cut trace noPending traceTime
                            hmsg controlBounds hreading rfl networkFamily hproto6 flight
                            matchedPath.not_ended matchedPath.not_awaiting_rst matchedPath.not_pending_abort
                            lastAckLive timeWaitLive
                        have legacyTrace
                            (ipv4 : v6 = false) (zero : mtu = 0#u32)
                            (cut : min reduced.send_cold.path_mss.val pathCap <
                              min row.send_cold.path_mss.val pathCap) :=
                          TcpLayerTopRowPathNative.legacy_reduction_trace_of_path_update
                            config.receive_bytes key matchedPath pathCong hft livePath networkRead
                            (selectedIPv4 ipv4) t e msg qtl qihl (by simpa only [zero] using path)
                            (Or.inr cut) trace noPending traceTime hmsg controlBounds
                            (by simpa only [ipv4, zero] using hreading) ipv4 hproto6 flight originalComplete
                            (legacyQuote ipv4).1 matchedPath.not_ended matchedPath.not_awaiting_rst
                            matchedPath.not_pending_abort lastAckLive timeWaitLive
                        have notSynRecv (establishedRow : established incPath.agreed incPath.proto = true) :
                            row.state ≠ .SynReceived := by
                          intro synRecv
                          have unacked := (pathRows.1.syn_una_iss_sync at_ row selectedPath hft).1
                            (Or.inr synRecv)
                          have acked := (matchedPath.snd_sync hft sent).2.2.2.1
                          unfold established at establishedRow
                          rw [acked, unacked] at establishedRow
                          simp at establishedRow
                        have congestionAfterReduction (reported : U32)
                            (written : PathMtuWrite row reduced reported.val
                              (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
                            (establishedRow : established incPath.agreed incPath.proto = true) :
                            ∃ current, CongestionRecordOk (tcpLocalConfigOf config.receive_bytes key)
                              net incPath.agreed
                              (entries incPath.log ++ [.icmp t (tcpErroredOf e),
                                .wire (.pathMtuReduced t
                                  (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))]) current ∧
                              current.cwnd = row1.congestion.cwnd.val ∧
                              current.ssthresh = row1.congestion.ssthresh.val ∧
                              current.smss = row1.congestion.mss.val := by
                          obtain ⟨⟨previous, seen, oldWindow, oldThreshold, oldMss⟩, _⟩ :=
                            matchedPath.cong_sync hft establishedRow
                          obtain ⟨_, _, _, _, _, _, _, _, sameMss, _, window, threshold, mss⟩ := nativeEffect
                          have routes := TcpLayerTopRouteFree.routeFree_of_kept
                            clockedRel.kept.below clockedRel.kept.above pathReads
                            matchedPath.in_names incPath recorded
                          have notSynSent := TcpLayerTopTimersTickRecordInputs.not_synSent_of_established
                            matchedPath establishedRow
                          have cap := TcpLayerTopRowPathNative.RowPathCong.cap_after_write
                            matchedPath pathCong routes hft livePath notSynSent establishedRow
                            config.receive_bytes key net networkRead written t (tcpErroredOf e)
                          let current : CongestionVars :=
                            { previous with
                              cwnd := row1.congestion.cwnd.val,
                              ssthresh := row1.congestion.ssthresh.val,
                              smss := row1.congestion.mss.val }
                          refine ⟨current, ?_, rfl, rfl, rfl⟩
                          exact congestion_record_after_path_reduction
                            (tcpLocalConfigOf config.receive_bytes key) net incPath.agreed
                            (entries incPath.log) t
                            (reported.val - TcpLayerTopRowPathNative.rowIpHeader row) (tcpErroredOf e)
                            previous current seen
                            (by simpa only [current, oldWindow] using window (notSynRecv establishedRow))
                            (by simpa only [current, oldThreshold, threshold] using
                              Nat.le_refl row.congestion.ssthresh.val)
                            (by simpa only [current, sameMss] using cap)
                            (by simpa only [current, oldMss] using mss)
                        let reductionLog (reported : U32) :=
                          entries incPath.log ++ [.icmp t (tcpErroredOf e),
                            .wire (.pathMtuReduced t
                              (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))]
                        let incAfterReduction (reported : U32) : Inc Msg :=
                          { incPath with own := incPath.own ++ [.entry (.icmp t (tcpErroredOf e)),
                            .entry (.wire (.pathMtuReduced t
                              (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))] }
                        have incAfterReductionEntries (reported : U32) :
                            entries (incAfterReduction reported).log = reductionLog reported := by
                          change entries (incPath.carried ++ (incPath.own ++ _)) = _
                          rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
                          rfl
                        have incAfterReductionOk (reported : U32)
                            (traced : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
                              tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened) :
                            (incAfterReduction reported).Ok (tcpLocalConfigOf config.receive_bytes) key 0
                              tcpEndpointConfig := by
                          refine ⟨net, networkRead, ?_, ?_⟩
                          · intro entry member
                            change entry ∈ incPath.own ++ [_, _] at member
                            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
                            rcases member with old | rfl | rfl
                            · exact eventOk entry old
                            · trivial
                            · trivial
                          · change EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
                              tcpEndpointConfig incPath.agreed (entries (incAfterReduction reported).log)
                              incPath.start.isReopened
                            rw [incAfterReductionEntries]
                            exact traced
                        have pathRowAfterReduction (reported : U32)
                            (written : PathMtuWrite row reduced reported.val
                              (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
                            (inc' : Inc Msg) (tail : List (Entry Msg))
                            (logged : entries inc'.log = reductionLog reported ++ tail)
                            (neutral : ∀ entry ∈ tail, ∀ time limit,
                              entry ≠ .wire (.pathMtuReduced time limit) ∧
                              entry ≠ .wire (.pathMtuConfirmed time limit)) :
                            TcpLayerTopRowPath.RowPathCong row1 inc' := by
                          have floor := path_mtu_preserves_floor
                            mem.coreconvertAsRefSelf_BufferSliceU8Inst
                            mem.coreconvertAsMutSelf_BufferSliceU8Inst
                            mem.coreconvertAsRefSelf_RunsSliceRunInst
                            mem.coreconvertAsMutSelf_RunsSliceRunInst
                            mtu qtl qihl path (pathCong.path_floor hft livePath)
                          apply cappedPath inc'
                          refine TcpLayerTopRowPathNative.RowPathCong.of_write pathCong written
                            (by scalar_tac) (fun _ _ => floor) ?_
                          intro rb key
                          unfold TcpLayerTopRowPath.cfgPath
                          change pathLimit _ (proj (entries inc'.log)) =
                            min (pathLimit _ (proj (entries incPath.log)))
                              (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                          rw [logged]
                          simpa only [reductionLog, List.cons_append, List.nil_append, List.append_assoc] using
                            TcpLayerTopRowPath.pathLimit_proj_append_reduced
                              ((tcpLocalConfigOf rb key).pathVersion (TcpLayerTopRowPath.rowIpVersion row))
                              (entries incPath.log) [.icmp t (tcpErroredOf e)] tail t
                              (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                              (by
                                intro entry member time limit
                                rw [List.mem_singleton] at member
                                subst entry
                                constructor <;> intro incompatible <;> cases incompatible)
                              neutral
                        have reducingTrace
                            (cut : min reduced.send_cold.path_mss.val pathCap <
                              min row.send_cold.path_mss.val pathCap) :
                            ∃ reported : U32,
                              PathMtuWrite row reduced reported.val
                                (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row) ∧
                              EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
                                tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened ∧
                              NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
                                (reductionLog reported) incPath.start.isReopened := by
                          have ipHeader : TcpLayerTopRowPathNative.rowIpHeader row = if v6 then 40 else 20 := by
                            cases network : row.ends.network with
                            | V4 _ _ =>
                              have family : v6 = false := by
                                simpa only [network, quotedNetworkIpv6] using selectedFamily.symm
                              simp [TcpLayerTopRowPathNative.rowIpHeader, TcpLayerTopRowPath.rowIpVersion,
                                network, family]
                            | V6 _ _ =>
                              have family : v6 = true := by
                                simpa only [network, quotedNetworkIpv6] using selectedFamily.symm
                              simp [TcpLayerTopRowPathNative.rowIpHeader, TcpLayerTopRowPath.rowIpVersion,
                                network, family]
                          by_cases zero : mtu = 0#u32
                          · have ipv4 : v6 = false := by
                              cases family : v6
                              · rfl
                              · exfalso
                                apply below
                                simp only [family, ↓reduceIte, zero]
                                unfold icmp.MTU_MIN_V6
                                decide
                            have header : TcpLayerTopRowPathNative.rowIpHeader row = 20 := by
                              simpa only [ipv4, Bool.false_eq_true, ↓reduceIte] using ipHeader
                            obtain ⟨reported, _, written, nextTrace, nextPending⟩ :=
                              legacyTrace ipv4 zero cut
                            exact ⟨reported, by simpa only [header] using written,
                              by simpa only [reductionLog, header] using nextTrace,
                              by simpa only [reductionLog, header] using nextPending⟩
                          · obtain ⟨written, nextTrace, nextPending⟩ := explicitTrace zero cut
                            exact ⟨mtu, written, by simpa only [reductionLog, ipHeader] using nextTrace,
                              by simpa only [reductionLog, ipHeader] using nextPending⟩
                        have traceAfterReduction (reported : U32)
                            (written : PathMtuWrite row reduced reported.val
                              (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
                            (establishedRow : established incPath.agreed incPath.proto = true)
                            (pathTrace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
                              tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened)
                            (pathPending : NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
                              (reductionLog reported) incPath.start.isReopened) :
                            ∃ current : CongestionVars,
                              current.cwnd = row1.congestion.cwnd.val ∧
                              current.ssthresh = row1.congestion.ssthresh.val ∧
                              current.smss = row1.congestion.mss.val ∧
                              EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
                                tcpEndpointConfig incPath.agreed
                                (reductionLog reported ++ [.congestion t current]) incPath.start.isReopened ∧
                              NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
                                (reductionLog reported ++ [.congestion t current]) incPath.start.isReopened := by
                          obtain ⟨current, conformance, cwnd, ssthresh, smss⟩ :=
                            congestionAfterReduction reported written establishedRow
                          obtain ⟨⟨previous, seen, oldWindow, _, _⟩, _⟩ :=
                            matchedPath.cong_sync hft establishedRow
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, window, _, _⟩ := nativeEffect
                          exact ⟨current, cwnd, ssthresh, smss,
                            path_reduction_congestion_trace (tcpLocalConfigOf config.receive_bytes) key net
                              0 tcpEndpointConfig incPath.agreed (entries incPath.log)
                              incPath.start.isReopened t (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                              (tcpErroredOf e) previous current seen
                              (by simpa only [cwnd, oldWindow] using window (notSynRecv establishedRow))
                              traceTime conformance pathTrace pathPending⟩
                        let congestionTail (current : Option CongestionVars) : List (Entry Msg) :=
                          current.toList.map (Entry.congestion t)
                        have neutralCongestionTail (current : Option CongestionVars) :
                            proj (congestionTail current) = [] := by
                          cases current <;> rfl
                        let incAfterReductionTail (reported : U32) (current : Option CongestionVars) : Inc Msg :=
                          { incAfterReduction reported with
                            own := (incAfterReduction reported).own ++ (congestionTail current).map Ev.entry }
                        have reductionTailEntries (reported : U32) (current : Option CongestionVars) :
                            entries (incAfterReductionTail reported current).log =
                              reductionLog reported ++ congestionTail current := by
                          change entries ((incAfterReduction reported).carried ++
                            ((incAfterReduction reported).own ++ (congestionTail current).map Ev.entry)) = _
                          rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append,
                            show entries ((incAfterReduction reported).carried ++
                              (incAfterReduction reported).own) = reductionLog reported from
                                incAfterReductionEntries reported]
                          cases current <;> rfl
                        have reductionKeepsReopens (reported : U32) (current : Option CongestionVars)
                            (init : List (Inc Msg))
                            (selected : cs (slotRecordId at_ row) = init ++ [incPath])
                            (pathTrace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
                              tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened) :
                            IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
                              (init ++ [incAfterReductionTail reported current]) := by
                          let notice : Entry Msg := .icmp t (tcpErroredOf e)
                          let reduction : Entry Msg := .wire (.pathMtuReduced t
                            (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
                          let noted := extendLast incPath (.entry notice)
                          have pathInc : extendLast noted (.entry reduction) = incAfterReduction reported := by
                            simp [noted, notice, reduction, extendLast, incAfterReduction, List.append_assoc]
                          have priorTimes : ∀ old ∈ init, ∀ ev ∈ old.proto, ev.time ≤ t := by
                            intro old member
                            have read : old ∈ cs (slotRecordId at_ row) := by
                              rw [selected]
                              exact List.mem_append_left _ member
                            have time := TcpLayerTopTimersTickShared.ev_time_le_of_recReads record
                              (fun event found time read => logTime _ (mem_subLog found) time read) old read
                            exact TcpLayerTopTimersTickShared.proto_time_le_of_ev_time_le time
                          have reopens := record.2.2.2.1
                          have linked := record.2.1
                          have pairs := record.2.2.1
                          rw [selected] at reopens linked pairs
                          have linkedNoted : Linked none ((init ++ [noted]).map Inc.toConn) := by
                            simp only [List.map_append, List.map_singleton] at linked ⊢
                            exact TcpLayerTopHandshakeHostLog.linked_snoc_own_extend none
                              (init.map Inc.toConn) incPath.toConn (.entry notice) linked
                          have pairsNoted : PairsLinked (init ++ [noted]) :=
                            TcpLayerTopHandshakeHostLog.pairsLinked_snoc_own_extend init incPath (.entry notice) pairs
                          have next : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
                              (init ++ [extendLast noted (.entry reduction)]) := by
                            apply TcpLayerTopTimersTickShared.incReopens_extendLast
                              (e := reduction) (t := t)
                              (incReopens_append_quiet init incPath notice rfl reopens)
                              linkedNoted pairsNoted priorTimes rfl
                            · intro ev read
                              change some (.pathMtuReduced t _) = some ev at read
                              cases read
                              constructor <;> intro segment incompatible <;> cases incompatible
                            · intro time incompatible
                              cases incompatible
                            · intro nextNet read
                              have same := Option.some.inj (read.symm.trans networkRead)
                              subst nextNet
                              rw [pathInc]
                              change ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 incPath.agreed
                                (proj (entries (incAfterReduction reported).log))
                              rw [incAfterReductionEntries]
                              exact pathTrace.2.2.2.2.1
                          rw [pathInc] at next
                          cases current with
                          | none => simpa only [incAfterReductionTail, congestionTail, Option.toList_none,
                              List.map_nil, List.append_nil] using next
                          | some current =>
                            exact incReopens_append_quiet init (incAfterReduction reported)
                              (.congestion t current) rfl next
                        have reductionKeepsHostRecord (reported : U32) (current : Option CongestionVars)
                            (init : List (Inc Msg)) (aw : Option (Lookup.Awaits Address)) :
                            let next := incAfterReductionTail reported current
                            stateOf (init ++ [next]) (totalOwn init + next.own.length) aw =
                              ⟨[incPath.pair], []⟩ := by
                          let next := incAfterReductionTail reported current
                          obtain ⟨_, _, _, _, _, _, _, _, endedEq, _, _, phaseEq⟩ :=
                            path_reduction_protocol_fields incPath.agreed (entries incPath.log)
                              (congestionTail current) t
                              (reported.val - TcpLayerTopRowPathNative.rowIpHeader row) (tcpErroredOf e)
                              (neutralCongestionTail current)
                          have live : ended next.proto = false := by
                            change ended (proj (entries (incAfterReductionTail reported current).log)) = false
                            rw [reductionTailEntries]
                            exact endedEq.trans matchedPath.not_ended
                          have nonStart : phase next.agreed next.proto ≠ .start := by
                            change phase incPath.agreed
                              (proj (entries (incAfterReductionTail reported current).log)) ≠ .start
                            rw [reductionTailEntries]
                            exact fun atStart => started (phaseEq.symm.trans atStart)
                          exact state_at_end_of_live_record init next aw live nonStart
                        let reductionTailTags (reported : U32) (current : Option CongestionVars) : List (Tagged Msg) :=
                          [⟨some incPath.pair, none, .entry (.icmp t (tcpErroredOf e))⟩,
                            ⟨none, none, .entry (.wire (.pathMtuReduced t
                              (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))⟩] ++
                            (congestionTail current).map (fun entry => ⟨none, none, .entry entry⟩)
                        have reductionHostReads (reported : U32) (current : Option CongestionVars)
                            (init : List (Inc Msg))
                            (selected : cs (slotRecordId at_ row) = init ++ [incPath])
                            (pathTrace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
                              tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened)
                            (nextOk : (incAfterReductionTail reported current).Ok
                              (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig) :
                            HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
                              (toHostLog (l ++ [.clockTick t]) ++ (reductionTailTags reported current).map
                                (HostEv.conn (slotRecordId at_ row)))
                              (Function.update cs (slotRecordId at_ row)
                                (init ++ [incAfterReductionTail reported current])) := by
                          let tags := reductionTailTags reported current
                          let notice : Entry Msg := .icmp t (tcpErroredOf e)
                          let reduction : Entry Msg := .wire (.pathMtuReduced t
                            (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
                          have shape : TcpLayerTopDataOnTime.extendOwn incPath (tags.map Tagged.ev) =
                              incAfterReductionTail reported current := by
                            cases current <;> simp [TcpLayerTopDataOnTime.extendOwn, tags,
                              reductionTailTags, incAfterReductionTail, incAfterReduction,
                              congestionTail, List.append_assoc]
                          have prefixLive (tail : List (Entry Msg)) (neutral : proj tail = []) :
                              let protocol := proj (entries incPath.log ++ [notice, reduction] ++ tail)
                              ended protocol = false ∧ phase incPath.agreed protocol ≠ .start := by
                            obtain ⟨_, _, _, _, _, _, _, _, endEq, _, _, phaseEq⟩ :=
                              path_reduction_protocol_fields incPath.agreed (entries incPath.log) tail t
                                (reported.val - TcpLayerTopRowPathNative.rowIpHeader row) (tcpErroredOf e) neutral
                            exact ⟨endEq.trans matchedPath.not_ended,
                              fun atStart => started (phaseEq.symm.trans atStart)⟩
                          have tagged (event : Tagged Msg) (member : event ∈ tags) :
                              event = ⟨some incPath.pair, none, .entry notice⟩ ∨
                              event = ⟨none, none, .entry reduction⟩ ∨
                              ∃ c, event = ⟨none, none, .entry (.congestion t c)⟩ := by
                            cases current with
                            | none =>
                              simp only [tags, reductionTailTags, congestionTail, Option.toList_none,
                                List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
                                or_false] at member
                              exact member.elim Or.inl (fun next => Or.inr (Or.inl next))
                            | some c =>
                              simp only [tags, reductionTailTags, congestionTail, Option.toList_some,
                                List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                                List.mem_cons, List.not_mem_nil, or_false] at member
                              rcases member with first | second | third
                              · exact Or.inl first
                              · exact Or.inr (Or.inl second)
                              · exact Or.inr (Or.inr ⟨c, third⟩)
                          let readsOf (next : Inc Msg) :=
                            HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
                              (toHostLog (l ++ [.clockTick t]) ++ tags.map
                                (HostEv.conn (slotRecordId at_ row)))
                              (Function.update cs (slotRecordId at_ row) (init ++ [next]))
                          change readsOf (incAfterReductionTail reported current)
                          suffices reads : readsOf (TcpLayerTopDataOnTime.extendOwn incPath (tags.map Tagged.ev)) from
                            (congrArg readsOf shape).mp reads
                          unfold readsOf
                          refine TcpLayerTopDataGeneralGoReadsAppend.hostReads_append_live pathReads
                            matchedPath.in_names selected (t := t) (xs := tags) (by simp [tags, reductionTailTags])
                            logTime ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                          · intro event member
                            rcases tagged event member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
                          · intro event member
                            rcases tagged event member with rfl | rfl | ⟨_, rfl⟩
                            · exact ⟨fun _ eq => Option.some.inj eq.symm, fun _ => rfl,
                                ⟨fun _ _ _ eq => (emptyOptionNotSome eq).elim, trivial⟩⟩
                            · exact ⟨fun _ eq => (emptyOptionNotSome eq).elim, fun eq => Bool.noConfusion eq,
                                ⟨fun _ _ _ eq => (emptyOptionNotSome eq).elim, trivial⟩⟩
                            · exact ⟨fun _ eq => (emptyOptionNotSome eq).elim, fun eq => Bool.noConfusion eq,
                                ⟨fun _ _ _ eq => (emptyOptionNotSome eq).elim, trivial⟩⟩
                          · intro event member
                            rcases tagged event member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
                          · intro event member
                            rcases tagged event member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
                          · intro first hfirst
                            simp only [tags, reductionTailTags, List.cons_append, List.head?_cons,
                              Option.some.injEq] at hfirst
                            subst first
                            refine ⟨incPath.pair, hproto6, ?_, ?_, fun _ eq => Option.some.inj eq.symm⟩
                            · rw [← matchedPath.pair_eq hft]
                              exact hqpair_row
                            · unfold Holds
                              rw [← matchedPath.pair_eq hft]
                              rw [recordAt_tcb pathReads pathRows.1 selectedPath hft]
                          · intro event member _ _
                            cases current <;>
                              simp only [tags, reductionTailTags, congestionTail, Option.toList_none,
                                Option.toList_some, List.map_nil, List.map_cons, List.cons_append,
                                List.nil_append, List.tail_cons, List.mem_cons, List.not_mem_nil,
                                or_false] at member <;>
                              first | subst event; trivial | rcases member with rfl | rfl <;> trivial
                          · intro length bounded
                            have small : length ≤ 3 := by
                              cases current <;> simp [tags, reductionTailTags, congestionTail] at bounded <;> omega
                            have cases : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 := by omega
                            rcases cases with rfl | rfl | rfl | rfl
                            · simp only [List.take_zero, List.append_nil]
                              exact ⟨matchedPath.not_ended, started⟩
                            · change ended (proj (entries (incPath.log ++ [.entry notice]))) = false ∧
                                phase incPath.agreed (proj (entries (incPath.log ++ [.entry notice]))) ≠ .start
                              rw [TcpLayerTopRecoverable.entries_append, TcpLayerTopDataRfc.proj_append]
                              rw [show proj (entries ([.entry notice] : List (Ev Msg))) = [] from rfl,
                                List.append_nil]
                              exact ⟨matchedPath.not_ended, started⟩
                            · change ended (proj (entries (incPath.log ++ [.entry notice, .entry reduction]))) = false ∧
                                phase incPath.agreed
                                  (proj (entries (incPath.log ++ [.entry notice, .entry reduction]))) ≠ .start
                              rw [TcpLayerTopRecoverable.entries_append,
                                show entries ([.entry notice, .entry reduction] : List (Ev Msg)) =
                                  [notice, reduction] from rfl]
                              simpa only [List.append_nil] using prefixLive [] rfl
                            · cases current with
                              | none => simp [tags, reductionTailTags, congestionTail] at bounded
                              | some current =>
                                change ended (proj (entries
                                      (incPath.log ++ [.entry notice, .entry reduction, .entry (.congestion t current)]))) =
                                    false ∧ phase incPath.agreed (proj (entries
                                      (incPath.log ++ [.entry notice, .entry reduction, .entry (.congestion t current)]))) ≠
                                      .start
                                rw [TcpLayerTopRecoverable.entries_append,
                                  show entries ([.entry notice, .entry reduction, .entry (.congestion t current)] :
                                    List (Ev Msg)) = [notice, reduction, .congestion t current] from rfl]
                                simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                                  prefixLive [.congestion t current] rfl
                          · rw [shape]
                            exact nextOk
                          · rw [shape]
                            exact reductionKeepsReopens reported current init selected pathTrace
                        have reductionTailProto (reported : U32) (current : Option CongestionVars) :
                            (incAfterReductionTail reported current).proto =
                              incPath.proto ++ [.pathMtuReduced t
                                (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)] := by
                          let room := reported.val - TcpLayerTopRowPathNative.rowIpHeader row
                          change proj (entries (incAfterReductionTail reported current).log) = _
                          rw [reductionTailEntries]
                          change proj ((entries incPath.log ++ [.icmp t (tcpErroredOf e),
                            .wire (.pathMtuReduced t room)]) ++ congestionTail current) = _
                          rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append,
                            show proj ([.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t room)] :
                              List (Entry Msg)) = [.pathMtuReduced t room] from rfl,
                            neutralCongestionTail current,
                            List.append_nil]
                          rfl
                        have reductionTailPathRoom (reported : U32) (current : Option CongestionVars)
                            (written : PathMtuWrite row reduced reported.val
                              (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row)) :
                            ∀ event ∈ (incAfterReductionTail reported current).proto, ∀ time limit,
                              (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
                                fixedHeaderLen + 12 ≤ limit := by
                          have floor := path_mtu_preserves_floor
                            mem.coreconvertAsRefSelf_BufferSliceU8Inst
                            mem.coreconvertAsMutSelf_BufferSliceU8Inst
                            mem.coreconvertAsRefSelf_RunsSliceRunInst
                            mem.coreconvertAsMutSelf_RunsSliceRunInst
                            mtu qtl qihl path (pathCong.path_floor hft livePath)
                          obtain ⟨pathMss, _, _, _, writtenMss, _, _, _, _, _, _, _, _, shape⟩ := written
                          have readMss : reduced.send_cold.path_mss = pathMss := by rw [shape]
                          rw [readMss, writtenMss] at floor
                          let room := reported.val - TcpLayerTopRowPathNative.rowIpHeader row
                          have enough : fixedHeaderLen + 12 ≤ room := by
                            unfold fixedHeaderLen
                            dsimp only [room]
                            omega
                          intro event member time limit kind
                          rw [reductionTailProto reported current, List.mem_append, List.mem_singleton] at member
                          rcases member with old | rfl
                          · exact matchedPath.path_room event old time limit kind
                          · rcases kind with equal | impossible
                            · cases equal
                              exact enough
                            · cases impossible
                        let reductionTailBatch (reported : U32) (current : Option CongestionVars) :
                            List (CallsEv Msg) :=
                          (reductionTailTags reported current).map
                            (fun tag => .host (.conn (slotRecordId at_ row) tag))
                        let reductionTailCalls (reported : U32) (current : Option CongestionVars) :
                            List (CallsEv Msg) :=
                          .clockTick t :: reductionTailBatch reported current
                        have reductionTailCallsLog (reported : U32) (current : Option CongestionVars) :
                            toHostLog (l ++ reductionTailCalls reported current) =
                              toHostLog (l ++ [.clockTick t]) ++ (reductionTailTags reported current).map
                                (HostEv.conn (slotRecordId at_ row)) := by
                          unfold reductionTailCalls
                          rw [← List.singleton_append, ← List.append_assoc, toHostLog_append]
                          cases current <;> rfl
                        have reductionTailCallsTime (reported : U32) (current : Option CongestionVars) :
                            (tcpHostForm config.receive_bytes key).At t (reductionTailCalls reported current) := by
                          intro event member time read
                          cases current <;>
                            simp only [reductionTailCalls, reductionTailBatch, reductionTailTags, congestionTail,
                              Option.toList_none, Option.toList_some, List.map_cons, List.map_nil,
                              List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
                              or_false] at member
                          · rcases member with rfl | rfl | rfl
                            all_goals
                              simp only [Rfc.time, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
                                Ev.time, Entry.time, Option.some.injEq] at read
                              exact read.symm
                          · rcases member with rfl | rfl | rfl | rfl
                            all_goals
                              simp only [Rfc.time, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
                                Ev.time, Entry.time, Option.some.injEq] at read
                              exact read.symm
                        have reducedRecordTail
                            (cut : min reduced.send_cold.path_mss.val pathCap <
                              min row.send_cold.path_mss.val pathCap) :
                            ∃ (reported : U32) (current : Option CongestionVars) (init : List (Inc Msg)),
                              cs (slotRecordId at_ row) = init ++ [incPath] ∧
                              PathMtuWrite row reduced reported.val
                                (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row) ∧
                              let next := incAfterReductionTail reported current
                              HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
                                (toHostLog (l ++ reductionTailCalls reported current))
                                (Function.update cs (slotRecordId at_ row) (init ++ [next])) ∧
                              (tcpHostForm config.receive_bytes key).At t (reductionTailCalls reported current) ∧
                              next.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig ∧
                              TcpLayerTopRowPath.RowPathCong row1 next ∧
                              (∀ event ∈ next.proto, ∀ time limit,
                                (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
                                  fixedHeaderLen + 12 ≤ limit) ∧
                              NoPendingEndpointObligations tcpEndpointConfig next.agreed
                                (entries next.log) next.start.isReopened ∧
                              congestionNow (entries next.log) = current ∧
                              (established incPath.agreed incPath.proto = true ↔ current.isSome = true) ∧
                              (∀ record, current = some record →
                                record.cwnd = row1.congestion.cwnd.val ∧
                                record.ssthresh = row1.congestion.ssthresh.val ∧
                                record.smss = row1.congestion.mss.val) := by
                          obtain ⟨reported, written, pathTrace, pathPending⟩ := reducingTrace cut
                          obtain ⟨current, nextTrace, nextPending, observed, establishedTail, nativeRecord⟩ :
                              ∃ current : Option CongestionVars,
                                EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
                                  tcpEndpointConfig incPath.agreed
                                  (reductionLog reported ++ congestionTail current) incPath.start.isReopened ∧
                                NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
                                  (reductionLog reported ++ congestionTail current) incPath.start.isReopened ∧
                                congestionNow (reductionLog reported ++ congestionTail current) = current ∧
                                (established incPath.agreed incPath.proto = true ↔ current.isSome = true) ∧
                                (∀ record, current = some record →
                                  record.cwnd = row1.congestion.cwnd.val ∧
                                  record.ssthresh = row1.congestion.ssthresh.val ∧
                                  record.smss = row1.congestion.mss.val) := by
                            by_cases connected : established incPath.agreed incPath.proto = true
                            · obtain ⟨current, cwnd, ssthresh, smss, nextTrace, nextPending⟩ :=
                                traceAfterReduction reported written connected pathTrace pathPending
                              refine ⟨some current, nextTrace, nextPending, ?_, by simp [connected],
                                ?_⟩
                              · exact TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _
                              · intro other eq
                                obtain rfl := Option.some.inj eq
                                exact ⟨cwnd, ssthresh, smss⟩
                            · have noCongestion := path_reduction_no_congestion_before_established
                                (t := t) (limit := reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                                (ie := tcpErroredOf e) trace connected
                              refine ⟨none, ?_, ?_, ?_, by simp [connected], ?_⟩
                              · simpa only [congestionTail, Option.toList_none, List.map_nil, List.append_nil] using pathTrace
                              · simpa only [congestionTail, Option.toList_none, List.map_nil, List.append_nil] using pathPending
                              · simpa only [congestionTail, Option.toList_none, List.map_nil, List.append_nil,
                                  reductionLog] using noCongestion
                              · intro record impossible
                                cases impossible
                          obtain ⟨init, selected⟩ := List.getLast?_eq_some_iff.mp lastPath
                          have nextOk : (incAfterReductionTail reported current).Ok
                              (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
                            cases current with
                            | none =>
                              simpa only [incAfterReductionTail, congestionTail, Option.toList_none,
                                List.map_nil, List.append_nil] using incAfterReductionOk reported pathTrace
                            | some current =>
                              apply TcpLayerTopDataHostBurst.inc_ok_snoc_entry
                                (incAfterReductionOk reported pathTrace)
                              · intro _ _
                                trivial
                              · intro nextNet read
                                have same := Option.some.inj (read.symm.trans networkRead)
                                subst nextNet
                                change EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
                                  tcpEndpointConfig incPath.agreed
                                  (entries (incAfterReduction reported).log ++ [.congestion t current])
                                  incPath.start.isReopened
                                rw [incAfterReductionEntries]
                                exact nextTrace
                          refine ⟨reported, current, init, selected, written, ?_,
                            reductionTailCallsTime reported current, nextOk, ?_,
                            reductionTailPathRoom reported current written, ?_, ?_, establishedTail,
                            nativeRecord⟩
                          · rw [reductionTailCallsLog]
                            exact reductionHostReads reported current init selected pathTrace nextOk
                          · apply pathRowAfterReduction reported written _ (congestionTail current)
                              (reductionTailEntries reported current)
                            intro entry member time limit
                            cases current with
                            | none => simp [congestionTail] at member
                            | some vars =>
                              have eq : entry = .congestion t vars := by
                                simpa only [congestionTail, Option.toList_some, List.map_cons,
                                  List.map_nil, List.mem_singleton] using member
                              subst entry
                              constructor <;> intro incompatible <;> cases incompatible
                          · change NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
                              (entries (incAfterReductionTail reported current).log) incPath.start.isReopened
                            rw [reductionTailEntries]
                            exact nextPending
                          · rw [reductionTailEntries]
                            exact observed
                        by_cases cut : min reduced.send_cold.path_mss.val pathCap <
                            min row.send_cold.path_mss.val pathCap
                        · obtain ⟨reported, current, init, selected, written, nextReads, atCalls, nextOk,
                              nextPath, nextRoom, nextPending, _, establishedTail, nativeRecord⟩ :=
                            reducedRecordTail cut
                          let sClock := if now > s.clock then { s with clock := now } else s
                          let next := incAfterReductionTail reported current
                          let csNext := Function.update cs (slotRecordId at_ row) (init ++ [next])
                          have clockRows : sClock.rows = s.rows := by
                            unfold sClock
                            split <;> rfl
                          have finalRows : final.rows = row_mut_back (some row1) := by
                            unfold final
                            split <;> rfl
                          have finalRowShape :
                              ∃ (pathMss sendMss congestionMss congestionWindow : U64) (owes : Bool),
                                (row.agreed.send_mss = row.congestion.mss → sendMss = congestionMss) ∧
                                (row.state = .SynReceived ∨ row.send.una = row.send.iss →
                                  PathMtuWindow row congestionMss congestionWindow) ∧
                                congestionMss.val ≤ row.congestion.mss.val ∧
                                congestionWindow.val ≤ row.congestion.cwnd.val ∧
                                row1 = { row with
                                  owes := owes,
                                  incarnation.agreed := { row.agreed with send_mss := sendMss },
                                  incarnation.send_cold := { row.send_cold with path_mss := pathMss },
                                  incarnation.congestion := { row.congestion with
                                    cwnd := congestionWindow, mss := congestionMss } } := by
                            obtain ⟨pathMss, sendMss, congestionMss, owes,
                              _, _, _, _, cmssLe, _, mssEq, _, window, shape⟩ := written
                            split at capped
                            · rename_i adjusted
                              obtain ⟨congestionWindow, scaledEq, changed⟩ := capped
                              have scaledLe : congestionWindow.val ≤ row.congestion.cwnd.val := by
                                rw [scaledEq]
                                have hm : reduced.congestion.mss.val ≤ row.congestion.mss.val := by
                                  rw [shape]; exact cmssLe
                                have hw := window.cwnd_le
                                refine Nat.le_trans ?_ hw
                                rcases Nat.eq_zero_or_pos row.congestion.mss.val with h0 | hpos
                                · rw [h0, Nat.div_zero]; exact Nat.zero_le _
                                · exact Nat.div_le_of_le_mul (by
                                    rw [Nat.mul_comm row.congestion.mss.val]
                                    exact Nat.mul_le_mul_left _ hm)
                              refine ⟨pathMss, sendMss, congestionMss, congestionWindow, owes, mssEq,
                                fun hsr => ?_, cmssLe, scaledLe, ?_⟩
                              · -- the rescale needs our SYN acknowledged (SND.UNA = ISS + 1); a
                                -- SYN-RECEIVED row has SND.UNA = ISS
                                exfalso
                                have hui : row.send.una = row.send.iss := by
                                  rcases hsr with hsr | hui
                                  · exact (hrows.syn_una_iss_sync at_ row hslot hft).1 (Or.inr hsr)
                                  · exact hui
                                have hsend : reduced.send = row.send := by rw [shape]
                                have hsat := adjusted.2
                                rw [hsend, hui] at hsat
                                have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
                                have hmaxlim := hf_i.2.2.2.2.1
                                have hunamax : row.send.una.val < row.send.max.val :=
                                  Nat.lt_of_le_of_lt huna_le hpos_lt
                                rw [hui] at hunamax
                                have hsat_val : (core.num.U64.saturating_add row.send.iss 1#u64).val =
                                    row.send.iss.val + 1 := by
                                  rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far]
                                  rw [show (1#u64 : U64).val = 1 from rfl]
                                  apply Nat.min_eq_left
                                  rw [TcpLayerTopRowPath.far_val]
                                  omega
                                have := congrArg UScalar.val hsat
                                omega
                              · rw [changed, shape]
                            · refine ⟨pathMss, sendMss, congestionMss, reduced.congestion.cwnd, owes, mssEq,
                                fun _ => window, cmssLe, window.cwnd_le, ?_⟩
                              rw [capped, shape]
                          obtain ⟨pathMss, sendMss, congestionMss, congestionWindow, owes, mssEq, cutWindow,
                            cutMssLe, cutCwndLe, rowShape⟩ := finalRowShape
                          have unchangedParts (part : TcpLayerTopFrame.Part)
                              (kept : part ∉ [TcpLayerTopFrame.Part.agreed, .congestion]) :
                              part.Same row row1 := by
                            rw [rowShape]
                            cases part
                            case agreed => exact (kept (by simp)).elim
                            case congestion => exact (kept (by simp)).elim
                            case now => exact Nat.le_refl _
                            case offerTs => rfl
                            all_goals simp only [TcpLayerTopFrame.Part.Same, eq_self, and_self]
                          have congestionWellFormed : CongestionWf row1.congestion row1.cc.cubic := by
                            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                              _, _, _, _, _, oldCongestion, _⟩ := hf_i
                            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mssBound⟩ := nativeEffect
                            have recoverRead : row1.congestion.recover = row.congestion.recover := by
                              rw [rowShape]
                            change row1.congestion.mss.val ≤ 65535 ∧
                              seq.CYCLE.val ≤ row1.congestion.recover.val ∧
                              row1.congestion.recover.val < seq.LIMIT.val
                            rw [recoverRead]
                            exact ⟨Nat.le_trans mssBound oldCongestion.1, oldCongestion.2⟩
                          have generation : row1.generation = row.generation := by rw [rowShape]
                          have batchLog : toHostLog (reductionTailBatch reported current) =
                              (reductionTailTags reported current).map
                                (HostEv.conn (slotRecordId at_ row)) := by
                            cases current <;> rfl
                          have quietTag (tag : Tagged Msg) (member : tag ∈ reductionTailTags reported current) :
                              tag.ev.isOpen = false ∧ tag.ev.time = some t := by
                            simp only [reductionTailTags, List.mem_append, List.mem_cons,
                              List.not_mem_nil, or_false] at member
                            rcases member with (rfl | rfl) | tail
                            · exact ⟨rfl, rfl⟩
                            · exact ⟨rfl, rfl⟩
                            · obtain ⟨entry, member, rfl⟩ := List.mem_map.mp tail
                              obtain ⟨record, _, rfl⟩ := List.mem_map.mp member
                              exact ⟨rfl, rfl⟩
                          have step : TcpLayerTopFrameHost.SlotStep mem laws sClock final cs csNext
                              (l ++ [.clockTick t]) (reductionTailBatch reported current) t
                              at_ row row1 init incPath next := by
                            refine ⟨selectedPath, ?_, ?_, ?_, generation, selected, ?_, ?_,
                              rfl, rfl, rfl, rfl, matchedPath, ?_, ?_, ?_⟩
                            · rw [finalRows, (hback_of row1).2 at_]
                              simp
                            · rw [finalRows, clockRows, (hback_of row1).1]
                            · intro j other
                              rw [finalRows, clockRows, (hback_of row1).2 j]
                              simp [other]
                            · exact Function.update_self _ _ _
                            · intro recordId other
                              simp [csNext, Function.update_apply, other]
                            · intro event member
                              rw [batchLog] at member
                              obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
                              exact ⟨tag, rfl, quietTag tag tagged⟩
                            · have finalClock : final.clock = eff := by
                                unfold final
                                split <;> rfl
                              rw [finalClock, heff]
                              unfold sClock
                              split
                              · exact Nat.le_max_right _ _
                              · exact Nat.le_max_left _ _
                            · have clockReports : sClock.reports_owed = s.reports_owed := by
                                unfold sClock
                                split <;> rfl
                              rw [clockReports]
                              intro owed
                              unfold final
                              split
                              · rfl
                              · exact owed
                          have logSplit : l ++ reductionTailCalls reported current =
                              (l ++ [.clockTick t]) ++ reductionTailBatch reported current := by
                            unfold reductionTailCalls
                            rw [← List.singleton_append, ← List.append_assoc]
                          have batchReads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0
                              tcpEndpointConfig
                              (toHostLog ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)) csNext := by
                            rw [← logSplit]
                            exact nextReads
                          have changedPairs := TcpLayerTopFrameHost.changedPairs_of_same step pathRows.1
                            (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
                          have finalFrame :
                              final.key = s.key ∧ final.clock = eff ∧ final.owed = s.owed ∧
                              final.owed_len = s.owed_len ∧ final.owed_start = s.owed_start ∧
                              final.turn = s.turn ∧ final.deferred_mask = s.deferred_mask ∧
                              final.deferred_at = s.deferred_at := by
                            unfold final
                            split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                          obtain ⟨keyRead, clockRead, owedRead, owedLen, owedStart, turnRead,
                            deferredMask, deferredAt⟩ := finalFrame
                          have callTimes : ∀ event ∈ reductionTailCalls reported current,
                              event.time = some t := by
                            intro event member
                            change event ∈ .clockTick t :: reductionTailBatch reported current at member
                            rw [List.mem_cons] at member
                            rcases member with rfl | member
                            · rfl
                            · obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
                              exact (quietTag tag tagged).2
                          have latest : (tcpHostForm config.receive_bytes key).latest
                              (l ++ reductionTailCalls reported current) = t :=
                            latest_append_const l (reductionTailCalls reported current) now
                              (by simp [reductionTailCalls]) callTimes
                          have postClock : ClockInv mem laws config.receive_bytes key final
                              (l ++ reductionTailCalls reported current) := by
                            refine
                              { key_eq := keyRead.trans hRel.clock_inv.key_eq
                                non_decreasing := TcpLayerTopDataKept.nonDecreasing_append_at
                                  hRel.clock_inv.non_decreasing (Nat.le_max_right _ _) atCalls
                                clock_eq := by rw [clockRead, latest, timeRead]
                                host_time_le := ?_
                                owed_cap_pos := by rw [owedRead]; exact hRel.clock_inv.owed_cap_pos
                                owed_cap_ok := by rw [owedRead]; exact hRel.clock_inv.owed_cap_ok
                                owed_len_le := by rw [owedRead, owedLen]; exact hRel.clock_inv.owed_len_le
                                owed_start_lt := by rw [owedRead, owedStart]; exact hRel.clock_inv.owed_start_lt
                                turn_bound := ?_
                                deferred_clock := ?_
                                row_now_le := ?_
                                row_ecn_hold_clock := ?_ }
                            · intro event member time eventTime
                              rw [reductionTailCallsLog, List.mem_append] at member
                              rw [clockRead, ← timeRead]
                              rcases member with old | appended
                              · exact logTime event old time eventTime
                              · obtain ⟨tag, member, rfl⟩ := List.mem_map.mp appended
                                change tag.ev.time = some time at eventTime
                                rw [(quietTag tag member).2] at eventTime
                                exact Nat.le_of_eq (Option.some.inj eventTime).symm
                            · intro count read positive
                              rw [turnRead]
                              apply hRel.clock_inv.turn_bound count _ positive
                              rw [← clockRows, ← step.count]
                              exact read
                            · intro deferred
                              rw [deferredAt, clockRead, heff]
                              apply Nat.le_trans _ (Nat.le_max_left _ _)
                              exact hRel.clock_inv.deferred_clock (by rwa [← deferredMask])
                            · intro j otherRow slot
                              have sameNow : row1.now = row.now := by rw [rowShape]
                              rcases TcpLayerTopFrameHost.slot_after step j otherRow slot with
                                ⟨_, rowRead⟩ | ⟨_, previousSlot⟩
                              · rw [rowRead, sameNow]
                                exact Nat.le_trans
                                  (clockedRel.clock_inv.row_now_le at_ row selectedPath) step.clk_le
                              · exact Nat.le_trans
                                  (clockedRel.clock_inv.row_now_le j otherRow previousSlot) step.clk_le
                            · intro j otherRow slot
                              rcases TcpLayerTopFrameHost.slot_after step j otherRow slot with
                                ⟨_, rowRead⟩ | ⟨_, previousSlot⟩
                              · rw [rowRead]
                                exact (clockedRel.clock_inv.row_ecn_hold_clock at_ row selectedPath).of_frame
                                  (by rw [rowShape]) (fun h => by rw [rowShape] at h; exact h)
                                  (by rw [rowShape]) step.clk_le
                              · exact (clockedRel.clock_inv.row_ecn_hold_clock j otherRow previousSlot).clock_mono
                                  step.clk_le
                          have selectedLive : row.state ≠ .Closed := by
                            intro closed
                            rw [closed] at hft
                            exact hft
                          have nextSyns :
                              ourSyns next.proto = ourSyns incPath.proto ∧
                              peerSyns next.proto = peerSyns incPath.proto ∧
                              crossingSyns next.proto = crossingSyns incPath.proto := by
                            change ourSyns (incAfterReductionTail reported current).proto = _ ∧
                              peerSyns (incAfterReductionTail reported current).proto = _ ∧
                              crossingSyns (incAfterReductionTail reported current).proto = _
                            rw [reductionTailProto]
                            exact TcpLayerTopDataGeneralGoSyns.syns_snoc_quiet _ _
                              ⟨rfl, fun _ impossible => (emptyOptionNotSome impossible).elim⟩
                          let pathEvent : Event := .pathMtuReduced t
                            (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                          have pathQuiet : TcpProtoSpec.Progress.Quiet pathEvent := ⟨rfl, rfl⟩
                          have establishedRead : established next.agreed next.proto =
                              established incPath.agreed incPath.proto := by
                            change established incPath.agreed (incAfterReductionTail reported current).proto = _
                            rw [reductionTailProto]
                            unfold established
                            rw [TcpProtoSpec.Progress.peerSyn_quiet pathQuiet,
                              TcpProtoSpec.Progress.sndState_quiet pathQuiet]
                          have settledRead : crossingOptionsSettled next.proto =
                              crossingOptionsSettled incPath.proto := by
                            unfold crossingOptionsSettled
                            rw [nextSyns.1, nextSyns.2.1]
                            have ackRead : crossingAckSeen next.proto = crossingAckSeen incPath.proto := by
                              change crossingAckSeen (incAfterReductionTail reported current).proto = _
                              rw [reductionTailProto]
                              exact TcpProtoSpec.Progress.crossingAckSeen_quiet pathQuiet _
                            rw [ackRead]
                          have agreement : TcpLayerTopFrame.Fld.agreed_sync.holds
                              (bufLaw laws) (runsLaw laws)
                              ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
                              (slotRecordId at_ row) row1 next := by
                            intro four notSynSent
                            have stateRead : row1.state = row.state := by rw [rowShape]
                            rw [stateRead] at four notSynSent
                            obtain ⟨oldMss, rcvShift, sndShift, stamps, paws, settled⟩ :=
                              matchedPath.agreed_sync four notSynSent
                            obtain ⟨_, _, _, _, _, _, nativeAgreement, _⟩ := nativeEffect
                            obtain ⟨_, _, _, _, _, _, _, smaller, _, _, _, _, _, shape⟩ := written
                            have sendBound : row1.agreed.send_mss.val ≤ row.agreed.send_mss.val := by
                              rw [nativeAgreement, shape]
                              exact smaller
                            have exactMss : sendMss.val ≤ row.agreed.send_mss.val := by
                              rw [rowShape] at sendBound
                              exact sendBound
                            rw [rowShape]
                            refine ⟨Nat.le_trans exactMss oldMss, rcvShift, sndShift, stamps, paws, ?_⟩
                            rw [establishedRead, nextSyns.2.2, settledRead]
                            exact settled
                          have peerSynRead : peerSyn next.proto = peerSyn incPath.proto := by
                            change peerSyn (incAfterReductionTail reported current).proto = _
                            rw [reductionTailProto]
                            exact TcpProtoSpec.Progress.peerSyn_quiet pathQuiet _
                          have receivesRead : rxs next.proto = rxs incPath.proto := by
                            change rxs (incAfterReductionTail reported current).proto = _
                            rw [reductionTailProto]
                            exact TcpProtoSpec.Progress.rxs_quiet pathQuiet _
                          have sendsRead : txs next.proto = txs incPath.proto := by
                            change txs (incAfterReductionTail reported current).proto = _
                            rw [reductionTailProto]
                            exact TcpProtoSpec.Progress.txs_quiet pathQuiet _
                          have phaseRead : phase next.agreed next.proto = phase incPath.agreed incPath.proto := by
                            change phase incPath.agreed (proj (entries (incAfterReductionTail reported current).log)) = _
                            rw [reductionTailEntries]
                            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, same⟩ :=
                              path_reduction_protocol_fields incPath.agreed (entries incPath.log)
                                (congestionTail current) t
                                (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                                (tcpErroredOf e) (by cases current <;> rfl)
                            exact same
                          let suffix : List (Entry Msg) :=
                            [.icmp t (tcpErroredOf e), .wire pathEvent] ++ congestionTail current
                          have entriesRead : entries next.log = entries incPath.log ++ suffix := by
                            change entries (incAfterReductionTail reported current).log = _
                            rw [reductionTailEntries]
                            simp only [reductionLog, suffix, pathEvent, List.append_assoc,
                              List.cons_append, List.nil_append]
                          have suffixCases (entry : Entry Msg) (member : entry ∈ suffix) :
                              entry = .icmp t (tcpErroredOf e) ∨ entry = .wire pathEvent ∨
                                ∃ record, entry = .congestion t record := by
                            simp only [suffix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
                            rcases member with (rfl | rfl) | tail
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inl rfl)
                            · obtain ⟨record, _, rfl⟩ := List.mem_map.mp tail
                              exact Or.inr (Or.inr ⟨record, rfl⟩)
                          have sameSettings (entry : Entry Msg) (member : entry ∈ suffix) :
                              entry.setting = false := by
                            rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
                          have quietStall (entry : Entry Msg) (member : entry ∈ suffix) :
                              TcpLayerTopTimersTickRtoRmiLog.StallQuiet entry := by
                            rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;>
                              refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
                              intros <;> simp only [ne_eq, pathEvent, Entry.wire.injEq, reduceCtorEq, not_false_eq_true]
                          have agreementRead : next.agreed = incPath.agreed := rfl
                          have protocolRead : next.proto = incPath.proto ++ [pathEvent] :=
                            reductionTailProto reported current
                          have sndRead : sndState next.agreed next.proto = sndState incPath.agreed incPath.proto := by
                            rw [protocolRead]
                            exact TcpProtoSpec.Progress.sndState_quiet pathQuiet _ _
                          have rcvRead : receiveState next.agreed next.proto =
                              receiveState incPath.agreed incPath.proto := by
                            rw [protocolRead]
                            exact TcpProtoSpec.Progress.receiveState_quiet pathQuiet _ _
                          have sentAcksRead : sentAcks next.agreed next.proto = sentAcks incPath.agreed incPath.proto := by
                            rw [protocolRead]
                            unfold sentAcks
                            rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                            rfl
                          have entriesSnoc : entries next.log =
                              ((entries incPath.log ++ [.icmp t (tcpErroredOf e)]) ++ [.wire pathEvent]) ++
                                congestionTail current := by
                            rw [entriesRead]
                            simp only [suffix, List.append_assoc, List.cons_append, List.nil_append]
                          have endedRead : ended next.proto = ended incPath.proto := by
                            rw [protocolRead, TcpProtoSpec.ResetProgress.ended_append]
                            exact Bool.or_false _
                          have repliesRead : owedReplies next.agreed next.proto =
                              owedReplies incPath.agreed incPath.proto := by
                            rw [protocolRead, agreementRead, TcpProtoSpec.ResetProgress.owedReplies_append]
                            rfl
                          have allowanceRead : ackAllowance next.agreed next.proto =
                              ackAllowance incPath.agreed incPath.proto := by
                            rw [protocolRead, agreementRead]
                            unfold ackAllowance
                            rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                            rfl
                          let observers : List TcpLayerTopFrame.Obs :=
                            [.names, .obl, .pathRoom, .bytesSent, .phase, .owed, .syns,
                              .stateFlags, .rxProc, .pfx, .settingsRead, .rcv, .sentAcks, .ts, .snd, .ackAllowance,
                              .live, .streams, .rto, .calls, .awaits, .listenCarried, .alive, .stall]
                          have observerFrame (observer : TcpLayerTopFrame.Obs) (member : observer ∈ observers) :
                              observer.KeptTo (slotRecordId at_ row) (l ++ [.clockTick t]) incPath
                                ((l ++ [.clockTick t]) ++ reductionTailBatch reported current) next := by
                            simp only [observers, List.mem_cons, List.not_mem_nil, or_false] at member
                            rcases member with
                              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            · intro nameRead old
                              exact (TcpLayerTopFrameHost.names_after step nameRead).mpr old
                            · exact fun _ => nextPending
                            · exact fun _ => nextRoom
                            · intro clock
                              change bytesSent (incAfterReductionTail reported current).proto clock =
                                bytesSent incPath.proto clock
                              rw [reductionTailProto]
                              exact congrFun (TcpProtoSpec.Progress.bytesSent_quiet pathQuiet _) clock
                            · exact phaseRead
                            · exact repliesRead
                            · refine ⟨nextSyns.1, nextSyns.2.1, peerSynRead, ?_,
                                nextSyns.2.2, settledRead, establishedRead⟩
                              unfold passiveOpen
                              rw [peerSynRead]
                            · change timeWait incPath.agreed (incAfterReductionTail reported current).proto = _ ∧
                                closing incPath.agreed (incAfterReductionTail reported current).proto = _ ∧
                                lastAck incPath.agreed (incAfterReductionTail reported current).proto = _ ∧
                                ourFinAcked incPath.agreed (incAfterReductionTail reported current).proto = _
                              rw [reductionTailProto]
                              refine ⟨TcpProtoSpec.Progress.timeWait_quiet pathQuiet _ _, ?_,
                                TcpProtoSpec.Progress.lastAck_quiet pathQuiet _ _,
                                TcpProtoSpec.Progress.ourFinAcked_quiet pathQuiet _ _⟩
                              unfold closing
                              rw [TcpProtoSpec.Progress.activeClose_quiet pathQuiet,
                                TcpProtoSpec.Progress.peerFinSeq_quiet pathQuiet,
                                TcpProtoSpec.Progress.ourFinAcked_quiet pathQuiet]
                            · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf, receivesRead, and_self]
                            · exact ⟨suffix, entriesRead⟩
                            · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf, entriesRead]
                              exact settingsReads_append_noSettings _ _ _ _ _ _ sameSettings
                            · have octets : recvOctets next.agreed next.proto =
                                  recvOctets incPath.agreed incPath.proto := by
                                rw [protocolRead]
                                unfold recvOctets
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                                rfl
                              refine ⟨rcvRead, ?_, ?_, ?_, ?_, ?_, octets⟩
                              · rw [protocolRead]; exact TcpProtoSpec.Progress.peerFinSeq_quiet pathQuiet _ _
                              · rw [protocolRead]
                                unfold rcvUpOffset
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                                rfl
                              · rw [protocolRead, agreementRead]
                                unfold rcvdData
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append]
                                simp [pathEvent]
                              · unfold peerOctets
                                rw [octets]
                              · rw [protocolRead]
                                unfold acceptedBytes
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                                rfl
                            · refine ⟨rcvRead, fun n edge _ accepted => ?_⟩
                              simpa only [TcpLayerTopFrame.SentAcksOk, sentAcksRead] using accepted
                            · have stampRead : tsState next.agreed next.proto =
                                  tsState incPath.agreed incPath.proto := by
                                rw [protocolRead]
                                unfold tsState
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                                rfl
                              simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf, stampRead]
                              exact ⟨id, fun stamp read => ⟨stamp, read, rfl, rfl, rfl, rfl⟩⟩
                            · refine ⟨sndRead, ?_, ?_, ?_⟩
                              · rw [protocolRead]; exact TcpProtoSpec.Progress.ourFinSeq_quiet pathQuiet _
                              · intro number
                                rw [protocolRead]
                                unfold sentBefore sentOctets
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                                rfl
                              · rw [protocolRead, agreementRead]
                                have unchanged : sndStep incPath.agreed (sndState incPath.agreed incPath.proto)
                                    (incPath.proto, pathEvent) = sndState incPath.agreed incPath.proto := rfl
                                have noAdvance : lt32 (sndState incPath.agreed incPath.proto).una
                                    (sndState incPath.agreed incPath.proto).una = false := by
                                  rw [TcpLayerArrive.lt32_nat]; simp
                                unfold ackedStreamOffset
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append,
                                  List.foldl_cons, List.foldl_nil]
                                change (if (sndState incPath.agreed incPath.proto).iss.isSome &&
                                    lt32 (sndState incPath.agreed incPath.proto).una
                                      (sndStep incPath.agreed (sndState incPath.agreed incPath.proto)
                                        (incPath.proto, pathEvent)).una then _ else _) = _
                                simp only [unchanged, noAdvance, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                            · exact allowanceRead
                            · have resetRead : awaitingRstClose next.proto = awaitingRstClose incPath.proto := by
                                rw [protocolRead]
                                unfold awaitingRstClose lastRxTx
                                rw [List.filter_append]
                                simp [pathEvent]
                              have abortRead : (entries next.log).any Entry.abortCall =
                                  (entries incPath.log).any Entry.abortCall := by
                                rw [entriesRead, List.any_append]
                                cases current <;> simp [suffix, congestionTail, Entry.abortCall]
                              have openRead : (entries next.log).any Entry.openCall =
                                  (entries incPath.log).any Entry.openCall := by
                                rw [entriesRead, List.any_append]
                                cases current <;> simp [suffix, congestionTail, Entry.openCall]
                              have receivesLive : connectionLive next.agreed (entries next.log)
                                  next.start.isReopened = connectionLive incPath.agreed
                                    (entries incPath.log) incPath.start.isReopened := by
                                change (((entries next.log).any Entry.openCall ||
                                    (next.start.isReopened && phase next.agreed next.proto != .start)) &&
                                    !ended next.proto) =
                                  (((entries incPath.log).any Entry.openCall ||
                                    (incPath.start.isReopened && phase incPath.agreed incPath.proto != .start)) &&
                                    !ended incPath.proto)
                                rw [openRead, phaseRead, endedRead]
                              refine ⟨fun active => endedRead.trans active, fun clear => resetRead.trans clear,
                                fun _ => ?_, fun noAbort => abortRead.trans noAbort,
                                fun active => receivesLive.trans active⟩
                              rw [protocolRead]
                              exact TcpProtoSpec.SendStream.pendingAbort_notSent _ pathEvent rfl
                            · have stream : sendStream (entries next.log) = sendStream (entries incPath.log) := by
                                rw [entriesRead]
                                unfold sendStream
                                rw [List.filterMap_append]
                                cases current <;> simp [suffix, congestionTail]
                              refine ⟨stream, congrArg List.length stream, ?_, ?_, ?_⟩
                              · rw [entriesRead, agreementRead]
                                simpa only [suffix, congestionTail, List.append_assoc] using
                                  (path_reduction_ecn_observers incPath.agreed (entries incPath.log) t
                                    (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                                    (tcpErroredOf e) current).2.1
                              · rw [entriesRead]
                                unfold receivedStream
                                rw [List.filterMap_append]
                                cases current <;> simp [suffix, congestionTail]
                              · rw [entriesSnoc]
                                unfold urgentEndOffset
                                cases current <;>
                                  simp only [congestionTail, Option.toList_none, Option.toList_some,
                                    List.map_cons, List.map_nil, List.append_nil]
                                all_goals
                                  repeat rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc]
                                  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
                            · have stepRto (log : List (Entry Msg)) :
                                  rtoAfter tcpEndpointConfig.rto incPath.agreed (log ++ [.wire pathEvent]) =
                                    rtoAfter tcpEndpointConfig.rto incPath.agreed log := by
                                have same : established incPath.agreed (proj (log ++ [.wire pathEvent])) =
                                    established incPath.agreed (proj log) := by
                                  rw [TcpLayerTopDataRfc.proj_append]
                                  change established incPath.agreed (proj log ++ [pathEvent]) = _
                                  unfold established
                                  rw [TcpProtoSpec.Progress.peerSyn_quiet pathQuiet,
                                    TcpProtoSpec.Progress.sndState_quiet pathQuiet]
                                unfold rtoAfter
                                rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
                                  List.foldl_cons, List.foldl_nil]
                                dsimp only [rtoStep, pathEvent]
                                rw [same, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
                                simp only [Bool.false_eq_true, ↓reduceIte]
                              refine ⟨?_, fun y => ?_⟩
                              · rw [entriesSnoc]
                                have neutral (log : List (Entry Msg)) :
                                    rtoAfter tcpEndpointConfig.rto incPath.agreed (log ++ congestionTail current) =
                                      rtoAfter tcpEndpointConfig.rto incPath.agreed log := by
                                  cases current with
                                  | none => simp [congestionTail]
                                  | some record =>
                                    exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl
                                      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
                                rw [neutral, stepRto]
                                exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl
                                  (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
                              · rw [entriesSnoc]
                                have neutral (log : List (Entry Msg)) :
                                    lastSend tcpEndpointConfig.rto incPath.agreed (log ++ congestionTail current) y =
                                      lastSend tcpEndpointConfig.rto incPath.agreed log y := by
                                  cases current with
                                  | none => simp [congestionTail]
                                  | some record =>
                                    exact TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ y trivial trivial
                                rw [neutral, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ y trivial trivial]
                                exact TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ y trivial trivial
                            · have lastCallRead {V : Type} (selector : UserCall → Option V) :
                                  lastCall (entries next.log) selector = lastCall (entries incPath.log) selector := by
                                rw [entriesRead, lastCall_append]
                                have noneRead : lastCall suffix selector = none := by cases current <;> rfl
                                rw [noneRead]
                                rfl
                              have policy (defaults : Settings) :
                                  Settings.read defaults (entries next.log) = Settings.read defaults (entries incPath.log) := by
                                rw [entriesRead, Settings.read_append, Settings.read_of_noSettings _ _ sameSettings]
                              have projected : proj (entries next.log) = next.proto := rfl
                              refine ⟨?_, ?_, ?_, ?_⟩
                              · unfold listening
                                rw [lastCallRead, projected, endedRead, peerSynRead, nextSyns.1]
                                rfl
                              · unfold listens
                                rw [lastCallRead]
                              · rw [entriesRead, List.any_append]
                                cases current <;> simp [suffix, congestionTail, Entry.closeCall]
                              · simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow,
                                  reportsOn, diffservNow, ttlNow, openedPassively, lastCallRead, policy, and_self]
                            · change awaitsAt (slotRecordId at_ row)
                                  (toHostLog ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)) =
                                awaitsAt (slotRecordId at_ row) (toHostLog (l ++ [.clockTick t]))
                              rw [toHostLog_append]
                              exact TcpLayerTopDataGeneralProcEvs.awaitsAt_append_quiet step.quiet
                            · have ownSuffix : next.log = incPath.log ++ suffix.map Ev.entry := by
                                change incPath.carried ++ ((incPath.own ++
                                  [.entry (.icmp t (tcpErroredOf e)), .entry (.wire pathEvent)]) ++
                                  (congestionTail current).map Ev.entry) =
                                    (incPath.carried ++ incPath.own) ++ suffix.map Ev.entry
                                simp only [suffix, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                                  List.cons_append, List.nil_append]
                              change listenCarried incPath.agreed next.log =
                                listenCarried incPath.agreed incPath.log
                              rw [ownSuffix]
                              have quietListen : ∀ entry ∈ suffix,
                                  (∀ time call, entry ≠ Entry.user time call) ∧
                                  (∀ ev, entry.event? = some ev →
                                    (∀ send, ev ≠ .sent send) ∧ (∀ received, ev ≠ .received received)) := by
                                intro entry member
                                rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩
                                · refine ⟨(fun _ _ impossible => by cases impossible), ?_⟩
                                  intro ev read
                                  change none = some ev at read
                                  cases read
                                · refine ⟨(fun _ _ impossible => by cases impossible), ?_⟩
                                  intro ev read
                                  change some pathEvent = some ev at read
                                  obtain rfl := Option.some.inj read
                                  simp only [ne_eq, pathEvent, reduceCtorEq, not_false_eq_true, implies_true,
                                    and_self]
                                · refine ⟨(fun _ _ impossible => by cases impossible), ?_⟩
                                  intro ev read
                                  change none = some ev at read
                                  cases read
                              exact TcpLayerTopTimersTickRtoRmiLog.listenCarried_append
                                incPath.agreed suffix incPath.log started quietListen
                            · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf,
                                protocolRead, agreementRead]
                              refine ⟨?_, ?_, TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx _ _ _
                                (fun _ impossible => by dsimp only [pathEvent] at impossible; cases impossible)
                                (fun _ impossible => by dsimp only [pathEvent] at impossible; cases impossible)⟩
                              · unfold keepAlivesUnanswered
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                                rfl
                              · unfold lastKeepAliveTime
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                                rfl
                            · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf,
                                entriesRead, agreementRead]
                              have noIo (entry : Entry Msg) (member : entry ∈ suffix) :=
                                (quietStall entry member).1
                              refine ⟨TcpLayerTopTimersTickRtoRmiLog.sndState_append_nonTxRx
                                _ _ _ noIo, ?_⟩
                              intro y outstandingOld
                              obtain ⟨_, stalled, _, _⟩ :=
                                TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
                                  incPath.agreed y t suffix (entries incPath.log) quietStall
                                  outstandingOld
                              exact ⟨stalled,
                                TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet
                                  incPath.agreed y suffix (entries incPath.log) quietStall
                                  outstandingOld, fun k =>
                                TcpLayerTopTimersTickRtoRmiLog.sameStall_append
                                  _ _ _ _ k noIo⟩
                          have karnKept : TcpLayerTopFrame.Fld.karn_sync.holds
                              (bufLaw laws) (runsLaw laws)
                              ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
                              (slotRecordId at_ row) row1 next :=
                            path_reduction_karn_sync (bufLaw laws) (runsLaw laws) matchedPath
                              (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
                              (by rw [rowShape]) (by rw [rowShape]) entriesRead agreementRead
                              (fun entry member => (quietStall entry member).1.1)
                          have congestionKept : TcpLayerTopFrame.Fld.cong_sync.holds
                              (bufLaw laws) (runsLaw laws)
                              ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
                              (slotRecordId at_ row) row1 next := by
                            obtain ⟨_, _, _, _, _, _, agreed, _, segmentRead, _, window, _, segment⟩ :=
                              nativeEffect
                            obtain ⟨_, _, _, _, _, _, _, _, _, fitsReduced, _, _, _, reducedShape⟩ :=
                              written
                            have fits : row.agreed.send_mss.val ≤ row.congestion.mss.val →
                                row1.agreed.send_mss.val ≤ row1.congestion.mss.val := by
                              rw [agreed, segmentRead, reducedShape]
                              exact fitsReduced
                            change HasFourTuple row1.state → established next.agreed next.proto = true → _
                            intro four establishedNow
                            have establishedOld : established incPath.agreed incPath.proto = true :=
                              establishedRead.symm.trans establishedNow
                            have recordExists : ∃ record, current = some record := by
                              cases selectedRecord : current with
                              | none =>
                                have impossible := establishedTail.mp establishedOld
                                simp [selectedRecord] at impossible
                              | some record => exact ⟨record, rfl⟩
                            obtain ⟨record, selectedRecord⟩ := recordExists
                            have recordLog : entries next.log = entries incPath.log ++
                                [.icmp t (tcpErroredOf e), .wire pathEvent, .congestion t record] := by
                              rw [entriesRead]
                              change entries incPath.log ++
                                ([.icmp t (tcpErroredOf e), .wire pathEvent] ++ congestionTail current) = _
                              rw [selectedRecord]
                              rfl
                            have keeps : TcpLayerTopFrame.Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
                                ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
                                (slotRecordId at_ row) row1 next :=
                              path_reduction_cong_sync (bufLaw laws) (runsLaw laws)
                                matchedPath rowShape recordLog agreementRead
                                (nativeRecord record selectedRecord) (window (notSynRecv establishedOld)) segment fits
                            exact keeps four establishedNow
                          have ecnKept : TcpLayerTopFrame.Fld.ecn_sync.holds
                              (bufLaw laws) (runsLaw laws)
                              ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
                              (slotRecordId at_ row) row1 next := by
                            have tailEntries :
                                entries next.log = entries incPath.log ++
                                  [.icmp t (tcpErroredOf e), .wire pathEvent] ++
                                  current.toList.map (Entry.congestion t) := by
                              simpa only [suffix, congestionTail, List.append_assoc] using entriesRead
                            exact path_reduction_ecn_sync (bufLaw laws) (runsLaw laws)
                              matchedPath tailEntries agreementRead (by rw [rowShape])
                              (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
                          have retransKept : TcpLayerTopFrame.Fld.retrans_sync.holds
                              (bufLaw laws) (runsLaw laws)
                              ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
                              (slotRecordId at_ row) row1 next := by
                            simp only [TcpLayerTopFrame.Fld.holds, rowShape, agreementRead, entriesRead]
                            intro four inFlight
                            change row.send.una.val < row.send.max.val at inFlight
                            obtain ⟨issBound, _, flightBound⟩ :=
                              TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot four
                            obtain ⟨iss, una, sentMax, _⟩ :=
                              matchedPath.snd_sync four (Nat.lt_of_le_of_lt issBound inFlight)
                            let y := UInt32.ofNat row.send.una.val
                            have onFlight : outstanding (sndState incPath.agreed
                                (proj (entries incPath.log))) y = true := by
                              change outstanding (sndState incPath.agreed incPath.proto) y = true
                              exact TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [iss]; rfl)
                                una sentMax inFlight flightBound
                            obtain ⟨_, stall, _, _⟩ :=
                              TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
                                incPath.agreed y t suffix (entries incPath.log) quietStall onFlight
                            have probes := TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet
                              incPath.agreed y suffix (entries incPath.log) quietStall onFlight
                            obtain ⟨oldStall, since, probe, report⟩ := matchedPath.retrans_sync four inFlight
                            refine ⟨stall.trans oldStall, since,
                              fun zero => probes.trans (probe zero), ?_⟩
                            intro advised enabled
                            have reportsKept : reportsOn tcpEndpointConfig (entries incPath.log ++ suffix) =
                                reportsOn tcpEndpointConfig (entries incPath.log) := by
                              unfold reportsOn settingsNow
                              rw [Settings.read_append, Settings.read_of_noSettings _ _ sameSettings]
                            obtain ⟨k, time, same, reached, read⟩ := report advised (reportsKept ▸ enabled)
                            have before : k < (entries incPath.log).length := same.1
                            exact ⟨k, time,
                              TcpLayerTopTimersTickRtoRmiLog.sameStall_append _ _ _ _ _
                                (fun entry member => (quietStall entry member).1) same,
                              by rw [List.take_append_of_le_length (Nat.le_of_lt before)]; exact reached,
                              by rwa [List.getElem?_append_left before]⟩
                          have cubicKept : TcpLayerTopFrame.Fld.cubic_sync.holds
                              (bufLaw laws) (runsLaw laws)
                              ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
                              (slotRecordId at_ row) row1 next := by
                            intro _ notTimeWait active
                            have oldEpoch : row.cc.cubic.epoch_active = true := by
                              rw [rowShape] at active
                              exact active
                            have old := matchedPath.cubic_sync hft
                              (fun tw => notTimeWait (by rw [rowShape]; exact tw)) oldEpoch
                            have issued := old.2.2.2.1
                            have cwndKept : row1.congestion.cwnd = row.congestion.cwnd := by
                              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, window, reducedShape⟩ := written
                              have reducedKept := window.2 (fun ⟨state, _⟩ => by
                                rcases state with syn | una
                                · exact notSynRecv old.1 syn
                                · rw [una] at issued
                                  exact (Nat.not_lt_of_ge (Nat.le_succ _)) issued)
                              split at capped
                              · rename_i adjusted
                                have sameSend : reduced.send = row.send := by rw [reducedShape]
                                have una := congrArg UScalar.val adjusted.2
                                rw [sameSend, TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far] at una
                                have bound := Nat.min_le_left (row.send.iss.val + (1#u64).val) seq.FAR.val
                                have one : (1#u64 : U64).val = 1 := rfl
                                rw [one] at una bound
                                exact ((Nat.not_lt_of_ge (una.le.trans bound)) issued).elim
                              · rw [capped, reducedKept]
                            obtain ⟨⟨previous, prevRecord, prevCwnd, _, _⟩, _⟩ :=
                              matchedPath.cong_sync hft old.1
                            obtain ⟨record, selectedRecord⟩ : ∃ record, current = some record := by
                              cases chosen : current
                              · have present := establishedTail.mp old.1
                                rw [chosen] at present
                                cases present
                              · exact ⟨_, rfl⟩
                            have recordCwnd : record.cwnd = previous.cwnd := by
                              exact ((nativeRecord record selectedRecord).1.trans
                                (congrArg UScalar.val cwndKept)).trans prevCwnd.symm
                            let icmpEntry : Entry Msg := .icmp t (tcpErroredOf e)
                            let pathEntry : Entry Msg := .wire pathEvent
                            let priorEntries := (entries incPath.log ++ [icmpEntry]) ++ [pathEntry]
                            have appended : entries next.log = priorEntries ++ [.congestion t record] := by
                              rw [entriesRead]
                              change entries incPath.log ++ ([icmpEntry, pathEntry] ++ congestionTail current) = _
                              rw [selectedRecord]
                              simp [priorEntries, congestionTail, List.append_assoc]
                            have bounds : cubicCaBounds next.agreed (entries next.log) =
                                cubicCaBounds incPath.agreed (entries incPath.log) := by
                              rw [agreementRead, appended]
                              exact cubic_bounds_after_path_report incPath.agreed (entries incPath.log)
                                t t (tcpErroredOf e) pathEvent previous record prevRecord recordCwnd
                            rw [establishedRead, bounds, rowShape]
                            have oldWindow : congestionWindow = row.congestion.cwnd := by
                              rw [rowShape] at cwndKept
                              exact cwndKept
                            simp only [oldWindow]
                            exact old
                          let provedFields : List TcpLayerTopFrame.Fld :=
                            [.agreed_sync, .listen_sync, .syn_sent_syns, .agreed_scaling_sync,
                              .agreed_sack_sync, .repair_sack_sync,
                              .receive_mss_ok, .ecn_setup_syn_ack, .crossing_offers, .ts_sync,
                              .ack_allowance_sync, .karn_sync, .cong_sync, .cubic_sync, .ecn_sync, .retrans_sync]
                          have proveField (field : TcpLayerTopFrame.Fld) (member : field ∈ provedFields) :
                              field.holds (bufLaw laws) (runsLaw laws)
                                ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
                                (slotRecordId at_ row) row1 next := by
                            simp only [provedFields, List.mem_cons, List.not_mem_nil, or_false] at member
                            rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                              rfl | rfl | rfl
                            · exact agreement
                            · intro state
                              have four := hft
                              rw [rowShape] at state
                              rw [state] at four
                              exact four.elim
                            · simp only [TcpLayerTopFrame.Fld.holds]
                              rw [rowShape, nextSyns.1]
                              exact matchedPath.syn_sent_syns
                            · simp only [TcpLayerTopFrame.Fld.holds]
                              rw [rowShape, nextSyns.2.1]
                              exact matchedPath.agreed_scaling_sync
                            · simp only [TcpLayerTopFrame.Fld.holds]
                              have nextPeer : peerSyn next.proto = peerSyn incPath.proto := by
                                change peerSyn (incAfterReductionTail reported current).proto = _
                                rw [reductionTailProto]
                                exact TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)
                              rw [rowShape, nextPeer, nextSyns.1]
                              exact matchedPath.agreed_sack_sync
                            · simp only [TcpLayerTopFrame.Fld.holds]
                              rw [rowShape]
                              exact matchedPath.repair_sack_sync
                            · simp only [TcpLayerTopFrame.Fld.holds]
                              rw [rowShape]
                              exact matchedPath.receive_mss_ok
                            · simp only [TcpLayerTopFrame.Fld.holds]
                              rw [rowShape, nextSyns.2.1]
                              exact matchedPath.ecn_setup_syn_ack
                            · simp only [TcpLayerTopFrame.Fld.holds]
                              rw [rowShape, establishedRead, nextSyns.2.2, settledRead, nextSyns.1, nextSyns.2.1]
                              exact matchedPath.crossing_offers
                            · have stampRead : tsState next.agreed next.proto =
                                  tsState incPath.agreed incPath.proto := by
                                rw [protocolRead, agreementRead]
                                unfold tsState
                                rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
                                rfl
                              have bytesRead : bytesSent next.proto = bytesSent incPath.proto := by
                                rw [protocolRead]
                                exact TcpProtoSpec.Progress.bytesSent_quiet pathQuiet _
                              simp only [TcpLayerTopFrame.Fld.holds]
                              rw [rowShape, stampRead, bytesRead]
                              exact matchedPath.ts_sync
                            · simp only [TcpLayerTopFrame.Fld.holds]
                              rw [rowShape, allowanceRead, repliesRead]
                              exact matchedPath.ack_allowance_sync
                            · exact karnKept
                            · exact congestionKept
                            · exact cubicKept
                            · exact ecnKept
                            · exact retransKept
                          have postMatch : RowMatchesInc (bufLaw laws) (runsLaw laws)
                              ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
                              (slotRecordId at_ row) row1 next := by
                            refine TcpLayerTopFrame.rowMatchesInc_step matchedPath
                              [.agreed, .congestion] unchangedParts ⟨rfl, rfl⟩
                              observers observerFrame [] (by simp) false (by simp) ?_
                            intro field required
                            have covered (state : conn.State) : TcpLayerTopFrame.Fld.all.all
                                (fun field => !(field.Needs [.agreed, .congestion] observers [] false state state) ||
                                  decide (field ∈ provedFields)) = true := by
                              cases state <;> decide
                            rw [rowShape] at required
                            have member := List.all_eq_true.mp (covered row.state) field
                              (TcpLayerTopFrame.Fld.mem_all field)
                            rw [required] at member
                            exact proveField field (by simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
                              using member)
                          have rowChecks :=
                            path_reduction_row_checks step pathRows.1 rowShape hft selectedLive
                              nextSyns congestionWellFormed postMatch
                          have postRows : RowsInv mem laws config key final csNext
                              (l ++ reductionTailCalls reported current) := by
                            rw [logSplit]
                            exact TcpLayerTopFrameHostRows.rowsInv_after step pathReads pathRows.1
                              batchReads (logSplit ▸ postClock) rowChecks changedPairs
                          have owedLog : owedState (l ++ reductionTailCalls reported current) = owedState l := by
                            unfold owedState
                            rw [owedFrom_append]
                            cases current <;> cases owedFrom OwedState.empty l <;> rfl
                          have reportLog : pendingReports (l ++ reductionTailCalls reported current) =
                              pendingReports l := by
                            unfold pendingReports
                            rw [pendingReportsFrom_append]
                            cases current <;> cases pendingReportsFrom [] l <;> rfl
                          have postKept : Kept (tcpHostForm config.receive_bytes key) tcpReading
                              (l ++ reductionTailCalls reported current)
                              (h ++ [.below (.Upward (.Error p e))]) := by
                            apply kept_after_path_reduction hRel.kept p e (slotRecordId at_ row) t
                              (reported.val - TcpLayerTopRowPathNative.rowIpHeader row) incPath.pair current
                            change (tcpHostForm config.receive_bytes key).Allowed
                              (l ++ reductionTailCalls reported current)
                            refine ⟨⟨csNext, nextReads⟩,
                              by rw [owedLog]; exact hRel.kept.allowed.2.1,
                              by rw [reportLog]; exact hRel.kept.allowed.2.2.1,
                              postClock.non_decreasing,
                              unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
                                (by cases current <;> simp [reductionTailCalls, reductionTailBatch,
                                  reductionTailTags, congestionTail]),
                              hostChallengeThrottleOk_without_host_limit rfl⟩
                          have oldActive := TcpLayerTopFrameHost.active_before step selectedLive
                          have beforeChecks :=
                            path_reduction_not_before_checks step pathNotBefore oldActive livePath rowShape
                          have postBefore : NotBeforeInv mem laws final csNext
                              (l ++ reductionTailCalls reported current) := by
                            rw [logSplit]
                            exact TcpLayerTopFrameHostDue.notBefore_after step pathRows.1 pathNotBefore beforeChecks
                          have clockSlot (i : Usize) (c : conn.Conn Bf Rn) :
                              SlotSome mem sClock i c ↔ SlotSome mem s i c := by
                            unfold SlotSome
                            rw [clockRows]
                          have newSlot := TcpLayerTopFrameHost.slot_at step
                          have finalAdvice : final.advice_owed = s.advice_owed := by
                            unfold final
                            split <;> rfl
                          have finalReportsOff : final.reports_owed = false → s.reports_owed = false := by
                            unfold final
                            split
                            · intro impossible
                              cases impossible
                            · exact id
                          have postQueue : HostQueueInv mem laws final (l ++ reductionTailCalls reported current) :=
                            path_reduction_queue hRel.host_queue step hslot newSlot clockSlot rowShape owedRead
                              owedLen owedStart deferredMask deferredAt finalAdvice finalReportsOff owedLog reportLog
                          have dueAck : TcpLayerTopFrameHostDue.NoNewAck incPath next :=
                            no_new_ack_after_path_reduction (reductionTailProto reported current) rfl
                          have dueChecks :=
                            path_reduction_due_checks step pathDue oldActive selectedPath
                              rowShape keepsOwes repliesRead sndRead dueAck
                          have postDue : DueInv mem laws final csNext (l ++ reductionTailCalls reported current) := by
                            rw [logSplit]
                            exact TcpLayerTopFrameHostDue.due_after step pathRows.1 pathDue dueChecks
                          have postRel : TcpTopRel mem laws config key final
                              (l ++ reductionTailCalls reported current)
                              (h ++ [.below (.Upward (.Error p e))]) := by
                            refine
                              { kept := postKept
                                clock_inv := postClock
                                host_queue := postQueue
                                witness := ⟨csNext, nextReads, postRows, postBefore, postDue⟩
                                no_wire_close := ?_
                                open_first := ?_ }
                            · rw [reductionTailCallsLog]
                              exact clockedRel.no_wire_close.append
                                (path_reduction_keeps_lifecycle (tcpErroredOf e) (slotRecordId at_ row) t
                                  (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                                  incPath.pair current).1
                            · rw [reductionTailCallsLog]
                              exact clockedRel.open_first.append
                                (path_reduction_keeps_lifecycle (tcpErroredOf e) (slotRecordId at_ row) t
                                  (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                                  incPath.pair current).2
                          have tailRecords (vars : Option CongestionVars)
                              (hvars : vars.isSome = true → established incPath.agreed incPath.proto = true)
                              (oldRecords : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) row incPath) :
                              TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) row1
                                (incAfterReductionTail reported vars) := by
                            let noted : Inc Msg :=
                              { incPath with own := incPath.own ++ [.entry (.icmp t (tcpErroredOf e))] }
                            have notedLog : entries noted.log = entries incPath.log ++ [.icmp t (tcpErroredOf e)] := by
                              change entries (incPath.carried ++
                                (incPath.own ++ [Ev.entry (.icmp t (tcpErroredOf e))])) = _
                              rw [← List.append_assoc]
                              exact TcpLayerTopRecoverable.entries_append incPath.log
                                [Ev.entry (.icmp t (tcpErroredOf e))]
                            have notedRecords : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) row noted :=
                              rowRecords_of_icmp_note row.changed row.soft_error row.reports oldRecords rfl
                                (Or.inl ⟨t, tcpErroredOf e, rfl⟩) rfl notedLog (fun _ _ h => nomatch h)
                            have cutRecords : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) row1
                                (incAfterReduction reported) :=
                              rowRecords_of_path_cut (t := t)
                                (n := reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
                                notedRecords rowShape mssEq rfl
                                (by rw [incAfterReductionEntries, notedLog]; simp [reductionLog])
                                (pathRowAfterReduction reported written (incAfterReduction reported) []
                                  (by rw [incAfterReductionEntries, List.append_nil]) (by simp))
                                cutWindow cutMssLe cutCwndLe
                            cases vars with
                            | none =>
                              have same : incAfterReductionTail reported none = incAfterReduction reported := by
                                show ({ incAfterReduction reported with
                                  own := (incAfterReduction reported).own ++ [] } : Inc Msg) = _
                                rw [List.append_nil]
                              rw [same]
                              exact cutRecords
                            | some vars =>
                              exact rowRecords_of_icmp_note row1.changed row1.soft_error row1.reports cutRecords
                                rfl (Or.inr (Or.inr ⟨t, vars, rfl⟩)) rfl
                                (by rw [reductionTailEntries, incAfterReductionEntries]; rfl)
                                (fun _ _ _ => by
                                  -- an established log is in no SYN state (`phase_eq`)
                                  have hph := matchedPath.phase_eq
                                  have hsync : phase incPath.agreed incPath.proto = .synchronized := by
                                    unfold phase; simp [hvars rfl]
                                  rw [hsync] at hph
                                  have hst : row1.state = row.state := by rw [rowShape]
                                  rw [hst]
                                  constructor
                                  · intro hs; simp only [rowPhase, hs] at hph; split at hph <;> cases hph
                                  · intro hs; simp only [rowPhase, hs] at hph; cases hph)
                          have cutStep : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs final
                              (l ++ reductionTailCalls reported current) :=
                            ⟨csNext, nextReads, postRows, postBefore, postDue, fun hold =>
                              TcpLayerTopRowsInvPlus.recordsInv_after step
                                (TcpLayerTopRowsInvPlus.recordsInv_of_rows_eq hold clockRows)
                                (tailRecords current establishedTail.mpr ((hold at_ row hslot).last incPath lastPath))
                                (TcpLayerTopRowsInvPlus.ReopenKept.of_same (by rw [rowShape])
                                  (by rw [rowShape]) (by rw [rowShape]))⟩
                          refine ⟨.Done, final, harr_of final reportRun, trivial, Or.inl
                            ⟨reductionTailCalls reported current, ⟨postRel, cutStep⟩, atCalls, ?_,
                              (fun impossible => by cases impossible),
                              (fun _ impossible => by cases impossible)⟩⟩
                          · have newClock : final.clock.val ≤ t := by
                              have finalClock : final.clock = eff := by
                                unfold final
                                split <;> rfl
                              exact Nat.le_of_eq ((congrArg UScalar.val finalClock).trans timeRead.symm)
                            have oldClock : sClock.clock.val ≤ t := step.clk_le.trans newClock
                            intro recoverable
                            change (tcpHostForm config.receive_bytes key).Recoverable
                              (l ++ reductionTailCalls reported current) t
                            rw [logSplit]
                            exact onTime_path_reduction clockedRel pathReads pathRows.1 oldActive selected
                              (reductionTailProto reported current) rfl oldClock newClock
                              (fun recordId present => (TcpLayerTopFrameHost.names_after step recordId).mp present)
                              (logSplit ▸ postRel) batchReads (logSplit ▸ postRows)
                              (onTime recoverable)
                        · exact arrive_icmp_no_reduce_branch now eff p e at_ row reduced row1 row_mut_back
                            msg v6 mtu qseq pos qtl qihl hRel hreadsW hrows hnbW hdueW hrec heff
                            (harr_of final reportRun) hslot hft hproto6 hqpair_row hqseq_spec rfl
                            selectedFamily.symm hmsg controlBounds hreading hlift huna_le hpos_lt
                            (fun ipv4 _ => (legacyQuote ipv4).1) (fun ipv4 _ => (legacyQuote ipv4).2)
                            path cut capped (hback_of row1) matchedPath pathCong livePath

/-- **The ICMP arrival over the carried relation.** Every ICMP error the layer is
passed up reaches a state related by `TcpTopInvPlus`: the arrival at the carried
witness, whose every reached state is a records step from it. -/
theorem arrive_icmp_plus {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (carried : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h) :
    TcpLayerTopRowsInvPlus.ArriveOblPlus mem laws config key s l h now (.Upward (.Error p e)) := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := carried.witness_records
  exact TcpLayerTopArriveOver.ArriveOblOver.mono
    (fun _ _ _ hr => TcpLayerTopRowsInvPlus.TcpTopInvPlus.of_step hr.1 hr.2 records)
    (arrive_icmp_records now p e carried.toRel reads rows notBefore due records)

#print axioms rowRecords_of_path_cut
#print axioms arrive_icmp_records
#print axioms arrive_icmp_plus

end TcpLayerTopHandshakeArriveIcmpEnd
