import RfcFormTcpCalls.LastRules
import TcpLayer.Lemmas.Frame.Host.Ordinary
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainFits
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Calls
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Part1.Step
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Order.Changed
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Order.Queue
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Order.Table
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRowPathMss
import TcpLayer.Lemmas.Timers.RowUnsent.Told
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.Prepare
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sent

/-! # A size refusal taken as a lost segment that lowers the path limit

IP refused the chosen segment as too large, naming a limit that keeps the
send MSS but lowers the path limit of the connection's log (RFC 1191 section
6.4, RFC 8201 section 5.4). Native `too_large_chosen` writes the path MSS
alone (`limit_segment_kept`) and takes the refusal as `unsent_chosen` takes
any refusal: the segment counts as lost. The call is
`pathLimited nm pair t limit tx more true`, logged as IP's refusal, the
reduction, then the segment as sent.

The step is proved in two parts on the prepare's host with the chosen row's
path MSS set (`prepare_path`, which reads that host as one `prepare` left):
IP's refusal with the reduction (`lost_part1`), then the segment as sent on
the row it leaves (`plain_unsent_core` on the chosen row with its path MSS
written, `ChosenRow.path_mss`). The two parts log
`pathLimited … false` and `unsentSeg`, which have the host log of the one
call `pathLimited … true`; the whole is read as one slot step from the
prepare's host against that call (`changedRows_of_log`,
`changedNotBefore_of_log`, `changedDue_of_log`, `HostQueueInv.of_log`).

The reduction keeps the send MSS and the SMSS, and the lost segment changes
no congestion variable, so no congestion record follows. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue notBefore_after due_after)
open TcpLayerTopRowsInvPlus (RowRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerTopTimersRowEmit (SentCorePreserved prepare_row_origin_spec changedPairs_of_fourTuple)
open TcpLayerTopRowPath (RowPathCong cfgPath rowIpVersion rowOptions)
open TcpLayerTopHandshakeIcmpSpecs (PathMtuWindow)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A size refusal taken as a lost segment whose limit lowers the path limit
keeps `TcpTopInvPlus`, with events at the call. -/
theorem lost_unsent_step
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (limit : U32) (row : conn.Conn Bf Rn) (hslot : SlotSome mem s' at_ row)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (backCount : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (backRow : ∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
    (turn' : Usize)
    (turnBound : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n →
      turn' = 0#usize ∨ turn'.val < n.val)
    (cs : Nat → List (Inc Msg))
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRowsP : RowsInvPlus mem laws config key cookieKey deviceMtu s' cs (l ++ es))
    (hNB : NotBeforeInv deviceMtu mem laws s' cs (l ++ es)) (hDue : DueInv deviceMtu mem laws s' cs (l ++ es))
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (pm : U64)
    (pmVal : pm.val = min row.send_cold.path_mss.val (limit.val - 20))
    (atLeast : 28 ≤ limit.val - 20)
    (sendFits : row.agreed.send_mss.val + rowOptions row ≤ limit.val - 20)
    (lowers : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      fixedHeaderLen + leastDeviceMss ≤ limit.val ∧
        limit.val < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto)
    (loweredAll : ∀ (cs₀ : Nat → List (Inc Msg)),
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs₀ (tcpCookieTags cookieKey) →
      lowersPath (tcpNamedConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (l ++ es))
        (slotRecordId at_ row) inc.pair limit.val = true) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ after : conn.Conn Bf Rn,
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok after ∧
      ∃ es', TcpTopInvPlus mem laws config key cookieKey deviceMtu
          { s' with
            rows := back (some (TcpLayerSentFrame.setPath pm
              (TcpLayerTopTimersBurst.unsentAfterSent
                (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after))),
            reply_last := false, turn := turn', prepared := .Nothing }
          (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
        TcpLayerTopTimersRowUnsentCond.SentIn (slotRecordId at_ row) es' ∧
        TcpLayerTopTimersRowUnsentCond.LossesDue es' ∧
        TcpLayerTopRowsInvPlus.SegmentKept mem s' config key cookieKey deviceMtu (l ++ es) es' := by
  intro r
  have rel := H.toRel
  have rel' := H'.toRel
  have hci := rel'.clock_inv
  have hRows := hRowsP.1
  have lawful := laws.rows
  obtain ⟨row0, hslot0, ready0, _, _, _, heff_eq, _⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨_, _, _, hr_at⟩ := hslot
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  have four : HasFourTuple row.state := ready0.live
  have live : row.state ≠ .Closed := by
    intro closed; rw [closed] at four; exact four
  -- the row prepare chose
  have chosen := TcpLayerTopTimersRowEmit.ChosenRow.of_prepare now hd at_ rel prep selected rel'
    row hslot
  -- the segment on the prepare's host, read as the request Part 1 answers
  obtain ⟨after, tx0, more0, hsent, _, downOk0, _⟩ :=
    plain_unsent_core hd at_ H' (.TooLarge limit) (.tooLarge limit.val) row chosen back backCount backRow turn'
      turnBound cs hR hRowsP hNB hDue init inc hcs_nm
  -- the prepare's host with the chosen row's path MSS set
  obtain ⟨t₀, h₀⟩ := TcpLayerPrepareFrame.rowsPath_set mem lawful at_ pm s.rows
  obtain ⟨t₁, _, hP⟩ := TcpLayerPrepareFrame.prepare_path mem lawful prep t₀ h₀
  obtain ⟨back₁, back₁_eq, backCount₁, backRow₁⟩ :=
    TcpLayerPrepareFrame.pathBack lawful hP hr_at back backCount backRow
  subst back₁_eq
  obtain ⟨backCountP, backRowP⟩ :=
    TcpLayerPrepareFrame.back_over_path lawful hP back backCount backRow
  -- part 1: IP's refusal and the reduction
  have part1 := TcpLayerSizeRefusal.lost_part1 now hd at_ H prep selected H' limit row hslot back₁
    backCount₁ backRow₁ cs hR hRowsP hNB hDue init inc hcs_nm pm pmVal atLeast sendFits lowers
    tx0 more0 downOk0
  dsimp only at part1
  obtain ⟨HP1, out1, _, _⟩ := part1
  -- part 2: the segment as sent, on the row part 1 leaves
  have chosen₁ := TcpLayerTopTimersRowEmit.ChosenRow.path_mss
    (sm := { s' with rows := back₁ (some (TcpLayerSentFrame.setPath pm row)) }) chosen pm selected
    out1.slot rfl rfl
  have cs1_nm : (Function.update cs (slotRecordId at_ row)
      (init ++ [TcpLayerSizeRefusal.sizeNext inc s'.clock.val limit.val none]))
        (slotRecordId at_ (TcpLayerSentFrame.setPath pm row)) =
      init ++ [TcpLayerSizeRefusal.sizeNext inc s'.clock.val limit.val none] := by
    rw [out1.recordId]; exact out1.cs_nm
  obtain ⟨after₁, tx, more, hsent₁, htx, downOk, P⟩ :=
    plain_unsent_core hd at_ HP1 (.TooLarge limit) (.tooLarge limit.val) (TcpLayerSentFrame.setPath pm row) chosen₁ back
      backCountP backRowP turn'
      (fun n counted => turnBound n (hP.count.symm.trans counted)) _ out1.reads out1.rows
      out1.notBefore out1.due init _ cs1_nm
  have afterEq : after₁ = TcpLayerSentFrame.setPath pm after :=
    ok_inj (hsent₁.symm.trans (TcpLayerSentFrame.sent_ok_path pm hsent))
  subst afterEq
  refine ⟨after, hsent, ?_⟩
  -- the names of the whole step
  set nm := slotRecordId at_ row with hnm
  set t := s'.clock.val with ht
  set L := l ++ es with hL
  set next := TcpLayerSizeRefusal.sizeNext inc t limit.val none with hnext
  set rowF := TcpLayerTopTimersBurst.unsentAfterSent
    (TcpLayerTopTimersBurst.planOccupies s'.built.plan) (TcpLayerSentFrame.setPath pm after)
    with hrowF
  set inc2 := Inc.appendOwn next [.entry (.sent tx more)] with hinc2
  set cs1 := Function.update cs nm (init ++ [next]) with hcs1
  set cs2 := TcpLayerTopTimersTickReads.csAppend cs1 (slotRecordId at_ (TcpLayerSentFrame.setPath pm row))
    init next [.entry (.sent tx more)] with hcs2
  set S2 : Tcp M Bf Rn Rw Ow :=
    { s' with rows := back (some rowF), reply_last := false, turn := turn', prepared := .Nothing } with hS2
  set es1 := TcpLayerSizeRefusal.sizeCalls nm inc.pair t limit.val tx0 more0 none with hes1
  set ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ (TcpLayerSentFrame.setPath pm row))
    next.pair tx more (tcpRefusalOf (.TooLarge limit)) true with hev
  set esB := TcpLayerSizeRefusal.sizeCallsLost nm inc.pair t limit.val tx more none with hesB
  have rowFEq : TcpLayerSentFrame.setPath pm (TcpLayerTopTimersBurst.unsentAfterSent
      (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after) = rowF := rfl
  rw [rowFEq]
  have nm1 : slotRecordId at_ (TcpLayerSentFrame.setPath pm row) = nm := out1.recordId
  have nmF : slotRecordId at_ rowF = nm :=
    (TcpLayerTopFrameHost.recordId_eq P.step).trans nm1
  -- the two parts log what the one call logs
  have hostLog1 : toHostLog es1 =
      (TcpLayerSizeRefusal.sizeReductionHostTags inc.pair t limit.val none).map (HostEv.conn nm) :=
    TcpLayerSizeRefusal.sizeCalls_hostLog nm inc.pair t limit.val tx0 more0 none
  have hostLogB : toHostLog esB =
      (TcpLayerSizeRefusal.sizeReductionTags inc.pair t limit.val true tx more none).map
        (HostEv.conn nm) :=
    TcpLayerSizeRefusal.sizeCallsLost_hostLog nm inc.pair t limit.val tx more none
  have hostSame : toHostLog ((L ++ es1) ++ [ev]) = toHostLog (L ++ esB) := by
    rw [toHostLog_append (L ++ es1) [ev], toHostLog_append L es1, toHostLog_append L esB,
      List.append_assoc, hostLog1, hostLogB]
    congr 1
  have hR_B : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (L ++ esB)) cs2 (tcpCookieTags cookieKey) := by
    rw [← hostSame]; exact P.reads
  have evTimes : ∀ e ∈ esB, e.time = some t :=
    TcpLayerSizeRefusal.sizeCallsLost_time nm inc.pair t limit.val tx more none
  have deferredMem : ∀ time n, CallsEv.deferred time n ∈ (L ++ es1) ++ [ev] →
      CallsEv.deferred time n ∈ L ++ esB := by
    intro time n member
    rw [List.mem_append, List.mem_append] at member
    rcases member with (old | mid) | last
    · exact List.mem_append_left _ old
    · simp [es1, TcpLayerSizeRefusal.sizeCalls, TcpLayerSizeRefusal.sizeCongestionTail] at mid
    · simp [ev] at last
  -- the whole step as one slot step from the prepare's host
  have stepB : SlotStep deviceMtu mem laws s' S2 cs cs2 L esB t at_ row rowF init inc inc2 :=
    { slot := hslot
      at_row := P.step.at_row
      count := P.step.count.trans out1.step.count
      other := fun j hj => (P.step.other j hj).trans (out1.step.other j hj)
      places := P.step.places.trans out1.step.places
      generation_eq := P.step.generation_eq.trans out1.step.generation_eq
      cs_nm := hcs_nm
      cs'_nm := by rw [← out1.recordId]; exact P.step.cs'_nm
      cs'_other := fun n hn =>
        (P.step.cs'_other n (by rw [nm1]; exact hn)).trans (out1.step.cs'_other n hn)
      start_eq := P.step.start_eq.trans out1.step.start_eq
      pair_eq := P.step.pair_eq.trans out1.step.pair_eq
      carried_eq := P.step.carried_eq.trans out1.step.carried_eq
      match0 := out1.step.match0
      quiet := by
        intro h0 member
        rw [TcpLayerSizeRefusal.sizeCallsLost_hostLog] at member
        obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
        simp [TcpLayerSizeRefusal.sizeReductionTags] at tagged
        rcases tagged with rfl | rfl | rfl
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, congrArg some htx⟩
      clk_le := le_refl _
      reports_owed := id }
  have slotF : SlotSome mem S2 at_ rowF := TcpLayerTopFrameHost.slot_at stepB
  have csF : cs2 (slotRecordId at_ rowF) = init ++ [inc2] := by
    rw [TcpLayerTopFrameHost.recordId_eq P.step]; exact P.step.cs'_nm
  have matchF : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (L ++ esB) nm rowF inc2 := by
    rw [← nm1]; exact TcpLayerSizeRefusal.RowMatchesInc.of_hostLog P.matched hostSame.symm
  have ownsF : ActiveRowOwns deviceMtu mem laws S2 (L ++ esB) (slotRecordId at_ rowF) inc2 :=
    ⟨at_, rowF, slotF, P.live', rfl, by rw [nmF]; exact matchF⟩
  -- the clock
  have hndB : NonDecreasing (L ++ esB) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) evTimes
  have hlatB : r.latest (L ++ esB) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm evTimes
  have clockB : ClockInv mem laws config key cookieKey deviceMtu S2 (L ++ esB) := by
    refine P.clock.frame [.log] ?_ ?_
    · clock_same
      case resets => exact fun _ => hci.log_owes.append (.of_none rfl)
    · clock_rest
      case non_decreasing => exact hndB
      case clock_eq => exact hlatB.symm
      case host_time_le =>
        intro e he ta hta
        rw [← hostSame] at he
        exact P.clock.host_time_le e he ta hta
  -- the host queue
  have owedUnsent : ∀ x : List (CallsEv Msg), owedState (x ++ [ev]) = owedState x := by
    intro x
    unfold owedState
    rw [owedFrom_append]
    cases owedFrom OwedState.empty x <;> rfl
  have reportsUnsent : ∀ x : List (CallsEv Msg), pendingReports (x ++ [ev]) = pendingReports x := by
    intro x
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] x <;> rfl
  have owedEq : owedState (L ++ esB) = owedState ((L ++ es1) ++ [ev]) :=
    (TcpLayerSizeRefusal.sizeCallsLost_owed nm inc.pair t limit.val tx more none L).trans
      ((TcpLayerSizeRefusal.sizeCalls_owed nm inc.pair t limit.val tx0 more0 none L).symm.trans
        (owedUnsent (L ++ es1)).symm)
  have reportsEq : pendingReports (L ++ esB) = pendingReports ((L ++ es1) ++ [ev]) :=
    (TcpLayerSizeRefusal.sizeCallsLost_reports nm inc.pair t limit.val tx more none L).trans
      ((TcpLayerSizeRefusal.sizeCalls_reports nm inc.pair t limit.val tx0 more0 none L).symm.trans
        (reportsUnsent (L ++ es1)).symm)
  have queueB : HostQueueInv mem laws S2 (L ++ esB) :=
    TcpLayerSizeRefusal.HostQueueInv.of_log P.queue owedEq reportsEq deferredMem
  -- the rows
  have rowChecks : ChangedRows mem laws config key cookieKey deviceMtu S2 cs2 (L ++ esB) at_ rowF inc2 :=
    TcpLayerSizeRefusal.changedRows_of_log P.rows hostSame slotF csF ownsF
  have coreB : SentCorePreserved row rowF := by
    have c := P.core
    cases c
    constructor <;> assumption
  have pairsB := changedPairs_of_fourTuple stepB hRows coreB four
  have namedB : nm ∈ names (toHostLog (L ++ esB)) := matchF.in_names
  have recordedF : inc2 ∈ cs2 nm := by rw [← nmF, csF]; simp
  have retainedB : rowF.state ≠ .Closed → rowF.reopen.from_tw = true →
      rowF.reopen.from_tw = row.reopen.from_tw := by
    intro liveF fromTw
    have active : ActiveRowInc deviceMtu mem laws S2 cs2 (L ++ esB) at_ rowF inc2 :=
      ⟨slotF, liveF, by rw [csF]; simp, by rw [nmF]; exact matchF⟩
    exact coreB.fresh_back (Or.inr (rowChecks.reopen_saved_sync active fromTw).1)
  have missingB : rowF.state ≠ .Closed → (sndState inc2.agreed inc2.proto).iss = none →
      rowF.reopen = row.reopen := by
    intro liveF missing
    obtain ⟨_, _, _, trace⟩ := (hR_B.1 nm namedB).2.2.2.2.2.2.2.2 inc2 recordedF
    have absent : TcpProtoSpec.SendStream.NoIss inc2.agreed inc2.proto :=
      TcpProtoSpec.SendStream.noIss_inv _ trace.events_ok missing
    have phaseNot : phase inc2.agreed inc2.proto ≠ .synchronized := by
      intro sync
      unfold phase established at sync
      simp only [absent.synAcked, absent.fin, absent.syns, Option.isSome_none,
        Bool.and_false, Bool.or_false, List.isEmpty_nil] at sync
      split at sync <;> simp_all
      split at sync <;> contradiction
    have fourF : HasFourTuple rowF.state := coreB.hasFourTuple_iff.mpr four
    have fresh : rowF.state = .SynSent ∨ rowF.state = .SynReceived := by
      rw [matchF.phase_eq] at phaseNot
      cases st : rowF.state <;> simp [TcpLayerTopInv.rowPhase, st, HasFourTuple] at phaseNot fourF ⊢
    have flagEq : rowF.reopen.from_tw = row.reopen.from_tw := coreB.fresh_back fresh
    have floorEq : rowF.reopen.prev_max = row.reopen.prev_max := coreB.reopen_prev_max_eq
    cases a : rowF.reopen
    cases b : row.reopen
    rw [a, b] at flagEq floorEq
    cases flagEq
    cases floorEq
    rfl
  have ordinaryB : ∀ n x u, HostEv.conn n x ∈ toHostLog esB →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    rw [TcpLayerSizeRefusal.sizeCallsLost_hostLog] at member
    obtain ⟨tag, tagged, same⟩ := List.mem_map.mp member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj same
    simp [TcpLayerSizeRefusal.sizeReductionTags] at tagged
    rcases tagged with rfl | rfl | rfl <;> intro hc <;> cases hc
  have nextProto : inc2.proto = inc.proto ++ [.pathMtuReduced t limit.val, .sent tx] := by
    rw [P.proto, out1.proto]
    simp
  have rowsB : RowsInv mem laws config key cookieKey deviceMtu S2 cs2 (L ++ esB) :=
    TcpLayerTopFrameHostRows.rowsInv_after_handoff
      (way := TcpLayerTopFrameHost.oneWay_of_proto_append stepB hR hR_B nextProto)
      stepB hR hRows hR_B clockB rowChecks pairsB
      live retainedB missingB ordinaryB
      (grows := (·.append (none_ := by simp [esB, TcpLayerSizeRefusal.sizeCallsLost, TcpLayerSizeRefusal.sizeCongestionTail])))
  have notBeforeB : NotBeforeInv deviceMtu mem laws S2 cs2 (L ++ esB) :=
    notBefore_after stepB hRows hNB
      (TcpLayerSizeRefusal.changedNotBefore_of_log P.notBefore hostSame slotF)
  have dueB : DueInv deviceMtu mem laws S2 cs2 (L ++ esB) :=
    due_after stepB hRows hDue
      (TcpLayerSizeRefusal.changedDue_of_log P.due hostSame deferredMem slotF)
  -- the calls kept
  have allowedB : r.Allowed (L ++ esB) :=
    ⟨⟨cs2, hR_B, rowsB.timers_kept⟩, by rw [TcpLayerSizeRefusal.sizeCallsLost_owed]; exact rel'.kept.allowed.2.1,
      by rw [TcpLayerSizeRefusal.sizeCallsLost_reports]; exact rel'.kept.allowed.2.2.1, hndB,
      unmatchedIcmpOk_append rel'.kept.allowed.2.2.2.2.1
        (TcpLayerSizeRefusal.sizeCallsLost_not_unmatched nm inc.pair t limit.val tx more none),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      TcpLayerSizeRefusal.lastRulesOk_append_sizeCallsLost nm inc.pair t limit.val tx more none
        rel'.kept.allowed.2.2.2.2.2.2 loweredAll⟩
  have keptB : Kept r tcpReading (L ++ esB)
      (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) := by
    refine TcpLayerTopDataKept.kept_step rel'.kept allowedB ?_ ?_ ?_ ?_
    · change esB.flatMap CallsEv.below = _
      rw [TcpLayerSizeRefusal.sizeCallsLost_below]
      simp [tookBelow, tcpReading, tcpRefusalOf, IpRefusal.below]
    · change esB.flatMap CallsEv.above = _
      rw [TcpLayerSizeRefusal.sizeCallsLost_above]
      simp [tookAbove]
    · change List.Forall₂ _ _ (esB.flatMap CallsEv.up)
      rw [TcpLayerSizeRefusal.sizeCallsLost_up]
      simp [ups, Machines.Calls.Ev.asUp]
    · have same : esB.flatMap CallsEv.down = [ev].flatMap CallsEv.down := by
        rw [TcpLayerSizeRefusal.sizeCallsLost_down]; rfl
      change List.Forall₂ _ _ (esB.flatMap CallsEv.down)
      rw [same]
      exact downOk
  -- the lifecycle of the host log
  have hostLogAll : toHostLog (L ++ esB) = toHostLog L ++
      (TcpLayerSizeRefusal.sizeReductionTags inc.pair t limit.val true tx more none).map
        (HostEv.conn nm) := by
    rw [toHostLog_append L esB, hostLogB]
  have lifecycle :=
    TcpLayerSizeRefusal.size_reduction_keeps_lifecycle nm t limit.val (by omega) inc.pair true tx more none
  have hPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu S2 (L ++ esB)
      (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) :=
    ⟨keptB, clockB, queueB, ⟨cs2, hR_B, ⟨rowsB, P.records⟩, notBeforeB, dueB⟩,
      by rw [hostLogAll]; exact rel'.only_logged.append lifecycle.1,
      by rw [hostLogAll]; exact rel'.opened.append lifecycle.2⟩
  -- the step's time
  have hclk_form : r.clock L now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : r.At (r.clock L now) esB := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ evTimes
  have ownsB : ActiveRowOwns deviceMtu mem laws S2 (L ++ esB) nm inc2 :=
    ⟨at_, rowF, slotF, P.live', nmF, matchF⟩
  have hOnTime : OnTime r L esB (r.clock L now) (r.clock L now) := by
    rw [hclk_form]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step_path hci hR hRows clockB queueB hR_B
      rowsB (le_refl t) (le_refl t) (active_before stepB live) stepB.cs_nm stepB.cs'_nm
      stepB.cs'_other (fun n named => (names_after stepB n).mp named) rfl ?_
      (Or.inl ⟨⟨[.pathMtuReduced t limit.val, .sent tx], nextProto,
        (fun e he rx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> intro hc <;> cases hc),
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · rfl
          · exact htx)⟩, ownsB⟩)
      (TcpLayerSizeRefusal.sizeCallsLost_not_unmatched nm inc.pair t limit.val tx more none)
      (fun old => TcpLayerSizeRefusal.lastRulesOk_append_sizeCallsLost nm inc.pair t limit.val tx
        more none old loweredAll)
    intro j r0 cur hact
    rcases active_after stepB hRows j r0 cur hact with ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨[.pathMtuReduced t limit.val, .sent tx], nextProto,
        fun e he rx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> intro hc <;> cases hc⟩,
        recordId_eq stepB⟩
    · exact Or.inr ⟨hne_j, other_id_ne j r0 hne_j, hprev⟩
  refine ⟨esB, hPlus, hAt, hOnTime, .lost, fun e here => ?_, .of_slot stepB hR hR_B rowsB fun old => P.skips ?_,
    fun _ => .of_noSyn, fun _ _ => .of_noSyn⟩
  · obtain rfl | here := List.mem_cons.mp here
    · refine ⟨P.fits.trans ?_, P.plain⟩
      rw [out1.proto, pathLimit, List.foldl_append]
      exact Nat.min_le_right _ _
    · cases here
  · rw [hnext, TcpLayerSizeRefusal.sizeNext_log, TcpLayerTopDataRfc.entries_append]
    exact old.append_quiet

end TcpLayerTopAssemblyDischarges
