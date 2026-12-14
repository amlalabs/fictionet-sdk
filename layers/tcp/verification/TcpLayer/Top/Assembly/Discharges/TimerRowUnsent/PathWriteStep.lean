import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PathWritten
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Record
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Match
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.RowRecords
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.NotBefore
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Write
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Retry
import TcpLayer.Lemmas.Row.Path.SizeRefusal.CutFacts
import TcpLayer.Lemmas.Row.Path.SizeRefusal.PathCong
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.Observers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.ClockFrame

/-! # The path write of a size refusal, the segment still chosen (piece A)

IP refused the chosen segment as too large, naming a limit `L` (RFC 9293
section 3.7.1: MMS_S) that keeps the send MSS but lowers the path limit of
the connection's log (RFC 1191 section 6.4, RFC 8201 section 5.4). Native
`too_large_chosen` first runs `limit_segment`, which writes the path MSS alone
(`limit_segment_kept`: `setPath pm row`), and only then `unsent_chosen`.

`path_write_step` is that first part: from the host after the prepare, the
row in slot `at_` gets its path MSS written and the log gains IP's refusal,
the reduction and, where a congestion state is in force, the congestion
record (`pathWrittenCalls`); the segment stays chosen and the layer events
are those before it. The host after it keeps `TcpTopInvPlus` and the step is
a slot step (`PathWritten`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrameHost (SlotStep)
open TcpLayerTopRowsInvPlus (RowRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerTopRowPath (RowPathCong cfgPath rowIpVersion rowOptions)
open TcpLayerTopHandshakeIcmpSpecs (PathMtuWindow)
open TcpLayerTopHandshakeHostLog
open TcpLayerTopRecoverable
open TcpLayerScoreboard (ok_inj)
open TcpLayerSentFrame (setPath)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAssemblyDischarges

section calls

variable (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat)
  (current : Option CongestionVars)

theorem pathWrittenCalls_owed (log : List (CallsEv Msg)) :
    owedState (log ++ pathWrittenCalls nm pair t L current) = owedState log := by
  unfold owedState
  rw [owedFrom_append]
  cases current <;> cases owedFrom OwedState.empty log <;> rfl

theorem pathWrittenCalls_reports (log : List (CallsEv Msg)) :
    pendingReports (log ++ pathWrittenCalls nm pair t L current) = pendingReports log := by
  unfold pendingReports
  rw [pendingReportsFrom_append]
  cases current <;> cases pendingReportsFrom [] log <;> rfl

theorem pathWrittenCalls_not_unmatched :
    ∀ x ∈ pathWrittenCalls nm pair t L current, ∀ t' e, x ≠ .unmatchedIcmp t' e := by
  intro x member t' e same
  subst same
  obtain ⟨_, _, impossible⟩ := List.mem_map.mp member
  cases impossible

theorem pathWritten_keeps_lifecycle :
    let log := (TcpLayerSizeRefusal.sizeReductionHostTags pair t L current).map (HostEv.conn nm)
    NoWireClose log ∧ NoActiveOpen log := by
  intro log
  constructor
  · apply NoWireClose.taggedList
    intro tag member t' impossible
    cases current <;>
      simp [TcpLayerSizeRefusal.sizeReductionHostTags, TcpLayerSizeRefusal.sizeCongestionTail]
        at member
    all_goals first
      | (rcases member with rfl | rfl <;> cases impossible)
      | (rcases member with rfl | rfl | rfl <;> cases impossible)
  · apply NoActiveOpen.taggedList
    intro tag member t' address bound peer impossible
    cases current <;>
      simp [TcpLayerSizeRefusal.sizeReductionHostTags, TcpLayerSizeRefusal.sizeCongestionTail]
        at member
    all_goals first
      | (rcases member with rfl | rfl <;> cases impossible)
      | (rcases member with rfl | rfl | rfl <;> cases impossible)

theorem pathWritten_no_rtt_cleared :
    NoRttClearLog ((TcpLayerSizeRefusal.sizeReductionHostTags pair t L current).map
      (HostEv.conn nm)) := by
  apply NoRttClearLog.taggedList
  intro tag member t' impossible
  cases current <;>
    simp [TcpLayerSizeRefusal.sizeReductionHostTags, TcpLayerSizeRefusal.sizeCongestionTail]
      at member
  all_goals first
    | (rcases member with rfl | rfl <;> cases impossible)
    | (rcases member with rfl | rfl | rfl <;> cases impossible)

end calls

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The path write of a size refusal on the chosen row whose limit keeps the
send MSS but lowers the path limit: the row's path MSS written (`setPath pm`),
the log gaining IP's refusal, the reduction and the congestion record, the
segment still chosen, keeps `TcpTopInvPlus` (`PathWritten`). -/
theorem path_write_step
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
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
    (cs : Nat → List (Inc Msg))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRowsP : RowsInvPlus mem laws config key cookieKey deviceMtu s' cs (l ++ es))
    (hNB : NotBeforeInv deviceMtu mem laws s' cs (l ++ es)) (hDue : DueInv deviceMtu mem laws s' cs (l ++ es))
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (pm : U64)
    (pmVal : pm.val = min row.send_cold.path_mss.val (limit.val - 20))
    (atLeast : 48 ≤ limit.val - 20)
    (sendFits : row.agreed.send_mss.val + rowOptions row ≤ limit.val - 20)
    (lowers : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      fixedHeaderLen + minSendMss ≤ limit.val ∧
        limit.val < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) :
    ∃ current : Option CongestionVars,
      PathWritten mem laws config key cookieKey deviceMtu s'
        { s' with rows := back (some (setPath pm row)) } cs
        (Function.update cs (slotRecordId at_ row)
          (init ++ [TcpLayerSizeRefusal.sizeNext inc s'.clock.val limit.val current]))
        (l ++ es) (pathWrittenCalls (slotRecordId at_ row) inc.pair s'.clock.val limit.val current)
        h s'.clock.val at_ row (setPath pm row) init inc
        (TcpLayerSizeRefusal.sizeNext inc s'.clock.val limit.val current) ∧
      (established inc.agreed inc.proto = true ↔ current.isSome = true) ∧
      (∀ record, current = some record →
        record.cwnd = row.congestion.cwnd.val ∧
        record.ssthresh = row.congestion.ssthresh.val ∧
        record.smss = row.congestion.mss.val) := by
  have hRows := hRowsP.1
  have rel' := H'.toRel
  have hci := rel'.clock_inv
  obtain ⟨row0, hslot0, ready0, _, _, _, _, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ H.toRel prep selected rel'
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨cnt, hcnt, hat_lt, hr_at⟩ := hslot
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  have four : HasFourTuple row.state := ready0.live
  have live : row.state ≠ .Closed := by
    intro closed; rw [closed] at four; exact four
  set nm := slotRecordId at_ row with hnm
  set t := s'.clock.val with ht
  set L := l ++ es with hL
  set row1 := setPath pm row with hrow1
  set sA : Tcp M Bf Rn Rw Ow := { s' with rows := back (some row1) } with hsA
  have wf := hRows.slot_wf at_ row hslot
  have hf := wf.connected four
  have last0 : (cs nm).getLast? = some inc := by rw [hcs_nm]; simp
  obtain ⟨inc0, last0', hrm0, _⟩ := hf.matched
  obtain rfl : inc = inc0 := Option.some.inj (last0.symm.trans last0')
  have pathCong : RowPathCong deviceMtu row inc := hRowsP.path hslot last0
  have named : nm ∈ names (toHostLog L) := hrm0.in_names
  have recorded : inc ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨_, _, _, trace⟩ := (hR.1 nm named).2.2.2.2.2.2.2.2 inc recorded
  have active0 : ActiveRowInc deviceMtu mem laws s' cs L at_ row inc := ⟨hslot, live, last0, hrm0⟩
  -- the native write: the path MSS alone
  have cong0 : row.congestion.mss = row.agreed.send_mss := pathCong.cong_eq four
  have congFits : row.congestion.mss.val + rowOptions row ≤ limit.val - 20 := by
    rw [cong0]; exact sendFits
  have write : TcpLayerSizeRefusal.SegmentLimitWrite row row1 limit.val
      (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
    apply TcpLayerSizeRefusal.SegmentLimitWrite.of_setPath pmVal
    · revert sendFits
      unfold rowOptions
      cases row.agreed.stamps <;> intro fits <;> dsimp only at fits ⊢ <;> omega
    · revert congFits
      unfold rowOptions
      cases row.agreed.stamps <;> intro fits <;> dsimp only at fits ⊢ <;> omega
  have unaMax : row.send.una.val ≤ row.send.max.val :=
    Nat.le_trans hf.una_le_next hf.next_le_max
  obtain ⟨pathMss, sendMss, congestionMss, congestionWindow, owes, mssEq, cutWindow, cutMssLe,
    cutCwndLe, cutPos, cutFloor, cutOneSegment, rowShape⟩ :=
    write.cut_facts atLeast hf.max_lt_limit unaMax
  have window : PathMtuWindow row congestionMss congestionWindow := by
    obtain ⟨_, _, cmss, _, _, _, _, _, _, _, _, _, nativeWindow, shape⟩ := id write
    have sameMss : cmss = congestionMss := by
      have a : row1.congestion.mss = cmss := by rw [shape]
      have b : row1.congestion.mss = congestionMss := by rw [rowShape]
      exact a.symm.trans b
    have sameWindow : row1.congestion.cwnd = congestionWindow := by rw [rowShape]
    rw [← sameMss, ← sameWindow]
    exact nativeWindow
  have sendRead : row1.agreed.send_mss = sendMss := by rw [rowShape]
  have exactMss : sendMss.val ≤ row.agreed.send_mss.val := by
    rw [← sendRead]
  have congRead : row1.congestion.mss = congestionMss := by rw [rowShape]
  have fitsLe : row.agreed.send_mss.val ≤ row.congestion.mss.val →
      sendMss.val ≤ congestionMss.val := by
    intro _
    rw [← sendRead, ← congRead]
    exact Nat.le_of_eq (congrArg UScalar.val cong0.symm)
  -- the record facts the reduction reads
  obtain ⟨routesRet, routesUser⟩ := TcpLayerTopRouteFree.routeFree_of_kept rel'.kept.below
    rel'.kept.above hR named inc recorded
  have twLive : TcpLayerTopInv.DeferredTwLive s'.clock row :=
    (TcpLayerTopTimersRowTwLive.prepare_row_tw_live H.toRel prep selected).2 row hslot
  have timeWaitLive : timeWait inc.agreed inc.proto = true →
      t < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    intro inTimeWait
    have timeWaitRow : row.state = .TimeWait := by
      have read := (hrm0.state_sync four).1
      rw [inTimeWait] at read
      cases state : row.state <;> simp [state] at read
      rfl
    exact twLive.lt_anchor timeWaitRow (hNB.time_wait_exact at_ row inc active0 timeWaitRow)
  have logTime : ∀ e ∈ toHostLog L, ∀ ta, e.time = some ta → ta ≤ t := hci.host_time_le
  obtain ⟨current, hRApre, nextPending, observedNow, establishedTail, nativeRecord, nextRoom⟩ :=
    TcpLayerSizeRefusal.size_record_step_of config.receive_bytes key hR named hcs_nm hrm0
      pathCong four ⟨routesRet, routesUser⟩ hRows.handOffs_complete t logTime timeWaitLive
      limit.val write (lowers config.receive_bytes key)
  set next := TcpLayerSizeRefusal.sizeNext inc t limit.val current with hnext
  set cs2 := Function.update cs nm (init ++ [next]) with hcs2
  set esA := pathWrittenCalls nm inc.pair t limit.val current with hesA
  have hostLogA : toHostLog (L ++ esA) = toHostLog L ++
      (TcpLayerSizeRefusal.sizeReductionHostTags inc.pair t limit.val current).map
        (HostEv.conn nm) := by
    rw [toHostLog_append, hesA, pathWrittenCalls_hostLog]
  have hRA : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (L ++ esA)) cs2 (tcpCookieTags cookieKey) := by
    rw [hostLogA]; exact hRApre
  -- the slot step
  have hrA_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sA.rows at_ =
      ok (some row1) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ = _
    rw [backRow]; simp
  have hslotA : SlotSome mem sA at_ row1 := ⟨cnt, (backCount row1).trans hcnt, hat_lt, hrA_at⟩
  have step : SlotStep deviceMtu mem laws s' sA cs cs2 L esA t at_ row row1 init inc next :=
    { slot := hslot
      at_row := hrA_at
      count := backCount row1
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) j = _
        rw [backRow]; simp [hj]
      generation_eq := rfl
      cs_nm := hcs_nm
      cs'_nm := Function.update_self _ _ _
      cs'_other := fun n hn => Function.update_of_ne hn _ _
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm0
      quiet := by
        intro h0 member
        rw [hesA, pathWrittenCalls_hostLog] at member
        obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
        rcases TcpLayerSizeRefusal.sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
      clk_le := le_refl _
      reports_owed := id }
  -- the row's match after the write
  have rowBounds := TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot four
  have sentOf : established inc.agreed inc.proto = true → row.send.iss.val < row.send.max.val := by
    intro est
    by_contra unsent
    have issMax : row.send.max.val = row.send.iss.val := by
      have := hf.iss_le_una
      omega
    have nil := (hrm0.unsent_syn_no_syns four issMax).1
    have none := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc.agreed) _ nil
    have absent : TcpProtoSpec.SendStream.NoIss inc.agreed inc.proto :=
      TcpProtoSpec.SendStream.noIss_inv _ trace.events_ok none
    unfold established at est
    rw [absent.synAcked] at est
    simp at est
  have notSynRecv : established inc.agreed inc.proto = true → row.state ≠ .SynReceived := by
    intro est synRecv
    have unacked := (hRows.syn_una_iss_sync at_ row hslot four).1 (Or.inr synRecv)
    have acked := (hrm0.snd_sync four (sentOf est)).2.2.2.1
    unfold established at est
    rw [acked, unacked] at est
    simp at est
  have nativeRecord' : ∀ record, current = some record →
      record.cwnd = congestionWindow.val ∧ record.ssthresh = row.congestion.ssthresh.val ∧
        record.smss = congestionMss.val := by
    intro record sel
    obtain ⟨a, b, c⟩ := nativeRecord record sel
    rw [rowShape] at a b c
    exact ⟨a, b, c⟩
  have postMatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (L ++ esA) nm row1 next :=
    TcpLayerSizeRefusal.size_row_matches step four rowBounds rowShape exactMss cutMssLe fitsLe
      (Nat.le_of_eq (congrArg UScalar.val (mssEq cong0.symm).symm)) window notSynRecv sentOf
      nextPending nextRoom observedNow establishedTail nativeRecord'
  have rowChecks := TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_row_checks step hRows rowShape
    four live (TcpLayerSizeRefusal.sizeNext_syns inc t limit.val current) hf.congestion_wf wf.flight
    postMatch
  have changedPairs := TcpLayerTopFrameHost.changedPairs_of_same step hRows
    (by rw [rowShape]) (by rw [rowShape])
  -- the clock
  have evTimes : ∀ e ∈ esA, e.time = some t := pathWrittenCalls_time nm inc.pair t limit.val current
  have hndA : NonDecreasing (L ++ esA) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) evTimes
  have hlatA : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest
      (L ++ esA) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm evTimes
  have clockA : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu sA (L ++ esA) := by
    refine hci.frame [.log, .rows] ?_ ?_
    · clock_same
      all_goals exact backCount row1
    · clock_rest
      case non_decreasing => exact hndA
      case clock_eq => exact hlatA.symm
      case host_time_le =>
        intro e he ta hta
        rw [hostLogA, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp he
          rcases TcpLayerSizeRefusal.sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩ <;>
            simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta <;>
            exact Nat.le_of_eq hta.symm
      case row_now_le =>
        intro j r0 hs0
        rcases TcpLayerTopFrameHost.slot_after step j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]; exact hci.row_now_le at_ row hslot
        · exact hci.row_now_le j r0 hs_old
      case row_ecn_hold_clock =>
        intro j r0 hs0
        rcases TcpLayerTopFrameHost.slot_after step j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]; exact hci.row_ecn_hold_clock at_ row hslot
        · exact hci.row_ecn_hold_clock j r0 hs_old
      case row_fresh_isn =>
        intro j r0 hs0
        rcases TcpLayerTopFrameHost.slot_after step j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]; exact hci.row_fresh_isn at_ row hslot
        · exact hci.row_fresh_isn j r0 hs_old
  -- the rows
  have ordinary : ∀ n x u, HostEv.conn n x ∈ toHostLog esA →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    rw [hesA, pathWrittenCalls_hostLog] at member
    obtain ⟨tag, tagged, same⟩ := List.mem_map.mp member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj same
    rcases TcpLayerSizeRefusal.sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩ <;>
      intro h <;> cases h
  have rowsA : RowsInv mem laws config key cookieKey deviceMtu sA cs2 (L ++ esA) :=
    TcpLayerTopFrameHostRows.rowsInv_after step hR hRows hRA clockA rowChecks changedPairs
      live (fun _ => by rw [rowShape]) ordinary
  -- the records
  have records0 := (hRowsP.2 at_ row hslot).last inc last0
  have pathAfter : RowPathCong deviceMtu row1 (TcpLayerSizeRefusal.sizeNext inc t limit.val none) := by
    refine pathCong.of_cut (limit.val - 20)
      (by have capLt : limit.val < 2 ^ 32 := limit.hBounds; omega)
      (TcpLayerTopRowPath.RowPathCong.same_state rfl) rfl rfl pmVal ?_ ?_ ?_ ?_
    · show row.congestion.mss.val = min row.congestion.mss.val (limit.val - 20 - rowOptions row)
      exact (Nat.min_eq_left (by omega)).symm
    · show row.agreed.send_mss.val = min row.agreed.send_mss.val (limit.val - 20 - rowOptions row)
      exact (Nat.min_eq_left (by omega)).symm
    · intro _
      show 27 < pm.val
      have floor := pathCong.path_floor four
      rw [pmVal]
      simp only [Nat.min_def]
      split <;> omega
    · intro rb key'
      have below := (lowers rb key').2
      rw [TcpLayerSizeRefusal.sizeNext_proto,
        show inc.proto ++ [Event.pathMtuReduced t limit.val] =
          proj (entries inc.log ++ [.wire (.pathMtuReduced t limit.val)]) from
          (TcpLayerSizeRefusal.proj_snoc_size _ t limit.val).symm,
        TcpLayerSizeRefusal.cfgPath_after_reduced rb key' _ _ t limit.val below]
      unfold fixedHeaderLen
      rw [Nat.min_eq_right (by omega)]
      omega
  have hpre : row.send.max = row.send.iss → row.send.una = row.send.iss := by
    intro same
    have v := congrArg UScalar.val same
    have := hf.iss_le_una
    exact UScalar.eq_of_val_eq (by omega)
  have synced : current.isSome = true → row.state ≠ .SynSent ∧ row.state ≠ .SynReceived := by
    intro present
    have est := establishedTail.mpr present
    exact ⟨TcpLayerTopTimersTickRecordInputs.not_synSent_of_established hrm0 est, notSynRecv est⟩
  have newRecords : RowRecords deviceMtu (runsLaw laws) row1 next :=
    TcpLayerSizeRefusal.size_row_records records0 rowShape mssEq pathAfter cutWindow cutMssLe
      cutCwndLe cutPos cutFloor cutOneSegment hpre synced
  have orphanStep := TcpLayerSizeRefusal.size_orphan_step (t := t) (cap := limit.val)
    (current := current) hrm0 (w := row1) rfl rfl rfl rfl
  have retryStep : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row1 (init ++ [next]) := fun old =>
    TcpLayerSizeRefusal.RowRetry.after_size_kept old rfl rfl rfl rfl rfl id rfl
      (TcpLayerSizeRefusal.sizeNext_entries_snoc inc t limit.val current)
      (fun e member => by
        cases current <;> simp [TcpLayerSizeRefusal.sizeCongestionTail] at member
        subst member; rfl)
  have recordsA : RecordsInv deviceMtu laws sA cs2 :=
    TcpLayerTopRowsInvPlus.recordsInv_after step hRowsP.2 newRecords orphanStep retryStep
  -- the deadlines
  have notBeforeA : NotBeforeInv deviceMtu mem laws sA cs2 (L ++ esA) :=
    TcpLayerTopFrameHostDue.notBefore_after step hRows hNB (by
      by_cases timeWaitRow : row.state = .TimeWait
      · exact TcpLayerSizeRefusal.size_not_before_checks_tw step hNB active0 timeWaitRow
          (TcpLayerSizeRefusal.sizeNext_proto inc t limit.val current) rowShape
      · exact TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_not_before_checks step hNB
          active0 timeWaitRow rowShape)
  have dueA : DueInv deviceMtu mem laws sA cs2 (L ++ esA) :=
    TcpLayerTopFrameHostDue.due_after step hRows hDue
      (TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_due_checks step hDue active0 hslot
        rowShape id (TcpLayerSizeRefusal.sizeNext_replies inc t limit.val current)
        (TcpLayerSizeRefusal.sizeNext_snd inc t limit.val current)
        (TcpLayerTopHandshakeArriveIcmpEnd.no_new_ack_after_path_reduction
          (TcpLayerSizeRefusal.sizeNext_proto inc t limit.val current) rfl))
  -- the host queue
  have queueA : HostQueueInv mem laws sA (L ++ esA) :=
    TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_queue rel'.host_queue step hslot hslotA
      (fun _ _ => Iff.rfl) rowShape rfl rfl rfl rfl rfl rfl id
      (pathWrittenCalls_owed nm inc.pair t limit.val current L)
      (pathWrittenCalls_reports nm inc.pair t limit.val current L)
  -- the calls kept: the host events take nothing from below and give nothing down
  have allowedA : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
      (L ++ esA) :=
    ⟨⟨cs2, hRA⟩, by rw [pathWrittenCalls_owed]; exact rel'.kept.allowed.2.1,
      by rw [pathWrittenCalls_reports]; exact rel'.kept.allowed.2.2.1, hndA,
      unmatchedIcmpOk_append rel'.kept.allowed.2.2.2.2.1
        (pathWrittenCalls_not_unmatched nm inc.pair t limit.val current),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathLimitOk_append rel'.kept.allowed.2.2.2.2.2.2
        (pathWrittenCalls_quiet nm inc.pair t limit.val current)⟩
  have keptA : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
      tcpReading (L ++ esA) h := by
    have k := TcpLayerTopDataKept.kept_step (hs := []) rel'.kept allowedA ?_ ?_ ?_ ?_
    · rwa [List.append_nil] at k
    · change esA.flatMap CallsEv.below = _
      rw [hesA, pathWrittenCalls_below]; rfl
    · change esA.flatMap CallsEv.above = _
      rw [hesA, pathWrittenCalls_above]; rfl
    · change List.Forall₂ _ _ (esA.flatMap CallsEv.up)
      rw [hesA, pathWrittenCalls_up]; exact List.Forall₂.nil
    · change List.Forall₂ _ _ (esA.flatMap CallsEv.down)
      rw [hesA, pathWrittenCalls_down]; exact List.Forall₂.nil
  have lifecycle := pathWritten_keeps_lifecycle nm inc.pair t limit.val current
  have rtt := pathWritten_no_rtt_cleared nm inc.pair t limit.val current
  have hPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu sA (L ++ esA) h :=
    ⟨keptA, clockA, queueA, ⟨cs2, hRA, ⟨rowsA, recordsA⟩, notBeforeA, dueA⟩,
      by rw [hostLogA]; exact rel'.no_wire_close.append lifecycle.1,
      by rw [hostLogA]; exact rel'.no_rtt_cleared.append rtt,
      by rw [hostLogA]; exact rel'.open_first.append lifecycle.2⟩
  have pathNext : RowPathCong deviceMtu row1 next := (newRecords.2.2.1)
  refine ⟨current, ⟨hPlus, hRA, ⟨rowsA, recordsA⟩, notBeforeA, dueA, step, postMatch, pathNext⟩,
    establishedTail, ?_⟩
  intro record sel
  obtain ⟨a, b, c⟩ := nativeRecord record sel
  exact ⟨a, b, c⟩

end TcpLayerTopAssemblyDischarges
