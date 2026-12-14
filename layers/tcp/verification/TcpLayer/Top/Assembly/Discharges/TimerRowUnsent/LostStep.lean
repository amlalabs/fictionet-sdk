import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainCore
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Record
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Match
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.RowRecords
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.NotBefore
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Calls
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.MatchLog
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Write
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Retry
import TcpLayer.Lemmas.Row.Path.SizeRefusal.CutFacts
import TcpLayer.Lemmas.Row.Path.SizeRefusal.PathCong
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Timers.Tick.RecordInputs

/-! # A size refusal taken as a lost segment that lowers the path limit

IP refused the chosen segment as too large, naming a limit that keeps the
send MSS but lowers the path limit of the connection's log (RFC 1191 section
6.4, RFC 8201 section 5.4). Native `too_large_chosen` writes the path MSS
alone (`limit_segment_kept`) and takes the refusal as `unsent_chosen` takes
any refusal: the segment counts as lost. The call is
`pathLimited nm pair t limit tx more true`, logged as the segment sent, then
the reduction, then the congestion record when a congestion state is in
force.

The step is the plain step (`plain_unsent_core`, the segment logged as
sent) followed by the reduction on the row it leaves, with the path MSS
written (`size_record_step_of`, `size_row_matches` and the path reduction
checks), read as one slot step from the prepare's host. -/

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
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A size refusal taken as a lost segment whose limit lowers the path limit
keeps `TcpTopInvPlus`, with events at the call. -/
theorem lost_unsent_step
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
    (turn' : Usize)
    (turnBound : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n →
      0 < n.val → turn'.val < n.val)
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
        limit.val < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto)
    (loweredAll : ∀ (cs₀ : Nat → List (Inc Msg)),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs₀ (tcpCookieTags cookieKey) →
      lowersPath (tcpLocalConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (l ++ es))
        (slotRecordId at_ row) inc.pair limit.val = true) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ after : conn.Conn Bf Rn,
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok after ∧
      ∃ es', TcpTopInvPlus mem laws config key cookieKey
          deviceMtu { s' with
            rows := back (some (TcpLayerSentFrame.setPath pm
              (TcpLayerTopTimersBurst.unsentAfterSent
                (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after))),
            turn := turn', prepared := .Nothing }
          (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  intro r
  have hRows := hRowsP.1
  have rel' := H'.toRel
  have hci := rel'.clock_inv
  obtain ⟨row0, hslot0, ready0, _, _, _, heff_eq, _⟩ :=
    prepare_row_origin_spec now hd at_ H.toRel prep selected rel'
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨_, _, _, hr_at⟩ := hslot
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  have four : HasFourTuple row.state := ready0.live
  obtain ⟨after, tx, more, hsent, htx, downOk, P⟩ :=
    plain_unsent_core hd at_ H' (.TooLarge limit) row
      (TcpLayerTopTimersRowEmit.ChosenRow.of_prepare now hd at_ H.toRel prep selected H'.toRel row hslot)
      back backCount backRow turn' turnBound cs hR hRowsP hNB hDue init inc hcs_nm
  refine ⟨after, hsent, ?_⟩
  set nm := slotRecordId at_ row
  set t := s'.clock.val
  set L := l ++ es
  set ev1 : CallsEv Msg := CallsEv.unsentSeg nm inc.pair tx more (tcpRefusalOf (.TooLarge limit))
  set row' := TcpLayerTopTimersBurst.unsentAfterSent
    (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after
  set inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
  set cs1 := TcpLayerTopTimersTickReads.csAppend cs nm init inc [.entry (.sent tx more)]
  set s1 : Tcp M Bf Rn Rw Ow :=
    { s' with rows := back (some row'), turn := turn', prepared := .Nothing }
  set row1 := TcpLayerSentFrame.setPath pm row'
  set S2 : Tcp M Bf Rn Rw Ow :=
    { s' with rows := back (some row1), turn := turn', prepared := .Nothing }
  -- the row the plain step leaves
  have hstep1 := P.step
  have hrm0 := hstep1.match0
  have slot1 : SlotSome mem s1 at_ row' := TcpLayerTopFrameHost.slot_at hstep1
  have nm1 : slotRecordId at_ row' = nm := recordId_eq hstep1
  have hcs1 : cs1 nm = init ++ [inc2] := hstep1.cs'_nm
  have last1 : (cs1 nm).getLast? = some inc2 := by rw [hcs1]; simp
  have last1' : (cs1 (slotRecordId at_ row')).getLast? = some inc2 := by rw [nm1]; exact last1
  have four' : HasFourTuple row'.state := P.core.hasFourTuple_iff.mpr four
  have live' : row'.state ≠ .Closed := P.live'
  have records1 := (P.records at_ row' slot1).last inc2 last1'
  have pathCong1 : RowPathCong deviceMtu row' inc2 := records1.2.2.1
  have wf1 := P.rows.slot_wf at_ row' slot1
  have hf1 := wf1.connected four'
  have hrm1 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (L ++ [ev1]) nm row' inc2 := P.matched
  have hrm1' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (L ++ [ev1]) (slotRecordId at_ row')
      row' inc2 := by rw [nm1]; exact hrm1
  have active1 : ActiveRowInc deviceMtu mem laws s1 cs1 (L ++ [ev1]) at_ row' inc2 :=
    ⟨slot1, live', last1', hrm1'⟩
  have named1 : nm ∈ names (toHostLog (L ++ [ev1])) := hrm1.in_names
  have recorded1 : inc2 ∈ cs1 nm := by rw [hcs1]; simp
  obtain ⟨_, _, _, trace1⟩ := (P.reads.1 nm named1).2.2.2.2.2.2.2.2 inc2 recorded1
  -- the path MSS written on it
  have agreedEq : row'.agreed = row.agreed := P.core.agreed_eq
  have endsEq : row'.ends = row.ends := P.core.ends_eq
  have optsEq : rowOptions row' = rowOptions row := by unfold rowOptions; rw [agreedEq]
  have smssEq : row'.agreed.send_mss = row.agreed.send_mss := by rw [agreedEq]
  have cong1 : row'.congestion.mss = row'.agreed.send_mss := pathCong1.cong_eq four'
  have pmVal' : pm.val = min row'.send_cold.path_mss.val (limit.val - 20) := by
    rw [P.pathMss]; exact pmVal
  have sendFits' : row'.agreed.send_mss.val + rowOptions row' ≤ limit.val - 20 := by
    rw [smssEq, optsEq]; exact sendFits
  have congFits' : row'.congestion.mss.val + rowOptions row' ≤ limit.val - 20 := by
    rw [cong1]; exact sendFits'
  have write : TcpLayerSizeRefusal.SegmentLimitWrite row' row1 limit.val
      (match row'.agreed.stamps with | .Off => 0 | .On => 12) := by
    apply TcpLayerSizeRefusal.SegmentLimitWrite.of_setPath pmVal'
    · revert sendFits'
      unfold rowOptions
      cases row'.agreed.stamps <;> intro fits <;> dsimp only at fits ⊢ <;> omega
    · revert congFits'
      unfold rowOptions
      cases row'.agreed.stamps <;> intro fits <;> dsimp only at fits ⊢ <;> omega
  have unaMax : row'.send.una.val ≤ row'.send.max.val :=
    Nat.le_trans hf1.una_le_next hf1.next_le_max
  obtain ⟨pathMss, sendMss, congestionMss, congestionWindow, owes, mssEq, cutWindow, cutMssLe,
    cutCwndLe, cutPos, cutFloor, cutOneSegment, rowShape⟩ :=
    write.cut_facts atLeast hf1.max_lt_limit unaMax
  have window : PathMtuWindow row' congestionMss congestionWindow := by
    obtain ⟨_, _, cmss, _, _, _, _, _, _, _, _, _, nativeWindow, shape⟩ := id write
    have sameMss : cmss = congestionMss := by
      have a : row1.congestion.mss = cmss := by rw [shape]
      have b : row1.congestion.mss = congestionMss := by rw [rowShape]
      exact a.symm.trans b
    have sameWindow : row1.congestion.cwnd = congestionWindow := by rw [rowShape]
    rw [← sameMss, ← sameWindow]
    exact nativeWindow
  have sendRead : row1.agreed.send_mss = sendMss := by rw [rowShape]
  have exactMss : sendMss.val ≤ row'.agreed.send_mss.val := by
    rw [← sendRead]
  have congRead : row1.congestion.mss = congestionMss := by rw [rowShape]
  have fitsLe : row'.agreed.send_mss.val ≤ row'.congestion.mss.val →
      sendMss.val ≤ congestionMss.val := by
    intro _
    rw [← sendRead, ← congRead]
    exact Nat.le_of_eq (congrArg UScalar.val cong1.symm)
  -- the reduction lowers the path limit of the log the plain step leaves
  have versionEq : rowIpVersion row' = rowIpVersion row := by
    unfold rowIpVersion; rw [endsEq]
  have pathLimitSame : ∀ (rb : Usize) (key : Std.Array U8 32#usize) (v : IpVersion),
      cfgPath deviceMtu rb key v inc2.proto = cfgPath deviceMtu rb key v inc.proto := by
    intro rb key v
    unfold cfgPath
    rw [P.proto]
    exact TcpLayerTopRowPath.pathLimit_append_quiet _ _ _ (fun e member t n => by
      obtain rfl := List.mem_singleton.mp member
      exact ⟨nofun, nofun⟩)
  have lowers1 : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      fixedHeaderLen + minSendMss ≤ limit.val ∧
        limit.val < cfgPath deviceMtu rb key (rowIpVersion row') inc2.proto := by
    intro rb key
    rw [versionEq, pathLimitSame]
    exact lowers rb key
  -- the record facts the reduction reads
  have entries1 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have recorded : inc ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨routesRet, routesUser⟩ := TcpLayerTopRouteFree.routeFree_of_kept rel'.kept.below
    rel'.kept.above hR hrm0.in_names inc recorded
  have routes1 : returnRoutes (entries inc2.log) = [] ∧ userRoute (entries inc2.log) = none := by
    rw [entries1]
    constructor
    · unfold returnRoutes at routesRet ⊢
      rw [List.filterMap_append, routesRet]
      rfl
    · unfold userRoute at routesUser ⊢
      rw [lastCall_append]
      exact routesUser
  have twLive1 : TcpLayerTopInv.DeferredTwLive s'.clock row' := by
    intro tw
    have tw0 : row.state = .TimeWait := by
      rcases P.core.state_step with same | ⟨_, later⟩ | ⟨_, later⟩ | ⟨_, later⟩
      · exact same.symm.trans tw
      · change row'.state = _ at later; rw [tw] at later; cases later
      · change row'.state = _ at later; rw [tw] at later; cases later
      · change row'.state = _ at later; rw [tw] at later; cases later
    have old := ((TcpLayerTopTimersRowTwLive.prepare_row_tw_live H.toRel prep selected).2 row
      hslot) tw0
    have timer : row'.timers.time_wait = row.timers.time_wait := P.core.time_wait_eq
    have marker : row'.tw_at_far = row.tw_at_far := P.core.tw_at_far_eq
    rw [timer, marker]
    exact old
  have timeWaitLive1 : timeWait inc2.agreed inc2.proto = true →
      t < twAnchor inc2.agreed inc2.proto + 2 * mslMs := by
    intro inTimeWait
    have timeWaitRow : row'.state = .TimeWait := by
      have read := (hrm1.state_sync four').1
      rw [inTimeWait] at read
      cases state : row'.state <;> simp [state] at read
      rfl
    exact twLive1.lt_anchor timeWaitRow (P.notBefore.time_wait_exact at_ row' inc2 active1 timeWaitRow)
  have logTime1 : ∀ e ∈ toHostLog (L ++ [ev1]), ∀ ta, e.time = some ta → ta ≤ t :=
    P.clock.host_time_le
  obtain ⟨current, hR2pre, nextPending, observedNow, establishedTail, nativeRecord, nextRoom⟩ :=
    TcpLayerSizeRefusal.size_record_step_of config.receive_bytes key P.reads named1 hcs1 hrm1
      pathCong1 four' routes1 P.rows.handOffs_complete t logTime1 timeWaitLive1 limit.val write
      (lowers1 config.receive_bytes key)
  set next := TcpLayerSizeRefusal.sizeNext inc2 t limit.val current
  set cs2 := Function.update cs1 nm (init ++ [next])
  set esA := TcpLayerSizeRefusal.sizeCalls nm inc.pair t limit.val tx more current
  set esB := TcpLayerSizeRefusal.sizeCallsLost nm inc.pair t limit.val tx more current
  -- NOT PROVED (owner ruling (a), 2026-12-13): `pathLimited … true` now logs IP's
  -- refusal and the reduction before the segment sent, as native `too_large_chosen`
  -- runs `limit_segment` before `unsent_chosen`. This step still composes the plain
  -- lost step first and the reduction after it, whose host log puts `.sent` first, so
  -- the two host logs differ and this equation is false. The step must be recomposed:
  -- the path write and its reduction on the prepared row first, then the plain lost
  -- step on the row it leaves (see the handoff in the merge report).
  have hostSame : toHostLog (L ++ esB) = toHostLog ((L ++ [ev1]) ++ esA) := by
    sorry
  have hR_B : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (L ++ esB)) cs2 (tcpCookieTags cookieKey) := by
    rw [hostSame, toHostLog_append, TcpLayerSizeRefusal.sizeCalls_hostLog]
    exact hR2pre
  -- the reduction as a slot step from the host the plain step leaves
  have hstepA : SlotStep deviceMtu mem laws s1 S2 cs1 cs2 (L ++ [ev1]) esA t at_ row' row1 init inc2 next :=
    { slot := slot1
      at_row := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ = _
        rw [backRow]; simp
      count := (backCount row1).trans (backCount row').symm
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row')) j
        rw [backRow, backRow]; simp [hj]
      generation_eq := rfl
      cs_nm := by rw [nm1]; exact hcs1
      cs'_nm := by rw [nm1]; exact Function.update_self _ _ _
      cs'_other := fun n hn => by rw [nm1] at hn; exact Function.update_of_ne hn _ _
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm1'
      quiet := by
        intro h0 member
        rw [TcpLayerSizeRefusal.sizeCalls_hostLog] at member
        obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
        rw [nm1]
        rcases TcpLayerSizeRefusal.sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
      clk_le := le_refl _
      reports_owed := id }
  -- the whole step as one slot step from the prepare's host
  have hstepB : SlotStep deviceMtu mem laws s' S2 cs cs2 L esB t at_ row row1 init inc next :=
    { slot := hslot
      at_row := hstepA.at_row
      count := backCount row1
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) j = _
        rw [backRow]; simp [hj]
      generation_eq := P.core.generation_eq
      cs_nm := hcs_nm
      cs'_nm := Function.update_self _ _ _
      cs'_other := fun n hn => (Function.update_of_ne hn _ _).trans (hstep1.cs'_other n hn)
      start_eq := hstep1.start_eq
      pair_eq := hstep1.pair_eq
      carried_eq := hstep1.carried_eq
      agreed_eq := hstep1.agreed_eq
      match0 := hrm0
      quiet := by
        intro h0 member
        rw [TcpLayerSizeRefusal.sizeCallsLost_hostLog] at member
        obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
        cases current <;> simp [TcpLayerSizeRefusal.sizeReductionTags] at tagged
        · rcases tagged with rfl | rfl | rfl
          · exact ⟨_, rfl, rfl, rfl⟩
          · exact ⟨_, rfl, rfl, rfl⟩
          · exact ⟨_, rfl, rfl, congrArg some htx⟩
        · rcases tagged with rfl | rfl | rfl | rfl
          · exact ⟨_, rfl, rfl, rfl⟩
          · exact ⟨_, rfl, rfl, rfl⟩
          · exact ⟨_, rfl, rfl, congrArg some htx⟩
          · exact ⟨_, rfl, rfl, rfl⟩
      clk_le := le_refl _
      reports_owed := id }
  have slot2 : SlotSome mem S2 at_ row1 := TcpLayerTopFrameHost.slot_at hstepB
  have nm2 : slotRecordId at_ row1 = nm := recordId_eq hstepB
  have hcs2 : cs2 nm = init ++ [next] := Function.update_self _ _ _
  have last2 : (cs2 nm).getLast? = some next := by rw [hcs2]; simp
  -- the row's match after the reduction
  have rowBounds1 := TcpLayerTopFrame.rowBounds_of_rowsInv P.rows slot1 four'
  have sentOf : established inc2.agreed inc2.proto = true → row'.send.iss.val < row'.send.max.val := by
    intro est
    by_contra unsent
    have issMax : row'.send.max.val = row'.send.iss.val := by
      have := hf1.iss_le_una
      omega
    have nil := (hrm1.unsent_syn_no_syns four' issMax).1
    have none := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc2.agreed) _ nil
    have absent : TcpProtoSpec.SendStream.NoIss inc2.agreed inc2.proto :=
      TcpProtoSpec.SendStream.noIss_inv _ trace1.events_ok none
    unfold established at est
    rw [absent.synAcked] at est
    simp at est
  have notSynRecv : established inc2.agreed inc2.proto = true → row'.state ≠ .SynReceived := by
    intro est synRecv
    have unacked := (P.rows.syn_una_iss_sync at_ row' slot1 four').1 (Or.inr synRecv)
    have acked := (hrm1.snd_sync four' (sentOf est)).2.2.2.1
    unfold established at est
    rw [acked, unacked] at est
    simp at est
  have nativeRecord' : ∀ record, current = some record →
      record.cwnd = congestionWindow.val ∧ record.ssthresh = row'.congestion.ssthresh.val ∧
        record.smss = congestionMss.val := by
    intro record sel
    obtain ⟨a, b, c⟩ := nativeRecord record sel
    rw [rowShape] at a b c
    exact ⟨a, b, c⟩
  have postMatchA := TcpLayerSizeRefusal.size_row_matches hstepA four' rowBounds1 rowShape exactMss
    cutMssLe fitsLe (Nat.le_of_eq (congrArg UScalar.val (mssEq cong1.symm).symm)) window notSynRecv sentOf nextPending nextRoom observedNow establishedTail
    nativeRecord'
  have postMatchB' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (L ++ esB) (slotRecordId at_ row')
      row1 next := TcpLayerSizeRefusal.RowMatchesInc.of_hostLog postMatchA hostSame
  have postMatchB : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (L ++ esB) nm row1 next := by
    rw [← nm1]; exact postMatchB'
  have rowChecksB : ChangedRows mem laws config key cookieKey deviceMtu S2 cs2 (L ++ esB) at_ row1 next :=
    TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_row_checks hstepA P.rows rowShape four' live'
      (TcpLayerSizeRefusal.sizeNext_syns inc2 t limit.val current) hf1.congestion_wf wf1.flight
      postMatchB'
  -- the clock
  have evTimes : ∀ e ∈ esB, e.time = some t :=
    TcpLayerSizeRefusal.sizeCallsLost_time nm inc.pair t limit.val tx more current
  have hndB : NonDecreasing (L ++ esB) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) evTimes
  have hlatB : r.latest (L ++ esB) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm evTimes
  have countSame : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count S2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows := hstepA.count
  have clockB : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu S2 (L ++ esB) := by
    refine P.clock.frame [.log, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case non_decreasing => exact hndB
      case clock_eq => exact hlatB.symm
      case host_time_le =>
        intro e he ta hta
        rw [hostSame, toHostLog_append, List.mem_append] at he
        rcases he with he | he
        · exact P.clock.host_time_le e he ta hta
        · rw [TcpLayerSizeRefusal.sizeCalls_hostLog] at he
          obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp he
          rcases TcpLayerSizeRefusal.sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩ <;>
            simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta <;>
            exact Nat.le_of_eq hta.symm
      case row_now_le =>
        intro j r0 hs0
        rcases slot_after hstepA j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]; exact P.clock.row_now_le at_ row' slot1
        · exact P.clock.row_now_le j r0 hs_old
      case row_ecn_hold_clock =>
        intro j r0 hs0
        rcases slot_after hstepA j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]; exact P.clock.row_ecn_hold_clock at_ row' slot1
        · exact P.clock.row_ecn_hold_clock j r0 hs_old
      case row_fresh_isn =>
        intro j r0 hs0
        rcases slot_after hstepA j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]; exact P.clock.row_fresh_isn at_ row' slot1
        · exact P.clock.row_fresh_isn j r0 hs_old
  -- the rows
  have coreB : SentCorePreserved row row1 := by
    have c := P.core
    cases c
    constructor <;> assumption
  have pairsB := changedPairs_of_fourTuple hstepB hRows coreB four
  have namedB : nm ∈ names (toHostLog (L ++ esB)) := postMatchB.in_names
  have recordedNext : next ∈ cs2 nm := by rw [hcs2]; simp
  have retainedB : row1.state ≠ .Closed → row1.reopen.from_tw = true →
      row1.reopen.from_tw = row.reopen.from_tw := by
    intro live fromTw
    have active : ActiveRowInc deviceMtu mem laws S2 cs2 (L ++ esB) at_ row1 next :=
      ⟨slot2, live, by rw [nm2]; exact last2, by rw [nm2]; exact postMatchB⟩
    exact coreB.fresh_back (Or.inr (rowChecksB.reopen_saved_sync active fromTw).1)
  have missingB : row1.state ≠ .Closed → (sndState next.agreed next.proto).iss = none →
      row1.reopen = row.reopen := by
    intro live missing
    obtain ⟨_, _, _, trace⟩ := (hR_B.1 nm namedB).2.2.2.2.2.2.2.2 next recordedNext
    have absent : TcpProtoSpec.SendStream.NoIss next.agreed next.proto :=
      TcpProtoSpec.SendStream.noIss_inv _ trace.events_ok missing
    have phaseNot : phase next.agreed next.proto ≠ .synchronized := by
      intro sync
      unfold phase established at sync
      simp only [absent.synAcked, absent.fin, absent.syns, Option.isSome_none,
        Bool.and_false, Bool.or_false, List.isEmpty_nil] at sync
      split at sync <;> simp_all
      split at sync <;> contradiction
    have fourB : HasFourTuple row1.state := four'
    have fresh : row1.state = .SynSent ∨ row1.state = .SynReceived := by
      rw [postMatchB.phase_eq] at phaseNot
      cases st : row1.state <;> simp [TcpLayerTopInv.rowPhase, st, HasFourTuple] at phaseNot fourB ⊢
    have flagEq : row1.reopen.from_tw = row.reopen.from_tw := coreB.fresh_back fresh
    have floorEq : row1.reopen.prev_max = row.reopen.prev_max := coreB.reopen_prev_max_eq
    cases a : row1.reopen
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
    cases current <;> simp [TcpLayerSizeRefusal.sizeReductionTags] at tagged
    · rcases tagged with rfl | rfl | rfl <;> intro hc <;> cases hc
    · rcases tagged with rfl | rfl | rfl | rfl <;> intro hc <;> cases hc
  have rowsB : RowsInv mem laws config key cookieKey deviceMtu S2 cs2 (L ++ esB) :=
    TcpLayerTopFrameHostRows.rowsInv_after_handoff hstepB hR hRows hR_B clockB rowChecksB pairsB
      P.live retainedB missingB ordinaryB
  -- the records
  have pathAfter : RowPathCong deviceMtu row1 (TcpLayerSizeRefusal.sizeNext inc2 t limit.val none) := by
    refine pathCong1.of_cut (limit.val - 20)
      (by have capLt : limit.val < 2 ^ 32 := limit.hBounds; omega)
      (TcpLayerTopRowPath.RowPathCong.same_state rfl) rfl rfl pmVal' ?_ ?_ ?_ ?_
    · show row'.congestion.mss.val = min row'.congestion.mss.val (limit.val - 20 - rowOptions row')
      exact (Nat.min_eq_left (by omega)).symm
    · show row'.agreed.send_mss.val = min row'.agreed.send_mss.val (limit.val - 20 - rowOptions row')
      exact (Nat.min_eq_left (by omega)).symm
    · intro _
      show 27 < pm.val
      have floor := pathCong1.path_floor four'
      rw [pmVal']
      simp only [Nat.min_def]
      split <;> omega
    · intro rb key'
      have below := (lowers1 rb key').2
      rw [TcpLayerSizeRefusal.sizeNext_proto,
        show inc2.proto ++ [Event.pathMtuReduced t limit.val] =
          proj (entries inc2.log ++ [.wire (.pathMtuReduced t limit.val)]) from
          (TcpLayerSizeRefusal.proj_snoc_size _ t limit.val).symm,
        TcpLayerSizeRefusal.cfgPath_after_reduced rb key' _ _ t limit.val below]
      unfold fixedHeaderLen
      rw [Nat.min_eq_right (by omega)]
      omega
  have hpre : row'.send.max = row'.send.iss → row'.send.una = row'.send.iss := by
    intro same
    have v := congrArg UScalar.val same
    have := hf1.iss_le_una
    exact UScalar.eq_of_val_eq (by omega)
  have synced : current.isSome = true → row'.state ≠ .SynSent ∧ row'.state ≠ .SynReceived := by
    intro present
    have est := establishedTail.mpr present
    exact ⟨TcpLayerTopTimersTickRecordInputs.not_synSent_of_established hrm1 est, notSynRecv est⟩
  have newRecords : RowRecords deviceMtu (runsLaw laws) row1 next :=
    TcpLayerSizeRefusal.size_row_records records1 rowShape mssEq pathAfter cutWindow cutMssLe
      cutCwndLe cutPos cutFloor cutOneSegment hpre synced
  have orphanStep := TcpLayerSizeRefusal.size_orphan_step (t := t) (cap := limit.val)
    (current := current) hrm1 (w := row1) rfl rfl rfl rfl
  have retryStep : TcpLayerPathRetry.RowRetry (runsLaw laws) row' (init ++ [inc2]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row1 (init ++ [next]) := fun old =>
    TcpLayerSizeRefusal.RowRetry.after_size_kept old rfl rfl rfl rfl rfl id rfl
      (TcpLayerSizeRefusal.sizeNext_entries_snoc inc2 t limit.val current)
      (fun e member => by
        cases current <;> simp [TcpLayerSizeRefusal.sizeCongestionTail] at member
        subst member; rfl)
  have recordsB : RecordsInv deviceMtu laws S2 cs2 :=
    TcpLayerTopRowsInvPlus.recordsInv_after hstepA P.records newRecords orphanStep retryStep
  -- the deadlines
  have notBeforeChecks : ChangedNotBefore deviceMtu mem laws S2 cs2 (L ++ esB) at_ row1 next := by
    by_cases timeWaitRow : row'.state = .TimeWait
    · exact TcpLayerSizeRefusal.size_not_before_checks_tw hstepA P.notBefore active1 timeWaitRow
        (TcpLayerSizeRefusal.sizeNext_proto inc2 t limit.val current) rowShape (L ++ esB)
    · exact TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_not_before_checks hstepA P.notBefore
        active1 timeWaitRow rowShape (L ++ esB)
  have notBeforeB := notBefore_after hstepB hRows hNB notBeforeChecks
  have deferredLog : ∀ time n, CallsEv.deferred time n ∈ L ++ [ev1] →
      CallsEv.deferred time n ∈ L ++ esB := by
    intro time n member
    rw [List.mem_append] at member ⊢
    rcases member with old | new
    · exact Or.inl old
    · simp [ev1] at new
  have dueChecks := TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_due_checks hstepA P.due
    active1 slot1 rowShape id (TcpLayerSizeRefusal.sizeNext_replies inc2 t limit.val current)
    (TcpLayerSizeRefusal.sizeNext_snd inc2 t limit.val current)
    (TcpLayerTopHandshakeArriveIcmpEnd.no_new_ack_after_path_reduction
      (TcpLayerSizeRefusal.sizeNext_proto inc2 t limit.val current) rfl) (L ++ esB) deferredLog
  have dueB := due_after hstepB hRows hDue dueChecks
  -- the host queue
  have owedUnsent : owedState (L ++ [ev1]) = owedState L := by
    unfold owedState
    rw [owedFrom_append]
    cases owedFrom OwedState.empty L <;> rfl
  have reportsUnsent : pendingReports (L ++ [ev1]) = pendingReports L := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] L <;> rfl
  have queueB := TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_queue_to P.queue hstepA slot1 slot2
    (fun _ _ => Iff.rfl) rowShape rfl rfl rfl rfl rfl rfl id
    (by rw [TcpLayerSizeRefusal.sizeCallsLost_owed, owedUnsent])
    (by rw [TcpLayerSizeRefusal.sizeCallsLost_reports, reportsUnsent]) deferredLog
  -- the calls kept
  have allowedB : r.Allowed (L ++ esB) :=
    ⟨⟨cs2, hR_B⟩, by rw [TcpLayerSizeRefusal.sizeCallsLost_owed]; exact rel'.kept.allowed.2.1,
      by rw [TcpLayerSizeRefusal.sizeCallsLost_reports]; exact rel'.kept.allowed.2.2.1, hndB,
      unmatchedIcmpOk_append rel'.kept.allowed.2.2.2.2.1
        (TcpLayerSizeRefusal.sizeCallsLost_not_unmatched nm inc.pair t limit.val tx more current),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      TcpLayerSizeRefusal.pathLimitOk_append_sizeCallsLost nm inc.pair t limit.val tx more current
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
    · have same : esB.flatMap CallsEv.down = [ev1].flatMap CallsEv.down := by
        rw [TcpLayerSizeRefusal.sizeCallsLost_down]; rfl
      change List.Forall₂ _ _ (esB.flatMap CallsEv.down)
      rw [same]
      exact downOk
  -- the lifecycle of the host log
  have hostLogB : toHostLog (L ++ esB) = toHostLog L ++
      (TcpLayerSizeRefusal.sizeReductionTags inc.pair t limit.val true tx more current).map
        (HostEv.conn nm) := by
    rw [toHostLog_append, TcpLayerSizeRefusal.sizeCallsLost_hostLog]
  have lifecycle :=
    TcpLayerSizeRefusal.size_reduction_keeps_lifecycle nm t limit.val inc.pair true tx more current
  have rtt :=
    TcpLayerSizeRefusal.size_reduction_no_rtt_cleared nm t limit.val inc.pair true tx more current
  have hPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu S2 (L ++ esB)
      (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) :=
    ⟨keptB, clockB, queueB, ⟨cs2, hR_B, ⟨rowsB, recordsB⟩, notBeforeB, dueB⟩,
      by rw [hostLogB]; exact rel'.no_wire_close.append lifecycle.1,
      by rw [hostLogB]; exact rel'.no_rtt_cleared.append rtt,
      by rw [hostLogB]; exact rel'.open_first.append lifecycle.2⟩
  -- the step's time
  have hclk_form : r.clock L now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : r.At (r.clock L now) esB := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ evTimes
  have ownsB : ActiveRowOwns deviceMtu mem laws S2 (L ++ esB) nm next :=
    ⟨at_, row1, slot2, live', nm2, postMatchB⟩
  have nextProto : next.proto = inc.proto ++ [.sent tx, .pathMtuReduced t limit.val] := by
    rw [TcpLayerSizeRefusal.sizeNext_proto, P.proto]
    simp
  have hOnTime : OnTime r L esB (r.clock L now) (r.clock L now) := by
    rw [hclk_form]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step_path hci hR hRows clockB queueB hR_B
      rowsB (le_refl t) (le_refl t) (active_before hstepB P.live) hstepB.cs_nm hstepB.cs'_nm
      hstepB.cs'_other (fun n named => (names_after hstepB n).mp named) hstepB.agreed_eq ?_
      (Or.inl ⟨⟨[.sent tx, .pathMtuReduced t limit.val], nextProto,
        (fun e he rx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> intro hc <;> cases hc),
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact htx
          · rfl)⟩, ownsB⟩)
      (TcpLayerSizeRefusal.sizeCallsLost_not_unmatched nm inc.pair t limit.val tx more current)
      (fun old => TcpLayerSizeRefusal.pathLimitOk_append_sizeCallsLost nm inc.pair t limit.val tx
        more current old loweredAll)
    intro j r0 cur hact
    rcases active_after hstepB hRows j r0 cur hact with ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨[.sent tx, .pathMtuReduced t limit.val], nextProto,
        fun e he rx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> intro hc <;> cases hc⟩,
        recordId_eq hstepB⟩
    · exact Or.inr ⟨hne_j, other_id_ne j r0 hne_j, hprev⟩
  exact ⟨esB, hPlus, hAt, hOnTime⟩

end TcpLayerTopAssemblyDischarges
