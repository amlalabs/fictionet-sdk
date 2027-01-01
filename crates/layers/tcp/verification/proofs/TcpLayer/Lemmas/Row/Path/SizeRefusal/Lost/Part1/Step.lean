import RfcFormTcpCalls.LastRules
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Lemmas.Frame.Host.Ordinary
import TcpLayer.Lemmas.RowsInvPlus.Prepare.TimerRowEmit
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Part1.Out
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Part1.Record
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Part1.Cong
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Retry
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.Frames
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Match
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.RowRecords
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.NotBefore
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.PathLimit
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Calls
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Lifecycle
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.Opened
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Reset.SendOfOwedFields
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused

/-! # A lost size refusal, first part: IP's refusal and the reduction

IP refused the chosen segment as too large, naming a limit `L` that keeps
the send MSS (and the SMSS, equal to it) but lowers the path limit of the
connection's log (RFC 1191 section 6.4, RFC 8201 section 5.4). Native
`too_large_chosen` first runs `limit_segment`, which writes the row's path
MSS `min path_mss (L - 20)` alone (`lower_send_mss`, `limit_segment_kept`),
and, since the send MSS stays, then takes the refusal as `unsent_chosen` does.

`lost_part1` is the state between the two: the row's path MSS written, the
row still chosen (`prepared`, `built`, the turn and the clock as `prepare`
left them), and the log with IP's refusal and the reduction alone (one
`pathLimited … false` call, `sizeCalls … none`), before the segment is
logged as sent and before any congestion record. It gives `TcpTopInvPlus`
of that state with the events at the call, the facts `LostPart1Out` names,
and the call's time. The segment the refusal answers (`tx`, `more`) is read
as the layer's request (`down`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowPath
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey}

/-- A size refusal of the chosen row whose limit keeps the send MSS and lowers
the path limit: after IP's refusal and the reduction alone, with the row's
path MSS written and the row still chosen, `TcpTopInvPlus` holds with the
events at the call. -/
theorem lost_part1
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
    (tx : Tx) (more : SendMore)
    (downOk : List.Forall₂ tcpReading.down
      (downs ([.down (.request hd.requested), .unsent (.TooLarge limit)] : List LayerEv))
      ([CallsEv.pathLimited (slotRecordId at_ row) inc.pair s'.clock.val limit.val tx more false].flatMap
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).down)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let nm := slotRecordId at_ row
    let t := s'.clock.val
    let row1 := TcpLayerSentFrame.setPath pm row
    let s1 : Tcp M Bf Rn Rw Ow := { s' with rows := back (some row1) }
    let es1 := sizeCalls nm inc.pair t limit.val tx more none
    let next := sizeNext inc t limit.val none
    let cs1 := Function.update cs nm (init ++ [next])
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s1 (l ++ es ++ es1)
        (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) ∧
      LostPart1Out mem laws config key cookieKey deviceMtu s' s1 cs cs1 (l ++ es) es1 t limit.val at_ row
        row1 init inc next ∧
      r.At (r.clock (l ++ es) now) es1 ∧
      OnTime r (l ++ es) es1 (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  intro r nm t row1 s1 es1 next cs1
  have rel := H.toRel
  have rel' := H'.toRel
  have hci := rel'.clock_inv
  obtain ⟨row0, hslot0, ready0, _, _, _, heff_eq, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel prep selected rel'
  have ⟨cnt, hcnt, hat_lt, hr_at⟩ := hslot
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  have hft : HasFourTuple row.state := ready0.live
  have hRows := hRowsP.1
  have hf_i := (hRows.slot_wf at_ row hslot).connected hft
  have hlast_inc : (cs nm).getLast? = some inc := by rw [hcs_nm]; simp
  obtain ⟨inc0, hlast0, hrm0, _⟩ := hf_i.matched
  obtain rfl : inc = inc0 := Option.some.inj (hlast_inc.symm.trans hlast0)
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq hft
  have recorded : inc ∈ cs nm := by rw [hcs_nm]; simp
  have named : nm ∈ names (toHostLog (l ++ es)) := hrm0.in_names
  have selectedLive : row.state ≠ .Closed := by
    intro closed; rw [closed] at hft; exact hft
  -- in TIME-WAIT the reduction comes before the 2 MSL deadline: the prepared row is live
  -- at the prepare's clock (`prepare_row_tw_live`), its deadline the log's (`time_wait_exact`)
  have timeWaitLive : timeWait inc.agreed inc.proto = true →
      t < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    intro inTimeWait
    have timeWaitRow : row.state = .TimeWait := by
      have read := (hrm0.state_sync hft).1
      rw [inTimeWait] at read
      cases state : row.state <;> simp [state] at read
      rfl
    have active : ActiveRowInc deviceMtu mem laws s' cs (l ++ es) at_ row inc :=
      ⟨hslot, (by rw [timeWaitRow]; exact fun closed => by cases closed), hlast_inc, hrm0⟩
    exact ((TcpLayerTopTimersRowTwLive.prepare_row_tw_live rel prep selected).2 row hslot).closing.lt_anchor
      timeWaitRow (hNB.time_wait_exact at_ row inc active timeWaitRow)
  -- the native write: the path MSS alone
  have pathCong : RowPathCong deviceMtu row inc := hRowsP.path hslot hlast_inc
  have options : (match row.agreed.stamps with | .Off => 0 | .On => 12) = rowOptions row := by
    unfold rowOptions
    cases row.agreed.stamps <;> rfl
  have congEq : row.congestion.mss = row.agreed.send_mss := pathCong.cong_eq hft
  have sendFits' : row.agreed.send_mss.val ≤ limit.val - 20 -
      (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
    rw [options]; omega
  have congFits' : row.congestion.mss.val ≤ limit.val - 20 -
      (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
    rw [congEq]; exact sendFits'
  have write : SegmentLimitWrite row row1 limit.val
      (match row.agreed.stamps with | .Off => 0 | .On => 12) :=
    SegmentLimitWrite.of_setPath pmVal sendFits' congFits'
  have unaMax : row.send.una.val ≤ row.send.max.val :=
    Nat.le_trans hf_i.una_le_next hf_i.next_le_max
  obtain ⟨pathMss, sendMss, congestionMss, congestionWindow, owes, mssEq, cutWindow, cutMssLe,
    cutCwndLe, cutPos, cutFloor, cutOneSegment, rowShape⟩ :=
    write.cut_facts atLeast hf_i.max_lt_limit unaMax
  -- the record after IP's refusal and the reduction
  have routes := TcpLayerTopRouteFree.routeFree_of_kept rel'.kept.below rel'.kept.above hR
    named inc recorded
  have logTime : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ t :=
    hci.host_time_le
  obtain ⟨hR', nextPending, noCongestion, nextRoom⟩ :=
    size_record_step_bare config.receive_bytes key hR named hcs_nm hrm0 pathCong hft
      hRows.handOffs_complete t logTime timeWaitLive limit.val (lowers (config.receive_bytes (slotRecordId at_ row)) key)
  have hR'' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ es1)) cs1 (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, sizeCalls_hostLog]
    exact hR'
  -- the slot steps: the row as it was, and the row with its path MSS written
  have hr1_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ =
      ok (some row1) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ = _
    rw [backRow]; simp
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s' s1 cs cs1 (l ++ es) es1 t at_ row row1
      init inc next :=
    { slot := hslot
      at_row := hr1_at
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
      match0 := hrm0
      quiet := by
        intro h0 member
        rw [sizeCalls_hostLog] at member
        obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
        rcases sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
      clk_le := le_refl _
      reports_owed := id }
  have selfStep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s' s' cs cs1 (l ++ es) es1 t at_ row row
      init inc next :=
    { step with
      at_row := hr_at
      count := rfl
      other := fun _ _ => rfl
      reports_owed := id }
  have rowBounds := TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot hft
  have matchRow : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) ((l ++ es) ++ es1) nm row next :=
    size_row_matches_of_cong (pathMss := row.send_cold.path_mss) (sendMss := row.agreed.send_mss)
      (congestionMss := row.congestion.mss) (congestionWindow := row.congestion.cwnd)
      (owes := row.owes) selfStep hft rowBounds rfl (Nat.le_refl _) (hrm0.smss_le_send_mss hft)
      nextPending nextRoom
      (bare_cong_sync (bufLaw laws) (runsLaw laws) hrm0)
      (bare_cubic_sync (bufLaw laws) (runsLaw laws) hrm0)
      (bare_stream_closed (bufLaw laws) (runsLaw laws) hrm0 hft routes pm pmVal sendFits'
        congFits' (fun rb key' => (lowers rb key').2) noCongestion)
  have postMatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) ((l ++ es) ++ es1) nm row1 next :=
    TcpLayerSizeRefusal.RowMatchesInc.setPath matchRow pm
  have rowChecks := TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_row_checks step hRows rowShape
    hft selectedLive (sizeNext_syns inc t limit.val none) hf_i.congestion_wf
    (hRows.slot_wf at_ row hslot).flight postMatch
  have changedPairs := TcpLayerTopFrameHost.changedPairs_of_same step hRows rfl rfl
  -- the clock
  have hev_time : ∀ e ∈ es1, e.time = some t := sizeCalls_time nm inc.pair t limit.val tx more none
  have hnd' : NonDecreasing ((l ++ es) ++ es1) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hev_time
  have hlat' : r.latest ((l ++ es) ++ es1) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm hev_time
  have hClk : ClockInv mem laws config key cookieKey deviceMtu s1 ((l ++ es) ++ es1) := by
    refine hci.frame [.log, .rows] ?_ ?_
    · clock_same
      case count => exact step.count
    · clock_rest
      case non_decreasing => exact hnd'
      case clock_eq => exact hlat'.symm
      case host_time_le =>
        intro e he ta hta
        rw [toHostLog_append, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · rw [sizeCalls_hostLog] at he
          obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp he
          rcases sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩ <;>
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
  -- the rows, deadlines and records
  have ordinary : ∀ n x u, HostEv.conn n x ∈ toHostLog es1 →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    rw [sizeCalls_hostLog] at member
    obtain ⟨tag, tagged, same⟩ := List.mem_map.mp member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj same
    rcases sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩ <;> intro h <;> cases h
  have hRows1 : RowsInv mem laws config key cookieKey deviceMtu s1 cs1 ((l ++ es) ++ es1) :=
    TcpLayerTopFrameHostRows.rowsInv_after
      (way := TcpLayerTopFrameHost.oneWay_of_proto_append step hR hR'' (sizeNext_proto inc t limit.val none))
      (grows := (·.append (none_ := sizeCalls_none_unsent _ _ _ _ _ _ _)))
      step hR hRows hR'' hClk rowChecks changedPairs
      selectedLive (fun _ => rfl) ordinary
  have oldActive := TcpLayerTopFrameHost.active_before step selectedLive
  have hNB1 : NotBeforeInv deviceMtu mem laws s1 cs1 ((l ++ es) ++ es1) :=
    TcpLayerTopFrameHostDue.notBefore_after step hRows hNB (by
      by_cases timeWaitRow : row.state = .TimeWait
      · exact size_not_before_checks_tw step hNB oldActive timeWaitRow
          (sizeNext_proto inc t limit.val none) rfl rowShape id
      · exact TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_not_before_checks step hNB oldActive
          timeWaitRow rowShape id)
  have hDue1 : DueInv deviceMtu mem laws s1 cs1 ((l ++ es) ++ es1) :=
    TcpLayerTopFrameHostDue.due_after step hRows hDue
      (TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_due_checks step hDue oldActive hslot
        rowShape id
        (fun less => absurd ((congrArg (·.agreed.send_mss.val) rowShape).trans_lt less) (Nat.lt_irrefl _))
        (sizeNext_replies inc t limit.val none)
        (sizeNext_snd inc t limit.val none)
        (TcpLayerTopHandshakeArriveIcmpEnd.no_new_ack_after_path_reduction
          (sizeNext_proto inc t limit.val none) rfl)
        (sizeNext_answered inc t limit.val none)
        (by
          rw [sizeNext_entries]
          exact (hDue.window_waits at_ row inc oldActive).host hRows (hci.row_now_le at_ row hslot) oldActive
            (by simp [sizeSuffix, sizeTagEntries, sizeCongestionTail, WaitQuiet])
            (by simp [sizeSuffix, sizeTagEntries, sizeCongestionTail, Entry.time, Event.time, t])))
  have pathAfter : RowPathCong deviceMtu row1 (sizeNext inc t limit.val none) := by
    refine pathCong.of_cut (limit.val - 20)
      (by have capLt : limit.val < 2 ^ 32 := limit.hBounds; omega)
      (TcpLayerTopRowPath.RowPathCong.same_state rfl) rfl rfl pmVal ?_ ?_ ?_ ?_
    · show row.congestion.mss.val = min row.congestion.mss.val (limit.val - 20 - rowOptions row)
      rw [← options]
      exact (Nat.min_eq_left congFits').symm
    · show row.agreed.send_mss.val = min row.agreed.send_mss.val (limit.val - 20 - rowOptions row)
      rw [← options]
      exact (Nat.min_eq_left sendFits').symm
    · intro _
      show 27 < pm.val
      have floor := pathCong.path_floor hft
      rw [pmVal]
      simp only [Nat.min_def]
      split <;> omega
    · intro rb key'
      have below := (lowers rb key').2
      rw [sizeNext_proto,
        show inc.proto ++ [Event.pathMtuReduced t limit.val] =
          proj (entries inc.log ++ [.wire (.pathMtuReduced t limit.val)]) from
          (proj_snoc_size _ t limit.val).symm,
        cfgPath_after_reduced rb key' _ _ t limit.val below]
      unfold fixedHeaderLen
      rw [Nat.min_eq_right (by omega)]
      omega
  have hpre : row.send.max = row.send.iss → row.send.una = row.send.iss := by
    intro same
    have v := congrArg UScalar.val same
    have := hf_i.iss_le_una
    exact UScalar.eq_of_val_eq (by omega)
  have newRecords : RowRecords deviceMtu (runsLaw laws) row1 next :=
    size_row_records ((hRowsP.2.records at_ row hslot).last inc hlast_inc) rowShape mssEq pathAfter
      cutWindow cutMssLe cutCwndLe cutPos cutFloor cutOneSegment hpre (fun present => by
        cases present)
  have orphanStep : OrphanDeadlineStep row row1 inc next :=
    size_orphan_step hrm0 rfl rfl rfl rfl
  have retryStep : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row1 (init ++ [next]) := fun old =>
    RowRetry.after_size_kept old rfl rfl rfl rfl rfl id rfl
      (sizeNext_entries_snoc inc t limit.val none)
      (fun e member => by simp [sizeCongestionTail] at member)
  have hRec1 : RecordsInv deviceMtu laws s1 cs1 :=
    recordsInv_after step hRowsP.2 newRecords orphanStep retryStep (fun _ => .of_open selectedLive)
      (expiry := expiry_after_size step nextPending nextRoom rfl rfl)
  -- the host queue
  have hslot1 : SlotSome mem s1 at_ row1 := TcpLayerTopFrameHost.slot_at step
  have owedLog := sizeCalls_owed nm inc.pair t limit.val tx more none (l ++ es)
  have reportLog := sizeCalls_reports nm inc.pair t limit.val tx more none (l ++ es)
  have hQ : HostQueueInv mem laws s1 ((l ++ es) ++ es1) :=
    TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_queue rel'.host_queue step hslot hslot1
      (fun _ _ => Iff.rfl) rowShape rfl rfl rfl rfl rfl rfl id owedLog reportLog
  -- the size refusal is a path reduction under every reading
  have versionRead : pairVersion inc.pair = rowIpVersion row := by
    rw [← hpair_eq]
    unfold endsToPair pairVersion rowIpVersion
    cases row.ends.network <;> rfl
  have lowered₀ : ∀ cs₀, HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs₀ (tcpCookieTags cookieKey) →
      lowersPath (tcpNamedConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (l ++ es)) nm
        inc.pair limit.val = true := by
    intro cs₀ hr₀
    exact size_lowersPath config.receive_bytes key hR hr₀ named hcs_nm
      (hRows.reopen_no_syn_data nm named) (hRows.listen_start_clean nm named)
      (H'.opened.first nm) hrm0.not_ended (opened_of_matched hR hlast_inc hrm0 hft)
      (by rw [versionRead]; exact lowers (config.receive_bytes (slotRecordId at_ row)) key)
  -- the calls kept
  have hKept : Kept r tcpReading ((l ++ es) ++ es1)
      (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) := by
    have allowed : r.Allowed ((l ++ es) ++ es1) :=
      ⟨⟨cs1, hR'', hRows1.timers_kept⟩, by rw [owedLog]; exact rel'.kept.allowed.2.1,
        by rw [reportLog]; exact rel'.kept.allowed.2.2.1, hnd',
        unmatchedIcmpOk_append rel'.kept.allowed.2.2.2.2.1
          (sizeCalls_not_unmatched nm inc.pair t limit.val tx more none),
        TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
        lastRulesOk_append_sizeCalls rel'.kept.allowed.2.2.2.2.2.2 lowered₀⟩
    refine TcpLayerTopDataKept.kept_step rel'.kept allowed ?_ ?_ ?_ ?_
    · change es1.flatMap CallsEv.below = _
      rw [sizeCalls_below]
      simp [tookBelow, tcpReading, tcpRefusalOf, IpRefusal.below]
    · change es1.flatMap CallsEv.above = _
      rw [sizeCalls_above]
      simp [tookAbove]
    · change List.Forall₂ _ _ (es1.flatMap CallsEv.up)
      rw [sizeCalls_up]
      simp [ups, Machines.Calls.Ev.asUp]
    · change List.Forall₂ _ _ (es1.flatMap CallsEv.down)
      exact downOk
  have lifecycle := size_reduction_keeps_lifecycle nm t limit.val (by omega) inc.pair false tx more none
  rw [sizeReductionTags_kept] at lifecycle
  have hostLogRead : toHostLog ((l ++ es) ++ es1) = toHostLog (l ++ es) ++
      (sizeReductionHostTags inc.pair t limit.val none).map (HostEv.conn nm) := by
    rw [toHostLog_append, sizeCalls_hostLog]
  have hPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s1 ((l ++ es) ++ es1)
      (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) :=
    ⟨hKept, hClk, hQ, ⟨cs1, hR'', ⟨hRows1, hRec1⟩, hNB1, hDue1⟩,
      by rw [hostLogRead]; exact rel'.only_logged.append lifecycle.1,
      by rw [hostLogRead]; exact rel'.opened.append lifecycle.2⟩
  -- the step's time
  have hclk_form : r.clock (l ++ es) now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : r.At (r.clock (l ++ es) now) es1 := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hev_time
  have hOnTime : OnTime r (l ++ es) es1 (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
    rw [hclk_form]
    exact TcpLayerTopHandshakeArriveIcmpEnd.onTime_path_reduction (after := s1) rel' hR hRows
      oldActive hcs_nm
      (sizeNext_proto inc t limit.val none) rfl (le_refl _) (le_refl _)
      (fun n present => (TcpLayerTopFrameHost.names_after step n).mp present)
      hPlus.toRel hR'' hRows1
  have nextEntries : entries next.log =
      entries inc.log ++ [.sizeRefusal t limit.val, .wire (.pathMtuReduced t limit.val)] :=
    sizeNext_none_entries inc t limit.val
  refine ⟨by simpa only [List.append_assoc] using hPlus, ?_, hAt, hOnTime⟩
  exact
    { reads := hR''
      rows := ⟨hRows1, hRec1⟩
      notBefore := hNB1
      due := hDue1
      clock := hClk
      queue := hQ
      step := step
      slot := hslot1
      recordId := rfl
      cs_nm := Function.update_self _ _ _
      matched := postMatch
      live := selectedLive
      log_entries := nextEntries
      proto := sizeNext_proto inc t limit.val none
      congestion := by rw [nextEntries, congestionNow_bare]
      pending := nextPending }

end TcpLayerSizeRefusal
