import TcpLayer.Lemmas.SegmentKept
import TcpLayer.Lemmas.Timers.RowUnsent.LossesDue
import RfcFormTcpCalls.LastRules
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Lemmas.Frame.Host.Ordinary
import TcpLayer.Lemmas.RowsInvPlus.Prepare.TimerRowEmit
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.NativeRun
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Match
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Record
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.RowRecords
import TcpLayer.Lemmas.NothingLeft.FinSent
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Retry
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.NotBefore
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Retry
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.PathLimit
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Calls
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Lifecycle
import TcpLayer.Lemmas.Row.Path.SizeRefusal.LimitSegment
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.SendOfOwedFields
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.Opened

/-! # The `TcpTopInvPlus` step of a size refusal that lowers the send MSS

The case `pathLimited … (lost := false)` of a refusal on a chosen row:
`limit_segment (Limit::Segment limit)` lowers the row's send MSS, the chosen
segment is cleared and the clock is stepped; nothing is sent. The statement is
the `TooLarge` instance of `TimerRowUnsentPlus` with that native outcome. The
log records IP's refusal, an input, before the reduction, so the reduction
follows no ICMP entry. That the log has protocol events or owns its OPEN
(`lowersPath_hostReads_eq_any`) is read from the row (`opened_of_matched`). -/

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

/-- A size refusal of the chosen row whose limit lowers its send MSS keeps
`TcpTopInvPlus`, with events at the call. The row waits for what it waited for. -/
theorem size_refusal_send_lowered_step
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (limit : U32) (row w : conn.Conn Bf Rn)
    (hslot : SlotSome mem s' at_ row)
    (hrun : icmp.Conn.limit_segment mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (.Segment limit) 0#u16 0#u16 = ok w)
    (lowered : w.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s'' es', TcpEffect.Tcp.refusedChosen mem s' now (.TooLarge limit) = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
      (∃ next, SlotSome mem s'' at_ next ∧ next.incarnation.wait_v6 = row.incarnation.wait_v6) ∧
      TcpLayerTopTimersRowUnsentCond.LossesDue es' ∧
      TcpLayerTopRowsInvPlus.SegmentKept mem s' config key cookieKey deviceMtu (l ++ es) es' := by
  intro r
  have ⟨cnt, hcnt, hat_lt, hr_at⟩ := hslot
  obtain ⟨o_mut, back, hread_mut, hmut⟩ := laws.rows.1 s'.rows at_
  rw [hr_at] at hread_mut
  obtain rfl := (TcpLayerScoreboard.ok_inj hread_mut).symm
  have run := refused_too_large_lowered mem s' now limit at_ row w back selected hmut hrun lowered
  obtain ⟨hcnt_back, hread_back⟩ := laws.rows.2.1 s'.rows at_ row back hmut w
  have rel := H.toRel
  have rel' := H'.toRel
  obtain ⟨row0, hslot0, ready0, _, _, _, heff_eq, _, tos, _, hsend, htos_div, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel prep selected rel'
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  -- the host after the step: the row written back, nothing chosen, the clock as it was
  let s'' : Tcp M Bf Rn Rw Ow := { s' with rows := back (some w), prepared := .Nothing }
  have clockAt : callTime now ≤ s'.clock.val := by
    have v := congrArg UScalar.val heff_eq
    rw [TcpLayerStepClock.effNow_val] at v
    omega
  have refused : TcpEffect.Tcp.refusedChosen mem s' now (.TooLarge limit) = ok s'' := by
    rw [run, TcpLayerStepClock.step_clock_of_le mem s'' now clockAt, bind_ok]
    rfl
  have hr''_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows at_ =
      ok (some w) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some w)) at_ = _
    rw [hread_back at_]; simp
  have hcnt'' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok cnt :=
    hcnt_back.trans hcnt
  have hslot'' : SlotSome mem s'' at_ w := ⟨cnt, hcnt'', hat_lt, hr''_at⟩
  -- the reading, the row and its last log
  obtain ⟨cs, hR, hRowsP, hNB, hDue⟩ := H'.witness
  have hRows := hRowsP.1
  set nm := slotRecordId at_ row with hnm
  have hft : HasFourTuple row.state := ready0.live
  have hf_i := (hRows.slot_wf at_ row hslot).connected hft
  obtain ⟨inc, hlast_inc, hrm0, _⟩ := hf_i.matched
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq hft
  have hci := rel'.clock_inv
  set t := s'.clock.val with ht
  have recorded : inc ∈ cs nm := by rw [hcs_nm]; simp
  have named : nm ∈ names (toHostLog (l ++ es)) := hrm0.in_names
  obtain ⟨net, networkRead, _, trace⟩ := (hR.1 nm named).2.2.2.2.2.2.2.2 inc recorded
  -- the segment IP refused, as the emission would have written it
  let out0 : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hout0 : out0.length = hd.len.val := by
    show out0.val.length = hd.len.val
    simp [out0]
  obtain ⟨_, out', row1, _, _, hout'_len, hslot1, _, _, _, hwr, _⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_exec_spec now hd at_ out0 rel prep selected rel' hout0
  have ⟨_, _, _, hr1_at⟩ := hslot1
  have hrow1_eq : row1 = row := Option.some.inj (ok_inj (hr1_at.symm.trans hr_at))
  subst row1
  obtain ⟨seg, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_wire_spec now hd at_ row inc.pair out0 out' rel prep
      selected rel' hslot hpair_eq hout'_len hwr
  let more := TcpLayerTopTimersRowEmit.rowSendMore row inc.pair
  let tx : Tx :=
    { t := t
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := TcpLayerTopTimersRowEmitInputs.emitSendLocal inc.agreed inc.proto row
        s'.built.plan.seq seg
      isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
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
  -- the native write
  have segRun := limit_segment_effect mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row limit 0#u16 0#u16 w hrun
  have loweredVal : w.agreed.send_mss.val < row.agreed.send_mss.val := lowered
  obtain ⟨atLeast, write⟩ : 28 ≤ limit.val - 20 ∧
      SegmentLimitWrite row w limit.val (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
    rcases segRun.write with ⟨same, _⟩ | written
    · subst same; exact (Nat.lt_irrefl _ loweredVal).elim
    · exact written
  have unaMax : row.send.una.val ≤ row.send.max.val :=
    Nat.le_trans hf_i.una_le_next hf_i.next_le_max
  obtain ⟨pathMss, sendMss, congestionMss, congestionWindow, owes, mssEq, cutWindow, cutMssLe,
    cutCwndLe, cutPos, cutFloor, cutOneSegment, rowShape⟩ :=
    write.cut_facts atLeast hf_i.max_lt_limit unaMax
  have window : PathMtuWindow row congestionMss congestionWindow := by
    obtain ⟨_, _, cmss, _, _, _, _, _, _, _, _, _, nativeWindow, shape⟩ := id write
    have sameMss : cmss = congestionMss := by
      have a : w.congestion.mss = cmss := by rw [shape]
      have b : w.congestion.mss = congestionMss := by rw [rowShape]
      exact a.symm.trans b
    have sameWindow : w.congestion.cwnd = congestionWindow := by rw [rowShape]
    rw [← sameMss, ← sameWindow]
    exact nativeWindow
  have sendRead : w.agreed.send_mss = sendMss := by rw [rowShape]
  have exactMss : sendMss.val ≤ row.agreed.send_mss.val := by
    rw [← sendRead]; exact Nat.le_of_lt loweredVal
  have fitsLe : row.agreed.send_mss.val ≤ row.congestion.mss.val →
      sendMss.val ≤ congestionMss.val := by
    intro fits
    have smss := write.send_mss_val
    have cmss := write.congestion_mss_val
    have a : w.agreed.send_mss = sendMss := sendRead
    have b : w.congestion.mss = congestionMss := by rw [rowShape]
    rw [a] at smss; rw [b] at cmss
    omega
  -- the record after the reduction
  have pathCong : RowPathCong deviceMtu row inc := hRowsP.path hslot hlast_inc
  have routes := TcpLayerTopRouteFree.routeFree_of_kept rel'.kept.below rel'.kept.above hR
    named inc recorded
  have logTime : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ t :=
    hci.host_time_le
  obtain ⟨lowers, current, hR', nextPending, observedNow, establishedTail, nativeRecord,
      nextRoom⟩ :=
    size_record_step config.receive_bytes key hR named hcs_nm hrm0 pathCong hft
      hci.device_mtu_range routes
      hRows.handOffs_complete t logTime timeWaitLive limit.val atLeast write loweredVal
  set next := sizeNext inc t limit.val current with hnext
  set cs' := Function.update cs nm (init ++ [next]) with hcs'
  set es' := sizeCalls nm inc.pair t limit.val tx more current with hes'
  have hR'' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ es')) cs' (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, hes', sizeCalls_hostLog]
    exact hR'
  -- facts of the row the step reads
  have selectedLive : row.state ≠ .Closed := by
    intro closed; rw [closed] at hft; exact hft
  have sentOf : established inc.agreed inc.proto = true → row.send.iss.val < row.send.max.val := by
    intro est
    by_contra unsent
    have issMax : row.send.max.val = row.send.iss.val := by
      have := hf_i.iss_le_una
      omega
    have nil := (hrm0.unsent_syn_no_syns hft issMax).1
    have none := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc.agreed) _ nil
    have absent : TcpProtoSpec.SendStream.NoIss inc.agreed inc.proto :=
      TcpProtoSpec.SendStream.noIss_inv _ trace.events_ok none
    unfold established at est
    rw [absent.synAcked] at est
    simp at est
  have notSynRecv : established inc.agreed inc.proto = true → row.state ≠ .SynReceived := by
    intro est synRecv
    have unacked := (hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inr synRecv)
    have acked := (hrm0.snd_sync hft (sentOf est)).2.2.2.1
    unfold established at est
    rw [acked, unacked] at est
    simp at est
  have rowBounds := TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot hft
  have nativeRecord' : ∀ record, current = some record →
      record.cwnd = congestionWindow.val ∧ record.ssthresh = row.congestion.ssthresh.val ∧
        record.smss = congestionMss.val := by
    intro record sel
    obtain ⟨a, b, c⟩ := nativeRecord record sel
    rw [rowShape] at a b c
    exact ⟨a, b, c⟩
  -- the slot step
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s' s'' cs cs' (l ++ es) es' t at_ row w
      init inc next :=
    { slot := hslot
      at_row := hr''_at
      count := hcnt''.trans hcnt.symm
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some w)) j = _
        rw [hread_back j]; simp [hj]
      places := by rw [rowShape]; rfl
      generation_eq := by rw [rowShape]
      cs_nm := hcs_nm
      cs'_nm := by rw [hcs']; exact Function.update_self _ _ _
      cs'_other := fun n hn => by rw [hcs']; exact Function.update_of_ne hn _ _
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      match0 := hrm0
      quiet := by
        intro h0 member
        rw [hes', sizeCalls_hostLog] at member
        obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
        rcases sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
        · exact ⟨_, rfl, rfl, rfl⟩
      clk_le := le_refl _
      reports_owed := id }
  have postMatch := size_row_matches step hft rowBounds rowShape exactMss cutMssLe fitsLe
    (Nat.le_of_eq (congrArg UScalar.val (mssEq (pathCong.cong_eq hft).symm).symm)) window
    notSynRecv sentOf nextPending nextRoom observedNow establishedTail nativeRecord'
  have congestionWellFormed : CongestionWf w.congestion w.cc.cubic := by
    have oldCongestion := hf_i.congestion_wf
    have recoverRead : w.congestion.recover = row.congestion.recover := by rw [rowShape]
    have mssRead : w.congestion.mss = congestionMss := by rw [rowShape]
    change w.congestion.mss.val ≤ 65535 ∧
      seq.CYCLE.val ≤ w.congestion.recover.val ∧
      w.congestion.recover.val < seq.LIMIT.val
    rw [recoverRead, mssRead]
    exact ⟨Nat.le_trans cutMssLe oldCongestion.1, oldCongestion.2⟩
  have rowChecks := TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_row_checks step hRows rowShape
    hft selectedLive (sizeNext_syns inc t limit.val current) congestionWellFormed
    (hRows.slot_wf at_ row hslot).flight postMatch
  have changedPairs := TcpLayerTopFrameHost.changedPairs_of_same step hRows
    (by rw [rowShape]) (by rw [rowShape])
  -- the clock
  have hev_time : ∀ e ∈ es', e.time = some t := sizeCalls_time nm inc.pair t limit.val tx more current
  have hnd' : NonDecreasing ((l ++ es) ++ es') :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hev_time
  have hlat' : r.latest ((l ++ es) ++ es') = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm hev_time
  have hClk'' : ClockInv mem laws config key cookieKey deviceMtu s'' ((l ++ es) ++ es') := by
    refine hci.frame [.log, .clock, .turn, .count, .rows] ?_ ?_
    · clock_same
      case resets => exact fun before => before.append (by cases current <;> exact .of_none rfl)
    · clock_rest
      case clock_lt_far => exact hci.clock_lt_far
      case non_decreasing => exact hnd'
      case clock_eq => exact hlat'.symm
      case host_time_le =>
        intro e he ta hta
        rw [toHostLog_append, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · rw [hes', sizeCalls_hostLog] at he
          obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp he
          rcases sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩ <;>
            simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta <;>
            exact Nat.le_of_eq hta.symm
      case turn_bound =>
        intro n hn
        exact hci.turn_bound n (by rw [← step.count]; exact hn)
      case row_now_le =>
        intro j r0 hs0
        rcases TcpLayerTopFrameHost.slot_after step j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · have sameNow : w.now = row.now := by rw [rowShape]
          rw [hr0, sameNow]; exact hci.row_now_le at_ row hslot
        · exact hci.row_now_le j r0 hs_old
      case row_ecn_hold_clock =>
        intro j r0 hs0
        rcases TcpLayerTopFrameHost.slot_after step j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]
          exact (hci.row_ecn_hold_clock at_ row hslot).of_frame
            (by rw [rowShape]) (fun h => by rw [rowShape] at h; exact h)
            (by rw [rowShape]) step.clk_le (fun _ => by rw [rowShape]) (by rw [rowShape])
        · exact hci.row_ecn_hold_clock j r0 hs_old
      case row_fresh_isn =>
        intro j r0 hs0
        rcases TcpLayerTopFrameHost.slot_after step j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]
          exact (hci.row_fresh_isn at_ row hslot).of_frame
            (by rw [rowShape]; exact id) (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
            (by rw [rowShape]) (by rw [rowShape]) step.clk_le
        · exact hci.row_fresh_isn j r0 hs_old
  -- the rows, deadlines and records
  have ordinary : ∀ n x u, HostEv.conn n x ∈ toHostLog es' →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    rw [hes', sizeCalls_hostLog] at member
    obtain ⟨tag, tagged, same⟩ := List.mem_map.mp member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj same
    rcases sizeReductionHostTags_mem tagged with rfl | rfl | ⟨_, rfl⟩ <;> intro h <;> cases h
  have hRows'' : RowsInv mem laws config key cookieKey deviceMtu s'' cs' ((l ++ es) ++ es') :=
    TcpLayerTopFrameHostRows.rowsInv_after
      (way := TcpLayerTopFrameHost.oneWay_of_proto_append step hR hR'' (sizeNext_proto inc t limit.val current))
      (grows := (·.append (none_ := sizeCalls_none_unsent _ _ _ _ _ _ _)))
      step hR hRows hR'' hClk'' rowChecks changedPairs
      selectedLive (fun _ => by rw [rowShape]) ordinary
  have oldActive := TcpLayerTopFrameHost.active_before step selectedLive
  have owesAfter : row.owes = true ∨ w.agreed.send_mss.val < row.agreed.send_mss.val → w.owes = true := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, keep, _, shape⟩ := id write
    rw [shape]
    exact keep
  have hNB'' : NotBeforeInv deviceMtu mem laws s'' cs' ((l ++ es) ++ es') :=
    TcpLayerTopFrameHostDue.notBefore_after step hRows hNB (by
      by_cases timeWaitRow : row.state = .TimeWait
      · exact size_not_before_checks_tw step hNB oldActive timeWaitRow
          (sizeNext_proto inc t limit.val current) rfl rowShape (fun old => owesAfter (Or.inl old))
      · exact TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_not_before_checks step hNB oldActive
          timeWaitRow rowShape (fun old => owesAfter (Or.inl old)))
  have hDue'' : DueInv deviceMtu mem laws s'' cs' ((l ++ es) ++ es') :=
    TcpLayerTopFrameHostDue.due_after step hRows hDue
      (TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_due_checks step hDue oldActive hslot
        rowShape (fun old => owesAfter (.inl old))
        (fun less => (congrArg (·.owes) rowShape).symm.trans
          (owesAfter (.inr ((congrArg (·.agreed.send_mss.val) rowShape).trans_lt less))))
        (sizeNext_replies inc t limit.val current)
        (sizeNext_snd inc t limit.val current)
        (TcpLayerTopHandshakeArriveIcmpEnd.no_new_ack_after_path_reduction
          (sizeNext_proto inc t limit.val current) rfl)
        (sizeNext_answered inc t limit.val current)
        (by
          rw [sizeNext_entries]
          exact (hDue.window_waits at_ row inc oldActive).host hRows (hci.row_now_le at_ row hslot) oldActive
            (by cases current <;> simp [sizeSuffix, sizeTagEntries, sizeCongestionTail, WaitQuiet])
            (by cases current <;> simp [sizeSuffix, sizeTagEntries, sizeCongestionTail, Entry.time, Event.time, t])))
  have options : (match row.agreed.stamps with | .Off => 0 | .On => 12) = rowOptions row := by
    unfold rowOptions
    cases row.agreed.stamps <;> rfl
  have smssRead : w.agreed.send_mss.val = limit.val - 20 - rowOptions row := by
    have smss := write.send_mss_val
    rw [options] at smss
    rw [smss] at loweredVal ⊢
    omega
  have sendLowered : limit.val - 20 - rowOptions row < row.agreed.send_mss.val := by
    rw [← smssRead]; exact loweredVal
  have lowersAll : ∀ (rb : Usize) (key' : Std.Array U8 32#usize),
      fixedHeaderLen + leastDeviceMss ≤ limit.val ∧
        limit.val < cfgPath deviceMtu rb key' (rowIpVersion row) inc.proto :=
    fun rb key' => lowers_of_send_lowered hrm0 pathCong hft hci.device_mtu_range rb key' limit.val atLeast
      sendLowered
  have pathAfter : RowPathCong deviceMtu w (sizeNext inc t limit.val none) :=
    RowPathCong.of_segment_limit_reduced pathCong segRun t
      (by rw [sizeNext_proto]; exact (proj_snoc_size _ t limit.val).symm) rfl lowersAll
  have hpre : row.send.max = row.send.iss → row.send.una = row.send.iss := by
    intro same
    have v := congrArg UScalar.val same
    have := hf_i.iss_le_una
    exact UScalar.eq_of_val_eq (by omega)
  have synced : current.isSome = true → row.state ≠ .SynSent ∧ row.state ≠ .SynReceived := by
    intro present
    have est := establishedTail.mpr present
    exact ⟨TcpLayerTopTimersTickRecordInputs.not_synSent_of_established hrm0 est, notSynRecv est⟩
  have newRecords : RowRecords deviceMtu (runsLaw laws) w next :=
    size_row_records ((hRowsP.2.records at_ row hslot).last inc hlast_inc) rowShape mssEq pathAfter
      cutWindow cutMssLe cutCwndLe cutPos cutFloor cutOneSegment hpre synced
  have orphanStep : OrphanDeadlineStep row w inc next :=
    size_orphan_step hrm0 (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
      (by rw [rowShape])
  have retryStep : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) w (init ++ [next]) := fun old =>
    RowRetry.after_size_reduction old (hRows.slot_wf at_ row hslot).flight.bounds
      (fun _ => TcpLayerNothingLeft.fin_sent_lt_max hR hRows hslot hft)
      (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
      (fun four => by rw [rowShape] at four; exact four) loweredVal
      (fun armed => by
        have opts := size_armed_options hRows hslot hrm0 hft armed
        rw [smssRead, opts]
        unfold flightDataHeaderLen
        have floor := atLeast
        split <;> omega)
      rfl (sizeNext_entries_snoc inc t limit.val current)
      (fun e member => by
        cases current <;> simp [sizeCongestionTail] at member
        subst member; rfl)
  have hRec'' : RecordsInv deviceMtu laws s'' cs' :=
    recordsInv_after step hRowsP.2 newRecords orphanStep retryStep
      (fun _ => .of_open (by rw [rowShape]; exact selectedLive))
      (expiry := expiry_after_size step nextPending nextRoom (by rw [rowShape]) (by rw [rowShape]))
  -- the host queue
  have owedLog := sizeCalls_owed nm inc.pair t limit.val tx more current (l ++ es)
  have reportLog := sizeCalls_reports nm inc.pair t limit.val tx more current (l ++ es)
  have hQ'' : HostQueueInv mem laws s'' ((l ++ es) ++ es') :=
    TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_queue rel'.host_queue step hslot hslot''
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
      (by rw [versionRead]; exact lowers)
  -- the calls kept
  have hKept'' : Kept r tcpReading ((l ++ es) ++ es')
      (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) := by
    have allowed : r.Allowed ((l ++ es) ++ es') :=
      ⟨⟨cs', hR'', hRows''.timers_kept⟩, by rw [owedLog]; exact rel'.kept.allowed.2.1,
        by rw [reportLog]; exact rel'.kept.allowed.2.2.1, hnd',
        unmatchedIcmpOk_append rel'.kept.allowed.2.2.2.2.1
          (sizeCalls_not_unmatched nm inc.pair t limit.val tx more current),
        TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
        lastRulesOk_append_sizeCalls rel'.kept.allowed.2.2.2.2.2.2 lowered₀⟩
    refine TcpLayerTopDataKept.kept_step rel'.kept allowed ?_ ?_ ?_ ?_
    · change es'.flatMap CallsEv.below = _
      rw [hes', sizeCalls_below]
      simp [tookBelow, tcpReading, tcpRefusalOf, IpRefusal.below]
    · change es'.flatMap CallsEv.above = _
      rw [hes', sizeCalls_above]
      simp [tookAbove]
    · change List.Forall₂ _ _ (es'.flatMap CallsEv.up)
      rw [hes', sizeCalls_up]
      simp [ups, Machines.Calls.Ev.asUp]
    · change List.Forall₂ _ _ (es'.flatMap CallsEv.down)
      rw [hes', sizeCalls_down]
      simp only [downs, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asDown]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      have hbh := TcpLayerTopTimersBurstHost.build_header_and_len _ _ _ _ row s'.built.plan s'.built
        ready0.cold_tx_sound ready0.tx_ok ready0.built_ok
      have hcast_le : (UScalar.cast UScalarTy.Usize s'.built.plan.text).val ≤
          s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
      have hlen_le4 : hd.len.val ≤ 4294967295 := by
        have := ready0.len_eq; have := hbh.1; have := hbh.2.2.1; omega
      obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_bare, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
        TcpLayerTopTimersReset.send_of_owed_fields
          ⟨row.ends, 0#u32, 0#u32, 0#u8, 0#u16, tos, row.settings.hop_limit, false, 0#u32, 0#u32, false⟩
          hd.len hlen_le4 hd.requested hsend
      simp only [tcpReading]
      refine ⟨?_, ?_, hrq_proto, hrq_bare, ?_, ?_, ?_, rfl, ?_⟩
      · rw [hrq_src, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · rw [hrq_dst, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · exact hrq_df
      · rw [hrq_tos, htos_div]; rfl
      · intro v hv
        have hv' : row.settings.hop_limit = some v := hrq_hop.symm.trans hv
        simp only [more, TcpLayerTopTimersRowEmit.rowSendMore, hv']
      · rw [hrq_pay, ← hout'_len]; simp [tx, tcpOcts]
  have lifecycle := size_reduction_keeps_lifecycle nm t limit.val (by omega) inc.pair false tx more current
  rw [sizeReductionTags_kept] at lifecycle
  have hostLogRead : toHostLog ((l ++ es) ++ es') = toHostLog (l ++ es) ++
      (sizeReductionHostTags inc.pair t limit.val current).map (HostEv.conn nm) := by
    rw [toHostLog_append, hes', sizeCalls_hostLog]
  have hPlus'' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' ((l ++ es) ++ es')
      (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) :=
    ⟨hKept'', hClk'', hQ'', ⟨cs', hR'', ⟨hRows'', hRec''⟩, hNB'', hDue''⟩,
      by rw [hostLogRead]; exact rel'.only_logged.append lifecycle.1,
      by rw [hostLogRead]; exact rel'.opened.append lifecycle.2⟩
  -- the step's time
  have hclk_form : r.clock (l ++ es) now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : r.At (r.clock (l ++ es) now) es' := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hev_time
  have hOnTime : OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
    rw [hclk_form]
    exact TcpLayerTopHandshakeArriveIcmpEnd.onTime_path_reduction (after := s'') rel' hR hRows
      oldActive hcs_nm
      (sizeNext_proto inc t limit.val current) rfl (le_refl _) (le_refl _)
      (fun n present => (TcpLayerTopFrameHost.names_after step n).mp present)
      hPlus''.toRel hR'' hRows''
  exact ⟨s'', es', refused, by simpa only [List.append_assoc] using hPlus'', hAt, hOnTime,
    ⟨w, hslot'', by rw [rowShape]⟩, fun e here => by
      obtain rfl | here := List.mem_cons.mp here
      · trivial
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp here; trivial,
    fun skips => skips.append H' (sizeCalls_sendsNoText nm inc.pair t limit.val tx more current),
    fun _ => .of_noSyn (by cases current <;> rfl), fun _ _ => .of_noSyn (by cases current <;> rfl)⟩

end TcpLayerSizeRefusal
