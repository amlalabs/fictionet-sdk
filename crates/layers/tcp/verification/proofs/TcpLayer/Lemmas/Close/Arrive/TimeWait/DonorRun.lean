import TcpLayer.Effect.Arrive.OpenWithWaiter
import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffSelected
import TcpLayer.Lemmas.Close.Arrive.TimeWait.NotWaits
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynMtuFree

/-! # The retained TIME-WAIT donor's run, read at the host before the arrival

`RetainedTimeWait` holds the native steps of an arrival the host did not hand to a
listener: the clock step, the host tick of the donor row, and the hand-off decision
that kept the row. `RetainedTimeWait.donor_run` runs the rest (the row's own wake
check and `arrive_open_with` under the offer the host read) and states the whole
arrival against the host `s` before it: the clock moves to `effNow s now`, slot `i`
holds the received row, every other slot is unchanged.
-/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpLayerTopInv TcpLayerTopCloseArriveCommon TcpLayerTopCloseSpec
open TcpLayerTopCloseArriveUntaken (decode_received_ok_hdr_facts seg_of_spec)
open TcpLayerTopCloseArriveHandoff

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveTwClassify

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.tick_row_for_take` on a live `TimeWait` row returns `(false, { s with rows := rows1 })`
updating only slot `at_` to a row one `TwLiveStep` from `row`. -/
theorem tick_row_for_take_timeWait_live_step
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (htw : row.incarnation.state = conn.State.TimeWait)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_idle : ¬ (row.incarnation.timers.idle.val < seq.FAR.val ∧ row.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : row.incarnation.timers.idle = row.user_timeout_at)
    (farRto : row.incarnation.timers.retransmit = seq.FAR) (noProbe : TcpEffect.probing row = false)
    (hka_far : row.keep_alive_at = seq.FAR)
    (hwake0 : row.incarnation.timers.wake.val =
      min row.incarnation.timers.retransmit.val (min row.incarnation.timers.ack.val
        (min row.incarnation.timers.time_wait.val (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val))))
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.incarnation.retrans.negative_advice_owed = true → s.advice_owed = true) :
    ∃ row1 rows1,
      Tcp.tick_row_for_take mem s at_ now1 = ok (false, { s with rows := rows1 }) ∧
      TwLiveStep row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows1 =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows1 at_ = ok (some row1) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows1 j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  obtain ⟨o, back, ho, hrm⟩ := laws.rows.1 s.rows at_
  rw [hrow] at ho; obtain rfl := Result.ok_injective ho
  have hupd := laws.rows.2.1 s.rows at_ row back hrm
  have htw_far_f := timeWaitFarGuard_false htw hnot_tw
  have clock : (if now1 > row.now then now1 else row.now) = now1 := by
    by_cases later : now1 > row.now
    · simp [later]
    · have upper : now1.val ≤ row.now.val := Nat.le_of_not_gt later
      have equal : row.now = now1 := UScalar.eq_of_val_eq (Nat.le_antisymm hnow upper)
      simp [equal]
  have notFar : ¬ (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    intro late
    have far : row.tw_at_far = true := late.2
    simp [late.1, far] at htw_far_f
  have hrow1 : ∃ row1,
      TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row1 ∧
      TwLiveStep row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) := by
    by_cases hw : row.incarnation.timers.wake.val ≤ now1.val ∧
        row.incarnation.timers.wake.val < seq.FAR.val
    · obtain ⟨row1, hr1, rest⟩ := tick_timeWait_live_step
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now1 htw hnot_tw hnot_idle hidle_ut farRto noProbe hka_far hwake0
      refine ⟨row1, ?_, rest⟩
      rw [TcpLayerTickRowForTake.tickRun_due _ _ _ _ row now1 row1 (Or.inl hw), clock]
      exact hr1
    · have quiet := TcpLayerTickRowForTake.tickRun_quiet
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now1 hw notFar
      rw [clock] at quiet
      exact ⟨{ row with now := now1 }, quiet,
        { pres := TwPreserved.with_clock now1 row.owes htw
          owes_mono := id, ack_owed_mono := id, ack_owed_origin := Or.inl, retx_eq_or_far := Or.inl rfl,
          ack_eq_or_owed := Or.inl rfl, persist_eq_or_far := Or.inl rfl,
          idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩, wake_eq := hwake0,
          timer_hold_imp := id, timer_hold_mono := id, cold_def_eq := rfl, cold_sound := id,
          times_le := fun ha hb hc hle => ⟨ha.trans hle, hb.trans hle, hc.trans hle⟩,
          probes_le := le_refl _, same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
        hka_far, rfl, rfl, hnot_tw, hnot_idle⟩
  obtain ⟨row1, run, hst1, hka1, hut1, hid1, hntw1, hnidl1⟩ := hrow1
  obtain ⟨hcnt1, hrow_upd1⟩ := hupd row1
  have hrep_eq : row1.reports.pending = row.reports.pending := by rw [hst1.pres.reports]
  have hadv_eq : row1.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed :=
    congrArg conn.RetransLimits.negative_advice_owed hst1.pres.retrans
  have hState : row1.incarnation.state = .TimeWait := hst1.pres.state
  refine ⟨row1, back (some row1), ?_, hst1, hka1, hut1, hid1, hntw1, hnidl1,
    hcnt1, by simpa using hrow_upd1 at_, fun j hj => by simpa [hj] using hrow_upd1 j⟩
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now1 row row1 back hrm run,
    TcpLayerTickRowForTake.raiseFlags_of_raised row1 { s with rows := back (some row1) }
      (fun h => hrep_sound (hrep_eq ▸ h)) (fun h => hadv_sound (hadv_eq ▸ h)), hState]
  rfl

/-- The retained donor's whole arrival against the host before it. The donor row
runs its wake check and the open-row receive under the offer the host read; the
received row starts its wait for the window and is written to slot `i`, and the host owes reports when the row does. A
segment the donor discards leaves the row as its wake check left it. -/
theorem _root_.TcpLayerTopCloseArriveHandoff.RetainedTimeWait.donor_run
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {input : Bl} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (frame : RetainedTimeWait mem laws config key cookieKey deviceMtu s cs l h now input i row inc)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (timing : NotBeforeInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (state : row.state = .TimeWait)
    (notDue : isTimeWaitDue row (effNow s now) = false)
    (notIdle : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ (effNow s now).val))
    (farRto : row.incarnation.timers.retransmit = seq.FAR) :
    ∃ live after rowsFinal,
      TwLiveStep row live (effNow s now) ∧
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst live frame.decoded frame.seg frame.bytes frame.ce
        frame.offers = ok (arrive.Reply.None, after) ∧
      (TcpLayerTier1.timeWaitDonorDiscards live frame.seg frame.offers = true → after = live) ∧
      Tcp.arrive_ready mem s now input = ok (.Done,
        { s with
          clock := effNow s now,
          rows := rowsFinal,
          reports_owed := if after.reports.pending then true else s.reports_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rowsFinal =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal i =
        ok (some (TcpEffect.waitedRow after)) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      (after.incarnation.state ≠ .Closed → after.incarnation.wait_v6 = row.incarnation.wait_v6) := by
  obtain ⟨start, stepped, ticked, proto, dg, src, dst, net, bytes, syns, ce, decoded, seg, offers,
    events, transport, addresses, network, payload, readSyns, readCe, startHost, sameRows, startSlot,
    quietEvents,
    decode, segment, keep, clockRead, find, tick, atClock, preserved, live, related, reads', rows',
    timing', due', records, clockTime, atEvents, onTime, notDue', retained, publicRun⟩ := frame
  dsimp only
  obtain ⟨R0, rfl⟩ : ∃ R0, start = { s with rows := R0 } := ⟨start.rows, startHost⟩
  let clock : U64 := effNow s now
  let clocked : Tcp M Bf Rn Rw Ow := { s with clock := clock, rows := R0 }
  have tick' : Tcp.tick_row_for_take mem clocked i clock = ok (false, stepped) := tick
  -- the row before the arrival
  have four : HasFourTuple row.state := by rw [state]; trivial
  have slot := active.slot
  have wf := (rows.slot_wf i row slot).connected four
  obtain ⟨_, _, _, keepAlive, idleEq, recvFin, _, issLtUna, _⟩ :=
    timeWait_send_facts reads rows timing active state
  have hirs_lo := wf.irs_min
  have hirs_nxt := wf.irs_le_next
  have hnxt_edge := wf.next_le_edge
  have hedge_lim := wf.edge_lt_limit
  have hW_le := wf.window_limit
  have hsh := wf.send_shift_le
  have huna_nxt := wf.una_le_next
  have hnxt_max := wf.next_le_max
  have hmax_lim := wf.max_lt_limit
  have hB : 4294967296 ≤ row.recv.next.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    omega
  have noProbe := TcpLayerTopCloseArriveTimeWait.timeWait_not_probing reads rows timing active state
  have wake0 := timing.timers_wake_eq i row slot
  have clockLe : s.clock.val ≤ clock.val := by
    show s.clock.val ≤ (effNow s now).val
    have value := TcpLayerStepClock.effNow_val s now
    omega
  have rowNow : row.now.val ≤ clock.val := (rel.clock_inv.row_now_le i row slot).trans clockLe
  have notIdleTimer : ¬ (row.timers.idle.val < seq.FAR.val ∧ row.timers.idle.val ≤ clock.val) := by
    rw [idleEq]; exact notIdle
  have reportsSound : row.reports.pending = true → clocked.reports_owed = true := by
    intro pending
    change s.reports_owed = true
    cases owed : s.reports_owed
    · rw [rel.host_queue.reports_owed_sound owed i row slot] at pending
      cases pending
    · rfl
  have adviceSound : row.retrans.negative_advice_owed = true → clocked.advice_owed = true := by
    intro pending
    change s.advice_owed = true
    cases owed : s.advice_owed
    · rw [rel.host_queue.advice_owed_sound owed i row slot] at pending
      cases pending
    · rfl
  have startRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row clocked.rows i =
      ok (some row) := by
    obtain ⟨_, _, _, read⟩ := startSlot
    exact read
  -- the host tick
  obtain ⟨row1, rows1, tickRun, hostStep, keepAlive1, timeout1, idle1, notDue1, notIdle1, count1,
    read1, other1⟩ :=
    tick_row_for_take_timeWait_live_step mem laws clocked i row clock startRead state rowNow notDue
      notIdleTimer idleEq farRto noProbe keepAlive wake0 reportsSound adviceSound
  obtain rfl : stepped = { clocked with rows := rows1 } :=
    ((Prod.mk.inj (Result.ok_injective (tick'.symm.trans tickRun))).2)
  obtain rfl : ticked = row1 := by
    obtain ⟨_, _, _, read⟩ := live.slot
    exact Option.some.inj (Result.ok_injective (read.symm.trans read1))
  -- the donor's own receive
  obtain ⟨_, _, _, headerSize, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨_, maxLength, _, _, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨seg', segment', _, _, _, _, _, _, textLength, _⟩ := seg_of_spec decoded bytes headerSize
  obtain rfl : seg = seg' := Result.ok_injective (segment.symm.trans segment')
  have textLe : seg.text.val ≤ 65535 := by omega
  have farRto1 : ticked.incarnation.timers.retransmit = seq.FAR :=
    hostStep.retx_eq_or_far.elim (·.trans farRto) id
  obtain ⟨liveRow, after, rowTick, rowStep, future, arrived, discarded⟩ :=
    time_wait_donor_receive mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ticked decoded seg bytes ce offers clock
      hostStep.pres.state hostStep.pres.now
      (by rw [hostStep.pres.recv]; exact recvFin)
      (by rw [hostStep.pres.recv]; exact hB)
      (by rw [hostStep.pres.recv]; omega)
      (by rw [hostStep.pres.recv]; exact hW_le)
      (by rw [hostStep.pres.send]; exact wf.iss_le_una) (by rw [hostStep.pres.send]; omega)
      (by rw [hostStep.pres.agreed]; exact hsh)
      textLe notDue1 notIdle1 (idle1.trans (idleEq.trans timeout1.symm)) farRto1
      (TcpLayerTopCloseArriveTimeWait.timeWait_not_probing reads' rows' timing' live hostStep.pres.state) keepAlive1
      hostStep.wake_eq
  -- the host run
  obtain ⟨old, back, readAgain, changeRow⟩ := laws.rows.1 rows1 i
  obtain rfl : old = some ticked := Result.ok_injective (readAgain.symm.trans read1)
  have steppedRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      ({ clocked with rows := rows1 } : Tcp M Bf Rn Rw Ow).rows i = ok (some ticked) := read1
  have noReset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem
    { clocked with rows := rows1 } i ticked seg steppedRead
    (.inl (by rw [hostStep.pres.state]; trivial))
  have tickedState : ticked.incarnation.state = .TimeWait := hostStep.pres.state
  have noSynReset : Tcp.syn_would_owe_reset mem { clocked with rows := rows1 } i seg
      decoded.options.mss net deviceMtu = ok false := by
    rw [TcpLayerArriveSynMtu.syn_would_owe_reset_quiet mem steppedRead
      (by rw [tickedState]; exact conn.State.noConfusion) seg decoded.options.mss net deviceMtu 0#u32,
      TcpEffect.syn_would_owe_reset_at_zero,
      TcpLayerTier1.opening_syn_would_owe_reset_spec mem { clocked with rows := rows1 } i ticked seg
      decoded.options.mss steppedRead (by rw [tickedState]; exact conn.State.noConfusion)]
    simp only [tickedState, Bool.and_false]
  have result := TcpLayerTakeGeneralRowQuiet.row_quiet_with_mtu mem clockRead decode segment keep find
    tick retained ((owedLaw laws).as_ref _) (fun _ => ⟨noReset, noSynReset⟩) changeRow laws.rows
    ((arrive_row_with_mtu_time_wait_reduce
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ticked liveRow clocked.key (micros := clocked.micros) decoded seg bytes net ce offers clock deviceMtu
          hostStep.pres.now
      rowStep.pres.state future rowTick).trans (by rw [arrived, TcpEffect.thenWaits_ok]))
    (by rw [tickedState]; exact conn.State.noConfusion)
  obtain ⟨count2, read2⟩ := laws.rows.2.1 rows1 i ticked back changeRow (TcpEffect.waitedRow after)
  have final :
      (if (TcpEffect.waitedRow after).reports.pending then
          ({ ({ clocked with rows := rows1 } : Tcp M Bf Rn Rw Ow) with
            rows := back (some (TcpEffect.waitedRow after)), reports_owed := true } : Tcp M Bf Rn Rw Ow)
        else { ({ clocked with rows := rows1 } : Tcp M Bf Rn Rw Ow) with
          rows := back (some (TcpEffect.waitedRow after)) }) =
      { s with
        clock := clock,
        rows := back (some (TcpEffect.waitedRow after)),
        reports_owed := if after.reports.pending then true else s.reports_owed } := by
    change (if after.reports.pending then _ else _) = _
    cases after.reports.pending <;> rfl
  rw [final] at result
  refine ⟨liveRow, after, back (some (TcpEffect.waitedRow after)), hostStep.trans rowStep, arrived, discarded,
    publicRun _ _ result, ?_, ?_, ?_, ?_⟩
  · exact count2.trans (count1.trans sameRows.1)
  · simpa using read2 i
  · intro j different
    have changed := read2 j
    simp only [different, ↓reduceIte] at changed
    exact changed.trans ((other1 j different).trans (sameRows.2 j))
  · intro openRow
    have liveState : liveRow.incarnation.state = .TimeWait := rowStep.pres.state
    have synchronized : TcpEffect.Synchronized liveRow.incarnation.state := by
      rw [liveState]
      exact ⟨nofun, nofun, nofun, nofun⟩
    exact ((TcpEffect.arrive_open_with_waiter arrived).active_waits synchronized openRow).trans
      (hostStep.trans rowStep).pres.marker

#print axioms tick_row_for_take_timeWait_live_step
#print axioms TcpLayerTopCloseArriveHandoff.RetainedTimeWait.donor_run

end TcpLayerTopCloseArriveTwClassify
