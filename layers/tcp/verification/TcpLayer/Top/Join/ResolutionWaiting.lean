import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.SetPathFrame
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Plus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.TimerResetColdFallbackPlus

/-! Mark the prepared TCP connection and then take the ordinary TCP
deferral, retaining the new resolution token in the joined history. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

private theorem recordDeferred
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s log (h ++ [.deferred (callTime now)]) :=
  { related with kept := ⟨related.kept.allowed,
      by simpa [tookBelow_append, tookBelow, tcpReading] using related.kept.below,
      by simpa [tookAbove_append, tookAbove] using related.kept.above,
      by simpa using related.kept.up,
      by simpa using related.kept.down⟩ }

/-- Mark the prepared connection and retain its token after deferral. The
prepare proof supplies the plan facts independently of the history to which
the caller is adding the waiting event. -/
theorem timerRowWaiting_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l es after : List (CallsEv Msg)} {prior h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header Rd} {at_ : Usize}
    (token : U64)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (planReady : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) prior)
    (ready : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' after h) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ marked deferred trace,
      (tcpTakes mem).LayerInst.waiting_for_v6 s' token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok deferred ∧
      (∃ retained, SlotSome mem deferred at_ retained ∧ retained.incarnation.wait_v6 = token ∧
        CallsEv.deferred (effNow s' now).val (slotRecordId at_ retained) ∈ trace) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu deferred (after ++ trace)
        (h ++ [.deferred (callTime now)]) ∧
      r.At (r.clock after now) trace ∧ OnTime r after trace (r.clock after now) (r.clock after now) ∧
      ∀ i row, i ≠ at_ → (SlotSome mem deferred i row ↔ SlotSome mem s' i row) := by
  obtain ⟨sameTime, row, slot, live, rowClock, seated, _⟩ :=
    TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts before.toRel prepared selected
  obtain ⟨chosen, chosenSlot, chosenReady, _, span, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ before.toRel prepared selected planReady.toRel
  have sameRow : chosen = row := by
    obtain ⟨_, _, _, chosenRead⟩ := chosenSlot
    obtain ⟨_, _, _, rowRead⟩ := slot
    exact Option.some.inj (Library.ok_inj (chosenRead.symm.trans rowRead))
  subst chosen
  have flags := TcpLayerTopTimersRowEmitResidual.prepare_row_flag_facts laws now hd at_ row
    prepared selected slot
  obtain ⟨clockRead, closing⟩ :=
    TcpLayerTopTimersRowTwLive.prepare_row_tw_live before.toRel prepared selected
  have closing' : DeferredTwLive (effNow s' now) row := by
    rw [clockRead]
    exact closing row slot
  have slotFields := slot
  obtain ⟨count, countRead, inBounds, readRow⟩ := slotFields
  obtain ⟨out, run, shape, counted, rowRead⟩ :=
    TcpEffect.waiting_v6_row mem laws.rows s' token selected readRow
  let marked : Tcp M Bf Rn Rw Ow := { s' with rows := out.rows }
  let row' : conn.Conn Bf Rn := { row with incarnation.wait_v6 := token }
  have runMark : (tcpTakes mem).LayerInst.waiting_for_v6 s' token = ok marked := run.trans
    (congrArg ok shape)
  have newRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row out.rows at_ =
      ok (some row') := by rw [rowRead, ite_eq_left rfl]
  have newSlot : SlotSome mem marked at_ row' :=
    ⟨count, counted.trans countRead, inBounds, newRead⟩
  obtain ⟨cs, reads, rows, notBefore, due⟩ := ready.witness
  have four : HasFourTuple row.state := chosenReady.live
  obtain ⟨inc, last, _, _⟩ := ((rows.1.slot_wf at_ row slot).connected four).matched
  obtain ⟨priorLog, selectedLog⟩ := List.getLast?_eq_some_iff.mp last
  have path := rows.path slot last
  obtain ⟨nextRows, records, nextNotBefore, nextDue, nextClock, queue⟩ :=
    TcpLayerSizeRefusal.sendFields_frame (t2 := out.rows) none (some token) slot newRead
      counted (fun j different => by rw [rowRead, ite_eq_right different])
      selectedLog four { path with } reads rows.1 rows.2 notBefore due ready.clock_inv ready.host_queue
  have markedRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu marked after h :=
    { ready with
      witness := ⟨cs, reads, ⟨nextRows, records⟩, nextNotBefore, nextDue⟩
      clock_inv := nextClock
      host_queue := queue }
  obtain ⟨deferred, trace, deferredCall, kept, atTime, onTime, recordsDefer⟩ :=
    TcpLayerTopRowsInvPlusPrepare.deferred_row_plus now at_ row' markedRel selected newSlot
      live rowClock sameTime closing' seated { flags with } span
  obtain ⟨armed, arm, armedShape⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row' marked.built.plan (effNow marked now)
  obtain ⟨table, turn, native, countAfter, _, rowsAfter⟩ :=
    TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows marked now at_ row' armed
      count selected (counted.trans countRead) inBounds newRead arm
  have exactDeferred : Tcp.deferred_chosen mem marked now = ok deferred := deferredCall
  have tableRead := congrArg (fun next : Tcp M Bf Rn Rw Ow => next.rows)
    (Library.ok_inj (exactDeferred.symm.trans native))
  have waiting : ∃ retained, SlotSome mem deferred at_ retained ∧ retained.incarnation.wait_v6 = token ∧
      CallsEv.deferred (effNow s' now).val (slotRecordId at_ retained) ∈ trace := by
    refine ⟨TcpLayerTopTimersChosen.deferRow armed, ⟨count, ?_, inBounds, ?_⟩, ?_, ?_⟩
    · rw [tableRead]
      exact countAfter
    · rw [tableRead, rowsAfter, ite_eq_left rfl]
    · rcases armedShape with shape | ⟨_, _, _, _, shape, _, _⟩ <;> (rw [shape]; rfl)
    · have sameId : slotRecordId at_ (TcpLayerTopTimersChosen.deferRow armed) = slotRecordId at_ row' := by
        rcases armedShape with shape | ⟨_, _, _, _, shape, _, _⟩ <;> (rw [shape]; rfl)
      rw [sameId]
      exact recordsDefer
  have countAfterRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count deferred.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows := by
    rw [tableRead, countAfter, countRead]
  have otherRead (i : Usize) (different : i ≠ at_) :
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row deferred.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i := by
    rw [tableRead, rowsAfter, ite_eq_right different]
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row out.rows i = _
    rw [rowRead, ite_eq_right different]
  exact ⟨marked, deferred, trace, runMark, deferredCall, waiting,
    recordDeferred now kept, atTime, onTime, fun i other different => by
      unfold SlotSome
      rw [countAfterRead, otherRead i different]⟩

/-- The active TCP side of the transport pair records a wait on the request
that its prepare actually returned. The ordinary prepare proof supplies the
planning invariant without changing the operator's joined history. -/
theorem tcp_waiting_plus
    (prepareKeeps : ∀ {s log history} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log history →
      ∃ out next trace, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ trace) history)
    {start offered : Tcp M Bf Rn Rw Ow} {beforeHistory history : List LayerEv} {readyLog : List (CallsEv Msg)} {now : U64}
    {header : fictionet_core.layer.Header Rd} (token : U64)
    (before : ∃ log, TcpTopInvPlus mem laws config key cookieKey deviceMtu start log beforeHistory)
    (prepared : (tcpTakes mem).LayerInst.prepare start now = ok (some header, offered))
    (ready : TcpTopInvPlus mem laws config key cookieKey deviceMtu offered readyLog history) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ marked deferred,
      (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok deferred ∧
      ∃ events, TcpTopInvPlus mem laws config key cookieKey deviceMtu deferred (readyLog ++ events)
        (history ++ [.deferred (callTime now)]) ∧
        r.At (r.clock readyLog now) events ∧
        OnTime r readyLog events (r.clock readyLog now) (r.clock readyLog now) ∧
        match offered.prepared with
        | .Row index =>
          (∃ row, SlotSome mem deferred index row ∧ row.incarnation.wait_v6 = token ∧
            CallsEv.deferred (effNow offered now).val (slotRecordId index row) ∈ events) ∧
          (∀ i row, i ≠ index → (SlotSome mem deferred i row ↔ SlotSome mem offered i row))
        | .Reset => deferred.rows = offered.rows
        | .Nothing => False := by
  obtain ⟨beforeLog, initial⟩ := before
  cases selected : offered.prepared with
  | Nothing =>
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem start now = _ at prepared
    rw [TcpEffect.Tcp.layer_prepare_eq] at prepared
    obtain ⟨⟨out, choice⟩, _, result⟩ := Library.bind_ok_inv prepared
    simp only [uncurry_apply_pair] at result
    cases out with
    | none => cases (Library.ok_pair_inj result).1
    | some len =>
      cases chosen : choice.prepared with
      | Nothing => rw [chosen] at result; cases (Library.ok_pair_inj result).1
      | Reset =>
        rw [chosen] at result
        obtain ⟨_, _, result⟩ := Library.bind_ok_inv result
        obtain ⟨_, _, result⟩ := Library.bind_ok_inv result
        obtain ⟨_, _, result⟩ := Library.bind_ok_inv result
        rw [← (Library.ok_pair_inj result).2, chosen] at selected
        cases selected
      | Row i =>
        rw [chosen] at result
        obtain ⟨row, _, result⟩ := Library.bind_ok_inv result
        cases row with
        | none => cases (Library.ok_pair_inj result).1
        | some row =>
          simp only [lift, bind_ok] at result
          obtain ⟨⟨_, _⟩, _, result⟩ := Library.bind_ok_inv result
          simp only [uncurry_apply_pair] at result
          obtain ⟨_, _, result⟩ := Library.bind_ok_inv result
          rw [← (Library.ok_pair_inj result).2] at selected
          cases selected
  | Reset =>
    obtain ⟨_, _, _, deferred, trace, calls, kept, atTime, onTime⟩ :=
      TcpLayerTopRowsInvPlusPrepare.resetAfterPrepare_plus now header initial prepared selected ready
    refine ⟨offered, deferred, ?_, calls, trace, recordDeferred now kept, atTime, onTime, ?_⟩
    · change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem offered token = _
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
      rw [selected]
    · exact (TcpLayerTopTimersChosen.deferred_chosen_reset_frame mem offered now selected calls).1
  | Row index =>
    obtain ⟨out, next, trace, run, planReady⟩ := prepareKeeps now initial
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans prepared)
    obtain ⟨marked, deferred, written, wait, defer, witness, kept, atTime, onTime, other⟩ :=
      timerRowWaiting_plus token initial prepared selected planReady ready
    refine ⟨marked, deferred, wait, defer, written, kept, atTime, onTime, witness, other⟩

#print axioms timerRowWaiting_plus
#print axioms tcp_waiting_plus

end TcpLayerTopJoin
