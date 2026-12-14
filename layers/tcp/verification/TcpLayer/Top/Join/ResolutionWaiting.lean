import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.SetPathFrame
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Plus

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

theorem timerRowWaiting_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header Rd} {at_ : Usize}
    (token : U64)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (ready : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h) :
    ∃ marked deferred trace,
      (tcpTakes mem).LayerInst.waiting_for_v6 s' token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok deferred ∧
      (∃ retained, SlotSome mem deferred at_ retained ∧ retained.incarnation.wait_v6 = token) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu deferred (l ++ es ++ trace)
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨sameTime, row, slot, live, rowClock, seated, _⟩ :=
    TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts before.toRel prepared selected
  obtain ⟨chosen, chosenSlot, chosenReady, _, span, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ before.toRel prepared selected ready.toRel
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
    TcpLayerSizeRefusal.sendFields_frame (t2 := out.rows) ⟨none, some token⟩ slot newRead
      counted (fun j different => by rw [rowRead, ite_eq_right different])
      selectedLog four { path with } reads rows.1 rows.2 notBefore due ready.clock_inv ready.host_queue
  have markedRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu marked (l ++ es) h :=
    { ready with
      witness := ⟨cs, reads, ⟨nextRows, records⟩, nextNotBefore, nextDue⟩
      clock_inv := nextClock
      host_queue := queue }
  obtain ⟨deferred, trace, deferredCall, kept, _, _⟩ :=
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
  have waiting : ∃ retained, SlotSome mem deferred at_ retained ∧ retained.incarnation.wait_v6 = token := by
    refine ⟨TcpLayerTopTimersChosen.deferRow armed, ⟨count, ?_, inBounds, ?_⟩, ?_⟩
    · rw [tableRead]
      exact countAfter
    · rw [tableRead, rowsAfter, ite_eq_left rfl]
    · rcases armedShape with shape | ⟨_, _, _, _, shape, _, _⟩ <;> (rw [shape]; rfl)
  refine ⟨marked, deferred, trace, runMark, deferredCall, waiting, { kept with kept := ?_ }⟩
  exact ⟨kept.kept.allowed,
    by simpa [tookBelow_append, tookBelow, tcpReading] using kept.kept.below,
    by simpa [tookAbove_append, tookAbove] using kept.kept.above,
    by simpa using kept.kept.up,
    by simpa using kept.kept.down⟩

#print axioms timerRowWaiting_plus

end TcpLayerTopJoin
