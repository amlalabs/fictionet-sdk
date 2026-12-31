import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Inputs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.PersistMoved
import TcpLayer.Lemmas.Timers.OfferRow.PlanRowResumed
import TcpLayer.Lemmas.Timers.OfferRow.ResumeTotal
import TcpLayer.Lemmas.NothingLeft.FinSent
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvWaited
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts

/-! # A slot whose row waited for the window (`resumed_row`)

`plan_row` first lets the row wait on (`resume_wait`). The row that leaves is a row the slot may hold: the log
stays, and `plan_row` plans it as it plans the row before. So the offer is proved from the row that waited. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A SYN still unsent keeps `resume_wait` from changing the row. -/
private theorem unsent_syn_waits_not {row waited : conn.Conn Bf Rn} {clk : U64}
    (inputs : OfferRowPlusInputs row clk)
    (una : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss)
    (wait : output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok waited)
    (unsent : TcpEffect.synUnsent row = true) : waited = row := by
  obtain ⟨isn, syn, max⟩ : row.isn = .Due ∧ (row.state = .SynSent ∨ row.state = .SynReceived) ∧
      row.send.max = row.send.iss := by
    unfold TcpEffect.synUnsent at unsent
    split at unsent
    · rename_i isn
      split at unsent
      · rename_i state; exact ⟨isn, .inl state, of_decide_eq_true unsent⟩
      · rename_i state; exact ⟨isn, .inr state, of_decide_eq_true unsent⟩
      · cases unsent
    · cases unsent
  exact Library.ok_inj (wait.symm.trans
    (TcpLayerTopTimersOfferRow.resume_wait_unacked (una syn) (inputs.seatNoHandoff isn syn max)))

/-- A host whose slot `i` was given a row that owes a segment may be given the row that waited instead. -/
theorem resumed_row {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {clk : U64}
    (oldSlot : SlotSome mem s i old)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some old, back))
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with rows := back (some row) } l h)
    (owes : row.owes = true) (noReset : row.reset = .None) (atClock : row.now = s.clock)
    (inputs : SlotSome mem { s with rows := back (some row) } i row → OfferRowPlusInputs row clk) :
    ∃ waited, output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst waited = ok waited ∧
      waited.owes = true ∧ waited.reset = .None ∧ waited.now = s.clock ∧
      waited.incarnation.congestion = row.incarnation.congestion ∧
      (∀ at_, ProbePast at_ row → ProbePast at_ waited) ∧
      (∀ key micros built, plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros built s.clock =
        plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst waited key micros built s.clock) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with rows := back (some waited) } l h ∧
      SlotSome mem { s with rows := back (some waited) } i waited ∧
      ∃ back', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (back (some waited)) i =
        ok (some waited, back') := by
  have written (new : conn.Conn Bf Rn) := TcpLayerTopTimersProgress.offer_slot_update mem (laws := laws) (row := new) mutable
  have placed (new : conn.Conn Bf Rn) : SlotSome mem { s with rows := back (some new) } i new := by
    obtain ⟨count, counted, inside, _⟩ := oldSlot
    exact ⟨count, (written new).count.trans counted, inside, (written new).at_row⟩
  have slot := placed row
  replace inputs := inputs slot
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  obtain ⟨waited, wait⟩ :=
    TcpLayerTopTimersOfferRow.resume_wait_total reads rows.1 notBefore slot owes noReset
  have synced := rows.1.syn_una_iss_sync i row slot
  have plans := fun key micros built => TcpLayerTopTimersOfferRow.plan_row_resumed (key := key) (micros := micros)
    (built := built) atClock wait
    (unsent_syn_waits_not inputs (fun syn => (synced (by rcases syn with st | st <;> rw [st] <;> trivial)).1 syn) wait)
  have settled := TcpLayerTopTimersOfferRow.resume_wait_settled wait
  -- A segment the layer below put off was put off at a time in the log.
  have retry (four : HasFourTuple row.state) (idle : row.send.una = row.send.max)
      (deferred : row.retrans.first_handoff = .Deferred) : row.retrans.retry_since.val ≤ row.now.val := by
    obtain ⟨inc, last, matched, -⟩ := ((rows.1.slot_wf i row slot).connected four).matched
    obtain ⟨o, origin, -, since, -⟩ := ((rows.recovery slot last).handoff_sync four idle).1 deferred
    rw [← since, atClock]
    exact TcpLayerTopTimersRtoRfc.deferred_origin_time_le
      (TcpLayerTopRecoverable.entries_time_le_of_hostReads reads H.clock_inv.host_time_le matched.in_names inc
        (List.mem_of_getLast? last)) o origin
  have past := fun at_ (past : ProbePast at_ row) => past.resumed wait
  have sooner := ((TcpEffect.resume_wait_effect _ _ _ _ _ _).mp wait).sooner
  obtain ⟨persist, wake, rfl⟩ := TcpEffect.resume_wait_shape wait
  have up := (written row).replaced (written { row with incarnation.timers := { row.timers with persist, wake } })
  obtain ⟨_, back', read, mutable'⟩ := laws.rows.1
    (back (some { row with incarnation.timers := { row.timers with persist, wake } })) i
  rw [(placed _).choose_spec.2.2] at read
  obtain rfl := Library.ok_inj read
  refine ⟨_, settled, owes, noReset, atClock, rfl, past, plans, ?_, placed _, back', mutable'⟩
  exact persist_moved (s := { s with rows := back (some row) }) (now := row.now) H.toRel reads rows
    notBefore due slot up le_rfl
    (sooner.imp (congrArg fun kept : conn.Conn Bf Rn => kept.timers.persist) fun ⟨_, acked, _⟩ => acked) past
    (TcpLayerTopTimersOfferRow.slotInv_resume_wait
      (TcpLayerTopTimersTickSlot.slotInv_of_invs H.clock_inv H.host_queue rows.1 notBefore due slot)
      owes noReset retry (TcpLayerNothingLeft.fin_sent_lt_max reads rows.1 slot) wait)

#print axioms resumed_row

end TcpLayerTopRowsInvPlusPrepare
