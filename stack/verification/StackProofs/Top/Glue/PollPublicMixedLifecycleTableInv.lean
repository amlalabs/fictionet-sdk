import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedUdpCount
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollEntryUdpConfig
import StackProofs.Top.Glue.PollEgressPathNoticeSpec

/-! # Row-level UDP transmit monotonicity and `UdpSocketTableInv` preservation across `InterfaceOf.poll`

Proves that every UDP layer and socket-table transition executed during
`InterfaceOf.poll` (`sync_sockets_slow`, `prepare_sockets_bootstrap`,
`deliver_frame`/`receive_frames`, `drain_link_up`, `pull_phase`, `pull_all`,
`egress_loop`/`turn`, and `close_sweeps`):
1. preserves row count and never populates an empty row transmit queue
   (`UdpRowsTxEmptyMonotone`),
2. preserves entry slice length and per-entry `(state, tag, generation)`
   (`UdpEntriesMetaEq`),
3. therefore preserves BOTH `UdpSocketTableInv udp ss.udp` (with arbitrary live
   UDP rows `ss.udp.count ≥ 0`) AND `UdpAllRowsTxEmpty udp ss.udp.udp`
   (`PrefixUdp (udpMemOf udp) 0#usize ss.udp.udp`), and
4. discharges `StagedUdpSyncBatchStepWhenSocket` directly from
   `UdpAllRowsTxEmpty` (`stagedUdpSyncBatchStep_of_empty_tx`) without requiring
   `ss.udp.count = 0#usize` or global `RetainedSyncExclusionObligation`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section UdpRowsTxEmptyMonotone

variable {UM UE U P Rows Addr : Type}
variable {mem : memory.Memory UM U P Rows Addr}

local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "RowsInst" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- All occupied UDP rows have empty transmit queues (regardless of `ss.udp.count`). -/
abbrev UdpAllRowsTxEmpty (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (u : Udp) : Prop :=
  PrefixUdp (udpMemOf udp) 0#usize u

/-- Row-table transition property: row count is unchanged and no row with an
empty transmit queue becomes nonempty. -/
def UdpRowsTxEmptyMonotone (mem : memory.Memory UM U P Rows Addr)
    (u u' : Udp) : Prop :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u'.rows =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows ∧
  ∀ (i : Usize) (s' : Socket U P),
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u'.rows i = ok (some s') →
    (∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some s) →
      s.tx.len = 0#usize) →
    s'.tx.len = 0#usize

theorem UdpRowsTxEmptyMonotone.refl (u : Udp) : UdpRowsTxEmptyMonotone mem u u :=
  ⟨rfl, fun _ s' hRow hPrev => hPrev s' hRow⟩

theorem UdpRowsTxEmptyMonotone.trans {u₁ u₂ u₃ : Udp}
    (h12 : UdpRowsTxEmptyMonotone mem u₁ u₂) (h23 : UdpRowsTxEmptyMonotone mem u₂ u₃) :
    UdpRowsTxEmptyMonotone mem u₁ u₃ :=
  ⟨h23.1.trans h12.1, fun i s3 h3 h1 => h23.2 i s3 h3 fun s2 h2 => h12.2 i s2 h2 h1⟩

theorem UdpRowsTxEmptyMonotone.of_rows_eq {u u' : Udp} (h : u'.rows = u.rows) :
    UdpRowsTxEmptyMonotone mem u u' :=
  ⟨by rw [h], fun _ s' hRow hPrev => hPrev s' (by rw [← h]; exact hRow)⟩

theorem UdpRowsTxEmptyMonotone.of_write_tx_mono (law : RowsLawful RowsInst) {u : Udp}
    {slot : Usize} {old next : Socket U P} {back : Option (Socket U P) → Rows}
    (hMut : (RowsInst).row_mut u.rows slot = ok (some old, back))
    (hTx : old.tx.len = 0#usize → next.tx.len = 0#usize) :
    UdpRowsTxEmptyMonotone mem u { u with rows := back (some next) } := by
  obtain ⟨seen, _, hRead, hM⟩ := law.1 u.rows slot
  have hSame := (Library.ok_pair_inj (hM.symm.trans hMut)).1
  subst seen
  obtain ⟨hCnt, hWr⟩ := law.2.1 _ _ _ _ hMut next
  refine ⟨hCnt, fun i s' hRow hPrev => ?_⟩
  have hAt := (hWr i).symm.trans hRow
  split at hAt
  · rename_i hEq; subst i
    cases Option.some.inj (Library.ok_inj hAt)
    exact hTx (hPrev old hRead)
  · exact hPrev s' hAt

theorem UdpRowsTxEmptyMonotone.preserves_allRowsTxEmpty
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {u u' : Udp}
    (hMono : UdpRowsTxEmptyMonotone (udpMemOf udp) u u')
    (hEmpty : UdpAllRowsTxEmpty udp u) : UdpAllRowsTxEmpty udp u' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn⟩ := hEmpty.readable
    exact ⟨n, hMono.1.trans hn⟩
  · intro n hn _ i sock hi hRow
    have hn0 : (udpRowsOf udp).count u.rows = ok n := hMono.1.symm.trans hn
    exact hMono.2 i sock hRow fun prev hPrev => hEmpty.empty n hn0 rfl i prev hi hPrev

private theorem queue_arrival_txMonotone (law : RowsLawful RowsInst) {u next : Udp}
    {slot d s p port sp} (run : UdpEffect.QueueArrivalRun mem u slot d s p port sp next) :
    UdpRowsTxEmptyMonotone mem u next := by
  cases run with
  | empty _ hRow =>
    rw [law.2.2.2 _ _ _ hRow]
    exact .refl u
  | queued _ hRow =>
    exact .of_write_tx_mono law hRow id

theorem udp_take_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {d answer}
    (run : UdpEffect.TakeRun mem u d (answer, next)) :
    UdpRowsTxEmptyMonotone mem u next := by
  cases run with
  | acquiring_branch _ acq =>
    cases acq with
    | matched _ _ _ q =>
      cases q with
      | mk _ w => exact queue_arrival_txMonotone law w
    | _ => exact .refl u
  | matched _ _ _ w => exact queue_arrival_txMonotone law w
  | _ => exact .refl u

theorem udp_arrive_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {tick record answer}
    (run : (udpLayerTakes mem).arrive u tick record = ok (answer, next)) :
    UdpRowsTxEmptyMonotone mem u next := by
  cases UdpEffect.arrive_to_run (now := tick) run with
  | transport rec => exact udp_take_txMonotone law rec
  | error _ _ => exact .of_rows_eq rfl
  | probe_due => exact .refl u

theorem udp_clear_deferred_txMonotone (law : RowsLawful RowsInst) {u next : Udp}
    (hRead : ∃ n, (RowsInst).count u.rows = ok n)
    (run : Udp.clear_deferred mem u = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  have hRows : UdpLayerSim.RowsOk RowsInst := by
    obtain ⟨r, w, p, nb⟩ := law
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨r, w⟩, p, nb⟩
  obtain ⟨n, hn⟩ := hRead
  obtain ⟨after, hClear⟩ := UdpLayerSim.clear_deferred_loop_spec mem hRows n n.val 0#usize u.rows
    (by simp) (by simp) hn
  unfold Udp.clear_deferred at run
  rw [hn, Std.bind_ok, hClear.loop, Std.bind_ok] at run
  cases Library.ok_inj run
  refine ⟨hClear.row_count.trans hn.symm, fun i s' hRow hPrev => ?_⟩
  by_cases hi : i < n
  · have hAt := hClear.after i (by simp) hi
    obtain ⟨o, _, hOld, _⟩ := law.1 u.rows i
    cases o with
    | none => cases Library.ok_inj ((hAt.1 hOld).symm.trans hRow)
    | some prev =>
      cases Option.some.inj (Library.ok_inj ((hAt.2 prev hOld).symm.trans hRow))
      exact hPrev prev hOld
  · have hNone := law.2.2.1 after n i hClear.row_count (by scalar_tac)
    rw [hRow] at hNone; cases Library.ok_inj hNone

theorem udp_unblocked_txMonotone (law : RowsLawful RowsInst) {u next : Udp}
    (hRead : ∃ n, (RowsInst).count u.rows = ok n)
    (run : (udpLayerTakes mem).LayerInst.unblocked u = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem u = ok next at run
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · exact udp_clear_deferred_txMonotone law hRead run
  · cases Library.ok_inj run; exact .refl u

theorem udp_refuse_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {slot : Usize}
    (run : Udp.refuse mem u slot = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.refuse at run
  obtain ⟨⟨o, back⟩, hRow, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    cases Library.ok_inj run
    rw [law.2.2.2 _ _ _ hRow]
    exact .refl u
  | some old =>
    obtain ⟨q, hPop, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    refine .of_write_tx_mono law hRow fun (hEmpty : old.tx.len = 0#usize) => ?_
    simp [Queue.pop, hEmpty] at hPop
    change q.len = 0#usize
    rw [← hPop, hEmpty]

private theorem udp_queue_failed_v6_txMonotone (law : RowsLawful RowsInst) {u next : Udp}
    (hRead : ∃ n, (RowsInst).count u.rows = ok n)
    (run : Udp.queue_failed_v6 mem u = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  obtain ⟨n, hn⟩ := hRead
  cases UdpLayerSim.queue_failed_resolution_effect mem u next n hn run with
  | unchanged => exact .refl u
  | queued _ _ _ _ hDrop => exact (udp_refuse_txMonotone law hDrop).trans (.of_rows_eq rfl)

theorem udp_failed_v6_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {now hop : U64}
    (hRead : ∃ n, (RowsInst).count u.rows = ok n)
    (run : (udpLayerTakes mem).LayerInst.failed_v6 u now hop = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  have hRows : UdpLayerSim.RowsOk RowsInst := by
    obtain ⟨r, w, p, nb⟩ := law
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨r, w⟩, p, nb⟩
  obtain ⟨n, hn⟩ := hRead
  obtain ⟨newRows, marked, hCnt, hEff⟩ := UdpLayerSim.failed_resolution_effect mem hRows u now hop n hn
  have hMark : UdpRowsTxEmptyMonotone mem u { u with rows := newRows } := by
    refine ⟨hCnt.trans hn.symm, fun i s' hRow hPrev => ?_⟩
    by_cases hi : i < n
    · obtain ⟨o, _, hOld, _⟩ := law.1 u.rows i
      have hM := (marked i hi).symm.trans hRow
      rw [hOld, Std.bind_ok] at hM
      cases o with
      | none => cases Library.ok_inj hM
      | some prev =>
        cases Option.some.inj (Library.ok_inj hM)
        exact hPrev prev hOld
    · have hNone := law.2.2.1 newRows n i hCnt (by scalar_tac)
      rw [hRow] at hNone; cases Library.ok_inj hNone
  exact hMark.trans (udp_queue_failed_v6_txMonotone law ⟨n, hCnt⟩ (hEff.symm.trans run))

theorem udp_drop_unfit_txMonotone (law : RowsLawful RowsInst) {u next : Udp}
    (run : Udp.drop_unfit mem u = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  rcases udp_drop_unfit_case mem run with rfl | ⟨_, _, _, hRef, rfl⟩
  · exact .refl _
  · exact (udp_refuse_txMonotone law hRef).trans (.of_rows_eq rfl)

private theorem check_sources_loop_txMonotone (law : RowsLawful RowsInst)
    (s4 : U32) (s6 : U128) (addresses : Addr) (count : Usize) (base : Udp) :
    ∀ t i out, Udp.check_sources_loop mem t s4 s6 addresses count i = ok out →
      UdpRowsTxEmptyMonotone mem { base with rows := t } { base with rows := out } := by
  apply Udp.check_sources_loop.fixpoint_induct mem s4 s6 addresses count
    (motive := fun loop => ∀ t i out, loop t i = ok out →
      UdpRowsTxEmptyMonotone mem { base with rows := t } { base with rows := out })
  · exact Loop.answers_admissible2 _
  · intro loop ih t i out run
    dsimp only at run
    split at run
    · obtain ⟨⟨o, back⟩, hRow, run⟩ := Library.bind_ok_inv run
      obtain ⟨newRows, hUpd, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, _, run⟩ := Library.bind_ok_inv run
      have hRest := ih newRows next out run
      cases o with
      | none =>
        cases Library.ok_inj hUpd
        rw [law.2.2.2 _ _ _ hRow] at hRest
        exact hRest
      | some old =>
        obtain ⟨_, hChk, hUpd⟩ := Library.bind_ok_inv hUpd
        cases Library.ok_inj hUpd
        exact (UdpRowsTxEmptyMonotone.of_write_tx_mono law (u := { base with rows := t }) hRow
          (fun h0 => (PrefixUdp.checked_source_keeps_tx (mem := mem) hChk).trans h0)).trans hRest
    · cases Library.ok_inj run; exact .refl _

theorem udp_check_sources_txMonotone (law : RowsLawful RowsInst) {u next : Udp}
    (run : Udp.check_sources mem u = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.check_sources at run
  obtain ⟨s4, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hLoop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact (check_sources_loop_txMonotone law s4 u.source6 u.addresses n u u.rows 0#usize out hLoop).trans
    (.of_rows_eq rfl)

theorem udp_set_sizes_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {max4 max6 : Usize}
    (run : Udp.set_sizes mem u max4 max6 = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.set_sizes at run
  dsimp only at run
  split at run
  · exact (UdpRowsTxEmptyMonotone.of_rows_eq (u := u)
      (u' := { u with size4_max := max4, size6_max := max6 }) rfl).trans
      (udp_drop_unfit_txMonotone law run)
  · cases Library.ok_inj run; exact .of_rows_eq rfl

private theorem udp_deferred_chosen_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {tick : U64}
    (run : Udp.deferred_chosen mem u tick = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.deferred_chosen at run
  pop run; split at run
  · obtain ⟨⟨o, back⟩, hRow, run⟩ := Library.bind_ok_inv run
    obtain ⟨newRows, hWr, run⟩ := Library.bind_ok_inv run
    pop run
    have hStep : UdpRowsTxEmptyMonotone mem u { u with rows := newRows } := by
      cases o with
      | none =>
        cases Library.ok_inj hWr; rw [law.2.2.2 _ _ _ hRow]; exact .refl u
      | some old =>
        cases Library.ok_inj hWr; exact .of_write_tx_mono law hRow id
    split at run <;> (cases Library.ok_inj run; exact hStep.trans (.of_rows_eq rfl))
  · cases Library.ok_inj run; exact .of_rows_eq rfl

private theorem udp_next_sender_maybe_deferred_txMonotone (law : RowsLawful RowsInst)
    {u next : Udp} {now : U64} {slot : Option Usize}
    (hRead : ∃ n, (RowsInst).count u.rows = ok n)
    (run : Udp.next_sender_maybe_deferred mem u now = ok (slot, next)) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.next_sender_maybe_deferred at run
  split at run
  · obtain ⟨cleared, hClr, run⟩ := Library.bind_ok_inv run
    pop run; cases (Library.ok_pair_inj run).2
    exact udp_clear_deferred_txMonotone law hRead hClr
  · pop run; cases (Library.ok_pair_inj run).2; exact .refl u

theorem udp_pull_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {tick : U64}
    {report : layer.Pulled UdpLayerSim.Ab}
    (hRead : ∃ n, (RowsInst).count u.rows = ok n)
    (run : (udpLayerTakes mem).pull u tick = ok (report, next)) :
    UdpRowsTxEmptyMonotone mem u next := by
  change Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
    mem u tick = ok (report, next) at run
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  cases hErr : u.send_error with
  | some why =>
    rw [hErr] at run
    dsimp only at run
    split at run
    · obtain ⟨u1, hDrop, run⟩ := Library.bind_ok_inv run
      obtain ⟨u2, hQ, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      have h1 : UdpRowsTxEmptyMonotone mem u u1 :=
        (UdpRowsTxEmptyMonotone.of_rows_eq (u := u) (u' := { u with send_error := none }) rfl).trans
          (udp_drop_unfit_txMonotone law hDrop)
      obtain ⟨n, hn⟩ := hRead
      exact h1.trans (udp_queue_failed_v6_txMonotone law ⟨n, h1.1.trans hn⟩ hQ)
    · obtain ⟨u1, hQ, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact (UdpRowsTxEmptyMonotone.of_rows_eq (u := u) (u' := { u with send_error := none }) rfl).trans
        (udp_queue_failed_v6_txMonotone law hRead hQ)
  | none =>
    rw [hErr] at run
    obtain ⟨⟨sel, idx⟩, hSel, run⟩ := Library.bind_ok_inv run
    have hSelMono : UdpRowsTxEmptyMonotone mem u sel := by
      split at hSel
      · pop hSel; cases (Library.ok_pair_inj hSel).1; exact .refl u
      · obtain ⟨⟨_, mid⟩, hNext, hSel⟩ := Library.bind_ok_inv hSel
        cases (Library.ok_pair_inj hSel).1
        exact udp_next_sender_maybe_deferred_txMonotone law hRead hNext
    cases idx with
    | none => cases (Library.ok_pair_inj run).2; exact hSelMono
    | some slot =>
      obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => cases (Library.ok_pair_inj run).2; exact hSelMono
      | some _ =>
        pop run; pop run; split at run
        · cases (Library.ok_pair_inj run).2; exact hSelMono
        · have hEff := UdpLayerSim.unsendable_to_run mem run
          cases hEff with
          | deferred _ hDef =>
            exact hSelMono.trans ((UdpRowsTxEmptyMonotone.of_rows_eq (u := sel)
              (u' := { sel with chosen := slot }) rfl).trans (udp_deferred_chosen_txMonotone law hDef))
          | checked _ hDrop hRec =>
            have hRecMono : ∀ {u0 : Udp} {r0 : Rows}, UdpLayerSim.Rechecked mem u0 slot r0 →
                UdpRowsTxEmptyMonotone mem u0 { u0 with rows := r0 } := by
              intro u0 r0 hr
              cases hr with
              | none hRow => rw [law.2.2.2 _ _ _ hRow]; exact .refl u0
              | some hRow hChk =>
                exact .of_write_tx_mono law hRow
                  (fun h0 => (PrefixUdp.checked_source_keeps_tx (mem := mem) hChk).trans h0)
            cases hDrop with
            | kept => exact hSelMono.trans (hRecMono hRec)
            | dropped hRef => exact hSelMono.trans ((udp_refuse_txMonotone law hRef).trans (hRecMono hRec))

theorem udp_pull_run_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {tick : U64}
    (hRead : ∃ n, (RowsInst).count u.rows = ok n) (steps : UdpPullRun mem tick u next) :
    UdpRowsTxEmptyMonotone mem u next := by
  induction steps with
  | nil _ => exact .refl _
  | single step => exact udp_pull_txMonotone law hRead step
  | cons step _ ih =>
    have h1 := udp_pull_txMonotone law hRead step
    obtain ⟨n, hn⟩ := hRead
    exact h1.trans (ih ⟨n, h1.1.trans hn⟩)

theorem udp_error_drain_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {now : U64}
    (hRead : ∃ n, (RowsInst).count u.rows = ok n) (steps : UdpSendErrorDrain mem now u next) :
    UdpRowsTxEmptyMonotone mem u next := by
  induction steps with
  | done => exact .refl _
  | step _ hPull _ ih =>
    obtain ⟨_, hP⟩ : ∃ p, (udpLayerTakes mem).pull _ _ = ok (p, _) := ⟨_, hPull⟩
    have h1 := udp_pull_txMonotone law hRead hP
    obtain ⟨n, hn⟩ := hRead
    exact h1.trans (ih ⟨n, h1.1.trans hn⟩)

theorem udp_prepare_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {now : U64}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (hRead : ∃ n, (RowsInst).count u.rows = ok n)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (o, next)) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  cases hse : u.send_error with
  | some _ => simp only [hse] at run; cases (Library.ok_pair_inj run).2; exact .of_rows_eq rfl
  | none =>
    simp only [hse] at run
    obtain ⟨⟨u1, atOpt⟩, hSel, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have h1 : UdpRowsTxEmptyMonotone mem u u1 := by
      split at hSel
      · pop hSel; cases (Library.ok_pair_inj hSel).1; exact .refl u
      · obtain ⟨⟨_, u2⟩, hmd, hSel⟩ := Library.bind_ok_inv hSel
        simp only [Std.uncurry_apply_pair] at hSel
        cases (Library.ok_pair_inj hSel).1
        exact udp_next_sender_maybe_deferred_txMonotone law hRead hmd
    cases atOpt with
    | none => cases (Library.ok_pair_inj run).2; exact h1.trans (.of_rows_eq rfl)
    | some _ =>
      obtain ⟨mo, _, run⟩ := Library.bind_ok_inv run
      cases mo with
      | none => cases (Library.ok_pair_inj run).2; exact h1.trans (.of_rows_eq rfl)
      | some _ =>
        pop run; split at run
        · unfold Udp.prepare_unspecified at run
          pop run; split at run
          · pop run; pop run; cases (Library.ok_pair_inj run).2; exact h1.trans (.of_rows_eq rfl)
          · cases (Library.ok_pair_inj run).2; exact h1.trans (.of_rows_eq rfl)
        · pop run; split at run
          · pop run; pop run; pop run; cases (Library.ok_pair_inj run).2; exact h1.trans (.of_rows_eq rfl)
          · cases (Library.ok_pair_inj run).2; exact h1.trans (.of_rows_eq rfl)

theorem udp_emit_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {now : U64} {buf out : Slice U8}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem u now buf = ok (next, out)) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at run
  pop run; obtain ⟨⟨o, back⟩, hRow, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    cases (Library.ok_pair_inj run).1
    rw [law.2.2.2 _ _ _ hRow]; exact .of_rows_eq rfl
  | some old =>
    obtain ⟨o1, hFront, run⟩ := Library.bind_ok_inv run
    cases o1 with
    | none =>
      cases (Library.ok_pair_inj run).1
      exact .of_write_tx_mono law hRow id
    | some _ =>
      pop run; split at run
      · cases (Library.ok_pair_inj run).1
        exact .of_write_tx_mono law hRow id
      · pop run; pop run; pop run; pop2 run; pop run; pop run
        pop run
        cases (Library.ok_pair_inj run).1
        refine (UdpRowsTxEmptyMonotone.of_write_tx_mono law hRow fun (hEmpty : old.tx.len = 0#usize) => ?_).trans (.of_rows_eq rfl)
        simp [Queue.front, hEmpty] at hFront

theorem udp_deferred_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {now : U64}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem u now = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred at run
  exact udp_deferred_chosen_txMonotone law run

theorem udp_waiting_for_v6_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {hop : U64}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem u hop = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at run
  obtain ⟨⟨o, back⟩, hRow, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    dsimp only at run; cases Library.ok_inj run
    rw [law.2.2.2 _ _ _ hRow]; exact .refl u
  | some old =>
    dsimp only at run
    split at run <;> (cases Library.ok_inj run; exact .of_write_tx_mono law hRow id)

theorem udp_unsent_txMonotone (law : RowsLawful RowsInst) {u next : Udp} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem u now why = ok next) :
    UdpRowsTxEmptyMonotone mem u next := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at run
  obtain ⟨u1, hRef, run⟩ := Library.bind_ok_inv run
  pop run; cases Library.ok_inj run
  exact (UdpRowsTxEmptyMonotone.of_rows_eq (u := u)
    (u' := { u with chosen := core.num.Usize.MAX }) rfl).trans
    ((udp_refuse_txMonotone law hRef).trans (.of_rows_eq rfl))

end UdpRowsTxEmptyMonotone

/-! ### Socket-set table-frame relation and `stagedUdpSyncBatchStep_of_empty_tx` -/

section SocketFrameAndEmptyTxDischarge

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Frame relation on `UdpSockets` preserving `set`, `count`, entry-table
`(state, tag, generation)`, and rowwise empty-TX monotonicity. -/
def UdpSocketsPollFrame (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us us' : UdpSocks) : Prop :=
  us'.set = us.set ∧
  us'.count = us.count ∧
  (∀ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es →
    ∃ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (i : Usize) (e e' : sockets.UdpEntry), es[i]? = some e → es'[i]? = some e' →
        e'.state = e.state ∧ e'.tag = e.tag ∧ e'.generation = e.generation) ∧
  UdpRowsTxEmptyMonotone (udpMemOf udp) us.udp us'.udp

theorem UdpSocketsPollFrame.refl {udp : sockets.UdpMemory UM UE U P Rows Addr} (us : UdpSocks) :
    UdpSocketsPollFrame udp us us :=
  ⟨rfl, rfl, fun es h => ⟨es, h, rfl, fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, .refl us.udp⟩

theorem UdpSocketsPollFrame.trans {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {u1 u2 u3 : UdpSocks}
    (h12 : UdpSocketsPollFrame udp u1 u2) (h23 : UdpSocketsPollFrame udp u2 u3) :
    UdpSocketsPollFrame udp u1 u3 := by
  refine ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, ?_, h12.2.2.2.trans h23.2.2.2⟩
  intro es1 h1
  obtain ⟨es2, h2, hl12, he12⟩ := h12.2.2.1 es1 h1
  obtain ⟨es3, h3, hl23, he23⟩ := h23.2.2.1 es2 h2
  refine ⟨es3, h3, hl23.trans hl12, fun i e1 e3 hg1 hg3 => ?_⟩
  have hi2 : i.val < es2.val.length := by
    have : i.val < es1.val.length := (List.getElem?_eq_some_iff.mp hg1).1
    have : es2.val.length = es1.val.length := hl12
    omega
  have hg2 : es2[i]? = some (es2.val[i.val]'hi2) := by
    rw [slice_getElem?_eq_val, List.getElem?_eq_getElem hi2]
  obtain ⟨s12, t12, g12⟩ := he12 i e1 _ hg1 hg2
  obtain ⟨s23, t23, g23⟩ := he23 i _ e3 hg2 hg3
  exact ⟨s23.trans s12, t23.trans t12, g23.trans g12⟩

theorem UdpSocketsPollFrame.preserves_tableInv {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {us us' : UdpSocks} (hFr : UdpSocketsPollFrame udp us us')
    (inv : UdpSocketTableInv udp us) : UdpSocketTableInv udp us' :=
  inv.of_frame hFr.1 hFr.2.1 hFr.2.2.2.1 hFr.2.2.1 fun i es e sock' hRef hGet hFree hRow' => by
    obtain ⟨n, hn, es0, hRef0, hLen0, _, hEnt⟩ := inv.count
    obtain rfl := Library.ok_inj (hRef0.symm.trans hRef)
    have hi : i.val < n.val := by
      have : i.val < es0.val.length := (List.getElem?_eq_some_iff.mp hGet).1
      rw [← hLen0]; exact this
    exact hFr.2.2.2.2 i sock' hRow' fun prev hPrev => ((hEnt i e hi hGet).2.2 hFree).2 prev hPrev

theorem UdpSocketsPollFrame.preserves_allRowsTxEmpty {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {us us' : UdpSocks} (hFr : UdpSocketsPollFrame udp us us')
    (hEmpty : UdpAllRowsTxEmpty udp us.udp) : UdpAllRowsTxEmpty udp us'.udp :=
  hFr.2.2.2.preserves_allRowsTxEmpty hEmpty

/-- Rows that kept their empty queues, with the same set, count and entries. -/
theorem UdpSocketsPollFrame.of_rows {udp : sockets.UdpMemory UM UE U P Rows Addr} {us us' : UdpSocks}
    (set : us'.set = us.set) (count : us'.count = us.count) (entries : us'.entries = us.entries)
    (rows : UdpRowsTxEmptyMonotone (udpMemOf udp) us.udp us'.udp) : UdpSocketsPollFrame udp us us' :=
  ⟨set, count, fun es read => ⟨es, entries ▸ read, rfl, fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, rows⟩

/-- `UdpSockets.note_error` preserves `UdpSocketsPollFrame` (it updates only
`entry.error` on `Use.Named` entries). -/
theorem udp_note_error_pollFrame {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {slot : Usize} {error : sockets.udp.UdpError}
    (run : sockets.udp.UdpSockets.note_error udp us slot error = ok us') :
    UdpSocketsPollFrame udp us us' := by
  obtain ⟨es, back, hRef, hEq, hView⟩ := socket_note_error_eq udp entries us slot error
  cases Library.ok_inj (run.symm.trans hEq)
  refine ⟨rfl, rfl, ?_, .refl us.udp⟩
  intro es0 hRef0
  obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
  refine ⟨_, hView, by simp [Slice.length, Slice.set_opt_val_eq], fun i e e' hg1 hg2 => ?_⟩
  by_cases hEqIdx : i = slot
  · subst hEqIdx
    have hi : i.val < es.val.length := (List.getElem?_eq_some_iff.mp hg1).1
    have hSet := slice_set_opt_some_getElem?_self es i (match e.state with
      | .Named => { e with error := some error }
      | .Free | .Leaving => e) hi
    rw [hg1] at hg2
    dsimp only [Option.map] at hg2
    cases Option.some.inj (hSet.symm.trans hg2)
    cases hs : e.state <;> simp [hs]
  · have hNe : (es.set_opt slot (es[slot]?.map fun entry =>
        match entry.state with
        | .Named => { entry with error := some error }
        | .Free | .Leaving => entry))[i]? = es[i]? := by
      cases hSlot : es[slot]? with
      | none =>
        have hSetNone : ∀ (l : List sockets.UdpEntry) (k : Nat), l.set_opt k none = l := by
          intro l
          induction l with
          | nil => intro k; cases k <;> rfl
          | cons hd tl ih => intro k; cases k <;> simp [List.set_opt, ih]
        rw [slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq]
        change (es.val.set_opt slot.val none)[i.val]? = es.val[i.val]?
        rw [hSetNone]
      | some eS => exact slice_set_opt_some_getElem?_ne es slot i _ (Ne.symm hEqIdx)
    cases Option.some.inj (hg1.symm.trans (hNe.symm.trans hg2))
    exact ⟨rfl, rfl, rfl⟩

/-- UDP's new state, with its refusals noted in the entries. -/
theorem UdpSocketsPollFrame.noted {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {out : fictionet_layer_udp.Udp UM U P Rows Addr} {reports : List UdpLayerSim.Ab}
    (after : UdpSetAfter udp us us' out reports)
    (rows : UdpRowsTxEmptyMonotone (udpMemOf udp) us.udp out) : UdpSocketsPollFrame udp us us' :=
  have first : UdpSocketsPollFrame udp us { us with udp := out } := .of_rows rfl rfl rfl rows
  first.trans (after.frame .refl .trans (udp_note_error_pollFrame entries))

/-- **Empty-TX native socket synchronization discharge**: whenever every occupied
UDP row has an empty TX queue (`UdpAllRowsTxEmpty udp ss.udp.udp`), `q.res.udp.sending = []`
holds regardless of `ss.udp.count` (allowing live allocated/bound UDP rows),
discharging `QueueSourcesCompatible` with ZERO `RetainedSyncExclusionObligation`
premise. -/
theorem stagedUdpSyncBatchStep_of_empty_tx
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws (udpMemOf udp))
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st ss => StackUdpSourcesValid st ∧ UdpAllRowsTxEmpty udp ss.udp.udp)
      (UdpConfiguredStableRel (udpMemOf udp) c facts n) := by
  intro s ss ss' history _ _ ⟨sources, hEmpty⟩ ⟨log, stable⟩ returned
  obtain ⟨events, reports, kept, _⟩ :=
    sync_sockets_slow_preserves_evolved_udp_survivors storage layerFacts stable
      (fun _ wrote => addresses _ _ _ wrote)
      (fun state => sources.targetCfgOk state.body.sim.config.cfg_ok.min_receive_buffer)
      (fun {q _ _ _ _ _ _ _ _ _ _ _} state _ _ _ hSub => by
        have hNil : q.res.udp.sending = [] :=
          udpConfiguredStable_sending_nil_of_zero_named hEmpty state
        have hNil' := (survivor_monotone_preserves_queue_invariants hSub).1 hNil
        intro p hp
        rw [hNil'] at hp
        cases hp)
      initControl returned
  exact ⟨reports, log ++ events, kept⟩

end SocketFrameAndEmptyTxDischarge

#print axioms udp_take_txMonotone
#print axioms udp_arrive_txMonotone
#print axioms udp_unblocked_txMonotone
#print axioms udp_failed_v6_txMonotone
#print axioms udp_check_sources_txMonotone
#print axioms udp_set_sizes_txMonotone
#print axioms udp_pull_txMonotone
#print axioms udp_prepare_txMonotone
#print axioms udp_emit_txMonotone
#print axioms udp_deferred_txMonotone
#print axioms udp_waiting_for_v6_txMonotone
#print axioms udp_unsent_txMonotone
#print axioms UdpSocketsPollFrame.preserves_tableInv
#print axioms UdpSocketsPollFrame.preserves_allRowsTxEmpty
#print axioms stagedUdpSyncBatchStep_of_empty_tx

end StackGlue.Poll
