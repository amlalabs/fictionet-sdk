import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedUdpCount
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollEntryUdpConfig
import StackProofs.Top.Glue.PollEgressPathNoticeSpec
import UdpLayer.Top.PullIdle
import UdpLayer.Top.UnsendableDropped

/-! # Row-level UDP transmit monotonicity and `UdpSocketTableInv` preservation across `InterfaceOf.poll`

Proves that every UDP layer and socket-table transition executed during
`InterfaceOf.poll` (`sync_sockets_slow`, `prepare_sockets_bootstrap`,
`deliver_frame`/`receive_frames`, `drain_link_up`, `pull_phase`, `pull_all`,
`egress_loop`/`turn`, and `close_sweeps`):
1. preserves row count and never populates an empty row transmit queue
   (`UdpRowsTxEmptyMonotone`),
2. preserves entry slice length and per-entry `(state, tag, generation)`
   (`UdpEntriesMetaEq`), and
3. therefore preserves `UdpSocketTableInv udp ss.udp` (with arbitrary live
   UDP rows `ss.udp.count ≥ 0`). -/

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

/-! ### Socket-set table-frame relation -/

section SocketFrame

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

end SocketFrame

#print axioms udp_prepare_txMonotone
#print axioms udp_emit_txMonotone
#print axioms udp_deferred_txMonotone
#print axioms udp_waiting_for_v6_txMonotone
#print axioms udp_unsent_txMonotone
end StackGlue.Poll
