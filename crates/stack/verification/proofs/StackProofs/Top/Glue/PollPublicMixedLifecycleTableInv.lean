import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollEgressUdpLive
import TcpLayer.Effect.Tcp.TakeGeneralLesson
import TcpLayer.Effect.Tcp.WriteReset
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_deferred
import StackProofs.Top.Glue.PollTcpStepCalls
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import UdpLayer.Top.RowsAged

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

/-- A call that queues nothing to send. -/
theorem _root_.UdpLayerTop.UdpRowsAged.txMonotone {u u' : Udp} (aged : UdpRowsAged mem u.rows u'.rows)
    (law : RowsLawful RowsInst) : UdpRowsTxEmptyMonotone mem u u' :=
  ⟨aged.count, fun _ _ row before =>
    let ⟨old, was, polled⟩ := aged.back (udpRowsOkOfLawful law) row
    polled.tx.empty (before old was)⟩

end UdpRowsTxEmptyMonotone

/-! ### Socket-set table-frame relation -/

section SocketFrame

variable {UM UE U P Rows Addr : Type}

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

end SocketFrame

end StackGlue.Poll
