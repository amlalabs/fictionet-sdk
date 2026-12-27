import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsentNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendNative
import UdpLayer.Effect.ResolutionWaiting

/-! # The chosen row after IP or Link answered "later"

Native `waiting_for_v6`, when Link named a lookup, and then `deferred`. Read from
the native code and the rows; no history is used. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Deferred

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsDf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The chosen row was put off. Its queue stays; it waits for `token` if Link
named one, and for what it waited for before if not. Every other row is the same. -/
structure UdpHeadDeferred (mem : memory.Memory UM U P Rows Addr) (ready after : UdpState)
    (token : Option U128) : Prop where
  frame : UdpPullFrame ready after
  chosen : after.chosen = core.num.Usize.MAX
  count : (uRowsDf mem).count after.rows = (uRowsDf mem).count ready.rows
  row : ∃ sock d, (uRowsDf mem).row ready.rows ready.chosen = ok (some sock) ∧
    (uRowsDf mem).row after.rows ready.chosen = ok (some { sock with
      wait_v6 := match token with | none => sock.wait_v6 | some hop => .Resolving hop
      deferred := d })
  other : ∀ j, j ≠ ready.chosen → (uRowsDf mem).row after.rows j = (uRowsDf mem).row ready.rows j

/-- `waiting_for_v6` writes the lookup on the chosen row, which has a queue. -/
theorem udp_waiting_written {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsDf mem))
    {s marked : UdpState} {sock : Socket U P} {hop : U128}
    (read : (uRowsDf mem).row s.rows s.chosen = ok (some sock)) (live : sock.tx.len ≠ 0#usize)
    (run : udpWaitingV6 mem s hop = ok marked) :
    UdpSendRowWritten mem s marked s.chosen sock { sock with wait_v6 := .Resolving hop } := by
  obtain ⟨_, again, effect⟩ := waiting_for_v6_effect mem laws s hop
  rw [Library.ok_inj (again.symm.trans run)] at effect
  obtain ⟨_, absent⟩ | ⟨sock', read', fields, count, rows⟩ := effect
  · rw [read] at absent; cases Library.ok_inj absent
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
  exact ⟨fields, count, read, by rw [rows, ite_eq_left rfl, ite_eq_right live],
    fun j other => by rw [rows, ite_eq_right other], rfl, rfl, rfl, rfl, rfl⟩

/-- `deferred` changes the deferral marks and the sender selection alone. -/
theorem udp_deferred_kept {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsDf mem)) {n : Usize}
    {s s' : UdpState} {now : U64} {sock : Socket U P} (count : (uRowsDf mem).count s.rows = ok n)
    (inside : s.chosen.val < n.val) (read : (uRowsDf mem).row s.rows s.chosen = ok (some sock))
    (run : udpDeferred mem s now = ok s') :
    UdpPullFrame s s' ∧ (uRowsDf mem).count s'.rows = ok n ∧
      (∀ i, i.val < n.val → UdpRowKept mem s.rows s'.rows i) ∧ UdpHeadDeferred mem s s' none := by
  have put := udp_deferred_row_of_run laws count inside run
  have frame : UdpPullFrame s s' := by
    unfold UdpPullFrame
    by_cases early : now < core.num.U64.MAX
    · have f := (put.marked early).1
      generalize s'.rows = r at f ⊢
      generalize s'.turn = t at f ⊢
      subst f; rfl
    · rw [put.idle early]
  obtain ⟨d, row⟩ : ∃ d, (uRowsDf mem).row s'.rows s.chosen = ok (some { sock with deferred := d }) := by
    by_cases early : now < core.num.U64.MAX
    · exact ⟨true, (put.marked early).2.2 sock read⟩
    · rw [put.idle early]; exact ⟨sock.deferred, read⟩
  refine ⟨frame, put.count, fun i _ => ?_, frame, ?_, put.count.trans count.symm, ⟨sock, d, read, row⟩, put.other⟩
  · by_cases here : i = s.chosen
    · subst here
      refine ⟨fun absent => ?_, fun old there => ⟨d, ?_⟩⟩
      · rw [read] at absent; cases Library.ok_inj absent
      · obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans there)); exact row
    · exact ⟨fun absent => (put.other i here).trans absent,
        fun old there => ⟨old.deferred, (put.other i here).trans there⟩⟩
  · by_cases early : now < core.num.U64.MAX
    · rw [(put.marked early).1]
    · rw [put.idle early]

/-- The same after a lookup was written on the row. -/
theorem UdpHeadDeferred.after_waiting {mem : memory.Memory UM U P Rows Addr} {s marked s' : UdpState}
    {sock : Socket U P} {hop : U128}
    (written : UdpSendRowWritten mem s marked s.chosen sock { sock with wait_v6 := .Resolving hop })
    (put : UdpHeadDeferred mem marked s' none) : UdpHeadDeferred mem s s' (some hop) := by
  have chosen : marked.chosen = s.chosen := by rw [written.fields]
  obtain ⟨old, d, read, row⟩ := put.row
  rw [chosen] at read row
  obtain rfl := Option.some.inj (Library.ok_inj (written.written.symm.trans read))
  refine ⟨?_, put.chosen, put.count.trans written.count, ⟨sock, d, written.read, row⟩,
    fun j other => (put.other j (by rw [chosen]; exact other)).trans (written.other j other)⟩
  have frame := put.frame
  unfold UdpPullFrame at frame ⊢
  rw [written.fields] at frame
  exact frame

end Deferred

end StackGlue.Poll
