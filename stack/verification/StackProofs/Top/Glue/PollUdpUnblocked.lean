import FictionetStack
import UdpLayer.Lemmas.Sim.Deferred

/-! # What native UDP `unblocked` does to the socket table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpUnblocked

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev uRowsMt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `after` is `before` with `f` applied to every socket. -/
structure UdpEverySocket (mem : memory.Memory UM U P Rows Addr) (f : Socket U P → Socket U P)
    (before after : Rows) : Prop where
  count : (uRowsMt mem).count after = (uRowsMt mem).count before
  row : ∀ i, (uRowsMt mem).row after i = do
    let place ← (uRowsMt mem).row before i
    ok (place.map f)

/-- What native `Layer.unblocked` returns on `s`. With no deferral recorded
(`deferred_at = U64::MAX`) the state is returned as it is, marks included.
Otherwise every socket's deferral mark is cleared and no other field changes. -/
structure UdpUnblocked (mem : memory.Memory UM U P Rows Addr) (s next : UdpState) : Prop where
  fields : next = { s with rows := next.rows, deferred_at := core.num.U64.MAX }
  count : (uRowsMt mem).count next.rows = (uRowsMt mem).count s.rows
  row : ∀ i, (uRowsMt mem).row next.rows i = do
    let place ← (uRowsMt mem).row s.rows i
    ok (place.map fun sock =>
      { sock with deferred := if s.deferred_at = core.num.U64.MAX then sock.deferred else false })
  quiet : s.deferred_at = core.num.U64.MAX → next = s

/-- The native run of `Layer.unblocked`, on any table that counts its rows. -/
private theorem unblocked_runs {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsMt mem))
    {n : Usize} {s : UdpState} (count : (uRowsMt mem).count s.rows = ok n) :
    ∃ next, (UdpLayer mem).unblocked s = ok next ∧ UdpUnblocked mem s next := by
  change ∃ next, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok next ∧ _
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · refine ⟨s, by simp [quiet], by rw [← quiet], rfl, fun i => ?_, fun _ => rfl⟩
    obtain ⟨place, _, acc⟩ := rows.law.agree s.rows i
    simp only [acc.row, Std.bind_ok, quiet, ↓reduceIte]
    cases place <;> rfl
  · obtain ⟨after, cleared⟩ := clear_deferred_loop_spec mem rows n n.val 0#usize s.rows
      (by simp) (by simp) count
    refine ⟨{ s with rows := after, deferred_at := core.num.U64.MAX }, ?_, rfl,
      cleared.row_count.trans count.symm, fun i => ?_, fun h => (quiet h).elim⟩
    · unfold Udp.clear_deferred
      simp only [bne_iff_ne, ne_eq, quiet, not_false_eq_true, ↓reduceIte, count, cleared.loop,
        Std.bind_ok]
    simp only [quiet, ↓reduceIte]
    obtain ⟨place, _, acc⟩ := rows.law.agree s.rows i
    rw [acc.row, Std.bind_ok]
    by_cases inside : i.val < n.val
    · cases place with
      | none => exact (cleared.after i (by simp) inside).1 acc.row
      | some sock => exact (cleared.after i (by simp) inside).2 sock acc.row
    · have past := fun r h => rows.past r n i h (Nat.le_of_not_gt inside)
      obtain rfl := Library.ok_inj ((past s.rows count).symm.trans acc.row)
      exact past after cleared.row_count

theorem udp_unblocked_returns {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsMt mem)) {n : Usize}
    {u : UdpState} (count : (uRowsMt mem).count u.rows = ok n) : ∃ u', (UdpLayer mem).unblocked u = ok u' :=
  let ⟨next, run, _⟩ := unblocked_runs rows count; ⟨next, run⟩

/-- The native run of `Layer.unblocked`, read back from its result. -/
theorem udp_unblocked_of_run {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsMt mem))
    {n : Usize} {s next : UdpState} (count : (uRowsMt mem).count s.rows = ok n)
    (run : (UdpLayer mem).unblocked s = ok next) :
    UdpUnblocked mem s next ∧ UdpEverySocket mem (fun sock =>
      { sock with deferred := if s.deferred_at = core.num.U64.MAX then sock.deferred else false })
      s.rows next.rows := by
  obtain ⟨_, ran, read⟩ := unblocked_runs rows count
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  exact ⟨read, read.count, read.row⟩

end UdpUnblocked

#print axioms udp_unblocked_returns
#print axioms udp_unblocked_of_run

end StackGlue.Poll
