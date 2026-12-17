import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeLayer
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckRow

/-! # Calls that write only deferral marks in the UDP rows -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- The rows of `after` are those of `before`, but for which rows are put off. -/
def UdpSameQueues (mem : memory.Memory UM U P Rows Addr) (before after : Rows) : Prop :=
  ∀ i, (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok none →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none) ∧
    ∀ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some row) → ∃ d,
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some { row with deferred := d })

theorem UdpSameQueues.refl (mem : memory.Memory UM U P Rows Addr) (rows : Rows) : UdpSameQueues mem rows rows :=
  fun _ => ⟨id, fun row h => ⟨row.deferred, h⟩⟩

theorem UdpSameQueues.trans {mem : memory.Memory UM U P Rows Addr} {a b c : Rows} (first : UdpSameQueues mem a b)
    (second : UdpSameQueues mem b c) : UdpSameQueues mem a c := fun i =>
  ⟨fun h => (second i).1 ((first i).1 h), fun row h => by
    obtain ⟨_, h⟩ := (first i).2 row h
    obtain ⟨d, h⟩ := (second i).2 _ h
    exact ⟨d, h⟩⟩

/-- One row put off or not. -/
theorem UdpSameQueues.write {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {rows : Rows} {at_ : Usize}
    {o : Option (Socket U P)} {back : Option (Socket U P) → Rows}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut rows at_ = ok (o, back)) (d : Bool) :
    UdpSameQueues mem rows (back (o.map fun row => { row with deferred := d })) := by
  obtain ⟨o', back', read, mut_⟩ := law.1 rows at_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mut_.symm.trans row))
  cases o' with
  | none => rw [Option.map_none, law.2.2.2 _ _ _ row]; exact .refl mem rows
  | some old =>
    intro i
    simp only [Option.map_some]
    rw [(law.2.1 _ _ _ _ row _).2 i]
    by_cases here : i = at_
    · subst here
      rw [read, ite_eq_left rfl]
      exact ⟨fun h => (by cases Library.ok_inj h), fun r h => ⟨d, by rw [← Option.some.inj (Library.ok_inj h)]⟩⟩
    · rw [ite_eq_right here]
      exact ⟨id, fun r h => ⟨r.deferred, h⟩⟩

theorem udpClearDeferred_queues {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {u next : Udp UM U P Rows Addr}
    (run : Udp.clear_deferred mem u = ok next) :
    next = { u with rows := next.rows, deferred_at := next.deferred_at } ∧ UdpSameQueues mem u.rows next.rows := by
  have loop : ∀ (count : Usize) (t : Rows) (i : Usize) (out : Rows),
      Udp.clear_deferred_loop mem t count i = ok out → UdpSameQueues mem t out := by
    intro count
    apply Udp.clear_deferred_loop.fixpoint_induct mem count
      (motive := fun loop => ∀ t i out, loop t i = ok out → UdpSameQueues mem t out)
    · exact Loop.answers_admissible2 _
    · intro loop ih t i out run
      dsimp only at run
      split at run
      · obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
        obtain ⟨mid, wrote, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        refine UdpSameQueues.trans ?_ (ih _ _ _ run)
        have step := UdpSameQueues.write law row false
        cases o <;> (cases Library.ok_inj wrote; exact step)
      · cases Library.ok_inj run; exact .refl mem _
  unfold Udp.clear_deferred at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, cleared, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨rfl, loop _ _ _ _ cleared⟩

end StackGlue.Poll
