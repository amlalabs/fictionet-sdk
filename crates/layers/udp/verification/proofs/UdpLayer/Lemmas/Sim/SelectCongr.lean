import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Sim.Deferred

/-! # The choice of a sender reads how much each socket has queued and how many of them wait -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The same sockets are there, with as many datagrams queued and as many of them waiting. -/
structure SameTurns (mem : memory.Memory X M P R AD) (before after : R) : Prop where
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = mem.fictionet_corelayerRowsSelf_RowsSocketInst.count before
  row : ∀ i, (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok none ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none) ∨
    ∃ a b, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some a) ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some b) ∧
      b.tx.len = a.tx.len ∧ b.waiting = a.waiting

private theorem next_sender_loop_same {r r' : R} (same_ : SameTurns mem r r') (n : Usize) :
    ∀ (k : Nat) (at_ seen : Usize), n.val - seen.val = k →
      Udp.next_sender_loop mem r' n at_ seen = Udp.next_sender_loop mem r n at_ seen := by
  intro k
  induction k with
  | zero =>
    intro at_ seen left
    have stop : ¬ seen < n := by scalar_tac
    rw [Udp.next_sender_loop.eq_1 mem r', Udp.next_sender_loop.eq_1 mem r, ite_eq_right stop, ite_eq_right stop]
  | succ k ih =>
    intro at_ seen left
    have inside : seen < n := by scalar_tac
    obtain ⟨seen1, added, value⟩ := usize_succ seen n (by scalar_tac)
    rw [Udp.next_sender_loop.eq_1 mem r', Udp.next_sender_loop.eq_1 mem r, ite_eq_left inside, ite_eq_left inside]
    have rest := fun at1 => ih at1 seen1 (by omega)
    rcases same_.row at_ with ⟨a, b⟩ | ⟨_, _, a, b, len, waits⟩ <;> simp only [Std.bind_ok, *]

theorem next_sender_same {r r' : R} (same_ : SameTurns mem r r') (s : Udp X M P R AD) :
    Udp.next_sender mem { s with rows := r' } = Udp.next_sender mem { s with rows := r } := by
  unfold Udp.next_sender
  simp only [same_.count, fun n at_ => next_sender_loop_same same_ n _ at_ 0#usize rfl]

end UdpLayerSim
