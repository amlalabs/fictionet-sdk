import FictionetLayerUdp.Groups.Udp_wake_waiting_loop
import UdpLayer.Top.BusyRow
import Library

/-! # Effect of `Udp::wake_waiting`

`U64.MAX - 1` while a socket holds a datagram, `U64.MAX` when none does. The
only proof that opens it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `wake_waiting` answers for the first `n` rows of `t`. -/
inductive WakeWaiting (t : R) (n : Usize) : U64 → Prop
  /-- No socket holds a datagram. -/
  | none (idle : NoneQueued mem t n) : WakeWaiting t n core.num.U64.MAX
  /-- One does. -/
  | some {w : U64} {i : Usize} {sock : Socket M P} (busy : BusyRow mem t n i sock) (last : w.val = U64.max - 1) :
      WakeWaiting t n w

/-- `wake_waiting` looks at every row. -/
theorem wake_waiting_spec {s : Udp X M P R AD} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (reads : ∀ i, ∃ slot, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok slot) :
    ∃ w, Udp.wake_waiting mem s = ok w ∧ WakeWaiting mem s.rows n w := by
  suffices go : ∀ (left : Nat) (at_ : Usize), n.val - at_.val = left →
      (∀ i sock, i.val < at_.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
        sock.tx.len = 0#usize) →
      ∃ w, Udp.wake_waiting_loop mem s.rows n at_ = ok w ∧ WakeWaiting mem s.rows n w by
    obtain ⟨w, run, seen⟩ := go _ 0#usize rfl fun _ _ below => (Nat.not_lt_zero _ below).elim
    exact ⟨w, by unfold Udp.wake_waiting; rw [count, bind_ok, run], seen⟩
  intro left
  induction left with
  | zero =>
    intro at_ done before
    have stop : ¬ at_ < n := by scalar_tac
    exact ⟨_, by rw [Udp.wake_waiting_loop, ite_eq_right stop],
      .none fun i sock inside => before i sock (by scalar_tac)⟩
  | succ left ih =>
    intro at_ more before
    have inside : at_ < n := by scalar_tac
    obtain ⟨next, succ, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at value
    obtain ⟨slot, read⟩ := reads at_
    rw [Udp.wake_waiting_loop, ite_eq_left inside, read, bind_ok]
    have rest (idle : ∀ sock, slot = some sock → sock.tx.len = 0#usize) := ih next (by omega) fun i sock below at_i => by
      by_cases here : i = at_
      · subst i
        exact idle sock (Library.ok_inj (read.symm.trans at_i))
      · have : i.val ≠ at_.val := fun e => here (UScalar.eq_of_val_eq e)
        exact before i sock (by omega) at_i
    cases slot with
    | none => simpa only [succ, bind_ok] using rest fun _ h => nomatch h
    | some sock =>
      by_cases queued : sock.tx.len > 0#usize
      · obtain ⟨w, last, value⟩ := Library.ok_of_spec (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by
          simp [core.num.U64.MAX, U64.rMax]))
        have max : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
        have one : (1#u64).val = 1 := rfl
        exact ⟨w, by simp only [queued, ↓reduceIte, last],
          .some ⟨inside, read, (Nat.ne_of_gt queued <| congrArg UScalar.val ·)⟩ (by rw [value.1, max, one])⟩
      · simpa only [queued, ↓reduceIte, succ, bind_ok] using rest fun _ h => by
          cases h
          exact UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos queued)

end UdpEffect
