import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Top.BusyRow

/-! # No send is queued exactly when every send queue is empty -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The run has no send queued exactly when no socket holds one. -/
theorem Sim.none_queued (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) :
    q.sending = [] ↔ NoneQueued mem s.rows n := by
  obtain ⟨g, some_, none_, perm⟩ := sim.rows
  have len {i : Usize} {sock : Socket M P} (inside : i.val < n.val)
      (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) :
      sock.tx.len.val = (g i.val).length := by
    obtain ⟨_, _, _, tx⟩ := (some_ i sock inside read).tx
    exact tx.view.len.trans tx.sends.length_eq
  constructor
  · intro none i sock inside read
    have empty := List.flatMap_eq_nil_iff.1 (List.perm_nil.1 (none ▸ perm)) i.val (List.mem_range.2 inside)
    exact UScalar.eq_of_val_eq (by rw [len inside read, empty]; rfl)
  · intro none
    refine List.perm_nil.1 (perm.symm.trans (.of_eq (List.flatMap_eq_nil_iff.2 fun j below => ?_)))
    obtain ⟨i, rfl⟩ : ∃ i : Usize, i.val = j :=
      ⟨UScalar.ofNatCore j ((List.mem_range.1 below).trans n.hBounds), UScalar.ofNatCore_val_eq _⟩
    have inside := List.mem_range.1 below
    obtain ⟨slot, _, access⟩ := rows.law.agree s.rows i
    cases slot with
    | none => exact (none_ i inside access.row).1
    | some sock => exact List.eq_nil_of_length_eq_zero (by rw [← len inside access.row, none i sock inside access.row]; rfl)

/-- With no deferral set, no queue in which every datagram waits holds one. -/
theorem Sim.none_queued_of_all_wait {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (sim : Sim mem c s q ups n) (cleared : s.deferred_at = core.num.U64.MAX) (all : AllWait mem s.rows n) :
    NoneQueued mem s.rows n := fun i sock inside read => by
  have within := all i sock inside read
  rw [sim.waits cleared i sock inside read] at within
  exact UScalar.eq_of_val_eq (Nat.le_zero.1 within)

end UdpLayerSim
