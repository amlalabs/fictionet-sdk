import FictionetLayerUdpCounted.Udp_check_sources_loop
import UdpLayer.Inv.Sim
import UdpWork.QueueCheck
import CoreProofs.Lemmas.Loop.For

/-! # The work of `check_sources`

`check_sources` looks the host's source address up again, then checks each
row's sources (`Socket.check_source`: its own address, and every entry of its
send queue). `E` bounds the send queues of the rows not yet checked; writing
a row back leaves the later rows as they were (the rows' law). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace fictionet_layer_udp.Counted

theorem Udp.check_sources_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload :
    Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory
    M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (i :
    Std.U32) (i1 : Std.U128) (t1 : Clause0_Addresses) (count : Std.Usize) («at» :
    Std.Usize) {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 t1 = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 t1 = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, «at».val ≤ j.val → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        t j = ok (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.check_sources_loop memoryMemoryInst t i i1 t1 count «at») ((count.val - «at».val)
        * (2 * A + 22 + E * (A + 12))) := by
  revert hE
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t «at» with
  | _ k ih =>
  intro hE
  subst hk
  rw [Udp.check_sources_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have hstep := Counted.mul_step (2 * A + 22 + E * (A + 12)) hnxtv (by scalar_tac : «at».val <
        count.val)
    have IH : ∀ t', (∀ j s, nxt.val ≤ j.val →
        memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = ok (some s) →
        s.tx.len.val ≤ E) →
        Bounded (Udp.check_sources_loop memoryMemoryInst t' i i1 t1 count nxt)
          ((count.val - nxt.val) * (2 * A + 22 + E * (A + 12))) :=
      fun t' h' => ih _ (by scalar_tac) t' nxt rfl h'
    have hrow : ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t
        «at» = ok (some s, back) → s.tx.len.val ≤ E := by
      intro s back hm
      obtain ⟨o, back', hat⟩ := hRows.law.agree t «at»
      rw [hat.row_mut, ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact hE «at» s (Nat.le_refl _) hat.row
    have hsome : ∀ s back s1, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t
        «at» = ok (some s, back) →
        ∀ j s', nxt.val ≤ j.val → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
            (back (some s1)) j = ok (some s') →
          s'.tx.len.val ≤ E := by
      intro s back s1 hm j s' hj hr
      have hw := (hRows.law.write t «at» s back hm s1).rows j
      have hne : j ≠ «at» := by
        intro e
        subst e
        omega
      simp only [hne, ↓reduceIte] at hw
      rw [hw] at hr
      exact hE j s' (by omega) hr
    have hnone : ∀ back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t «at»
        = ok (none, back) →
        ∀ j s', nxt.val ≤ j.val → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
            (back none) j = ok (some s') → s'.tx.len.val ≤ E := by
      intro back hm j s' hj hr
      rw [hRows.none_back t «at» back hm] at hr
      exact hE j s' (by omega) hr
    clear ih
    bound_done_split
  · bound_done_split

end fictionet_layer_udp.Counted

namespace fictionet_layer_udp.Counted

theorem Udp.check_sources.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) {n : Usize} {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.check_sources memoryMemoryInst self) (n.val * (2 * A + 22 + E * (A + 12)) + 2 * A
        + 4) := by
  have hE0 : ∀ j s, (0#usize : Usize).val ≤ j.val →
      memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok (some s) →
      s.tx.len.val ≤ E := fun j s _ h => hE j s h
  have h0 : (0#usize : Usize).val = 0 := by simp
  unfold Udp.check_sources
  bound_walk
  all_goals simp only [h0, Nat.sub_zero] at *
  all_goals scalar_tac

end fictionet_layer_udp.Counted
