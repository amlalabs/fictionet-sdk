import FictionetLayerUdpCounted.Udp_revoke_ended_loop
import FictionetLayerUdpCounted.Udp_port_shared_loop
import UdpLayer.Inv.Sim
import UdpWork.Rows
import CoreProofs.Lemmas.Loop.For
import FictionetLayerUdpCounted.Udp_permit_bootstrap

/-! # The work of `permit_bootstrap`

`permit_bootstrap` scans the rows once for another socket on its port
(`port_shared`), and, when the socket held no permission, marks what every
row queued from 0.0.0.0 on the port as revoked (`revoke_ended`: each row's
send queue walked once, `Queue.revoke_unspecified`). `E` bounds the send
queues of the rows not yet walked; writing a row back leaves the later rows as
they were (the rows' law). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace fictionet_layer_udp.Counted

theorem Queue.revoke_unspecified_loop_rounds_le {M : Type _}
    (coreconvertAsRefMSliceMetaInst : core.convert.AsRef M (Slice Meta))
    (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M (Slice Meta)) (t : M) (i : Std.Usize)
    (i1 : Std.Usize) (port : Std.U16) (entries : Std.Usize) (seen : Std.Usize) :
    Bounded (Queue.revoke_unspecified_loop coreconvertAsRefMSliceMetaInst
        coreconvertAsMutMSliceMetaInst t i i1 port entries seen) ((i1.val - seen.val) * 8) := by
  generalize hk : i1.val - seen.val = k
  induction k using Nat.strong_induction_on generalizing t seen with
  | _ k ih =>
  subst hk
  rw [Queue.revoke_unspecified_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next seen i1 (by scalar_tac)
    have hstep := Counted.mul_step 8 hnxtv (by scalar_tac : seen.val < i1.val)
    have IH : ∀ t, Bounded (Queue.revoke_unspecified_loop coreconvertAsRefMSliceMetaInst
        coreconvertAsMutMSliceMetaInst t i i1 port entries nxt) ((i1.val - nxt.val) * 8) :=
      fun t => ih _ (by scalar_tac) t nxt rfl
    clear ih
    bound_done
  · bound_done

theorem Queue.revoke_unspecified.work_le {M : Type _} {P : Type _}
    (coreconvertAsRefMSliceMetaInst : core.convert.AsRef M (Slice Meta))
    (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M (Slice Meta))
    (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice Std.U8))
    (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice Std.U8)) (self : Queue M P)
    (port : Std.U16) {E : Nat} (hE : self.len.val ≤ E) :
    Bounded (Queue.revoke_unspecified coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self port) (E * 8 + 2) := by
  have hm := Nat.mul_le_mul_right 8 hE
  have h0 : (0#usize : Usize).val = 0 := by simp
  unfold Queue.revoke_unspecified
  bound_walk
  all_goals simp only [h0, Nat.sub_zero, Nat.add_zero] at *
  all_goals scalar_tac

theorem Udp.revoke_ended_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload :
    Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory
    M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows)
    (port : Std.U16) (count : Std.Usize) («at» : Std.Usize) {E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hE : ∀ j s, «at».val ≤ j.val → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        t j = ok (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.revoke_ended_loop memoryMemoryInst t port count «at»)
      ((count.val - «at».val) * (E * 8 + 6)) := by
  revert hE
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t «at» with
  | _ k ih =>
  intro hE
  subst hk
  rw [Udp.revoke_ended_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have hstep := Counted.mul_step (E * 8 + 6) hnxtv (by scalar_tac : «at».val < count.val)
    have IH : ∀ t', (∀ j s, nxt.val ≤ j.val →
        memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = ok (some s) →
        s.tx.len.val ≤ E) →
        Bounded (Udp.revoke_ended_loop memoryMemoryInst t' port count nxt)
          ((count.val - nxt.val) * (E * 8 + 6)) :=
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

theorem Udp.revoke_ended.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (port : Std.U16) {n : Usize} {E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.revoke_ended memoryMemoryInst self port) (n.val * (E * 8 + 6) + 2) := by
  have hE0 : ∀ j s, (0#usize : Usize).val ≤ j.val →
      memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok (some s) →
      s.tx.len.val ≤ E := fun j s _ h => hE j s h
  have h0 : (0#usize : Usize).val = 0 := by simp
  unfold Udp.revoke_ended
  bound_walk
  all_goals simp only [h0, Nat.sub_zero] at *
  all_goals scalar_tac

theorem Udp.permit_bootstrap.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) («at» : Std.Usize) {n : Usize} {E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.permit_bootstrap memoryMemoryInst self «at»)
      (n.val * (E * 8 + 8) + 32) := by
  have h0 : (0#usize : Usize).val = 0 := by simp
  have hmul : n.val * (E * 8 + 8) = n.val * (E * 8 + 6) + n.val * 2 := by ring
  unfold Udp.permit_bootstrap
  bound_walk
  bound_prep
  all_goals (try simp only [h0, Nat.sub_zero] at *)
  all_goals scalar_tac

end fictionet_layer_udp.Counted
