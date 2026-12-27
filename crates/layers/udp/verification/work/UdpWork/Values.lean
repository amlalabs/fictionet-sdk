import FictionetLayerUdpCounted.Queue_pop_front
import UdpLayer.Effect.QueuePop
import FictionetLayerUdpCounted.Udp_refuse
import UdpLayer.Inv.Sim
import CoreProofs.Lemmas.CountedBound
import FictionetLayerUdpCounted.Queue_pop
import FictionetLayerUdpCounted.Udp_set_sizes

/-! # What `Queue.pop` and `refuse` leave

`pop` shortens a queue by one entry or leaves it; `refuse` pops the send
queue of one row and leaves the others and the host's addresses as they were.
The work bounds of `unsendable` and `pull` read these of the counted runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Queue.pop_len {M : Type _} {P : Type _} (coreconvertAsRefMSliceMetaInst :
    core.convert.AsRef M (Slice Meta)) (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M
    (Slice Meta)) (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice
    Std.U8)) (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice
    Std.U8)) (self : Queue M P) {q' : Queue M P} {c : Nat}
    (h : (Queue.pop coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self).run = ok (q',
        c)) : q'.len.val ≤ self.len.val := by
  have plain := (Queue.pop.erase coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
    coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self q').2 ⟨c, h⟩
  cases (UdpQueue.pop_effect _ _ _ _ _ _).mp plain with
  | empty => exact Nat.le_refl _
  | last _ fewer _ | next _ fewer _ _ _ _ =>
    have value := Counted.uscalar_sub_ok fewer
    simp only
    omega

/-- `refuse` keeps the host's addresses, and each row it leaves holds a send
queue no longer than the row it was. -/
theorem Udp.refuse_rows {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) («at» : Std.Usize) (hRows : UdpLayerSim.RowsOk
    memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s2 : Udp M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses} {c : Nat}
    (h : (Udp.refuse memoryMemoryInst self «at»).run = ok (s2, c)) :
    s2.addresses = self.addresses ∧ s2.source4 = self.source4 ∧ s2.source6 = self.source6 ∧
      ∀ j sk, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row s2.rows j = ok (some
          sk) →
        ∃ sk0, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
            (some sk0) ∧ sk.tx.len.val ≤ sk0.tx.len.val := by
  unfold Udp.refuse at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨p, _, _, hp, h, -⟩ := Counted.run_bind_inv_explicit h
  have hm := Counted.run_storage_ok hp
  obtain ⟨o, back⟩ := p
  cases o with
  | none =>
    have hs2 := (Counted.run_pure_value_ok h).1
    subst hs2
    refine ⟨rfl, rfl, rfl, fun j sk hr => ⟨sk, ?_, Nat.le_refl _⟩⟩
    rw [hRows.none_back _ _ _ hm] at hr
    exact hr
  | some s =>
    obtain ⟨q, _, _, hq, h, -⟩ := Counted.run_bind_inv_explicit h
    have hs2 := (Counted.run_pure_value_ok h).1
    subst hs2
    have hlen := Queue.pop_len _ _ _ _ s.tx hq
    refine ⟨rfl, rfl, rfl, fun j sk hr => ?_⟩
    have hw := (hRows.law.write self.rows «at» s back hm { s with tx := q, wait_v6 := .None }).rows j
    rw [hw] at hr
    by_cases hj : j = «at»
    · subst hj
      simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr
      subst hr
      obtain ⟨o', back', hat⟩ := hRows.law.agree self.rows j
      rw [hat.row_mut, ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact ⟨s, hat.row, hlen⟩
    · simp only [hj, ↓reduceIte] at hr
      exact ⟨sk, hr, Nat.le_refl _⟩

/-- Refusing from one socket keeps the number of row places. -/
theorem Udp.refuse_count {M : Type _} {Meta : Type _} {Payload : Type _} {Rows : Type _} {Addresses : Type _}
    (mem : memory.Memory M Meta Payload Rows Addresses) (s : Udp M Meta Payload Rows Addresses)
    (index : Usize) (law : UdpLayerSim.RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {next : Udp M Meta Payload Rows Addresses} {cost : Nat}
    (run : (Udp.refuse mem s index).run = ok (next, cost)) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count next.rows =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows := by
  unfold Udp.refuse at run
  obtain ⟨_, _, _, _, run, _⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨⟨socket, back⟩, _, _, read, run, _⟩ := Counted.run_bind_inv_explicit run
  have place := Counted.run_storage_ok read
  cases socket with
  | none =>
    obtain rfl := (Counted.run_pure_value_ok run).1
    rw [law.none_back _ _ _ place]
  | some socket =>
    obtain ⟨queue, _, _, _, run, _⟩ := Counted.run_bind_inv_explicit run
    obtain rfl := (Counted.run_pure_value_ok run).1
    exact (law.law.write s.rows index socket back place { socket with tx := queue, wait_v6 := .None }).count

end fictionet_layer_udp.Counted
