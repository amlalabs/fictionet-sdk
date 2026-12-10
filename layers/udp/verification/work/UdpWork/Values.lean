import FictionetLayerUdpCounted.Queue_pop
import FictionetLayerUdpCounted.Udp_refuse
import UdpLayer.Inv.Sim
import CoreProofs.Lemmas.CountedBound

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
  unfold Queue.pop at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  split at h
  · rw [(Counted.run_pure_value_ok h).1]
  · obtain ⟨i, _, _, hi, h, -⟩ := Counted.run_bind_inv_explicit h
    have hv := Counted.uscalar_sub_ok (Counted.run_lift_ok hi)
    split at h
    · rw [(Counted.run_pure_value_ok h).1]
      dsimp only
      omega
    · obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
      obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
      obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
      rw [(Counted.run_pure_value_ok h).1]
      dsimp only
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
    have hw := (hRows.law.write self.rows «at» s back hm { s with tx := q }).rows j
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

end fictionet_layer_udp.Counted
