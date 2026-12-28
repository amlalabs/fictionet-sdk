import FictionetLayerUdpCounted.Udp_refuse
import UdpLayer.Effect.Refuse
import UdpLayer.Lemmas.QueueRemove
import UdpLayer.Inv.Sim
import UdpWork.QueueRemove

/-! # What `refuse` leaves

`refuse` takes a datagram out of the send queue of one row and leaves the others
and the host's addresses as they were.
The work bounds of `unsendable` and `pull` read these of the counted runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

/-- Every socket's send queue holds at most `E` datagrams, in at most `T`
octets of storage. -/
structure SendQueues {X M P R AD : Type _} (mem : memory.Memory X M P R AD) (t : R) (T E : Nat) : Prop where
  /-- As `row` reads it. -/
  read : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
    Queue.Within mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx T E
  /-- As `row_mut` hands it out. -/
  write : ∀ i sock back, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t i = ok (some sock, back) →
    Queue.Within mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx T E

/-- Refusing takes one datagram out of a send queue. -/
theorem Udp.refuse.work {X M P R AD : Type _} (mem : memory.Memory X M P R AD) (s : Udp X M P R AD) (at_ : Usize)
    {T E : Nat} (reads : SendQueues mem s.rows T E) :
    Bounded (Udp.refuse mem s at_) (T * 4 + E * 5 + 12) := by
  have within := reads.write at_
  unfold Udp.refuse
  bound_done_split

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
  cases (UdpLayerSim.refuse_effect _ _ _ _).1 ((Udp.refuse.erase memoryMemoryInst self «at» s2).2 ⟨c, h⟩) with
  | absent write =>
    refine ⟨rfl, rfl, rfl, fun j sk hr => ⟨sk, ?_, Nat.le_refl _⟩⟩
    rw [← hRows.none_back _ _ _ write]
    exact hr
  | @dropped s back q write drop =>
    refine ⟨rfl, rfl, rfl, fun j sk hr => ?_⟩
    rw [(hRows.law.write self.rows «at» s back write { s with tx := q }).rows j] at hr
    by_cases hj : j = «at»
    · subst hj
      simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr
      subst hr
      obtain ⟨_, _, hat⟩ := hRows.law.agree self.rows j
      rw [hat.row_mut] at write
      obtain ⟨rfl, -⟩ := Library.ok_pair_inj write
      exact ⟨s, hat.row, UdpQueue.remove_len _ _ _ _ drop⟩
    · simp only [hj, ↓reduceIte] at hr
      exact ⟨sk, hr, Nat.le_refl _⟩

end fictionet_layer_udp.Counted
