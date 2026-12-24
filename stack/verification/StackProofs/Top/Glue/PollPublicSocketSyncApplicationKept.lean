import StackProofs.Top.Glue.PollPublicSocketSyncApplicationState
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog

/-! # What a public `sync_sockets` leaves owed, queued and waiting -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The SEND error slot and the waits. The fast branch writes nothing. The slow one
keeps what is owed, and every row keeps its wait, a failed lookup too: the next pull
reports them. -/
theorem PublicSyncResolving.slot {before after : State} {history final : ColdWildcardResolvingHistory}
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after final) :
    (PublicSyncBranch tcp udp before after false ∧ final = history) ∨
    (PublicSyncBranch tcp udp before after true ∧
      after.sockets.udp.udp.send_error = before.sockets.udp.udp.send_error ∧
      after.sockets.udp.udp.send_error_at = before.sockets.udp.udp.send_error_at ∧
      final.base.refusal = history.base.refusal ∧
      ∀ i sock, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          before.sockets.udp.udp.rows i = ok (some sock) →
        ∃ sock', udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          after.sockets.udp.udp.rows i = ok (some sock') ∧ sock'.wait_v6 = sock.wait_v6) := by
  cases done with
  | fast branch => exact .inl ⟨branch, rfl⟩
  | slow branch udpDone synced =>
    exact .inr ⟨branch, by rw [udpDone.host], by rw [udpDone.host], rfl, synced.waits⟩

theorem PublicSyncOrdinary.slot {before after : State} {history final : ColdWildcardEgressHistory}
    (done : PublicSyncOrdinary tcp udp history before after final) :
    (PublicSyncBranch tcp udp before after false ∧ final = history) ∨
    (PublicSyncBranch tcp udp before after true ∧
      after.sockets.udp.udp.send_error = before.sockets.udp.udp.send_error ∧
      after.sockets.udp.udp.send_error_at = before.sockets.udp.udp.send_error_at ∧
      final.refusal = history.refusal ∧
      ∀ i sock, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          before.sockets.udp.udp.rows i = ok (some sock) →
        ∃ sock', udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          after.sockets.udp.udp.rows i = ok (some sock') ∧ sock'.wait_v6 = sock.wait_v6) := by
  cases done with
  | fast branch => exact .inl ⟨branch, rfl⟩
  | slow branch udpDone read =>
    exact .inr ⟨branch, by rw [udpDone.host], by rw [udpDone.host], rfl, read.waits⟩

/-- Every wildcard queued before the call is queued after it, on its row and at its
index, also one that no longer fits. -/
theorem PublicSyncResolving.queued {before after : State} {history final : ColdWildcardResolvingHistory}
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after final) :
    ∀ t ∈ history.base.tracked, ∃ t' ∈ final.base.tracked, t'.occ = t.occ ∧ t'.pos = t.pos := by
  cases done with
  | fast _ => exact fun t ht => ⟨t, ht, rfl, rfl⟩
  | slow _ _ _ => exact fun t ht => ⟨_, List.mem_map_of_mem ht, rfl, rfl⟩

theorem PublicSyncOrdinary.queued {before after : State} {history final : ColdWildcardEgressHistory}
    (done : PublicSyncOrdinary tcp udp history before after final) :
    ∀ t ∈ history.tracked, ∃ t' ∈ final.tracked, t'.occ = t.occ ∧ t'.pos = t.pos := by
  cases done with
  | fast _ => exact fun t ht => ⟨t, ht, rfl, rfl⟩
  | slow _ _ _ => exact fun t ht => ⟨_, List.mem_map_of_mem ht, rfl, rfl⟩

/-- A row that waits for a lookup still waits for it, with the same token in the
native row, and the wildcard that waits is still its first entry. -/
theorem PublicSyncResolving.waiting {before after : State} {history final : ColdWildcardResolvingHistory}
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after final)
    (initial : history.At udp c₀ facts₀ n before.sockets) {i : Usize} {hop : U64}
    (waits : history.lookups i = .resolving hop) :
    ∃ t ∈ history.base.tracked, t.occ.slot = i ∧ t.pos = 0 ∧ final.lookups i = .resolving hop ∧
      (∃ t' ∈ final.base.tracked, t'.occ = t.occ ∧ t'.pos = 0) ∧
      ∃ sock, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        after.sockets.udp.udp.rows i = ok (some sock) ∧ sock.wait_v6 = .Resolving hop := by
  obtain ⟨_, _, _, _, st⟩ := id initial
  obtain ⟨t, ht, slot, pos, _⟩ := st.body.lookupHead i (by rw [waits]; simp)
  subst slot
  obtain ⟨inside, sock, read⟩ := st.body.present t ht
  have head : coldWildcardAt history.base.tracked t.occ.slot 0 = true :=
    List.any_eq_true.mpr ⟨t, ht, by simp [pos]⟩
  obtain ⟨es, met, pay, queue⟩ := (st.body.fifo _ sock inside read).tx
  have nativeWait : sock.wait_v6 = .Resolving hop := by
    have nonempty : sock.tx.len ≠ 0#usize := fun empty => by
      have len := queue.view.len
      rw [empty] at len
      obtain ⟨_, _, entry, _⟩ := queue.wildcards t ht rfl
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp entry
      exact absurd (len ▸ lt) (Nat.not_lt_zero _)
    have here := st.body.heads _ sock inside read nonempty
    rw [head, ite_eq_left rfl, waits] at here
    exact here
  refine ⟨t, ht, rfl, pos, ?_⟩
  cases done with
  | fast branch =>
    cases branch with
    | fast _ _ unchanged => exact ⟨waits, ⟨t, ht, rfl, pos⟩, sock, by rw [unchanged]; exact read, nativeWait⟩
  | slow _ _ synced =>
    obtain ⟨sock', read', kept⟩ := synced.waits _ sock read
    exact ⟨waits, ⟨_, List.mem_map_of_mem ht, rfl, pos⟩, sock', read', kept.trans nativeWait⟩

#print axioms PublicSyncResolving.slot
#print axioms PublicSyncOrdinary.slot
#print axioms PublicSyncResolving.queued
#print axioms PublicSyncOrdinary.queued
#print axioms PublicSyncResolving.waiting

end StackGlue.Poll
