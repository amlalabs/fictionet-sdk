import UdpWork.Prepare
import UdpWork.Values
import UdpLayer.Top.RetryAt
import UdpLayer.Top.QueuesWithin
import StackWork.Udp.Addresses

/-! # The send queues UDP's work is counted by

A state under `Sim` whose send queues hold at most `E` datagrams in at most `T` octets gives the counted calls their
bounds (`send_queues`), before and after `retry_at` (`retried_facts`). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_udp UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackWork.Udp

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
  {ups : List Up'} {n : Usize} {E T : Nat}

/-- The octets of each send queue bound its size. -/
theorem queues_within (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (hs : Sim mem c s q ups n)
    (hT : ∀ j sk p, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sk.tx.payload = ok p → p.length ≤ T) :
    QueuesWithin mem (fun _ => Usize.max) T s := by
  intro i sock read
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj ((hRows.past _ n i hs.count (Nat.le_of_not_lt past)).symm.trans read)
  obtain ⟨_, met, _, tx⟩ := (hs.rows.choose_spec.1 i sock inside read).tx
  exact ⟨_, _, _, tx.view, met.property, hT i sock _ read tx.view.hpay⟩

/-- What the counted calls read of the send queues. -/
theorem send_queues (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {places : Usize → Nat} (within : QueuesWithin mem places T s)
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) → sk.tx.len.val ≤ E) :
    fictionet_layer_udp.Counted.SendQueues mem s.rows T E := by
  have read : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      fictionet_layer_udp.Counted.Queue.Within mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx T E := by
    intro i sock row
    obtain ⟨_, _, _, view, -, octets⟩ := within i sock row
    refine ⟨hE i sock row, (layout_tail view.layout).trans octets, fun p back write => ?_⟩
    obtain ⟨_, writes, -⟩ := lawful_of hP view.hpay
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (writes.symm.trans write)
    exact octets
  refine ⟨read, fun i sock back write => ?_⟩
  obtain ⟨_, _, access⟩ := hRows.law.agree s.rows i
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (access.row_mut.symm.trans write)
  exact read i sock access.row

/-- After `retry_at` the rows, the address lists and the send queues are as many and as long. -/
theorem retried_facts (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (hs : Sim mem c s q ups n) {places : Usize → Nat}
    (within : QueuesWithin mem places T s)
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) → sk.tx.len.val ≤ E) (now : U64) :
    ∀ s2 w, (fictionet_layer_udp.Counted.Udp.retry_at mem s now).run = ok (s2, w) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s2.rows = ok n ∧
      (∀ sl, mem.AddressListInst.ipv4 s2.addresses = ok sl → (Slice.len sl).val ≤ addrLen c) ∧
      (∀ sl, mem.AddressListInst.ipv6 s2.addresses = ok sl → (Slice.len sl).val ≤ addrLen c) ∧
      fictionet_layer_udp.Counted.SendQueues mem s2.rows T E := by
  intro s2 w run
  obtain ⟨after, ran, sim, was⟩ := udp_retry_at hRows hs now
  obtain rfl := Library.ok_inj (ran.symm.trans ((fictionet_layer_udp.Counted.Udp.retry_at.erase mem s now s2).2 ⟨w, run⟩))
  refine ⟨sim.count, addr4_le mem sim, addr6_le mem sim, send_queues mem hP hRows (within.kept fun i new read => ?_) fun i new read => ?_⟩
  · obtain ⟨old, before, tx⟩ := was i new read
    exact ⟨old, before, .of_tx tx⟩
  · obtain ⟨old, before, tx⟩ := was i new read
    exact tx ▸ hE i old before

end StackWork.Udp
