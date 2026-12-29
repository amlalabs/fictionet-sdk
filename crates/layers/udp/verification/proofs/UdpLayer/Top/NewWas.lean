import UdpLayer.Record.Build.Queue
import UdpLayer.Record.Build.Socket
import UdpLayer.Record.Build.Udp
import UdpLayer.Top.New
import UdpLayer.Top.NewFacts

/-! # The host `Udp::new` made, and what became of the rows it was given -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}
  {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {s : Udp X M P R AD}

/-- The host `Udp::new` made is the fresh host on its own rows and the addresses given, with the sizes, the key
and the IPv6 source given, and the memory's bootstrap mode. Its IPv4 source is the one given, or with none given
the first address held that is not zero. -/
theorem udp_new_host (made : Udp.new mem config host arenas = ok (some s)) :
    ∃ (boot : Bootstrap) (lists : UdpEffect.AddressLists), mem.BOOTSTRAP = ok boot ∧
      UdpEffect.ReadsAs mem.AddressListInst arenas.addresses lists ∧
      s = UdpBuild.udp s.rows arenas.addresses host.size4_max host.size6_max
        (source4 := if host.source4 ≠ 0#u32 then host.source4 else (lists.v4.val.find? (· ≠ 0#u32)).getD 0#u32)
        (source6 := host.source6) (ephemeral_key := host.ephemeral_key)
        (bootstrap := UdpBuild.bootstrapMode boot) (config := config) := by
  obtain ⟨boot, lists, _, takes, state⟩ := UdpLayerSim.new_start mem made
  have fresh := state.fields
  rw [source4Of_eq_find_ne_zero host.source4 _ takes.no_group] at fresh
  exact ⟨boot, lists, takes.mode, takes.addresses, fresh⟩

/-- `Udp::new` keeps the number of rows, leaves an empty place empty, and closes each socket over its own
slices. -/
theorem udp_new_closes (lawful : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (made : Udp.new mem config host arenas = ok (some s)) :
    ∃ count, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok count ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count ∧
      ∀ i : Usize, i.val < count.val →
        (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok none →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none) ∧
        ∀ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some old) →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some
            { UdpQueue.closed old with waiting := 0#usize, tx := UdpQueue.cleared old.tx }) := by
  obtain ⟨_, _, count, takes, state⟩ := UdpLayerSim.new_start mem made
  have rows := state.rows ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨lawful.1, lawful.2.1⟩, lawful.2.2.1, lawful.2.2.2⟩
  exact ⟨count, takes.count, rows.count, rows.closed⟩

/-- What no write of a socket changes of the rows, `Udp::new` leaves as it was. -/
theorem udp_new_keeps {α : Type} (part : R → α) (lawful : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (kept : ∀ t i row back row', mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t i = ok (some row, back) →
      part (back (some row')) = part t)
    (made : Udp.new mem config host arenas = ok (some s)) : part s.rows = part arenas.rows := by
  obtain ⟨_, _, _, _, state⟩ := UdpLayerSim.new_start mem made
  exact (state.rows ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨lawful.1, lawful.2.1⟩, lawful.2.2.1, lawful.2.2.2⟩).kept part kept

/-- Rows of closed, empty sockets come back from `Udp::new` as they went in, where rows that read alike are the
same rows. -/
theorem udp_new_keeps_closed (lawful : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (alike : ∀ before after : R, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count before →
      (∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i) → after = before)
    (made : Udp.new mem config host arenas = ok (some s)) {count : Usize}
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok count)
    (each : ∀ i : Usize, i.val < count.val → ∃ (rxm txm : M) (rxp txp : P),
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some
        (UdpBuild.socket 0#u16 (UdpBuild.queue rxm rxp) (UdpBuild.queue txm txp)))) :
    s.rows = arenas.rows := by
  obtain ⟨n, was, now, closed⟩ := udp_new_closes lawful made
  obtain rfl := Library.ok_inj (counted.symm.trans was)
  refine alike arenas.rows s.rows (now.trans counted.symm) fun i => ?_
  by_cases inside : i.val < count.val
  · obtain ⟨_, _, _, _, row⟩ := each i inside
    exact ((closed i inside).2 _ row).trans row.symm
  · rw [lawful.2.2.1 _ count i now (by omega), lawful.2.2.1 _ count i counted (by omega)]

#print axioms udp_new_host
#print axioms udp_new_closes
#print axioms udp_new_keeps
#print axioms udp_new_keeps_closed

end UdpLayerTop
