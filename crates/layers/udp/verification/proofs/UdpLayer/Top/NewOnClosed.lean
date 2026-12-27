import UdpLayer.Record.Build.Queue
import UdpLayer.Record.Build.Socket
import UdpLayer.Record.Build.Udp
import UdpLayer.Top.AddressListReads
import UdpLayer.Top.Limits
import UdpLayer.Top.New
import UdpLayer.Top.NewFacts
import UdpLayer.Top.NewWas
import UdpLayer.Top.NoAddresses

/-! # What `Udp::new` answers on rows of closed, empty sockets -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- `Udp::new` on settings it takes, where every place holds a closed, empty socket whose queues fit, and rows that
read alike are the same rows: it answers the fresh host on the rows and addresses given, with the sizes, the key
and the IPv6 source given, and the memory's bootstrap mode. Its IPv4 source is the one given, or with none given
the first address held that is not zero. -/
theorem udp_new_on_closed (lawful : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (alike : ∀ before after : R, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count before →
      (∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i) → after = before)
    {config : memory.Config} {host : memory.HostConfig} {rows : R} {addresses : AD} {boot : Bootstrap}
    {lists : UdpEffect.AddressLists} {count : Usize} (booted : mem.BOOTSTRAP = ok boot)
    (reads : UdpEffect.ReadsAs mem.AddressListInst addresses lists)
    (takes : UdpLayerSim.Takes config host lists count)
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok count)
    (each : ∀ i : Usize, i.val < count.val → ∃ (rxm txm : M) (rxp txp : P) (places : UdpLayerSim.QueueSlices),
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some
        (UdpBuild.socket 0#u16 (UdpBuild.queue rxm rxp) (UdpBuild.queue txm txp))) ∧
      UdpLayerSim.QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        (UdpBuild.socket 0#u16 (UdpBuild.queue rxm rxp) (UdpBuild.queue txm txp)) config.entries.val
        config.payload_bytes.val (Usize.max / 2) places) :
    Udp.new mem config host { rows, addresses } =
      ok (some (UdpBuild.udp rows addresses host.size4_max host.size6_max
        (source4 := if host.source4 ≠ 0#u32 then host.source4 else (lists.v4.val.find? (· ≠ 0#u32)).getD 0#u32)
        (source6 := host.source6) (ephemeral_key := host.ephemeral_key)
        (bootstrap := UdpBuild.bootstrapMode boot) (config := config))) := by
  have rowsOk : UdpLayerSim.RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨lawful.1, lawful.2.1⟩, lawful.2.2.1, lawful.2.2.2⟩
  have held : ∀ (i : Usize) (sock : Socket M P), i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) →
      ∃ (rxm txm : M) (rxp txp : P) (places : UdpLayerSim.QueueSlices),
        sock = UdpBuild.socket 0#u16 (UdpBuild.queue rxm rxp) (UdpBuild.queue txm txp) ∧
        UdpLayerSim.QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock config.entries.val config.payload_bytes.val
          (Usize.max / 2) places := fun i sock inside was => by
    obtain ⟨rxm, txm, rxp, txp, places, row, fits⟩ := each i inside
    obtain rfl := Option.some.inj (Library.ok_inj (was.symm.trans row))
    exact ⟨rxm, txm, rxp, txp, places, rfl, fits⟩
  obtain ⟨made, run, some_, _⟩ := UdpLayerSim.udp_new_answers rowsOk config host { rows, addresses } booted counted
    reads fun i sock inside was => by
      obtain ⟨_, _, _, _, _, _, fits⟩ := held i sock inside was
      exact ⟨_, _, _, _, fits.rx_meta, fits.rx_payload, fits.tx_meta, fits.tx_payload⟩
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp (some_.mpr ⟨takes,
    fun i inside => let ⟨_, _, _, _, _, row, _⟩ := each i inside; ⟨_, row⟩,
    fun i sock inside was => by
      obtain ⟨_, _, _, _, places, _, fits⟩ := held i sock inside was
      exact ⟨places, fits⟩⟩)
  obtain ⟨_, _, _, given, state⟩ := UdpLayerSim.new_start mem run
  obtain rfl := Library.ok_inj (booted.symm.trans given.mode)
  obtain rfl := udpReadsAs_unique reads given.addresses
  obtain rfl := Library.ok_inj (counted.symm.trans given.count)
  have same : s.rows = rows := udp_new_keeps_closed lawful alike run counted fun i inside =>
    let ⟨rxm, txm, rxp, txp, _, row, _⟩ := each i inside; ⟨rxm, txm, rxp, txp, row⟩
  have fresh := state.fields
  rw [same, source4Of_eq_find_ne_zero host.source4 _ takes.no_group] at fresh
  exact run.trans (congrArg (fun host => ok (some host)) fresh)

/-- The same with no address held and nothing given but a key: the host has no source. -/
theorem udp_new_unaddressed {X M P R : Type} 
    {mem : memory.Memory X M P R (memory.Addresses (Array Std.U32 4#usize) (Array Std.U128 4#usize))}
    (addressed : mem.AddressListInst = memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList
      (Array.Insts.CoreConvertAsRefSlice U32 4#usize) (Array.Insts.CoreConvertAsRefSlice U128 4#usize))
    (lawful : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (alike : ∀ before after : R, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count before →
      (∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i) → after = before)
    {boot : Bootstrap} (booted : mem.BOOTSTRAP = ok boot) (config : memory.Config) (key : Std.Array U8 32#usize)
    {rows : R} (entries : config.entries.val ≠ 0) (payload : 1452 ≤ config.payload_bytes.val)
    (metas : 2 * config.sockets.val * config.entries.val < Usize.max)
    (bytes : 2 * config.sockets.val * config.payload_bytes.val < Usize.max)
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok config.sockets)
    (each : ∀ i : Usize, i.val < config.sockets.val →
      ∃ (rxm txm : M) (rxp txp : P) (places : UdpLayerSim.QueueSlices),
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some
          (UdpBuild.socket 0#u16 (UdpBuild.queue rxm rxp) (UdpBuild.queue txm txp))) ∧
        UdpLayerSim.QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          (UdpBuild.socket 0#u16 (UdpBuild.queue rxm rxp) (UdpBuild.queue txm txp)) config.entries.val
          config.payload_bytes.val (Usize.max / 2) places) :
    Udp.new mem config { memory.HostConfig.ZERO with ephemeral_key := key }
        { rows, addresses := memory.AddressesArrayU324ArrayU1284.NONE } =
      ok (some (UdpBuild.udp rows memory.AddressesArrayU324ArrayU1284.NONE 0#usize 0#usize (ephemeral_key := key)
        (bootstrap := UdpBuild.bootstrapMode boot) (config := config))) := by
  obtain ⟨lists, reads, noGroup, noAny⟩ := UdpLayerSim.no_addresses_read
  have none4 : lists.v4.val.find? (· ≠ 0#u32) = none := by
    rw [← Library.ok_inj reads.ipv4]
    simp [memory.AddressesArrayU324ArrayU1284.NONE, Array.repeat_val]
  rw [← addressed] at reads
  rw [zero_host key]
  have run := udp_new_on_closed lawful alike booted reads (host := ⟨0#u32, 0#u128, 0#usize, 0#usize, key⟩)
    ⟨entries, payload, metas, bytes, .inl rfl, .inl rfl, noGroup, noAny, le_rfl⟩ counted each
  rw [none4] at run
  simpa using run

#print axioms udp_new_on_closed
#print axioms udp_new_unaddressed

end UdpLayerTop
