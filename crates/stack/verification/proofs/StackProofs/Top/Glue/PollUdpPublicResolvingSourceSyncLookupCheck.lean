import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryCheck
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRun
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupSizes

/-! # A sync writes the settings, then checks each source queued

The run logs the sources and the sizes when native code writes them. The table's entries change
once, at the source check, which also fills a zero IPv4 source from the addresses. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- The state after the settings are written and the sources checked. Every entry keeps its place,
and the report owed and the lookups stay. `told` and `sized` are what is logged before the check. -/
theorem PublicSourceState.synced {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u stored u' : Udp UM U P Rows Addr}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal) (told sized : UdpLiveCfg)
    {live : UdpLiveCfg} (slots : live.slotCount = (cfgWithLive c₀ q.live).slotCount)
    (toldSlots : told.slotCount = live.slotCount) (sizedSlots : sized.slotCount = live.slotCount)
    (installed : stored = { u with
      source4 := stored.source4, source6 := live.s6, addresses := stored.addresses
      size4_max := live.z4, size6_max := live.z6 })
    (source4 : UdpEffect.source4Of stored.source4 live.addrs = live.s4)
    (reads : UdpEffect.ReadsAs mem.AddressListInst stored.addresses live.addrs)
    (installedOk : CfgOk (cfgWithLive c₀ (some live))) (run : Udp.check_sources mem stored = ok u') :
    PublicSourceState mem c₀ facts₀ n u'
      (l ++ [.refresh told, .configured (.configure sized), .refresh live]) h { q with live := some live } tagged
      (entries.map (·.rechecked live.s4 live.s6 live.addrs)) refusal := by
  have source6 : stored.source6 = live.s6 := by rw [installed]
  have base := ((PublicSourceRunKept.told ⟨st.run, st.kept⟩ told (toldSlots.trans slots)).configured sized
    (sizedSlots.trans toldSlots.symm)).told live sizedSlots.symm
  rw [List.append_assoc, List.append_assoc] at base
  have table := udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows reads run
  have cfg : cfgWithLive c₀ (some live) =
      { { cfgWithLive c₀ q.live with z4 := live.z4, z6 := live.z6 } with
        s4 := UdpEffect.source4Of stored.source4 live.addrs, s6 := stored.source6, addrs := live.addrs } := by
    rw [source4, source6]
    cases old : q.live <;> rw [old] at slots <;> simp only [cfgWithLive, slots]
  have owed : u'.send_error = u.send_error := by rw [table.fields, installed]
  refine ⟨base.run, base.kept, ?_, by rw [owed]; exact st.slotSound, fun free e' he hop => ?_,
    fun i sock' read => ?_⟩
  · have b := (st.body.with_sizes live.z4 live.z6).checked storage.rows (s := stored) (by rw [installed]) reads
      (cfg ▸ installedOk) table
    rw [← cfg, source4, source6] at b
    exact b
  · obtain ⟨e, old, rfl⟩ := List.mem_map.mp he
    rw [PublicSourceEntry.rechecked_wait]
    exact st.lookupSound (owed.symm.trans free) e old hop
  · obtain ⟨sock, readOld, _⟩ := table.back storage.rows read
    obtain ⟨sock₁, ran, read₁, _⟩ := table.row i sock readOld
    obtain rfl := Option.some.inj (Library.ok_inj (read₁.symm.trans read))
    have rows : stored.rows = u.rows := by rw [installed]
    rw [rows] at readOld
    have allowed : sock.bootstrap = .Acquiring → (cfgWithLive c₀ q.live).boot = .Acquiring :=
      (st.checks i sock readOld).1
    rw [cfg]
    exact socketCheckSource_checks (mem := mem) (sock := sock) (sock' := sock₁) (ad := stored.addresses)
      (s4 := UdpEffect.source4Of stored.source4 live.addrs) (s6 := stored.source6)
      (c := { { cfgWithLive c₀ q.live with z4 := live.z4, z6 := live.z6 } with
        s4 := UdpEffect.source4Of stored.source4 live.addrs, s6 := stored.source6, addrs := live.addrs })
      reads allowed rfl rfl ran

#print axioms PublicSourceState.synced

end StackGlue.Poll
