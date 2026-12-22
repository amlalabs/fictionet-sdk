import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupDrain
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryCheck

/-! # The source check at the end of a sync

The run has the new sources already. The table has them after this check: it reads each
queued entry's source again, and fills a zero IPv4 source from the addresses. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- With the slot empty and no failed lookup left, the source check gives a state of the table. -/
theorem PublicSourceDraining.check_sources {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ c : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr}
    {u u' : Udp UM U P Rows Addr} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups} {a : UdpEffect.AddressLists}
    (st : PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u l h q tagged entries lookups)
    (free : u.send_error = none) (clean : NoFailedLookupBelow mem u.rows n.val)
    (reads : UdpEffect.ReadsAs mem.AddressListInst u.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive u a)))) (run : Udp.check_sources mem u = ok u') :
    PublicSourceState mem c₀ facts₀ n u' (l ++ [.refresh (udpCheckedLive u a)]) h
      { q with live := some (udpCheckedLive u a) } tagged
      (entries.map (·.rechecked (udpCheckedLive u a).s4 (udpCheckedLive u a).s6 a)) lookups none := by
  have sound := st.sound clean
  have body := st.body
  rw [← free] at body
  have hCfg : cfgWithLive c₀ (some (udpCheckedLive u a)) =
      { c with s4 := UdpEffect.source4Of u.source4 a, s6 := u.source6, addrs := a } := by
    have z4 : u.size4_max = c.z4 := body.config.size4_max
    have z6 : u.size6_max = c.z6 := body.config.size6_max
    have near := st.near
    unfold SameButSources at near
    cases live : q.live <;> rw [live] at near <;> simp only [cfgWithLive, udpCheckedLive, z4, z6] at near ⊢ <;>
      exact congrArg (fun x : Cfg => { x with
        s4 := UdpEffect.source4Of u.source4 a, s6 := u.source6, addrs := a, z4 := c.z4, z6 := c.z6 }) near.symm
  have table := udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows reads run
  have base := st.base.told (udpCheckedLive u a)
  refine ⟨base.run, base.kept, .inl (by rw [table.fields]; exact free), ?_, fun _ => sound.1, fun _ => sound.2,
    fun i sock' read => ?_⟩
  · rw [hCfg]
    exact body.checked storage.rows rfl reads (hCfg ▸ installedOk) table
  · obtain ⟨sock, readOld, _⟩ := table.back storage.rows read
    obtain ⟨sock₁, ran, read₁, _⟩ := table.row i sock readOld
    obtain rfl := Option.some.inj (Library.ok_inj (read₁.symm.trans read))
    rw [hCfg]
    exact socketCheckSource_checks (c := { c with
      s4 := UdpEffect.source4Of u.source4 a, s6 := u.source6, addrs := a }) reads (st.checks i sock readOld).1 rfl rfl ran

#print axioms PublicSourceDraining.check_sources

end StackGlue.Poll
