import StackProofs.Top.Glue.PollEntryUdpConfiguredDrain
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Effect.Unsendable

/-! # Native UDP synchronization admission, source validity, and repair spec

Builds on `PollEntryUdpConfiguredDrain` to provide:
1. Concrete `UdpAddresses` readback laws for both borrowed (`&mut [T]`) and owned
   (`Vec<T>`) storage, `StackUdpSourcesValid` from `InterfaceOf.new` and
   `Stack.copied`, and conversion into `UdpLayerSim.CfgOk`.
2. Exact scope of queued-source compatibility (`O7QueueSourcesCompatible`):
   discharged unconditionally for empty queues, unchanged sources, and all
   bootstrap (`BootSource`) and ended-permit (`RevokedSource`) entries, while
   keeping the exact remaining obligation explicit for `CheckedSource` entries
   under source changes.
3. Native `UdpSyncCallAdmit` predicate matching `.setSizes`/`.checkSources`
   unconditional discharge and leaving `.setSources` explicitly guarded.
4. Abstract characterization of the missing semantic properties when queued sends
   outlive a source change (`UdpSourceRepairSpec`), keeping concrete reproducers
   outside this lane and never asserting an unproved universal source guard. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section AddressLawAndSourceCompatibility

variable {R MB : Usize} {UM UE U P Rows Addr : Type}

private abbrev uRowsOfA (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- View `Stack.addresses` (`Addresses (Array U32 4) (Array U128 4)`) as UDP's
slice-based `UdpEffect.AddressLists`. -/
def addressListsOf (ad : StackEffect.StorageSliceVec.UdpAddresses) : UdpEffect.AddressLists where
  v4 := ad.v4.to_slice
  v6 := ad.v6.to_slice
  any_ip := ad.any_ip

/-- Concrete storage law connecting `UdpMemory.set_addresses` to
`AddressListInst` readback (`UdpEffect.ReadsAs`). -/
def UdpAddressesLawful (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop :=
  ∀ prev next addrs',
    udp.set_addresses prev next = ok addrs' →
    UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs'
      (addressListsOf next)

theorem borrowUdpSocketsMemory_addressesLawful (boot : Bootstrap) :
    UdpAddressesLawful (StackEffect.StorageSliceVec.borrowUdpSocketsMemory boot) := by
  intro _ next addrs' h
  cases Library.ok_inj h
  exact ⟨rfl, rfl, rfl⟩

theorem vecUdpSocketsMemory_addressesLawful (boot : Bootstrap) :
    UdpAddressesLawful (StackEffect.StorageSliceVec.vecUdpSocketsMemory boot) := by
  intro _ next addrs' h
  cases Library.ok_inj h
  exact ⟨rfl, rfl, rfl⟩

/-- Address validity in the socket cache, independent of the IP admission mode. -/
structure StackUdpAddressValidity (st : Stack R MB) : Prop where
  s4_not_group : st.sources.1 ≠ 0#u32 → group4 st.sources.1 = ok false
  s6_not_group : st.sources.2 ≠ 0#u128 → group6 st.sources.2 = ok false
  addrs4 : ∀ x ∈ (addressListsOf st.addresses).v4.val,
    group4 x = ok false ∧ (st.sources.1 = 0#u32 → x = 0#u32)
  addrs6_not_group : ∀ x ∈ (addressListsOf st.addresses).v6.val, group6 x = ok false

/-- Native stack source validity matching every address requirement of
`UdpLayerSim.CfgOk`: non-group primary/secondary addresses, no secondary IPv4
addresses while `sources.1 = 0`, and `any_ip = false`. -/
structure StackUdpSourcesValid (st : Stack R MB) : Prop where
  s4_not_group : st.sources.1 ≠ 0#u32 → group4 st.sources.1 = ok false
  s6_not_group : st.sources.2 ≠ 0#u128 → group6 st.sources.2 = ok false
  addrs4 : ∀ x ∈ (addressListsOf st.addresses).v4.val,
    group4 x = ok false ∧ (st.sources.1 = 0#u32 → x = 0#u32)
  addrs6_not_group : ∀ x ∈ (addressListsOf st.addresses).v6.val, group6 x = ok false
  no_any_ip : (addressListsOf st.addresses).any_ip = false

theorem StackUdpSourcesValid.addressValidity {st : Stack R MB} (valid : StackUdpSourcesValid st) :
    StackUdpAddressValidity st :=
  ⟨valid.s4_not_group, valid.s6_not_group, valid.addrs4, valid.addrs6_not_group⟩

/-- The native IPv4 source chooser selects the cached primary source. -/
theorem StackUdpAddressValidity.source4_eq {st : Stack R MB} (h : StackUdpAddressValidity st) :
    UdpEffect.source4Of st.sources.1 (addressListsOf st.addresses) = st.sources.1 := by
  unfold UdpEffect.source4Of
  by_cases h0 : st.sources.1 = 0#u32
  · have hcond : (st.sources.1 != 0#u32) = false := by simp [h0]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone : (addressListsOf st.addresses).v4.val.find? UdpEffect.source4Test = none := by
      rw [List.find?_eq_none]
      intro x hx
      have hx0 := (h.addrs4 x hx).2 h0
      simp [UdpEffect.source4Test, hx0]
    rw [hnone, h0]; rfl
  · simp [bne_iff_ne.mpr h0]

/-- Under `StackUdpSourcesValid`, `source4Of st.sources.1 (addressListsOf st.addresses)`
equals `st.sources.1` and the resulting target `UdpLayerSim.Cfg` satisfies `CfgOk`. -/
theorem StackUdpSourcesValid.toCfgOk {st : Stack R MB} (h : StackUdpSourcesValid st)
    (cap slotCount : Nat) (ephemeralKey : Std.Array U8 32#usize) (boot : Bootstrap)
    (hCap : Udp.Host.minReceiveBuffer false ≤ cap) :
    let a := addressListsOf st.addresses
    UdpEffect.source4Of st.sources.1 a = st.sources.1 ∧
    CfgOk (Cfg.mk st.sources.1 st.sources.2 st.sizes.1 st.sizes.2 cap ephemeralKey slotCount a boot) := by
  exact ⟨h.addressValidity.source4_eq,
    ⟨hCap, h.s4_not_group, h.s6_not_group, h.addrs4, h.addrs6_not_group, h.no_any_ip⟩⟩

private theorem group4_zero_ok : group4 0#u32 = ok false := by
  rw [UdpEffect.group4_eq]; rfl

private theorem mem_list_set {α : Type} {l : List α} {i : Nat} {v x : α}
    (h : x ∈ l.set i v) : x = v ∨ x ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hr)
    | succ i' =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | hr
      · exact Or.inr List.mem_cons_self
      · rcases ih hr with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem group6_zero_ok : group6 0#u128 = ok false := by
  rw [UdpEffect.group6_eq]; rfl

/-- The native cache copies valid addresses and the actual IP admission bit. -/
theorem stack_copied_udp_address_validity {st st' : Stack R MB}
    (hV4 : ∀ i (_hi : i < st.ip.host.v4_len.val) (hb : i < st.ip.host.v4.val.length),
      i < 4 → (st.ip.host.v4.val[i]'hb).address ≠ 0#u32 ∧
        group4 (st.ip.host.v4.val[i]'hb).address = ok false)
    (hV6 : ∀ i (_hi : i < st.ip.host.v6_len.val) (hb : i < st.ip.host.v6.val.length),
      i < 4 → group6 (st.ip.host.v6.val[i]'hb).address = ok false)
    (hCopied : Stack.copied st = ok st') :
    StackUdpAddressValidity st' ∧ (addressListsOf st'.addresses).any_ip = st.ip.host.config.any_ip := by
  unfold Stack.copied at hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨⟨v4, v6⟩, hFirst, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨addrs, hAll, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  cases Library.ok_inj hCopied
  have hv4Spec : (st.ip.host.v4_len.val = 0 → v4 = 0#u32) ∧
      (0 < st.ip.host.v4_len.val → v4 ≠ 0#u32 ∧ group4 v4 = ok false) ∧
      (v6 ≠ 0#u128 → group6 v6 = ok false) := by
    unfold Stack.first_addresses at hFirst
    obtain ⟨v4', hv4', hFirst⟩ := Library.bind_ok_inv hFirst
    have hv4Parts : (st.ip.host.v4_len.val = 0 → v4' = 0#u32) ∧
        (0 < st.ip.host.v4_len.val → v4' ≠ 0#u32 ∧ group4 v4' = ok false) := by
      split at hv4'
      · rename_i hpos
        obtain ⟨c, hc, hv4'⟩ := Library.bind_ok_inv hv4'
        cases Library.ok_inj hv4'
        have hlen4 : st.ip.host.v4.val.length = 4 := st.ip.host.v4.property
        have hidx : c = st.ip.host.v4.val[0]'(by omega) := by
          obtain ⟨c', hc', hce⟩ := Library.ok_of_spec
            (Array.index_usize_spec st.ip.host.v4 0#usize (by simp [Std.Array.length, hlen4]))
          cases Library.ok_inj (hc.symm.trans hc'); exact hce
        rw [hidx]
        have hposN : 0 < st.ip.host.v4_len.val := hpos
        exact ⟨fun h0 => by omega, fun _ => hV4 0 hposN (by omega) (by omega)⟩
      · rename_i hnpos
        cases Library.ok_inj hv4'
        have h0 : ¬ 0 < st.ip.host.v4_len.val := hnpos
        exact ⟨fun _ => rfl, fun hpos => by omega⟩
    split at hFirst
    · rename_i hpos6
      obtain ⟨c6, hc6, hFirst⟩ := Library.bind_ok_inv hFirst
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hFirst
      have hlen6 : st.ip.host.v6.val.length = 4 := st.ip.host.v6.property
      have hidx6 : c6 = st.ip.host.v6.val[0]'(by omega) := by
        obtain ⟨c', hc', hce⟩ := Library.ok_of_spec
          (Array.index_usize_spec st.ip.host.v6 0#usize (by simp [Std.Array.length, hlen6]))
        cases Library.ok_inj (hc6.symm.trans hc'); exact hce
      rw [hidx6]
      have hpos6N : 0 < st.ip.host.v6_len.val := hpos6
      exact ⟨hv4Parts.1, hv4Parts.2, fun _ => hV6 0 hpos6N (by omega) (by omega)⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hFirst
      exact ⟨hv4Parts.1, hv4Parts.2, fun hne => (hne rfl).elim⟩
  unfold Stack.all_addresses at hAll
  obtain ⟨⟨hHost, av4, av6⟩, hLoop, hAll⟩ := Library.bind_ok_inv hAll
  cases Library.ok_inj hAll
  have hLoopSpec : ∀ v4Cur v6Cur at_ res,
      Stack.all_addresses_loop st.ip.host v4Cur v6Cur at_ = ok res →
      (∀ x ∈ v4Cur.val, group4 x = ok false ∧ (st.ip.host.v4_len.val = 0 → x = 0#u32)) →
      (∀ x ∈ v6Cur.val, group6 x = ok false) →
      res.1 = st.ip.host ∧
      (∀ x ∈ res.2.1.val, group4 x = ok false ∧ (st.ip.host.v4_len.val = 0 → x = 0#u32)) ∧
      (∀ x ∈ res.2.2.val, group6 x = ok false) := by
    apply Stack.all_addresses_loop.fixpoint_induct st.ip.host
      (motive := fun loop => ∀ v4Cur v6Cur at_ res, loop v4Cur v6Cur at_ = ok res →
        (∀ x ∈ v4Cur.val, group4 x = ok false ∧ (st.ip.host.v4_len.val = 0 → x = 0#u32)) →
        (∀ x ∈ v6Cur.val, group6 x = ok false) →
        res.1 = st.ip.host ∧
        (∀ x ∈ res.2.1.val, group4 x = ok false ∧ (st.ip.host.v4_len.val = 0 → x = 0#u32)) ∧
        (∀ x ∈ res.2.2.val, group6 x = ok false))
    · exact Loop.answers_admissible3 _
    · intro loop ih v4Cur v6Cur at_ res hstep hv4In hv6In
      dsimp only at hstep
      split at hstep
      · rename_i hlt4
        have hlt4N : at_.val < 4 := by
          change at_.val < memory.ADDRESSES.val at hlt4
          simpa [memory.ADDRESSES] using hlt4
        obtain ⟨v4Next, hv4Next, hstep⟩ := Library.bind_ok_inv hstep
        obtain ⟨v6Next, hv6Next, hstep⟩ := Library.bind_ok_inv hstep
        obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep
        have hv4Out : ∀ x ∈ v4Next.val, group4 x = ok false ∧ (st.ip.host.v4_len.val = 0 → x = 0#u32) := by
          split at hv4Next
          · rename_i hltLen
            obtain ⟨c, hc, hv4Next⟩ := Library.bind_ok_inv hv4Next
            have hlen4 : st.ip.host.v4.val.length = 4 := st.ip.host.v4.property
            have hidx : c = st.ip.host.v4.val[at_.val]'(by omega) := by
              obtain ⟨c', hc', hce⟩ := Library.ok_of_spec
                (Array.index_usize_spec st.ip.host.v4 at_ (by simp [Std.Array.length, hlen4]; omega))
              cases Library.ok_inj (hc.symm.trans hc'); exact hce
            have hltLenN : at_.val < st.ip.host.v4_len.val := hltLen
            have hcg := (hV4 at_.val hltLenN (by omega) hlt4N).2
            obtain ⟨u, hu, huVal⟩ := Library.ok_of_spec
              (Array.update_spec v4Cur at_ c.address (by simp [Std.Array.length, v4Cur.property]; omega))
            cases Library.ok_inj (hv4Next.symm.trans hu)
            intro x hx
            have hxSet : x ∈ v4Cur.val.set at_.val c.address := by
              simpa [huVal, Std.Array.set_val_eq] using hx
            rcases mem_list_set hxSet with rfl | hxOld
            · rw [hidx]; exact ⟨hcg, fun h0 => by omega⟩
            · exact hv4In x hxOld
          · cases Library.ok_inj hv4Next; exact hv4In
        have hv6Out : ∀ x ∈ v6Next.val, group6 x = ok false := by
          split at hv6Next
          · rename_i hltLen
            obtain ⟨c, hc, hv6Next⟩ := Library.bind_ok_inv hv6Next
            have hlen6 : st.ip.host.v6.val.length = 4 := st.ip.host.v6.property
            have hidx : c = st.ip.host.v6.val[at_.val]'(by omega) := by
              obtain ⟨c', hc', hce⟩ := Library.ok_of_spec
                (Array.index_usize_spec st.ip.host.v6 at_ (by simp [Std.Array.length, hlen6]; omega))
              cases Library.ok_inj (hc.symm.trans hc'); exact hce
            have hltLenN : at_.val < st.ip.host.v6_len.val := hltLen
            have hcg := hV6 at_.val hltLenN (by omega) hlt4N
            obtain ⟨u, hu, huVal⟩ := Library.ok_of_spec
              (Array.update_spec v6Cur at_ c.address (by simp [Std.Array.length, v6Cur.property]; omega))
            cases Library.ok_inj (hv6Next.symm.trans hu)
            intro x hx
            have hxSet : x ∈ v6Cur.val.set at_.val c.address := by
              simpa [huVal, Std.Array.set_val_eq] using hx
            rcases mem_list_set hxSet with rfl | hxOld
            · rw [hidx]; exact hcg
            · exact hv6In x hxOld
          · cases Library.ok_inj hv6Next; exact hv6In
        exact ih v4Next v6Next at1 res hstep hv4Out hv6Out
      · cases Library.ok_inj hstep; exact ⟨rfl, hv4In, hv6In⟩
  obtain ⟨hHostEq, hv4All, hv6All⟩ := hLoopSpec
    (Array.repeat 4#usize 0#u32) (Array.repeat 4#usize 0#u128) 0#usize (hHost, av4, av6) hLoop
    (fun x hx => by
      have hx0 : x = 0#u32 := by simpa using hx
      subst hx0; exact ⟨group4_zero_ok, fun _ => rfl⟩)
    (fun x hx => by
      have hx0 : x = 0#u128 := by simpa using hx
      subst hx0; exact group6_zero_ok)
  refine ⟨⟨fun hne => ?_, hv4Spec.2.2, fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · have hpos : 0 < st.ip.host.v4_len.val := by by_contra h0; exact hne (hv4Spec.1 (by omega))
    exact (hv4Spec.2.1 hpos).2
  · have hx' : x ∈ av4.val := by simpa [addressListsOf, Std.Array.val_to_slice] using hx
    refine ⟨(hv4All x hx').1, fun hv40 => (hv4All x hx').2 ?_⟩
    by_contra hne0; exact (hv4Spec.2.1 (by omega)).1 hv40
  · exact hv6All x (by simpa [addressListsOf, Std.Array.val_to_slice] using hx)
  · show hHost.config.any_ip = st.ip.host.config.any_ip
    dsimp only at hHostEq
    rw [hHostEq]

/-- `Stack.copied` produces `StackUdpSourcesValid` whenever `any_ip = false` and
all populated IPv4/IPv6 host slots (below 4) carry non-group addresses (with
IPv4 slots nonzero). -/
theorem stack_copied_udpSourcesValid {st st' : Stack R MB}
    (hAnyIp : st.ip.host.config.any_ip = false)
    (hV4 : ∀ i (_hi : i < st.ip.host.v4_len.val) (hb : i < st.ip.host.v4.val.length),
      i < 4 → (st.ip.host.v4.val[i]'hb).address ≠ 0#u32 ∧
        group4 (st.ip.host.v4.val[i]'hb).address = ok false)
    (hV6 : ∀ i (_hi : i < st.ip.host.v6_len.val) (hb : i < st.ip.host.v6.val.length),
      i < 4 → group6 (st.ip.host.v6.val[i]'hb).address = ok false)
    (hCopied : Stack.copied st = ok st') :
    StackUdpSourcesValid st' := by
  obtain ⟨valid, actual⟩ := stack_copied_udp_address_validity hV4 hV6 hCopied
  exact ⟨valid.s4_not_group, valid.s6_not_group, valid.addrs4, valid.addrs6_not_group, actual.trans hAnyIp⟩

/-- Any interface constructed by `InterfaceOf.new` starts with
`StackUdpSourcesValid` (empty IPv4/IPv6 address lists and `any_ip = false`). -/
theorem iface_new_udpSourcesValid {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    StackUdpSourcesValid s.stack := by
  have f := iface_new_initial_facts driver address linkSources ports dev dev' now s hNew
  obtain ⟨caps, _, _, mtu, _, _, limits, ip0, ipCfg, _, _, _, _, _, _, _, _, _, _,
    hIpNew, hIpCfg, hIpEq, hIpCfgEq, _⟩ := f.readback
  have hAnyIpS : s.stack.ip.host.config.any_ip = false := by
    rw [hIpCfgEq]; rfl
  have hLensS : s.stack.ip.host.v4_len = 0#usize ∧ s.stack.ip.host.v6_len = 0#usize := by
    match IpEffect.ip_new_to_run (StackEffect.Tx.ipMem R MB) _ _ _ _ hIpNew with
    | .created (hostNew := hHostNew) (hostEq := hHostEq) .. =>
      obtain ⟨_, hHostRun⟩ := IpEffect.host_new_to_run (StackEffect.Tx.ipMem R MB) _ _ _ _ _ _ _ _ hHostNew
      obtain ⟨_, hCfgRun⟩ := IpEffect.configured_to_run (StackEffect.Tx.ipMem R MB) _ _ hIpCfg
      rw [hIpEq]
      simp only [hCfgRun.outEq, IpEffect.clearedHost, hHostEq, hHostRun.outEq,
        IpEffect.hostNewState, and_self]
  unfold iface.InterfaceOf.new at hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨⟨_, _, _⟩, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨oStack, hStackNew, hNew⟩ := Library.bind_ok_inv hNew
  cases oStack with
  | none => cases (Prod.mk.inj (Library.ok_inj hNew)).1
  | some st0 =>
    obtain ⟨_, hSetLb, hNew⟩ := Library.bind_ok_inv hNew
    obtain ⟨_, hMtu32, hNew⟩ := Library.bind_ok_inv hNew
    simp only [lift, ok.injEq] at hMtu32; subst hMtu32
    obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
    obtain ⟨hSome, _⟩ := Prod.mk.inj (Library.ok_inj hNew)
    cases Option.some.inj hSome
    rw [StackEffect.set_loopback_eq] at hSetLb; cases Library.ok_inj hSetLb
    rw [StackEffect.new_eq] at hStackNew
    obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
    obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
    split at hStackNew
    · cases Library.ok_inj hStackNew
    · obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
      obtain ⟨oLink, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
      cases oLink with
      | none => cases Library.ok_inj hStackNew
      | some _ =>
        obtain ⟨oIp, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
        cases oIp with
        | none => cases Library.ok_inj hStackNew
        | some _ =>
          obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
          obtain ⟨⟨_, stCfg⟩, hCfg, hStackNew⟩ := Library.bind_ok_inv hStackNew
          cases Option.some.inj (Library.ok_inj hStackNew)
          rw [StackEffect.configure_eq] at hCfg
          obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
          obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
          obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
          obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
          obtain ⟨valid, _, hCfg⟩ := Library.bind_ok_inv hCfg
          cases valid with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hCfg
            cases hCfg.2
            refine ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, ?_, ?_, ?_⟩
            · intro x hx
              have hx0 : x = 0#u32 := by
                simpa [addressListsOf, memory.AddressesArrayU324ArrayU1284.NONE,
                  Std.Array.val_to_slice] using hx
              subst hx0; exact ⟨group4_zero_ok, fun _ => rfl⟩
            · intro x hx
              have hx0 : x = 0#u128 := by
                simpa [addressListsOf, memory.AddressesArrayU324ArrayU1284.NONE,
                  Std.Array.val_to_slice] using hx
              subst hx0; exact group6_zero_ok
            · unfold addressListsOf memory.AddressesArrayU324ArrayU1284.NONE; rfl
          | true =>
            simp only [↓reduceIte] at hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨⟨_, _, _, _⟩, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
            obtain ⟨stCopied, hCopied, hCfg⟩ := Library.bind_ok_inv hCfg
            rw [StackEffect.sync_link_due_eq] at hCfg
            have hKeepCop : stCopied.ip = st0.ip ∧ stCopied.sources = st0.sources ∧
                stCopied.addresses = st0.addresses := by
              split at hCfg
              · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at hCfg
                rw [← hCfg.2]; exact ⟨rfl, rfl, rfl⟩
              · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at hCfg
                rw [← hCfg.2]; exact ⟨rfl, rfl, rfl⟩
            have hCopIp : ∀ {stIn : Stack R MB}, Stack.copied stIn = ok stCopied → stIn.ip = stCopied.ip := by
              intro stIn hc
              unfold Stack.copied at hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨⟨_, _⟩, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
              cases Library.ok_inj hc; rfl
            have hInIp := (hCopIp hCopied).trans hKeepCop.1
            have hLens0 : st0.ip.host.v4_len = 0#usize ∧ st0.ip.host.v6_len = 0#usize := by
              simpa [IpLayerBuild.withLoopback] using hLensS
            have hValid := stack_copied_udpSourcesValid
              (by rw [hInIp]; exact hAnyIpS)
              (fun _ hi => by rw [hInIp, hLens0.1] at hi; exact (Nat.not_lt_zero _ hi).elim)
              (fun _ hi => by rw [hInIp, hLens0.2] at hi; exact (Nat.not_lt_zero _ hi).elim)
              hCopied
            exact ⟨by simpa [← hKeepCop.2.1] using hValid.s4_not_group,
              by simpa [← hKeepCop.2.1] using hValid.s6_not_group,
              by simpa [← hKeepCop.2.1, ← hKeepCop.2.2] using hValid.addrs4,
              by simpa [← hKeepCop.2.2] using hValid.addrs6_not_group,
              by simpa [← hKeepCop.2.2] using hValid.no_any_ip⟩

/-- Exact queued-source compatibility condition required by dynamic UDP
source reconfiguration (`c → c'`): every queued send `p ∈ q.sending` is either
a bootstrap/ended-permit zero-IPv4 send (`p.req.source = some a ∧ a.isV4 ∧ a.zero`),
or its source remains in `hostAddressesOf c'` and matches `sendSource` under `c'`. -/
def O7QueueSourcesCompatible (c' : Cfg) (q : Udp.Host.Run) : Prop :=
  ∀ p ∈ q.sending,
    ∃ a, p.source = some a ∧
      ((p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
       (a ∈ hostAddressesOf c' ∧ Udp.Host.sendSource (sendFactsOf c' [] [] p.req) p.req = some a))

theorem o7QueueSourcesCompatible_of_empty_sending (c' : Cfg) {q : Udp.Host.Run}
    (hempty : q.sending = []) : O7QueueSourcesCompatible c' q := by
  intro p hp; rw [hempty] at hp; cases hp

/-- Any queued entry under `BootSource` or `RevokedSource` satisfies the
bootstrap/ended-permit branch of `O7QueueSourcesCompatible` unconditionally
for every target configuration. -/
theorem boot_or_revoked_send_always_compatible
    {c : Cfg} {pay : List U8} {m : Meta} {p : Udp.Host.Taken} {o : Outbound}
    (hs : SendOf c pay m p)
    (hboot : BootSource c m p.req o.check ∨ RevokedSource c m p.req o.check) :
    ∃ a, p.source = some a ∧ (p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) := by
  rcases hboot with hb | hr
  · exact ⟨toAddress m.local, hs.reported, hb.asked, hb.v4, hb.zero⟩
  · exact ⟨toAddress m.local, hs.reported, hr.boot.asked, hr.boot.v4, hr.boot.zero⟩

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ b ∈ l₂, ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons hr _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := ih b hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

/-- Any queued entry under `CheckedSource` is compatible with target config `c'`
exactly when `toAddress m.local ∈ hostAddressesOf c'` and
`sendSource (sendFactsOf c' [] [] p.req) p.req = some (toAddress m.local)`. -/
theorem checked_send_compatible_iff
    {c c' : Cfg} {pay : List U8} {m : Meta} {p : Udp.Host.Taken}
    (hs : SendOf c pay m p)
    (hheld : toAddress m.local ∈ hostAddressesOf c')
    (hsrc : Udp.Host.sendSource (sendFactsOf c' [] [] p.req) p.req = some (toAddress m.local)) :
    ∃ a, p.source = some a ∧
      a ∈ hostAddressesOf c' ∧ Udp.Host.sendSource (sendFactsOf c' [] [] p.req) p.req = some a :=
  ⟨toAddress m.local, hs.reported, hheld, hsrc⟩

/-- Unchanged sources and addresses preserve `O7QueueSourcesCompatible` for
every queued datagram under `Sim`. -/
theorem o7QueueSourcesCompatible_of_same_sources
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsOfA mem))
    {c c' : Cfg} {u : Udp UM U P Rows Addr}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (sim : Sim mem c u q ups n)
    (hs4 : c'.s4 = c.s4) (hs6 : c'.s6 = c.s6) (haddrs : c'.addrs = c.addrs) :
    O7QueueSourcesCompatible c' q := by
  have hHostsEq : hostAddressesOf c' = hostAddressesOf c := by
    unfold hostAddressesOf; rw [hs4, hs6, haddrs]
  have hSrcEq : ∀ req, Udp.Host.sendSource (sendFactsOf c' [] [] req) req =
      Udp.Host.sendSource (sendFactsOf c [] [] req) req := by
    intro req; unfold Udp.Host.sendSource sendFactsOf; rw [hs4, hs6]
  intro p hp
  obtain ⟨g, hpresent, habsent, hperm⟩ := sim.rows
  have hmem : p ∈ (List.range n.val).flatMap g := hperm.mem_iff.mpr hp
  obtain ⟨idx, hidxRange, hpInG⟩ := List.mem_flatMap.mp hmem
  have hlt : idx < n.val := List.mem_range.mp hidxRange
  let i : Usize := UScalar.ofNatCore idx (by have := n.hBounds; omega)
  have hiv : i.val = idx := rfl
  obtain ⟨o, _, hrow, _⟩ := hRows.1 u.rows i
  cases o with
  | none =>
    have hnil := (habsent i (by omega) hrow).1
    rw [hiv] at hnil; rw [hnil] at hpInG; cases hpInG
  | some sock =>
    have hr := hpresent i sock (by omega) hrow
    obtain ⟨es, met, pay, htx⟩ := hr.tx
    rw [hiv] at htx
    obtain ⟨m, _, hsend⟩ := forall₂_mem_right htx.sends p hpInG
    obtain ⟨ob, hob⟩ := hsend.outbound
    rcases hob.source with hcs | hbs | hrv
    · obtain ⟨_, hsf⟩ := src_facts sim.config.cfg_ok (hcs.held.imp id And.left) hcs.resolved
      exact ⟨toAddress m.local, hsend.reported, Or.inr ⟨hHostsEq ▸ hsf.host, by rw [hSrcEq, hsend.source]⟩⟩
    · obtain ⟨a, hrep, hboot⟩ := boot_or_revoked_send_always_compatible hsend (Or.inl hbs)
      exact ⟨a, hrep, Or.inl hboot⟩
    · obtain ⟨a, hrep, hboot⟩ := boot_or_revoked_send_always_compatible hsend (Or.inr hrv)
      exact ⟨a, hrep, Or.inl hboot⟩

/-- Native admission predicate for `UdpSyncCall`: `.setSizes` and `.checkSources`
require only `.normal` error-slot mode (`send_error = none ∨ send_error_at ≠ UNFIT`,
which `sync_sockets_slow` discharges unconditionally via `preDrainEmpty` and
`postDrainEmpty`), while `.setSources` carries the explicit caller-supplied
source-preservation guard `setSourcesAdmit`. -/
def UdpSyncCallAdmit
    (setSourcesAdmit : Udp UM U P Rows Addr → U32 → U128 → Addr → Prop)
    (u : Udp UM U P Rows Addr) : UdpSyncCall Addr → Prop
  | .setSources v4 v6 addrs => setSourcesAdmit u v4 v6 addrs
  | .setSizes _ _ => u.send_error = none ∨ u.send_error_at ≠ UNFIT
  | .checkSources => u.send_error = none ∨ u.send_error_at ≠ UNFIT

end AddressLawAndSourceCompatibility

section DefensiveRepairSpecification

/-! ## Abstract missing semantic properties and defensive repair direction

These abstract lemmas specify the exact semantic boundary when queued datagrams
outlive a source/address update, without introducing concrete reproducers or
execution recipes and without asserting an unproved source-preservation guard
for arbitrary native runs. -/

/-- Under the UDP RFC, a fitting send with an explicit source address can never be
refused with `.doesNotFit`, even if its explicit source is no longer held by
the host. The `answerOf false false` branch encodes the native
`DoesNotFit` reply. The specified-source verdict uses the size and named-source
checks to distinguish it from `SourceNotLocal`. -/
theorem removed_explicit_source_doesNotFit_forbidden_spec
    {fNew : Udp.Host.SendFacts} {req : Udp.Host.SendRequest}
    (hFits : Udp.Host.SendFits fNew req) :
    ¬ Udp.Host.RefusalAllowed fNew req .doesNotFit ∧
    answerOf false false = .Up (.Sent (.Refused .DoesNotFit)) :=
  ⟨fun hNot => hNot hFits, rfl⟩

/-- Under the UDP RFC, a send whose request left `req.source = none` cannot be
emitted with a previously bound source `some a` once `fNew.chosenSource ≠ some a`,
and when `fNew` still fits and holds some `chosenSource = some b`, none of
`.doesNotFit`, `.sourceNotLocal`, or `.noSourceAddress` is allowed. -/
theorem primary_source_drift_unspecified_forbidden_spec
    {fNew : Udp.Host.SendFacts} {req : Udp.Host.SendRequest}
    {a b : Udp.Host.Address} {o : Udp.Host.IpSend}
    (hNone : req.source = none)
    (hChosen : fNew.chosenSource = some b)
    (hNe : a ≠ b)
    (hFits : Udp.Host.SendFits fNew req) :
    ¬ Udp.Host.SendAllowed fNew req (.sent o (some a)) ∧
    ¬ Udp.Host.RefusalAllowed fNew req .doesNotFit ∧
    ¬ Udp.Host.RefusalAllowed fNew req .sourceNotLocal ∧
    ¬ Udp.Host.RefusalAllowed fNew req .noSourceAddress := by
  refine ⟨?_, fun hNot => hNot hFits, ?_, ?_⟩
  · intro hAllow
    obtain ⟨src, _, _, _, _, _, _, _, _, hSrc, hRep, _, _, _, _⟩ := hAllow
    simp only [Udp.Host.sendSource, hNone, hChosen, Option.some.injEq] at hSrc
    exact hNe ((hRep a rfl).trans hSrc.symm)
  · rintro ⟨x, hx, _⟩; rw [hNone] at hx; cases hx
  · rintro ⟨_, hNo⟩; rw [hChosen] at hNo; cases hNo

/-- Enabling `any_ip = true` violates `UdpLayerSim.CfgOk.no_any_ip`. -/
theorem any_ip_blocks_cfgOk_spec {c : Cfg} (hAny : c.addrs.any_ip = true) : ¬ CfgOk c := by
  intro hOk; have hFalse := hOk.no_any_ip; rw [hAny] at hFalse; cases hFalse

/-- Abstract defensive repair specification capturing the exact semantic
properties missing for unrestricted live source reconfiguration:
1. `unsendable_explicit_notLocal`: on the `!unspecified_source` branch of
   `Udp.unsendable`, report `SourceNotLocal` (not `DoesNotFit`) whenever a
   fitting datagram's source is neither held nor awaiting acquisition.
2. `unspecified_primary_drift_needs_pin_or_guard`: either pin an already-`.take`n
   send's reported source against `fNew.hostAddresses` in the UDP RFC transition
   (decoupling it from later `fNew.chosenSource` changes), or restrict live
   primary-source reconfiguration to states satisfying `O7QueueSourcesCompatible`.
3. `no_any_ip_required`: preserve `stack.ip.host.config.any_ip = false` across
   all public stack configuration paths. -/
structure UdpSourceRepairSpec : Prop where
  unsendable_explicit_notLocal : ∀ {fNew : Udp.Host.SendFacts} {req : Udp.Host.SendRequest},
    Udp.Host.SendFits fNew req → ¬ Udp.Host.RefusalAllowed fNew req .doesNotFit
  unspecified_primary_drift_needs_pin_or_guard :
    ∀ {fNew : Udp.Host.SendFacts} {req : Udp.Host.SendRequest} {a b : Udp.Host.Address}
      {o : Udp.Host.IpSend},
      req.source = none → fNew.chosenSource = some b → a ≠ b →
      ¬ Udp.Host.SendAllowed fNew req (.sent o (some a))
  no_any_ip_required : ∀ {c : Cfg}, CfgOk c → c.addrs.any_ip = false

theorem udpSourceRepairSpec_holds : UdpSourceRepairSpec where
  unsendable_explicit_notLocal hFits := (removed_explicit_source_doesNotFit_forbidden_spec hFits).1
  unspecified_primary_drift_needs_pin_or_guard hNone hChosen hNe hAllow := by
    obtain ⟨src, _, _, _, _, _, _, _, _, hSrc, hRep, _, _, _, _⟩ := hAllow
    simp only [Udp.Host.sendSource, hNone, hChosen, Option.some.injEq] at hSrc
    exact hNe ((hRep _ rfl).trans hSrc.symm)
  no_any_ip_required hOk := hOk.no_any_ip

end DefensiveRepairSpecification

#print axioms borrowUdpSocketsMemory_addressesLawful
#print axioms vecUdpSocketsMemory_addressesLawful
#print axioms StackUdpSourcesValid.toCfgOk
#print axioms stack_copied_udpSourcesValid
#print axioms iface_new_udpSourcesValid
#print axioms o7QueueSourcesCompatible_of_empty_sending
#print axioms boot_or_revoked_send_always_compatible
#print axioms checked_send_compatible_iff
#print axioms o7QueueSourcesCompatible_of_same_sources
#print axioms removed_explicit_source_doesNotFit_forbidden_spec
#print axioms primary_source_drift_unspecified_forbidden_spec
#print axioms any_ip_blocks_cfgOk_spec
#print axioms udpSourceRepairSpec_holds

#print axioms StackUdpAddressValidity.source4_eq
#print axioms stack_copied_udp_address_validity

end StackGlue.Poll
