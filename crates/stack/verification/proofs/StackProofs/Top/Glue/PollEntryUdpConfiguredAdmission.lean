import StackProofs.Effect.Iface.New
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckRows
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Effect.Unsendable
import UdpLayer.Lemmas.Sim.HostAddress

/-! # The addresses that the stack gives UDP

`UdpAddresses` in lent and in owned storage reads back what was written (`UdpAddressesLawful`), and the addresses that
`InterfaceOf.new` and `Stack.copied` leave are ones UDP's configuration can have (`StackUdpSourcesValid`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section AddressLawAndSourceCompatibility

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {UM UE U P Rows Addr : Type}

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

/-- The addresses the stack copies to the sockets: no source is a group address,
and no other IPv4 address is there while the primary one is zero. It says
nothing of `any_ip`. -/
structure StackUdpAddressValidity (st : stackOn! lm im) : Prop where
  s4_not_group : st.sources.1 ≠ 0#u32 → group4 st.sources.1 = ok false
  s6_not_group : st.sources.2 ≠ 0#u128 → group6 st.sources.2 = ok false
  addrs4 : ∀ x ∈ (addressListsOf st.addresses).v4.val,
    group4 x = ok false ∧ (st.sources.1 = 0#u32 → x = 0#u32)
  addrs6_not_group : ∀ x ∈ (addressListsOf st.addresses).v6.val, group6 x = ok false

/-- The addresses the stack copies to the sockets are ones UDP's configuration
can have (`UdpLayerSim.CfgOk`), whether `any_ip` is on in that copy or not. -/
abbrev StackUdpSourcesValid (st : stackOn! lm im) : Prop := StackUdpAddressValidity st

/-- The native IPv4 source chooser selects the cached primary source. -/
theorem StackUdpAddressValidity.source4_eq {st : stackOn! lm im} (h : StackUdpAddressValidity st) :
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
theorem stack_copied_udp_address_validity {st st' : stackOn! lm im}
    (hV4 : ∀ i (_hi : i < st.ip.host.v4_len.val) (hb : i < st.ip.host.v4.val.length),
      i < 4 → (st.ip.host.v4.val[i]'hb).address ≠ 0#u32 ∧
        group4 (st.ip.host.v4.val[i]'hb).address = ok false)
    (hV6 : ∀ i (_hi : i < st.ip.host.v6_len.val) (hb : i < st.ip.host.v6.val.length),
      i < 4 → group6 (st.ip.host.v6.val[i]'hb).address = ok false)
    (hCopied : Stack.copied lm.mem im.mem st = ok st') :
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
  cases Library.ok_inj hCopied
  have hv4Spec : (st.ip.host.v4_len.val = 0 → v4 = 0#u32) ∧
      (0 < st.ip.host.v4_len.val → v4 ≠ 0#u32 ∧ group4 v4 = ok false) ∧
      (v6 ≠ 0#u128 → group6 v6 = ok false) := by
    unfold Stack.first_addresses at hFirst
    simp only [StackEffect.read_held] at hFirst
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
  obtain ⟨⟨av4, av6⟩, hLoop, hAll⟩ := Library.bind_ok_inv hAll
  obtain ⟨_, setting, hAll⟩ := Library.bind_ok_inv hAll
  cases Library.ok_inj setting
  cases Library.ok_inj hAll
  have hLoopSpec : ∀ v4Cur v6Cur at_ res,
      Stack.all_addresses_loop lm.mem im.mem st.ip.host v4Cur v6Cur at_ = ok res →
      (∀ x ∈ v4Cur.val, group4 x = ok false ∧ (st.ip.host.v4_len.val = 0 → x = 0#u32)) →
      (∀ x ∈ v6Cur.val, group6 x = ok false) →
      (∀ x ∈ res.1.val, group4 x = ok false ∧ (st.ip.host.v4_len.val = 0 → x = 0#u32)) ∧
      (∀ x ∈ res.2.val, group6 x = ok false) := by
    apply Stack.all_addresses_loop.fixpoint_induct lm.mem im.mem st.ip.host
      (motive := fun loop => ∀ v4Cur v6Cur at_ res, loop v4Cur v6Cur at_ = ok res →
        (∀ x ∈ v4Cur.val, group4 x = ok false ∧ (st.ip.host.v4_len.val = 0 → x = 0#u32)) →
        (∀ x ∈ v6Cur.val, group6 x = ok false) →
        (∀ x ∈ res.1.val, group4 x = ok false ∧ (st.ip.host.v4_len.val = 0 → x = 0#u32)) ∧
        (∀ x ∈ res.2.val, group6 x = ok false))
    · exact Loop.answers_admissible3 _
    · intro loop ih v4Cur v6Cur at_ res hstep hv4In hv6In
      simp only [StackEffect.read_held] at hstep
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
      · cases Library.ok_inj hstep; exact ⟨hv4In, hv6In⟩
  obtain ⟨hv4All, hv6All⟩ := hLoopSpec
    (Array.repeat 4#usize 0#u32) (Array.repeat 4#usize 0#u128) 0#usize (av4, av6) hLoop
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
  · rfl

/-- `Stack.copied` gives `StackUdpSourcesValid`, with `any_ip` on or off, when
all populated IPv4/IPv6 host slots (below 4) carry non-group addresses (with
IPv4 slots nonzero). -/
theorem stack_copied_udpSourcesValid {st st' : stackOn! lm im}
    (hV4 : ∀ i (_hi : i < st.ip.host.v4_len.val) (hb : i < st.ip.host.v4.val.length),
      i < 4 → (st.ip.host.v4.val[i]'hb).address ≠ 0#u32 ∧
        group4 (st.ip.host.v4.val[i]'hb).address = ok false)
    (hV6 : ∀ i (_hi : i < st.ip.host.v6_len.val) (hb : i < st.ip.host.v6.val.length),
      i < 4 → group6 (st.ip.host.v6.val[i]'hb).address = ok false)
    (hCopied : Stack.copied lm.mem im.mem st = ok st') :
    StackUdpSourcesValid st' :=
  (stack_copied_udp_address_validity hV4 hV6 hCopied).1

/-- Any interface constructed by `InterfaceOf.new` starts with
`StackUdpSourcesValid` (empty IPv4/IPv6 address lists). -/
theorem iface_new_udpSourcesValid {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time}
    {s : ifaceOn! lm im}
    (hNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    StackUdpSourcesValid s.stack := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hNew
  obtain ⟨caps, _, _, mtu, _, limits, ip0, ipCfg, _, _, _, _, _, _, _, _, _,
    hIpNew, hIpCfg, hIpEq, _⟩ := f.readback
  have hLensS : s.stack.ip.host.v4_len = 0#usize ∧ s.stack.ip.host.v6_len = 0#usize := by
    match IpEffect.ip_new_to_run (StackEffect.Tx.ipMem im) _ _ _ _ hIpNew with
    | .created (hostNew := hHostNew) (hostEq := hHostEq) .. =>
      obtain ⟨_, hHostRun⟩ := IpEffect.host_new_to_run (StackEffect.Tx.ipMem im) _ _ _ _ _ _ _ _ hHostNew
      obtain ⟨_, hCfgRun⟩ := IpEffect.configured_to_run (StackEffect.Tx.ipMem im) _ _ hIpCfg
      rw [hIpEq]
      simp only [hCfgRun.outEq, IpEffect.clearedHost, hHostEq, hHostRun.outEq,
        IpEffect.hostNewState, and_self]
  obtain ⟨_, _, _, _, _, _, st0, _, _, _, _, _, _, hStackNew, hSetLb, _, rfl, _⟩ :=
    StackEffect.iface_new_some_iff.mp hNew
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
        obtain ⟨⟨_, stCfg⟩, hCfg, hStackNew⟩ := Library.bind_ok_inv hStackNew
        obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
        cases Option.some.inj (Library.ok_inj hStackNew)
        rw [fictionet_stack.Stack.configure] at hCfg
        obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
        obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
        obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
        obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
        obtain ⟨valid, _, hCfg⟩ := Library.bind_ok_inv hCfg
        cases valid with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hCfg
          cases hCfg.2
          refine ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, ?_, ?_⟩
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
        | true =>
          simp only [↓reduceIte] at hCfg
          iterate 4 obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
          obtain ⟨⟨_, _, _, _⟩, _, hCfg⟩ := Library.bind_ok_inv hCfg
          iterate 10 obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
          obtain ⟨stCopied, hCopied, hCfg⟩ := Library.bind_ok_inv hCfg
          rw [StackEffect.sync_link_due_eq] at hCfg
          have hKeepCop : stCopied.ip = stCfg.ip ∧ stCopied.sources = stCfg.sources ∧
              stCopied.addresses = stCfg.addresses := by
            split at hCfg
            · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at hCfg
              rw [← hCfg.2]; exact ⟨rfl, rfl, rfl⟩
            · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at hCfg
              rw [← hCfg.2]; exact ⟨rfl, rfl, rfl⟩
          have hCopIp : ∀ {stIn : stackOn! lm im}, Stack.copied lm.mem im.mem stIn = ok stCopied → stIn.ip = stCopied.ip := by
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
            cases Library.ok_inj hc; rfl
          have hInIp := (hCopIp hCopied).trans hKeepCop.1
          have hLens0 : stCfg.ip.host.v4_len = 0#usize ∧ stCfg.ip.host.v6_len = 0#usize := by
            simpa [IpLayerBuild.withLoopback] using hLensS
          have hValid := stack_copied_udpSourcesValid
            (fun _ hi => by rw [hInIp, hLens0.1] at hi; exact (Nat.not_lt_zero _ hi).elim)
            (fun _ hi => by rw [hInIp, hLens0.2] at hi; exact (Nat.not_lt_zero _ hi).elim)
            hCopied
          exact ⟨by simpa [← hKeepCop.2.1] using hValid.s4_not_group,
            by simpa [← hKeepCop.2.1] using hValid.s6_not_group,
            by simpa [← hKeepCop.2.1, ← hKeepCop.2.2] using hValid.addrs4,
            by simpa [← hKeepCop.2.2] using hValid.addrs6_not_group⟩

end AddressLawAndSourceCompatibility

section DefensiveRepairSpecification

/-! ## Abstract missing semantic properties and defensive repair direction

These abstract lemmas specify the exact semantic boundary when queued datagrams
outlive a source/address update, without introducing concrete reproducers or
execution recipes and without asserting an unproved source-preservation guard
for arbitrary native runs. -/

end DefensiveRepairSpecification

#print axioms stack_copied_udpSourcesValid
#print axioms iface_new_udpSourcesValid

#print axioms StackUdpAddressValidity.source4_eq
#print axioms stack_copied_udp_address_validity

end StackGlue.Poll
