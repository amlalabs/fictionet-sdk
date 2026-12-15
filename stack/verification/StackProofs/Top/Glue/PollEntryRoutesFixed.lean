import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollEntryIpState
import LinkLayer.Effect.Advance
import IpLayer.Effect.Apply6

/-! Fixed-configuration Link/IP preservation lemmas for `Stack.configure`
(scoped explicitly to their necessary premises where no RFC model blocker
intervenes). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

private theorem advancedLink_eq_self {s : StackDriven.LinkState} {now : U64}
    (hle : (Machines.callNow now).val ≤ s.now.val) :
    LinkEffect.advancedLink s now = s := by
  have hnow : LinkEffect.advancedNow s.now now = s.now := by
    apply UScalar.eq_of_val_eq
    rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]
    omega
  unfold LinkEffect.advancedLink
  rw [hnow]

/-- When `callNow now ≤ s.now`, `Link.advance` is a no-op so
`Link.call (.Address4 rq)` executes the exact native `Link.address4` called
by `Stack.configure`. -/
theorem link_address4_matches_link_call_when_clock_le
    {s s' : StackDriven.LinkState} {now : U64}
    {rq : fictionet_interface_packets.Address4Request}
    (hle : (Machines.callNow now).val ≤ s.now.val) :
    Link.call StackEffect.Tx.linkMem s now (.Address4 rq) = ok (.Done, s') ↔
      Link.address4 StackEffect.Tx.linkMem s rq = ok s' := by
  unfold Link.call
  rw [LinkEffect.advance_eq StackEffect.Tx.linkMem s now, advancedLink_eq_self hle, Std.bind_ok]
  dsimp only
  constructor
  · intro h
    obtain ⟨s2, ha4, hok⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
    exact ha4
  · intro ha4; rw [ha4, Std.bind_ok]

/-- When `callNow now = s.now`, `Link.call (.Address rq)` executes the exact
native `discovery.Link.request` at `s.now` called by `Stack.configure`. -/
theorem link_request6_matches_link_call_when_clock_eq
    {s s' : StackDriven.LinkState} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (heq : Machines.callNow now = s.now) :
    Link.call StackEffect.Tx.linkMem s now (.Address rq) = ok (.Done, s') ↔
      discovery.Link.request StackEffect.Tx.linkMem s s.now rq = ok s' := by
  unfold Link.call
  rw [LinkEffect.advance_eq StackEffect.Tx.linkMem s now,
    advancedLink_eq_self (by rw [heq]), Std.bind_ok]
  dsimp only
  constructor
  · intro h
    obtain ⟨s2, hreq, hok⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
    exact hreq
  · intro hreq; rw [hreq, Std.bind_ok]

/-- Under an unchanged IPv4/IPv6 configuration with empty IPv6 table, empty
ICMP queue, no active IPv4 redirect, and unlearned IPv4 PMTU cache,
`Ip.configured` followed by `Ip.configure6` preserves `IpInv` on the exact
same RFC state `q` (only advancing `six.changes`, which `IpInv` ignores). -/
theorem ip_configure_fixed_keeps_inv {R MB : Usize}
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ip ip1 ip2 : StackDriven.IpState R MB} {q : Whole.State}
    {now : U64} {addrs6 : Slice Cidr6} {router6 : U128}
    (hinv : IpInv (StackEffect.Tx.ipMem R MB) c e4 [] g4 g6 ip q)
    (hRedir : ip.host.redirect4_set = false)
    (hPmtu4 : ip.host.has_pmtu4 = false)
    (hIcmp : ip.host.icmp.len = 0#usize)
    (hSixLen : ip.host.six.len = 0#usize)
    (hAddrs6 : addrs6.val = [])
    (hGw6 : router6 = ip.host.six.gateway)
    (hCfg : Ip.configured (StackEffect.Tx.ipMem R MB) ip = ok ip1)
    (hCfg6 : Ip.configure6 (StackEffect.Tx.ipMem R MB) ip1 now addrs6 router6 = ok ip2) :
    IpInv (StackEffect.Tx.ipMem R MB) c e4 [] g4 g6 ip2 q := by
  obtain ⟨w, rC⟩ := IpEffect.configured_to_run (StackEffect.Tx.ipMem R MB) ip ip1 hCfg
  obtain ⟨entries, view, hest, _, _⟩ := hinv.pmtu4
  have hSlotRef := view.read
  obtain ⟨s0, back0, hRef0, hMut0, hBackRef0⟩ := hinv.memLaws.lawP4 ip.host.pmtu4
  have hPairEq : (w.slots, w.back) = (s0, back0) := Result.ok_injective (rC.cacheMut.symm.trans hMut0)
  have hSlotsEq : w.slots = s0 := congrArg Prod.fst hPairEq
  have hBackEq : w.back = back0 := congrArg Prod.snd hPairEq
  have hPriorEq : w.slots = entries :=
    hSlotsEq.trans (Result.ok_injective (hRef0.symm.trans hSlotRef))
  obtain ⟨cleared4, hFill, hClearedLen, hEmpty4⟩ := Library.ok_of_spec
    (core.slice.Slice.fill.spec PathMtu4.Insts.CoreCloneClone w.slots NO_PMTU4
      (by change (ok NO_PMTU4 : Result PathMtu4) ⦃ e => e = NO_PMTU4 ⦄; simp))
  have hClrEq : w.cleared = cleared4 := by
    have := rC.cacheFill; rw [hFill, Result.ok.injEq] at this; exact this.symm
  have hMtuLo : 576 ≤ c.mtu.val := by simpa using hinv.cfgOk.mtu_ge
  have hMtuHi : c.mtu.val ≤ 65535 := hinv.cfgOk.mtu_le
  obtain ⟨m6, hm6Call, hm6Val⟩ := IpLayerPmtu.host_mtu6_spec (StackEffect.Tx.ipMem R MB)
    (IpEffect.clearedHost ip.host (w.back w.cleared))
  have hm6Eq : w.mtu6 = m6 := by
    have := rC.mtu6Call; rw [hm6Call, Result.ok.injEq] at this; exact this.symm
  have hHostMtu6Eq : IpLayerPmtu.hostMtu6 (IpEffect.clearedHost ip.host (w.back w.cleared)) =
      IpLayerPmtu.hostMtu6 ip.host := rfl
  have hm6Lo : 576 ≤ w.mtu6.val := by
    rw [hm6Eq, hm6Val, hHostMtu6Eq, ← hinv.pmax.mtu6_eq]
    have := hinv.pmax.mtu6_floor; omega
  have hm6Hi : w.mtu6.val ≤ 65535 := by
    rw [hm6Eq, hm6Val, hHostMtu6Eq, ← hinv.pmax.mtu6_eq]
    exact le_trans hinv.pmax.mtu6_le hMtuHi
  obtain ⟨p4, hp4, hp4v⟩ := Library.ok_of_spec (payload_limits_spec c.mtu hMtuLo hMtuHi)
  have hPay4Eq : (w.p4, w.p4Unused) = p4 := by
    have := rC.payload4Call; rw [hinv.cfgEq, hp4, Result.ok.injEq] at this; exact this.symm
  obtain ⟨p6, hp6, hp6v⟩ := Library.ok_of_spec (payload_limits_spec w.mtu6 hm6Lo hm6Hi)
  have hPay6Eq : (w.p6Unused, w.p6) = p6 := by
    have := rC.payload6Call; rw [hp6, Result.ok.injEq] at this; exact this.symm
  have hPmax1 : PayloadMax c e4 [] g4 g6 ip1 q := by
    have hp4_1 : w.p4 = p4.1 := congrArg Prod.fst hPay4Eq
    have hp6_2 : w.p6 = p6.2 := congrArg Prod.snd hPay6Eq
    rw [rC.outEq]
    refine {
      payload4 := by
        show w.p4.val = c.mtu.val - 20
        rw [hp4_1]; exact hp4v.1
      payload6 := by
        show w.p6.val = min ((q.cfg6 (hostOf c e4 [] g4 g6)).mtu6 - 40) 65535
        rw [hp6_2, hp6v.2, hm6Eq, hm6Val, hHostMtu6Eq, ← hinv.pmax.mtu6_eq]
        have := hinv.pmax.mtu6_le; omega
      mtu6_eq := hinv.pmax.mtu6_eq
      mtu6_floor := hinv.pmax.mtu6_floor
      mtu6_le := hinv.pmax.mtu6_le }
  have hRedir1 : IpLayerHost.redirOf ip1.host = IpLayerHost.redirOf ip.host := by
    rw [rC.outEq]; simp [IpLayerHost.redirOf, IpEffect.clearedHost, hRedir]
  have hInv1 : IpInv (StackEffect.Tx.ipMem R MB) c e4 [] g4 g6 ip1 q := by
    refine { hinv with
      cfgEq := by rw [rC.outEq]; exact hinv.cfgEq
      pmax := hPmax1
      addr4 := by rw [rC.outEq]; exact hinv.addr4
      addr6 := by rw [rC.outEq]; exact hinv.addr6
      groups4Len := by rw [rC.outEq]; exact hinv.groups4Len
      groups4Take := by rw [rC.outEq]; exact hinv.groups4Take
      groups6Len := by rw [rC.outEq]; exact hinv.groups6Len
      groups6Take := by rw [rC.outEq]; exact hinv.groups6Take
      last4 := by rw [rC.outEq]; intro d nh h; simp [IpEffect.clearedHost] at h
      last4Redir := by rw [rC.outEq]; intro h; simp [IpEffect.clearedHost] at h
      redirGateway := by rw [rC.outEq]; intro h; simp [IpEffect.clearedHost] at h
      last6 := by rw [rC.outEq]; intro s d nh h; simp [IpEffect.clearedHost] at h
      reasm := by rw [rC.outEq]; exact hinv.reasm
      owed := by rw [rC.outEq]; exact hinv.owed
      icmpCountHalf := by rw [rC.outEq]; exact hinv.icmpCountHalf
      icmpSizeMtu := by rw [rC.outEq]; exact hinv.icmpSizeMtu
      icmpSizeMax := by rw [rC.outEq]; exact hinv.icmpSizeMax
      owedOk := by rw [hRedir1]; exact hinv.owedOk
      limit := by rw [rC.outEq]; exact hinv.limit
      limit4 := by rw [rC.outEq]; exact hinv.limit4
      limitLeNow := by rw [rC.outEq]; exact hinv.limitLeNow
      nowBelowMax := by rw [rC.outEq]; exact hinv.nowBelowMax
      paths := by rw [hRedir1]; exact hinv.paths
      ident4Valid := by rw [rC.outEq]; exact hinv.ident4Valid
      ident4Clock := by rw [rC.outEq]; exact hinv.ident4Clock
      ident4Deadline := by rw [rC.outEq]; exact hinv.ident4Deadline
      sent4Ids := by rw [rC.outEq]; exact hinv.sent4Ids
      routes4Empty := by rw [rC.outEq]; exact hinv.routes4Empty
      routes6Empty := by rw [rC.outEq]; exact hinv.routes6Empty
      agedLe := by rw [rC.outEq]; exact hinv.agedLe
      slotsFrozen := by rw [rC.outEq]; exact hinv.slotsFrozen
      ringFrozen := by rw [rC.outEq]; exact hinv.ringFrozen
      dataRoom := by rw [rC.outEq]; exact hinv.dataRoom
      reassemblyData4 := by rw [rC.outEq]; exact hinv.reassemblyData4
      pmtu := by rw [rC.outEq]; exact hinv.pmtu
      pmtu4 := by
        rw [rC.outEq]
        refine ⟨cleared4, ⟨?_, ?_, by simp [IpEffect.clearedHost], ?_⟩, ?_, ?_, ?_⟩
        · rw [hClrEq, hBackEq]; exact hBackRef0 cleared4 (hSlotsEq ▸ hClearedLen)
        · rw [hClearedLen, hPriorEq]; exact view.fits
        · intro _ row hmem
          have hmem' := List.mem_of_mem_take hmem
          rw [hEmpty4, List.mem_replicate] at hmem'
          simp [hmem'.2, NO_PMTU4]
        · rw [hest]
          have hAllZero1 := view.empty hPmtu4
          dsimp only [IpEffect.clearedHost]
          simp only [IpLayerPmtu.ipv4CacheAtN]
          congr 1 <;> (
            funext idx
            have h1 : (entries.val.take ip.host.path_mtu_entries.1.val)[idx]? = none ∨
                ∃ e, (entries.val.take ip.host.path_mtu_entries.1.val)[idx]? = some e ∧
                  e.mtu = 0#u16 := by
              cases hg : (entries.val.take ip.host.path_mtu_entries.1.val)[idx]? with
              | none => exact Or.inl rfl
              | some e => exact Or.inr ⟨e, rfl, hAllZero1 e (List.mem_of_getElem? hg)⟩
            have h2 : (cleared4.val.take ip.host.path_mtu_entries.1.val)[idx]? = none ∨
                ∃ e, (cleared4.val.take ip.host.path_mtu_entries.1.val)[idx]? = some e ∧
                  e.mtu = 0#u16 := by
              cases hg : (cleared4.val.take ip.host.path_mtu_entries.1.val)[idx]? with
              | none => exact Or.inl rfl
              | some e =>
                have hmem := List.mem_of_mem_take (List.mem_of_getElem? hg)
                rw [hEmpty4, List.mem_replicate] at hmem
                exact Or.inr ⟨e, rfl, by simp [hmem.2, NO_PMTU4]⟩
            rcases h1 with h1 | ⟨e1, h1, hz1⟩
            · rcases h2 with h2 | ⟨e2, h2, hz2⟩
              · simp [h1, h2]
              · simp [h1, h2, hz2]
            · rcases h2 with h2 | ⟨e2, h2, hz2⟩
              · simp [h1, h2, hz1]
              · simp [h1, h2, hz1, hz2])
        · intro row hmem
          rw [hEmpty4, List.mem_replicate] at hmem
          simp [hmem.2, NO_PMTU4]
        · exact IpLayerPmtu.times4_of_unlearned (fun row hmem => by
            rw [hEmpty4, List.mem_replicate] at hmem; simp [hmem.2, NO_PMTU4])
      acquiring4 := by rw [rC.outEq]; exact hinv.acquiring4
      sixLen := by rw [rC.outEq]; exact hinv.sixLen
      six := by rw [rC.outEq]; exact hinv.six
      sixFit := by
        rw [rC.outEq]
        exact ⟨hinv.sixFit.valid, hinv.sixFit.limit, hinv.sixFit.arena, hinv.sixFit.mtu⟩
      holdNone := by rw [rC.outEq]; exact hinv.holdNone }
  unfold Ip.configure6 at hCfg6
  have hLoopEmpty : Ip.configure6_loop addrs6 ip1.host.six 0#usize = ok (ip1.host.six, 0#usize) := by
    rw [Ip.configure6_loop]
    have hLenZero : Slice.len addrs6 = 0#usize := by
      apply UScalar.eq_of_val_eq
      change (Slice.len addrs6).val = 0
      rw [Slice.len_val, Slice.length, hAddrs6]; rfl
    have hCfg6Const : CONFIGURED6 = ok 8#usize := by
      unfold CONFIGURED6 fictionet_layer_ip.ADDRESSES
      obtain ⟨v, hv, hval⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
      rw [hv, ok.injEq]
      exact UScalar.eq_of_val_eq (by simpa using hval)
    simp [hLenZero, hCfg6Const]
  rw [hLoopEmpty, Std.bind_ok] at hCfg6
  have hSixSame : { ip1.host.six with len := 0#usize, gateway := router6 } = ip1.host.six := by
    have hlen1 : ip1.host.six.len = 0#usize := by rw [rC.outEq]; exact hSixLen
    have hgw1 : router6 = ip1.host.six.gateway := by rw [rC.outEq]; exact hGw6
    rw [← hlen1, hgw1]
  have hApp6 : Ip.apply6 (StackEffect.Tx.ipMem R MB) ip1 now = ok ip2 := by
    simpa [hSixSame] using hCfg6
  obtain ⟨s6, hs6, _, _⟩ := hInv1.addr6
  obtain ⟨ip2', hPost⟩ := IpLayerSix.apply6_spec (StackEffect.Tx.ipMem R MB) hInv1.memLaws ip1 now
    hInv1.sixLen hInv1.sixFit s6 hs6 hInv1.routes6Empty q.owed hInv1.owed hInv1.icmpCountHalf
  have hEq2 : ip2 = ip2' := Result.ok_injective (hApp6.symm.trans hPost.run)
  subst hEq2
  have hZero6 : ip1.host.six.len = 0#usize := by rw [rC.outEq]; exact hSixLen
  have hIcmp1 : ip1.host.icmp.len = 0#usize := by rw [rC.outEq]; exact hIcmp
  have hAssEmpty : IpLayerSix.assignedFrom ip1.host.six 0 = [] := by
    unfold IpLayerSix.assignedFrom IpLayerSix.holdFrom placesOf
    simp [hZero6]
  have hGwEq : IpLayerSix.gatewayOf ip1.host.six = c.gateway6 := by
    unfold IpLayerSix.gatewayOf
    rw [hInv1.six.default]
    by_cases hg : ip1.host.six.gateway = 0#u128 <;> simp [hg]
  have hShape := hPost.shape
  refine { hInv1 with
    cfgEq := by rw [hShape]; simp [hGwEq, hInv1.cfgEq]
    pmax := hInv1.pmax.frame (by rw [hShape]) (by rw [hShape]; simp [IpLayerPmtu.hostMtu6]) rfl
    addr4 := by rw [hShape]; exact hInv1.addr4
    addr6 := by
      obtain ⟨s6', hs6', hle', htake', _⟩ := hPost.addresses
      exact ⟨s6', hs6', hle', by rw [htake', hAssEmpty]⟩
    groups4Len := by rw [hShape]; exact hInv1.groups4Len
    groups4Take := by rw [hShape]; exact hInv1.groups4Take
    groups6Len := by rw [hShape]; exact hInv1.groups6Len
    groups6Take := by rw [hShape]; exact hInv1.groups6Take
    last4 := by rw [hShape]; exact hInv1.last4
    last4Redir := by rw [hShape]; exact hInv1.last4Redir
    redirGateway := by rw [hShape]; exact hInv1.redirGateway
    last6 := by rw [hShape]; intro s d nh h; simp at h
    reasm := by rw [hShape]; exact hInv1.reasm
    owed := by
      have hqNil : q.owed = [] := List.eq_nil_of_length_eq_zero
        (by rw [hInv1.owed.frames_len, hIcmp1]; rfl)
      rw [hqNil] at hPost ⊢
      simpa using hPost.owes
    icmpCountHalf := by rw [hPost.count]; exact hInv1.icmpCountHalf
    icmpSizeMtu := by rw [hPost.size]; exact hInv1.icmpSizeMtu
    icmpSizeMax := by rw [hPost.size]; exact hInv1.icmpSizeMax
    owedOk := by
      have : IpLayerHost.redirOf ip2.host = IpLayerHost.redirOf ip1.host := by rw [hShape]; rfl
      rw [this]; exact hInv1.owedOk
    limit := by rw [hShape]; exact hInv1.limit
    limit4 := by rw [hShape]; exact hInv1.limit4
    limitLeNow := by rw [hShape]; exact hInv1.limitLeNow
    nowBelowMax := by rw [hShape]; exact hInv1.nowBelowMax
    paths := by
      have : IpLayerHost.redirOf ip2.host = IpLayerHost.redirOf ip1.host := by rw [hShape]; rfl
      rw [this]; exact hInv1.paths
    ident4Valid := by rw [hShape]; exact hInv1.ident4Valid
    ident4Clock := by rw [hShape]; exact hInv1.ident4Clock
    ident4Deadline := by rw [hShape]; exact hInv1.ident4Deadline
    sent4Ids := by rw [hShape]; exact hInv1.sent4Ids
    routes4Empty := by rw [hShape]; exact hInv1.routes4Empty
    routes6Empty := by rw [hShape]; exact hInv1.routes6Empty
    agedLe := by rw [hShape]; exact hInv1.agedLe
    slotsFrozen := by rw [hShape]; exact hInv1.slotsFrozen
    ringFrozen := by rw [hPost.count]; exact hInv1.ringFrozen
    dataRoom := by rw [hShape]; exact hInv1.dataRoom
    reassemblyData4 := by rw [hShape]; exact hInv1.reassemblyData4
    pmtu := by rw [hShape]; exact hInv1.pmtu
    pmtu4 := by rw [hShape]; exact hInv1.pmtu4
    acquiring4 := by rw [hShape]; exact hInv1.acquiring4
    sixLen := by rw [hShape]; exact hInv1.sixLen
    six := by
      rw [hShape]
      exact { hInv1.six with
        configured := by simpa [configuredOf, placesOf] using hInv1.six.configured }
    sixFit := by
      rw [hShape]
      refine ⟨hInv1.sixFit.valid, hInv1.sixFit.limit, ?_, hInv1.sixFit.mtu⟩
      intro s6x hs6x
      obtain ⟨s6', hs6', _, _, hlenEq⟩ := hPost.addresses
      rw [hs6', Result.ok.injEq] at hs6x; subst hs6x
      rw [hlenEq s6 hs6]
      exact hInv1.sixFit.arena s6 hs6
    holdNone := by rw [hShape]; exact hInv1.holdNone }

#print axioms link_address4_matches_link_call_when_clock_le
#print axioms link_request6_matches_link_call_when_clock_eq
#print axioms ip_configure_fixed_keeps_inv

end StackGlue.Poll
