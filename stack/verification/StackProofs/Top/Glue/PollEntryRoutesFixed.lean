import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollEntryIpState
import LinkLayer.Effect.Advance
import IpLayer.Effect.Apply6
import IpLayer.Effect.Configured
import IpLayer.Inv.IpInv.FrameTactic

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
    (_hPmtu4 : ip.host.has_pmtu4 = false)
    (hIcmp : ip.host.icmp.len = 0#usize)
    (hSixLen : ip.host.six.len = 0#usize)
    (hAddrs6 : addrs6.val = [])
    (hGw6 : router6 = ip.host.six.gateway)
    (hCfg : Ip.configured (StackEffect.Tx.ipMem R MB) ip = ok ip1)
    (hCfg6 : Ip.configure6 (StackEffect.Tx.ipMem R MB) ip1 now addrs6 router6 = ok ip2) :
    IpInv (StackEffect.Tx.ipMem R MB) c e4 [] g4 g6 ip2 q := by
  obtain ⟨w, rC⟩ := IpEffect.configured_to_run (StackEffect.Tx.ipMem R MB) ip ip1 hCfg
  have hMtuLo : 576 ≤ c.mtu.val := by simpa using hinv.cfgOk.mtu_ge
  have hMtuHi : c.mtu.val ≤ 65535 := hinv.cfgOk.mtu_le
  obtain ⟨m6, hm6Call, hm6Val⟩ := IpLayerPmtu.host_mtu6_spec (StackEffect.Tx.ipMem R MB)
    (IpEffect.clearedHost ip.host)
  have hm6Eq : w.mtu6 = m6 := by
    have := rC.mtu6Call; rw [hm6Call, Result.ok.injEq] at this; exact this.symm
  have hHostMtu6Eq : IpLayerPmtu.hostMtu6 (IpEffect.clearedHost ip.host) =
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
    refine IpInvFrame.inv_frame hinv [.last4, .last6, .last4Until, .last6Until, .payloadMax, .redirect4Set, .redirect4Gw] []
      (by rw [rC.outEq]; ip_frame_same) (by ip_frame_same) ?_
    ip_frame_rest
    case pmax =>
      exact hPmax1
    case last4 =>
      rw [rC.outEq]; intro d nh h; simp [IpEffect.clearedHost] at h
    case last4Redir =>
      rw [rC.outEq]; intro h; simp [IpEffect.clearedHost] at h
    case redirGateway =>
      rw [rC.outEq]; intro h; simp [IpEffect.clearedHost] at h
    case redirStands =>
      rw [rC.outEq]; intro h; simp [IpEffect.clearedHost] at h
    case last6 =>
      rw [rC.outEq]; intro s d nh h; simp [IpEffect.clearedHost] at h
    case owedOk =>
      rw [hRedir1]; exact hinv.owedOk
    case paths =>
      rw [hRedir1]; exact hinv.paths
  unfold Ip.configure6 at hCfg6
  have hLoopEmpty : Ip.configure6_loop addrs6 ip1.host.six ip1.host.six 0#usize = ok (ip1.host.six, 0#usize) := by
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
  refine IpInvFrame.inv_frame hInv1 [.v6, .v6Len, .config, .last6, .last6Until, .icmpQueue, .icmpBytes, .icmpCount, .icmpSize, .icmpStart, .icmpLen, .six] []
    (by ip_frame_same [hShape]) (by ip_frame_same) ?_
  ip_frame_rest
  case cfgEq =>
    rw [hShape]; simp [hGwEq, hInv1.cfgEq]
  case pmax =>
    exact hInv1.pmax.frame (by rw [hShape]) (by rw [hShape]; simp [IpLayerPmtu.hostMtu6]) rfl
  case addr6 =>
    obtain ⟨s6', hs6', hle', htake', _⟩ := hPost.addresses
    exact ⟨s6', hs6', hle', by rw [htake', hAssEmpty]⟩
  case last6 =>
    rw [hShape]; intro s d nh h; simp at h
  case owed =>
    have hqNil : q.owed = [] := List.eq_nil_of_length_eq_zero
      (by rw [hInv1.owed.frames_len, hIcmp1]; rfl)
    rw [hqNil] at hPost ⊢
    simpa using hPost.owes
  case icmpCountHalf =>
    rw [hPost.count]; exact hInv1.icmpCountHalf
  case icmpSizeMtu =>
    rw [hPost.size]; exact hInv1.icmpSizeMtu
  case icmpSizeMax =>
    rw [hPost.size]; exact hInv1.icmpSizeMax
  case ringFrozen =>
    rw [hPost.count]; exact hInv1.ringFrozen
  case pmtu =>
    rw [hShape]; exact hInv1.pmtu
  case pmtu4 =>
    rw [hShape]; exact hInv1.pmtu4
  case sixLen =>
    rw [hShape]; exact hInv1.sixLen
  case six =>
    rw [hShape]
    exact { hInv1.six with
      configured := by simpa [configuredOf, placesOf] using hInv1.six.configured }
  case sixFit =>
    rw [hShape]
    refine ⟨hInv1.sixFit.valid, hInv1.sixFit.limit, ?_, hInv1.sixFit.mtu⟩
    intro s6x hs6x
    obtain ⟨s6', hs6', _, _, hlenEq⟩ := hPost.addresses
    rw [hs6', Result.ok.injEq] at hs6x; subst hs6x
    rw [hlenEq s6 hs6]
    exact hInv1.sixFit.arena s6 hs6

#print axioms link_address4_matches_link_call_when_clock_le
#print axioms link_request6_matches_link_call_when_clock_eq
#print axioms ip_configure_fixed_keeps_inv

end StackGlue.Poll
