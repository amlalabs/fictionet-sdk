import StackWork.Loops.ConfiguredWithdraw
import StackWork.Loops.ConfiguredFourWork
import StackWork.Loops.Copied
import StackWork.Loops.IpConfigureSixCost
import StackWork.Loops.ConfigureFrames
import StackWork.Loops.RouteWork
import StackProofs.Effect.AddressCount
import StackProofs.Lemmas.StackMemory
import IpWork.Configured
import IpWork.AddrsValid

/-! # Work composition of stack address and route configuration -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev ipMem (RA MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 RA MB

private noncomputable def deadlineWork : Nat :=
  1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
    8 * (2 + fictionet_layer_link.Counted.spaced_from.cost +
      fictionet_layer_link.Counted.Link.ready_at.cost))

private noncomputable def ipv4RoundWork : Nat :=
  1 + 43 + fictionet_layer_ip.Counted.mask4.cost + (8 + deadlineWork)

private theorem address_count_le (input output : Usize) (cost : Nat)
    (run : (address_count input).run = ok (output, cost)) : output.val ≤ 8 := by
  have native := (address_count.erase input output).mpr ⟨cost, run⟩
  rw [StackEffect.address_count_val native]
  omega

private theorem prefix_le {α : Type} (array : Array α 8#usize)
    (limit : Usize) (rows : Slice α) (held : limit.val ≤ 8)
    (run : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) array { «end» := limit } = ok rows) :
    (Slice.len rows).val ≤ 8 := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index
    { «end» := limit } array.to_slice = ok rows at run
  have spec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := limit } array.to_slice (by
      simp only [Slice.length, Array.val_to_slice, array.property]
      scalar_tac)
  obtain ⟨out, read, _, len⟩ := Library.ok_of_spec spec
  rw [read] at run
  have eq := Library.ok_inj run
  subst rows
  simpa only [Slice.len_val, len] using held

theorem configured_address_validation_work {RA MB : Usize}
    (a : Slice fictionet_layer_ip.Cidr4) (b : Slice fictionet_layer_ip.Cidr6)
    (ha : (Slice.len a).val ≤ 8) (hb : (Slice.len b).val ≤ 8) :
    Bounded (fictionet_layer_ip.Counted.Ip.addrs_valid (ipMem RA MB) a b) 153 := by
  apply (fictionet_layer_ip.Counted.Ip.addrs_valid.work (ipMem RA MB) a b).mono
  have four : ((Slice.len a).val - (0#usize).val) * (2 + (Slice.len a).val * 2) ≤
      8 * (2 + 8 * 2) := by
    apply Nat.mul_le_mul <;> omega
  omega

theorem Stack.configure_work {RA MB : Usize} (self : Stack RA MB)
    (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Usize)
    (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize) (len6 : Usize) (routing : Routing)
    (V B R Q I C : Nat)
    (validCost : ∀ a b, (Slice.len a).val ≤ 8 → (Slice.len b).val ≤ 8 →
      Bounded (fictionet_layer_ip.Counted.Ip.addrs_valid (ipMem RA MB) a b) V)
    (broadcastCost : ∀ link rows, Bounded
      (fictionet_layer_link.Counted.Link.set_ipv4_broadcasts Mem link rows) B)
    (requestCost : ∀ (link : ArrayLink) (address : U128), Bounded
      (fictionet_layer_link.Counted.discovery.Link.request Mem link self.last_now
        (.Install address false none none)) R)
    (withdrawCost : ∀ link limit, limit.val ≤ 8 →
      Bounded (Stack.configure_loop3 addrs6 self.last_now limit link 0#usize) Q)
    (configuredCost : ∀ ip, Bounded (fictionet_layer_ip.Counted.Ip.configured (ipMem RA MB) ip) I)
    (configureSixCost : ∀ ip (addresses : Slice fictionet_layer_ip.Cidr6),
      StackWork.ConfigureFrames.KeepsQueue self.ip ip →
      (Slice.len addresses).val ≤ 8 → Bounded
        (fictionet_layer_ip.Counted.Ip.configure6 (ipMem RA MB) ip self.last_now addresses
          routing.gateway6) C) :
    Bounded (Stack.configure self addrs4 len4 addrs6 len6 routing)
      (1 + (address_count.cost + (address_count.cost +
        (V + (self.link.addresses_len.val * (1 + (13 + deadlineWork)) +
        (8 * ipv4RoundWork + (B + (8 * (1 + R) + (Q + (51 + (I + (C + (40 +
        Stack.sync_link_due.cost))))))))))))) := by
  unfold Stack.configure
  apply Bounded.bind_tick
  apply Bounded.bind_dep (address_count.bounded len4)
  intro count4 c4 read4
  have h4 := address_count_le len4 count4 c4 read4
  apply Bounded.bind_dep (address_count.bounded len6)
  intro count6 c6 read6
  have h6 := address_count_le len6 count6 c6 read6
  have first := Stack.configure_ipv4_withdraw_work self.link
  change Bounded _ (self.link.addresses_len.val * (1 + (13 + deadlineWork))) at first
  have second : ∀ (host : AddressHost RA MB) link broadcasts count, Bounded
      (Stack.configure_loop1 addrs4 count4 host link broadcasts count 0#usize)
        (8 * ipv4RoundWork) := by
    intro host link broadcasts count
    apply (Stack.configure_loop1_fixed_work addrs4 count4 host link broadcasts count 0#usize).mono
    change (count4.val - (0#usize).val) * ipv4RoundWork ≤ 8 * ipv4RoundWork
    exact Nat.mul_le_mul_right _ (by omega)
  have third : ∀ link, Bounded (Stack.configure_loop2 addrs6 self.last_now count6 link 0#usize)
      (8 * (1 + R)) := by
    intro link
    apply (Stack.configure_loop2_work addrs6 self.last_now count6 link 0#usize R requestCost).mono
    exact Nat.mul_le_mul_right _ (by omega)
  apply Bounded.bind_lift
  intro rows4 readRows4
  apply Bounded.bind_lift
  intro rows6 readRows6
  apply Bounded.bind (validCost rows4 rows6
    (prefix_le addrs4 count4 rows4 h4 readRows4) (prefix_le addrs6 count6 rows6 h6 readRows6))
  intro accepted
  bound_ite
  · apply Bounded.bind first
    rintro ⟨m, i, i1, a, a1, i2, a2, i3, i4, a3, i5, nh, i6, i7, n, a4, i8, i9,
      a5, i10, i11, i12, i13, i14, i15, w, w1, w2⟩
    apply Bounded.bind_dep (second _ _ _ _)
    rintro ⟨host, link, broadcasts, count⟩ c1 loop1Run
    have k1 := StackWork.ConfigureFrames.configure_loop1_keeps addrs4 count4 _ _ _ _ _ _
      ((Stack.configure_loop1.erase addrs4 count4 _ _ _ _ 0#usize _).mpr ⟨c1, loop1Run⟩)
    apply Bounded.bind_lift
    intro broadcastRows _
    apply Bounded.bind (broadcastCost link broadcastRows)
    intro link1
    apply Bounded.bind (third link1)
    intro link2
    apply Bounded.bind (withdrawCost link2 count6 h6)
    rintro ⟨m1, i16, i17, a6, a7, i18, a8, i19, i20, a9, i21, nh1, i22, i23, a10,
      i24, a11, a12, i25, i26, i27, i28, i29, i30, i31, i32, s3, s4, i33, i34,
      a13, e, i35, i36, w3, w4, i37, a14, i38, i39, a15, i40, i41, i42, i43,
      i44, i45, w5, w6, w7⟩
    apply Bounded.bind_dep (install_routes_work _ routing)
    intro host1 c2 routesRun
    obtain ⟨k2, fit2⟩ := StackWork.ConfigureFrames.install_routes_keeps _ host1 routing
      ((install_routes.erase _ routing host1).mpr ⟨c2, routesRun⟩)
    apply Bounded.bind_dep (configuredCost _)
    intro ip c3 configuredRun
    obtain ⟨k3, r3⟩ := StackWork.ConfigureFrames.configured_keeps _ _ ip
      ((fictionet_layer_ip.Counted.Ip.configured.erase _ _ ip).mpr ⟨c3, configuredRun⟩)
    have keeps : StackWork.ConfigureFrames.KeepsQueue self.ip ip := by
      refine ⟨k3.1.trans (k2.1.trans k1.1), k3.2.1.trans (k2.2.1.trans k1.2.1), ?_⟩
      rw [r3]
      have : ip.host.route_limits = self.ip.host.route_limits :=
        k3.2.2.trans (k2.2.2.trans k1.2.2)
      exact this ▸ (k3.2.2 ▸ fit2)
    apply Bounded.bind_lift
    intro rows6' readRows6'
    apply Bounded.bind (configureSixCost _ rows6' keeps (prefix_le addrs6 count6 rows6' h6 readRows6'))
    intro ip6
    apply Bounded.bind (Stack.copied_work _)
    intro copied
    apply Bounded.bind (K₂ := 0) (Stack.sync_link_due.bounded copied)
    intro final
    exact Bounded.pure _
  · exact Bounded.pure_le _ _

private noncomputable def configuredIpWork : Nat :=
  3 + 61 + 2 * fictionet_layer_ip.Counted.payload_limits.cost + fictionet_layer_ip.Counted.Host.mtu6.cost

theorem configured_ip_work {RA MB : Usize} (ip : StackEffect.StackIp RA MB) :
    Bounded (fictionet_layer_ip.Counted.Ip.configured (ipMem RA MB) ip) configuredIpWork := by
  unfold configuredIpWork
  apply fictionet_layer_ip.Counted.Ip.configured.work (n := 61)
  intro rows back read
  change Array.Insts.CoreConvertAsMutSlice.as_mut ip.host.pmtu4 = ok (rows, back) at read
  rw [array_as_mut_eq] at read
  have eq := (Library.ok_pair_inj read).1
  subst rows
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, ip.host.pmtu4.property]
  scalar_tac

/-- The work of revalidating IP's owed IPv6 messages in `configure`: one round
per queued message, over at most IP's IPv6 address limit and its IPv6 route
limit, moving messages of at most `N` octets. -/
noncomputable def configureRevalidateWork {RA MB : Usize} (self : Stack RA MB) (N : Nat) : Nat :=
  3 + self.ip.host.icmp.len.val *
    fictionet_layer_ip.Counted.revalidateRoundCost self.ip.host.address_limits.2.val self.ip.host.route_limits.2.val N

theorem Stack.configure_fixed_work {RA MB : Usize} (self : Stack RA MB)
    (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Usize)
    (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize) (len6 : Usize) (routing : Routing)
    (B R Q N : Nat)
    (broadcastCost : ∀ link rows, Bounded
      (fictionet_layer_link.Counted.Link.set_ipv4_broadcasts Mem link rows) B)
    (requestCost : ∀ (link : ArrayLink) (address : U128), Bounded
      (fictionet_layer_link.Counted.discovery.Link.request Mem link self.last_now
        (.Install address false none none)) R)
    (withdrawCost : ∀ link limit, limit.val ≤ 8 →
      Bounded (Stack.configure_loop3 addrs6 self.last_now limit link 0#usize) Q)
    (hCap : ∀ q bytes, (ipMem RA MB).coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (Stack.configure self addrs4 len4 addrs6 len6 routing)
      (1 + (address_count.cost + (address_count.cost +
        (153 + (self.link.addresses_len.val * (1 + (13 + deadlineWork)) +
        (8 * ipv4RoundWork + (B + (8 * (1 + R) + (Q + (51 + (configuredIpWork +
        ((5 + 12 * 8 + configureRevalidateWork self N) +
          (40 + Stack.sync_link_due.cost))))))))))))) := by
  apply Stack.configure_work self addrs4 len4 addrs6 len6 routing 153 B R Q
    configuredIpWork (5 + 12 * 8 + configureRevalidateWork self N)
    (configured_address_validation_work (RA := RA) (MB := MB))
    broadcastCost requestCost withdrawCost configured_ip_work ?_
  intro ip addresses keeps held
  apply (ip_configure6_capacity_work (ipMem RA MB) ip self.last_now addresses routing.gateway6 N
    hCap).mono
  obtain ⟨icmp, limits, routes⟩ := keeps
  unfold revalidateWork configureRevalidateWork fictionet_layer_ip.Counted.revalidateRoundCost fictionet_layer_ip.Counted.revalidateHopCost
  rw [icmp, limits]
  have mul := Nat.mul_le_mul_left self.ip.host.icmp.len.val
    (show 10 + 2 * fictionet_layer_ip.Counted.icmp.Icmp.place.cost +
        (fictionet_layer_ip.Counted.icmp.Icmp.message_bytes.cost +
          fictionet_proto_ip.Counted.ipv6.be16.cost +
          fictionet_core.Counted.addresses.Address.v6.cost + 50 +
          4 * self.ip.host.address_limits.2.val + 2 * ip.host.routes6_len.val) + (3 + 3 * N) ≤
      10 + 2 * fictionet_layer_ip.Counted.icmp.Icmp.place.cost +
        (fictionet_layer_ip.Counted.icmp.Icmp.message_bytes.cost +
          fictionet_proto_ip.Counted.ipv6.be16.cost +
          fictionet_core.Counted.addresses.Address.v6.cost + 50 +
          4 * self.ip.host.address_limits.2.val + 2 * self.ip.host.route_limits.2.val) + (3 + 3 * N)
      by omega)
  omega

end fictionet_stack.Counted
