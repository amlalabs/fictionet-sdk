import StackProofs.Acceptance.OnMemory
import StackWork.Loops.ConfiguredWithdraw
import StackWork.Loops.KeptAddresses
import LinkWork.BroadcastsHeld
import StackWork.Loops.ConfiguredFourWork
import StackWork.Loops.Copied
import StackWork.Loops.IpConfigureSixCost
import StackWork.Loops.RedirectWork
import StackWork.Loops.RevalidateShape
import StackWork.Loops.ConfigureFrames
import StackWork.Loops.RouteWork
import StackProofs.Effect.AddressCount
import StackProofs.Lemmas.StackMemory
import IpWork.AddrsValid
import StackProofs.Top.Glue.PollConfigureLinkCalls

/-! # Work composition of stack address and route configuration -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

private abbrev ipMem (RA MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 RA MB

/-- The work of installing one IPv4 address with `places` places in the ARP table. -/
private noncomputable def ipv4RoundWork (places : Nat) : Nat :=
  1 + 43 + fictionet_layer_ip.Counted.mask4.cost + (2 + 8) + 6 + (8 + fictionet_layer_link.Counted.Link.rearmWork places)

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

/-- What `configure`'s Redirect check and IPv4 recheck walk: IP's queue as it
was, with its IPv4 addresses and routes within `ip`'s limits. -/
def Reads4 {RA MB : Usize} (ip : StackEffect.StackIp RA MB)
    (host : StackWork.ConfigureFrames.StackHost RA MB) : Prop :=
  host.icmp = ip.host.icmp ∧ host.v4_len.val ≤ ip.host.address_limits.1.val ∧
    host.routes4_len.val ≤ ip.host.route_limits.1.val

/-- The work of Ip.set_gateway4: the Redirect taken off, put back on the host with the new
gateway, and the IPv4 recheck of what is owed. -/
theorem set_gateway4_cost {RA MB : Usize} (ip0 ip : StackEffect.StackIp RA MB) (now : U64) (g : U32)
    (learned : Option fictionet_layer_ip.Redirect4) (T K F : Nat)
    (takeCost : ∀ host, Reads4 ip0 host → Bounded
      (fictionet_layer_ip.Counted.Host.take_redirect4 (ipMem RA MB) host now) T)
    (keepCost : ∀ host redirect, Reads4 ip0 host → Bounded
      (fictionet_layer_ip.Counted.Host.keep_redirect4 (ipMem RA MB) host now redirect) K)
    (fourCost : ∀ host, Reads4 ip0 host → Bounded
      (fictionet_layer_ip.Counted.Host.revalidate_owed (ipMem RA MB) host now .V4) F)
    (reads : Reads4 ip0 ip.host) :
    Bounded (fictionet_layer_ip.Counted.Ip.set_gateway4 (ipMem RA MB) ip now g learned) (1 + (T + (K + F))) := by
  suffices h : Bounded (fictionet_layer_ip.Counted.Ip.set_gateway4 (ipMem RA MB) ip now g learned)
      (1 + (T + (0 + (K + (F + 0))))) from h.mono (by omega)
  unfold fictionet_layer_ip.Counted.Ip.set_gateway4
  apply Bounded.bind_tick
  apply Bounded.bind_dep (takeCost ip.host reads)
  rintro ⟨own, h⟩ c takeRun
  have native := (fictionet_layer_ip.Counted.Host.take_redirect4.erase _ _ _ _).mpr ⟨c, takeRun⟩
  have kl := StackWork.ConfigureFrames.take_redirect4_keeps _ _ h _ own native
  have kc := StackWork.ConfigureFrames.take_redirect4_counts _ _ h _ own native
  have readsH : Reads4 ip0 h := ⟨kl.1.trans reads.1, by rw [kc.1]; exact reads.2.1, by rw [kc.2.1]; exact reads.2.2⟩
  apply Bounded.bind (K₁ := 0) (by cases learned <;> exact Bounded.pure _)
  intro learned1
  refine Bounded.bind_dep (keepCost _ learned1 (by exact readsH)) ?_
  intro h1 c1 keepRun
  obtain ⟨k1, n1⟩ := StackWork.ConfigureFrames.keep_redirect4_keeps _ _ h1 _ learned1
    ((fictionet_layer_ip.Counted.Host.keep_redirect4.erase _ _ _ _ _).mpr ⟨c1, keepRun⟩)
  apply Bounded.bind (fourCost h1 ⟨k1.1.trans readsH.1, by rw [n1.1]; exact readsH.2.1,
    by rw [n1.2.1]; exact readsH.2.2⟩)
  intro h2
  exact Bounded.pure _

theorem Stack.configure_work {RA MB : Usize} (self : stackOn! lm RA MB)
    (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Usize)
    (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize) (len6 : Usize) (routing : fictionet_layer_ip.given.Routing)
    (V T B R Q I T₂ K F C : Nat)
    (validCost : ∀ a b, (Slice.len a).val ≤ 8 → (Slice.len b).val ≤ 8 →
      Bounded (fictionet_layer_ip.Counted.Ip.addrs_valid (ipMem RA MB) a b) V)
    (takeCost : ∀ host, StackWork.ConfigureFrames.KeepsCounts self.ip.host host → Bounded
      (fictionet_layer_ip.Counted.Host.take_redirect4 (ipMem RA MB) host self.last_now) T)
    (broadcastCost : ∀ link rows, Bounded
      (fictionet_layer_link.Counted.Link.set_ipv4_broadcasts lm.mem link rows) B)
    (requestCost : ∀ (link : lm.State) (address : U128), Bounded
      (fictionet_layer_link.Counted.discovery.Link.request lm.mem link self.last_now
        (.Install address false none none)) R)
    (withdrawCost : ∀ link limit, limit.val ≤ 8 →
      Bounded (Stack.configure_loop2 lm.mem addrs6 self.last_now limit link 0#usize) Q)
    (configuredCost : ∀ ip, Bounded (fictionet_layer_ip.Counted.Ip.configured (ipMem RA MB) ip) I)
    (takeAgainCost : ∀ host, Reads4 self.ip host → Bounded
      (fictionet_layer_ip.Counted.Host.take_redirect4 (ipMem RA MB) host self.last_now) T₂)
    (keepCost : ∀ host redirect, Reads4 self.ip host → Bounded
      (fictionet_layer_ip.Counted.Host.keep_redirect4 (ipMem RA MB) host self.last_now redirect) K)
    (fourCost : ∀ host, Reads4 self.ip host → Bounded
      (fictionet_layer_ip.Counted.Host.revalidate_owed (ipMem RA MB) host self.last_now .V4) F)
    (configureSixCost : ∀ ip (addresses : Slice fictionet_layer_ip.Cidr6),
      StackWork.ConfigureFrames.KeepsQueue self.ip ip →
      (Slice.len addresses).val ≤ 8 → Bounded
        (fictionet_layer_ip.Counted.Ip.configure6 (ipMem RA MB) ip self.last_now addresses
          routing.gateway6) C) :
    Bounded (Stack.configure lm.mem self addrs4 len4 addrs6 len6 routing)
      (1 + (address_count.cost + (address_count.cost +
        (V + (fictionet_layer_ip.Counted.Host.set_now.cost + (T + (self.link.addresses_len.val *
          (12 + fictionet_layer_link.Counted.Link.withdraw4Work
            self.link.owed_len.val self.link.neighbours.val.length) +
        (57 + (8 * ipv4RoundWork self.link.neighbours.val.length + (6 + (B + (Q + (8 * (9 + R) + (51 +
          16 * fictionet_layer_ip.Counted.Host.set_now.cost + (I + ((1 + (T₂ + (K + F))) + (C + (13 +
        Stack.sync_link_due.cost)))))))))))))))))) := by
  unfold Stack.configure
  apply Bounded.bind_tick
  apply Bounded.bind_dep (address_count.bounded len4)
  intro count4 c4 read4
  have h4 := address_count_le len4 count4 c4 read4
  apply Bounded.bind_dep (address_count.bounded len6)
  intro count6 c6 read6
  have h6 := address_count_le len6 count6 c6 read6
  have first := (Stack.configure_ipv4_withdraw_work addrs4 count4 self.link).mono
    (show _ ≤ self.link.addresses_len.val *
        (12 + fictionet_layer_link.Counted.Link.withdraw4Work
            self.link.owed_len.val self.link.neighbours.val.length) from
      Nat.mul_le_mul_left _ (by omega))
  have second : ∀ (host : AddressHost RA MB) (link : lm.State) kept broadcasts count,
      link.neighbours = self.link.neighbours → Bounded
      (Stack.configure_loop1 lm.mem addrs4 count4 host link kept broadcasts count 0#usize)
        (8 * ipv4RoundWork self.link.neighbours.val.length) := by
    intro host link kept broadcasts count same
    rw [← same]
    apply (Stack.configure_loop1_fixed_work addrs4 count4 host link kept broadcasts count 0#usize).mono
    exact Nat.mul_le_mul (by omega) (by unfold ipv4RoundWork; omega)
  have fourth : ∀ link, Bounded (Stack.configure_loop3 lm.mem addrs6 self.last_now count6 link 0#usize)
      (8 * (9 + R)) := by
    intro link
    apply (Stack.configure_loop3_work addrs6 self.last_now count6 link 0#usize R requestCost).mono
    exact Nat.mul_le_mul_right _ (by omega)
  apply Bounded.bind_lift
  intro rows4 readRows4
  apply Bounded.bind_lift
  intro rows6 readRows6
  apply Bounded.bind (validCost rows4 rows6
    (prefix_le addrs4 count4 rows4 h4 readRows4) (prefix_le addrs6 count6 rows6 h6 readRows6))
  intro accepted
  bound_ite
  · apply Bounded.bind_dep (fictionet_layer_ip.Counted.Host.set_now.bounded _ self.ip.host self.last_now)
    intro hostNow cNow clockRun
    obtain ⟨kn, nn⟩ := StackWork.ConfigureFrames.set_now_keeps _ _ hostNow _
      ((fictionet_layer_ip.Counted.Host.set_now.erase _ _ _ _).mpr ⟨cNow, clockRun⟩)
    apply Bounded.bind_dep (takeCost hostNow nn)
    rintro ⟨redirect, host0⟩ c0 takeRun
    have k0 := kn.trans (StackWork.ConfigureFrames.take_redirect4_keeps _ _ host0 _ redirect
      ((fictionet_layer_ip.Counted.Host.take_redirect4.erase _ _ _ _).mpr ⟨c0, takeRun⟩))
    apply Bounded.bind_dep first
    rintro ⟨m, i, i1, a, a1, i2, a2, i3, i4, a3, i5, nh, i6, i7, n, a4, i9,
      i10, a5, i11, i12, i13, i14, i15, i16, w, w1, w2⟩ cost0 loop0Run
    have rows := (StackGlue.Poll.configure_loop0_calls
      ((Stack.configure_loop0.erase lm.mem addrs4 count4 self.link 0#usize _).mpr ⟨cost0, loop0Run⟩)).neighbours
    apply Bounded.bind (kept_addrs4_work _ addrs4 count4 h4)
    intro kept
    apply Bounded.bind_dep (second _ _ _ _ _ rows)
    rintro ⟨host, link, broadcasts, count⟩ c1 loop1Run
    obtain ⟨k1, v1⟩ := StackWork.ConfigureFrames.configure_loop1_keeps
      ((Stack.configure_loop1.erase lm.mem addrs4 count4 _ _ _ _ _ 0#usize _).mpr ⟨c1, loop1Run⟩)
      (Nat.zero_le _)
    apply Bounded.bind_lift
    intro broadcastRows _
    apply Bounded.bind (fictionet_layer_link.Counted.Link.has_ipv4_broadcasts_configured_work link broadcastRows)
    intro same
    apply Bounded.bind (K₁ := B) (by
      split
      · exact Bounded.pure_le _ _
      · exact broadcastCost link broadcastRows)
    intro link1
    apply Bounded.bind (withdrawCost link1 count6 h6)
    rintro ⟨m1, i17, i18, a6, a7, i19, a8, i20, i21, a9, i22, nh1, i23, i24,
      a10, i26, a11, a12, i27, i28, i29, i30, i31, i32, i33, i34, s3, s4, i35,
      i36, i37, a13, e, i38, i39, w3, w4, i40, a14, i41, i42, a15, i43, i44,
      i45, i46, i47, i48, w5, w6, w7⟩
    apply Bounded.bind (fourth _)
    intro link2
    apply Bounded.bind_dep (install_routes_work _ self.last_now routing)
    intro host1 c2 routesRun
    obtain ⟨k2, r4, r6, v2⟩ := StackWork.ConfigureFrames.install_routes_keeps _ host1 _ routing
      ((install_routes.erase _ _ routing host1).mpr ⟨c2, routesRun⟩)
    apply Bounded.bind_dep (configuredCost _)
    intro ip c3 configuredRun
    obtain ⟨k3, n3⟩ := StackWork.ConfigureFrames.configured_keeps _ _ ip
      ((fictionet_layer_ip.Counted.Ip.configured.erase _ _ ip).mpr ⟨c3, configuredRun⟩)
    have limits : StackWork.ConfigureFrames.KeepsLimits self.ip.host ip.host :=
      k0.trans (StackWork.ConfigureFrames.KeepsLimits.trans ⟨k1.1, k1.2.1, k1.2.2.1, k1.2.2.2⟩
        (StackWork.ConfigureFrames.KeepsLimits.trans ⟨k2.1, k2.2.1, k2.2.2.1, k2.2.2.2⟩ k3))
    have reads : Reads4 self.ip ip.host ∧
        ip.host.routes6_len.val ≤ self.ip.host.route_limits.2.val := by
      have addresses : host.address_limits = self.ip.host.address_limits := k1.2.1.trans k0.2.1
      have routes : host1.route_limits = self.ip.host.route_limits :=
        k2.2.2.1.trans (k1.2.2.1.trans k0.2.2.1)
      refine ⟨⟨limits.1, ?_, ?_⟩, ?_⟩
      · rw [n3.1, ← addresses]
        exact v2 ▸ v1
      · rw [n3.2.1, ← routes]
        exact r4
      · rw [n3.2.2, ← routes]
        exact r6
    apply Bounded.bind_dep (set_gateway4_cost self.ip ip self.last_now routing.gateway4 redirect T₂ K F
      takeAgainCost keepCost fourCost reads.1)
    intro ipG cG gwRun
    have native := (fictionet_layer_ip.Counted.Ip.set_gateway4.erase _ _ _ _ _ _).mpr ⟨cG, gwRun⟩
    unfold fictionet_layer_ip.Ip.set_gateway4 at native
    obtain ⟨⟨own, h⟩, takeRun, native⟩ := Library.bind_ok_inv native
    obtain ⟨learned1, _, native⟩ := Library.bind_ok_inv native
    obtain ⟨host3, keepRun, native⟩ := Library.bind_ok_inv native
    obtain ⟨host4, fourRun, native⟩ := Library.bind_ok_inv native
    obtain rfl := (Library.ok_inj native).symm
    have kt := StackWork.ConfigureFrames.take_redirect4_keeps _ _ h _ own takeRun
    have ct := StackWork.ConfigureFrames.take_redirect4_counts _ _ h _ own takeRun
    obtain ⟨k4, n4⟩ := StackWork.ConfigureFrames.keep_redirect4_keeps _ _ host3 _ learned1 keepRun
    obtain ⟨same, short⟩ := StackWork.RevalidateShape.revalidate_owed_shape _ _ host4 _ _ fourRun
    have k5 : StackWork.ConfigureFrames.KeepsLimits self.ip.host host3 :=
      limits.trans (kt.trans (StackWork.ConfigureFrames.KeepsLimits.trans ⟨rfl, rfl, rfl, rfl⟩ k4))
    have keeps : StackWork.ConfigureFrames.KeepsQueue self.ip { ip with host := host4 } := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact k5.1 ▸ short
      · exact (congrArg (·.address_limits) same).trans k5.2.1
      · exact (congrArg (·.six) same).trans k5.2.2.2
      · have count : host4.routes6_len = host3.routes6_len := congrArg (·.routes6_len) same
        rw [count, n4.2.2]
        change h.routes6_len.val ≤ _
        rw [ct.2.2]
        exact reads.2
    apply Bounded.bind_lift
    intro rows6' readRows6'
    apply Bounded.bind (configureSixCost _ rows6' keeps (prefix_le addrs6 count6 rows6' h6 readRows6'))
    intro ip6
    apply Bounded.bind (Stack.copied_work _)
    intro copied
    apply Bounded.bind (K₂ := 0) (Stack.sync_link_due.bounded lm.mem copied)
    intro final
    exact Bounded.pure _
  · exact Bounded.pure_le _ _

private noncomputable def configuredIpWork : Nat :=
  3 + 61 + 2 * fictionet_layer_ip.Counted.payload_limits.cost + fictionet_layer_ip.Counted.Host.mtu6.cost

theorem configured_ip_work {RA MB : Usize} (ip : StackEffect.StackIp RA MB) :
    Bounded (fictionet_layer_ip.Counted.Ip.configured (ipMem RA MB) ip) configuredIpWork := by
  apply (fictionet_layer_ip.Counted.Ip.configured.bounded (ipMem RA MB) ip).mono
  unfold configuredIpWork
  cost_norm
  omega

/-- The work of `configure`'s IPv6 recheck: one round per queued message, over
at most IP's IPv6 address limit and its IPv6 route limit, moving messages of
at most `N` octets. -/
noncomputable def configureRevalidateWork {RA MB : Usize} (self : stackOn! lm RA MB) (N : Nat) : Nat :=
  3 + self.ip.host.icmp.len.val *
    fictionet_layer_ip.Counted.revalidateRoundCost
      (1 + fictionet_layer_ip.Counted.revalidateHopCost6 self.ip.host.address_limits.2.val
        self.ip.host.route_limits.2.val) N

/-- The work of `configure`'s IPv4 recheck, over at most IP's IPv4 address
limit and its IPv4 route limit. -/
noncomputable def configureRevalidate4Work {RA MB : Usize} (self : stackOn! lm RA MB) (N : Nat) : Nat :=
  3 + self.ip.host.icmp.len.val *
    fictionet_layer_ip.Counted.revalidateRoundCost
      (1 + fictionet_layer_ip.Counted.revalidateHopCost4 self.ip.host.address_limits.1.val
        self.ip.host.route_limits.1.val N) N

theorem Stack.configure_fixed_work {RA MB : Usize} (self : stackOn! lm RA MB)
    (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Usize)
    (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize) (len6 : Usize) (routing : fictionet_layer_ip.given.Routing)
    (B R Q N : Nat)
    (broadcastCost : ∀ link rows, Bounded
      (fictionet_layer_link.Counted.Link.set_ipv4_broadcasts lm.mem link rows) B)
    (requestCost : ∀ (link : lm.State) (address : U128), Bounded
      (fictionet_layer_link.Counted.discovery.Link.request lm.mem link self.last_now
        (.Install address false none none)) R)
    (withdrawCost : ∀ link limit, limit.val ≤ 8 →
      Bounded (Stack.configure_loop2 lm.mem addrs6 self.last_now limit link 0#usize) Q)
    (hCap : ∀ q bytes, (ipMem RA MB).coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (Stack.configure lm.mem self addrs4 len4 addrs6 len6 routing)
      (1 + (address_count.cost + (address_count.cost +
        (153 + (fictionet_layer_ip.Counted.Host.set_now.cost + (fictionet_layer_ip.Counted.takeRedirectCost self.ip.host.v4_len.val
            self.ip.host.routes4_len.val +
        (self.link.addresses_len.val *
          (12 + fictionet_layer_link.Counted.Link.withdraw4Work
            self.link.owed_len.val self.link.neighbours.val.length) +
        (57 + (8 * ipv4RoundWork self.link.neighbours.val.length + (6 + (B + (Q + (8 * (9 + R) + (51 +
          16 * fictionet_layer_ip.Counted.Host.set_now.cost + (configuredIpWork +
        ((1 + (fictionet_layer_ip.Counted.takeRedirectCost self.ip.host.address_limits.1.val
            self.ip.host.route_limits.1.val +
        (fictionet_layer_ip.Counted.keepRedirectCost self.ip.host.address_limits.1.val
            self.ip.host.route_limits.1.val +
        configureRevalidate4Work self N))) +
        ((5 + (13 + self.ip.host.six.len.val) * 8 + configureRevalidateWork self N) +
          (13 + Stack.sync_link_due.cost)))))))))))))))))) := by
  apply Stack.configure_work self addrs4 len4 addrs6 len6 routing 153
    (fictionet_layer_ip.Counted.takeRedirectCost self.ip.host.v4_len.val self.ip.host.routes4_len.val)
    B R Q configuredIpWork
    (fictionet_layer_ip.Counted.takeRedirectCost self.ip.host.address_limits.1.val
      self.ip.host.route_limits.1.val)
    (fictionet_layer_ip.Counted.keepRedirectCost self.ip.host.address_limits.1.val
      self.ip.host.route_limits.1.val)
    (configureRevalidate4Work self N)
    (5 + (13 + self.ip.host.six.len.val) * 8 + configureRevalidateWork self N)
    (configured_address_validation_work (RA := RA) (MB := MB))
    (fun host counts => counts.1 ▸ counts.2.1 ▸
      fictionet_layer_ip.Counted.Host.take_redirect4_work (ipMem RA MB) host self.last_now)
    broadcastCost requestCost withdrawCost configured_ip_work ?_ ?_ ?_ ?_
  · rintro host ⟨-, v4, r4⟩
    apply (fictionet_layer_ip.Counted.Host.take_redirect4_work (ipMem RA MB) host self.last_now).mono
    unfold fictionet_layer_ip.Counted.takeRedirectCost
    omega
  · rintro host redirect ⟨-, v4, r4⟩
    apply (fictionet_layer_ip.Counted.Host.keep_redirect4_work (ipMem RA MB) host self.last_now
      redirect).mono
    unfold fictionet_layer_ip.Counted.keepRedirectCost
    omega
  · rintro host ⟨icmp, v4, r4⟩
    apply (fictionet_layer_ip.Counted.Host.revalidate_owed_work (ipMem RA MB) host self.last_now
      .V4 N hCap).mono
    unfold configureRevalidate4Work fictionet_layer_ip.Counted.revalidateRoundCost
      fictionet_layer_ip.Counted.revalidateHopCost fictionet_layer_ip.Counted.revalidateHopCost4
    dsimp only
    rw [icmp]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    omega
  · rintro ip addresses ⟨icmp, limits, six, routes⟩ held
    apply (ip_configure6_capacity_work (ipMem RA MB) ip self.last_now addresses routing.gateway6 N
      hCap).mono
    unfold revalidateWork configureRevalidateWork fictionet_layer_ip.Counted.revalidateRoundCost
      fictionet_layer_ip.Counted.revalidateHopCost6
    rw [limits, six]
    apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ held) _)
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul icmp
    omega

end fictionet_stack.Counted
