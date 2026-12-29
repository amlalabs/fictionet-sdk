import RouterProofs.Effect.Interface.Mutate
import RouterProofs.Effect.Interface.PlacesLink
import RouterProofs.Effect.Places.Config
import FictionetRouter.Groups.interface_Used_set_ip_addrs
import FictionetRouter.Groups.interface_Port_new
import FictionetLayerLink.Groups.station_allowed
import FictionetLayerLink.Groups.Medium
import FictionetLayerIp.Groups.icmp_Limit_new
import FictionetStack.Groups.device_DeviceCapabilities_ip_mtu
import IpLayer.Top.Given.Lists
import IpLayer.Top.Given.Split
import CoreProofs.Lemmas.Loop.For

/-! # Effect lemmas for `Used::set_ip_addrs` and `Port::new`

Totality and frame lemmas for configuring port IP addresses and constructing a
new router port from a working device. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

/-- `LinkSecrets::into_sources` wraps the two 32-byte seeds directly. -/
theorem link_secrets_into_sources_eq (secrets : interface.LinkSecrets) :
    interface.LinkSecrets.into_sources secrets =
      ok { nd := { seed := secrets.neighbor_times },
           dad := { seed := secrets.duplicate_address_nonces } } := by
  unfold interface.LinkSecrets.into_sources
    fictionet_core.entropy.NdSource.new fictionet_core.entropy.DadSource.new
  simp only [Std.bind_ok]

/-- `Used::set_ip_addrs` always returns, preserving non-address/non-link fields (and leaving `self`
completely unchanged when returning `false`). -/
theorem used_set_ip_addrs_ok {D : Type _} (hk : KindsTotal) (self : interface.Used D) (now : U64)
    (cidrs : Slice fictionet_core.addresses.Cidr)
    (hmay : ∀ (s4 : Slice fictionet_layer_ip.Cidr4) (s6 : Slice fictionet_layer_ip.Cidr6),
      s4.length ≤ 4 → s6.length ≤ 4 → ∃ b, kinds.may_hold s4 s6 = ok b)
    (hcall : ∀ (l : PlacesLink) call, ∃ ans l',
      fictionet_layer_link.Link.call Places.placesMem l now call = ok (ans, l'))
    (hbcast : ∀ (l : PlacesLink) (s : Slice U32), s.length ≤ 4 → ∃ l',
      fictionet_layer_link.Link.set_ipv4_broadcasts Places.placesMem l s = ok l') :
    ∃ ok_ after, interface.Used.set_ip_addrs self now cidrs = ok (ok_, after) ∧
      (ok_ = false → after = self) ∧
      after.device = self.device ∧ after.device_mtu = self.device_mtu ∧
      after.limit = self.limit ∧ after.counts = self.counts ∧
      after.waiting = self.waiting ∧ after.wake = self.wake ∧
      after.is_blocked = self.is_blocked ∧ after.has_more = self.has_more := by
  unfold interface.Used.set_ip_addrs
  by_cases hgt : 8 < cidrs.length
  · have hnone := (IpGiven.given_addrs_of_spec cidrs).1 hgt
    simp only [hnone, Std.bind_ok]
    exact ⟨false, self, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨own, hown, _⟩ := (IpGiven.given_addrs_of_spec cidrs).2 (by omega)
    obtain ⟨v4, n4, v6, n6, hsplit, _⟩ := IpGiven.given_addrs_split_spec own
    have hdis : ∃ dis, fictionet_layer_link.Link.ipv6_disabled Places.placesMem self.link = ok dis := by
      unfold fictionet_layer_link.Link.ipv6_disabled
      exact ⟨_, rfl⟩
    obtain ⟨dis, hdis⟩ := hdis
    simp only [hown, hsplit, hdis, Std.bind_ok, Std.uncurry_apply_pair]
    by_cases hbad :
        (n4 > fictionet_layer_link.memory.Config.DEFAULT.addresses ||
          n6 > fictionet_layer_link.memory.Config.DEFAULT.addresses6) ||
        (n6 > 0#usize && dis)
    · simp only [hbad, ↓reduceIte]
      exact ⟨false, self, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hn4 : n4.val ≤ 4 := by
        simp only [fictionet_layer_link.memory.Config.DEFAULT,
          fictionet_layer_link.ADDRESSES] at hbad
        scalar_tac
      have hn6 : n6.val ≤ 4 := by
        simp only [fictionet_layer_link.memory.Config.DEFAULT,
          fictionet_layer_link.nd.ADDRESSES6] at hbad
        scalar_tac
      have hs2 : ∃ s2, core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice fictionet_layer_ip.Cidr4))
          v4 { «end» := n4 } = ok s2 ∧ s2.length ≤ 4 := by
        have hl : n4.val ≤ v4.to_slice.length := by simp [v4.property]; omega
        simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq,
          exists_eq_left']
        simp [Slice.length, Array.to_slice, List.slice, v4.property]
        omega
      obtain ⟨s2, hs2, hs2len⟩ := hs2
      have hs3 : ∃ s3, core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice fictionet_layer_ip.Cidr6))
          v6 { «end» := n6 } = ok s3 ∧ s3.length ≤ 4 := by
        have hl : n6.val ≤ v6.to_slice.length := by simp [v6.property]; omega
        simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq,
          exists_eq_left']
        simp [Slice.length, Array.to_slice, List.slice, v6.property]
        omega
      obtain ⟨s3, hs3, hs3len⟩ := hs3
      obtain ⟨b1, hb1⟩ := hmay s2 s3 hs2len hs3len
      simp only [hs2, hs3, hb1, Std.bind_ok]
      cases b1 with
      | false =>
        exact ⟨false, self, by simp only [Bool.false_eq_true, ↓reduceIte], fun _ => rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨l1, hl1⟩ := used_replace_ok hk self now own hcall
        obtain ⟨l2, hl2⟩ := used_answer_broadcasts_ok { self with link := l1, own } s2 (hbcast l1)
        refine ⟨true, { self with link := l2, own }, ?_, (fun h => by cases h),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [hl1, hl2, Std.bind_ok]

private theorem station_allowed_ok (med : fictionet_layer_link.Medium) (a : Std.Array U8 6#usize) :
    ∃ b, fictionet_layer_link.station_allowed med a = ok b := by
  unfold fictionet_layer_link.station_allowed
  cases med with
  | Ip => exact ⟨true, rfl⟩
  | Ethernet =>
    have h0 : Array.index_usize a 0#usize = ok a.val[0] := by simp [Array.index_usize, a.property]
    have h1 : Array.index_usize a 1#usize = ok a.val[1] := by simp [Array.index_usize, a.property]
    have h2 : Array.index_usize a 2#usize = ok a.val[2] := by simp [Array.index_usize, a.property]
    have h3 : Array.index_usize a 3#usize = ok a.val[3] := by simp [Array.index_usize, a.property]
    have h4 : Array.index_usize a 4#usize = ok a.val[4] := by simp [Array.index_usize, a.property]
    have h5 : Array.index_usize a 5#usize = ok a.val[5] := by simp [Array.index_usize, a.property]
    simp only [h0, h1, h2, h3, h4, h5, lift, Std.bind_ok]
    exact ⟨_, rfl⟩

/-- `Port::new` always returns for a working device, given `Used::set_ip_addrs` totality. -/
theorem port_new_ok {D : Type _} (driver : fictionet_stack.device.Device D)
    (working : RouterAccept.Working driver) (device : D)
    (hw : fictionet_net.address.HardwareAddress) (secrets : interface.LinkSecrets)
    (ip_addrs : Slice fictionet_core.addresses.Cidr)
    (hset : ∀ u : interface.Used D, ∃ ok_ after,
      interface.Used.set_ip_addrs u 0#u64 ip_addrs = ok (ok_, after)) :
    ∃ res, interface.Port.new driver device hw secrets ip_addrs = ok res := by
  unfold interface.Port.new
  obtain ⟨caps, hcaps⟩ := working.capabilities device
  simp only [hcaps, Std.bind_ok]
  cases hmed : caps.medium with
  | Ethernet =>
    cases hw with
    | Ip => exact ⟨.Err .HardwareAddress, rfl⟩
    | Ethernet a =>
      obtain ⟨b, hb⟩ := station_allowed_ok .Ethernet a
      simp only [hb, Std.bind_ok]
      cases b with
      | false => exact ⟨.Err .HardwareAddress, by simp only [Bool.false_eq_true, ↓reduceIte]⟩
      | true =>
        have him : ∃ i, fictionet_stack.device.DeviceCapabilities.ip_mtu caps = ok i := by
          unfold fictionet_stack.device.DeviceCapabilities.ip_mtu
          rw [hmed]; exact ⟨_, rfl⟩
        obtain ⟨i, hi⟩ := him
        obtain ⟨arenas, harenas⟩ := Places.places_empty_ok
        obtain ⟨made, hmade, _⟩ := link_new_places_ok arenas .Ethernet a
          { nd := { seed := secrets.neighbor_times },
            dad := { seed := secrets.duplicate_address_nonces } }
          (UScalar.cast .U32 i)
        simp only [↓reduceIte, hi, lift, Places.places_config_ok, harenas,
          link_secrets_into_sources_eq, hmade, Std.bind_ok]
        cases made with
        | none => exact ⟨.Err .Device, rfl⟩
        | some link1 =>
          have hlim : fictionet_layer_ip.icmp.Limit.new = ok ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩ := rfl
          obtain ⟨ok_, used, hused⟩ := hset
            ⟨device, link1, i, fictionet_layer_ip.given.GivenAddrs.NONE,
              ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩, Counts.NONE, 0#usize, core.num.U64.MAX,
              false, false⟩
          simp only [hlim, hused, Std.bind_ok, Std.uncurry_apply_pair]
          cases ok_ with
          | false => exact ⟨.Err .Address, by simp only [Bool.false_eq_true, ↓reduceIte]⟩
          | true => exact ⟨.Ok { used := some used }, by simp only [↓reduceIte]⟩
  | Ip =>
    cases hw with
    | Ethernet _ => exact ⟨.Err .HardwareAddress, rfl⟩
    | Ip =>
      obtain ⟨b, hb⟩ := station_allowed_ok .Ip (Array.repeat 6#usize 0#u8)
      simp only [hb, Std.bind_ok]
      cases b with
      | false => exact ⟨.Err .HardwareAddress, by simp only [Bool.false_eq_true, ↓reduceIte]⟩
      | true =>
        have him : ∃ i, fictionet_stack.device.DeviceCapabilities.ip_mtu caps = ok i := by
          unfold fictionet_stack.device.DeviceCapabilities.ip_mtu
          rw [hmed]; exact ⟨_, rfl⟩
        obtain ⟨i, hi⟩ := him
        obtain ⟨arenas, harenas⟩ := Places.places_empty_ok
        obtain ⟨made, hmade, _⟩ := link_new_places_ok arenas .Ip (Array.repeat 6#usize 0#u8)
          { nd := { seed := secrets.neighbor_times },
            dad := { seed := secrets.duplicate_address_nonces } }
          (UScalar.cast .U32 i)
        simp only [↓reduceIte, hi, lift, Places.places_config_ok, harenas,
          link_secrets_into_sources_eq, hmade, Std.bind_ok]
        cases made with
        | none => exact ⟨.Err .Device, rfl⟩
        | some link1 =>
          have hlim : fictionet_layer_ip.icmp.Limit.new = ok ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩ := rfl
          obtain ⟨ok_, used, hused⟩ := hset
            ⟨device, link1, i, fictionet_layer_ip.given.GivenAddrs.NONE,
              ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩, Counts.NONE, 0#usize, core.num.U64.MAX,
              false, false⟩
          simp only [hlim, hused, Std.bind_ok, Std.uncurry_apply_pair]
          cases ok_ with
          | false => exact ⟨.Err .Address, by simp only [Bool.false_eq_true, ↓reduceIte]⟩
          | true => exact ⟨.Ok { used := some used }, by simp only [↓reduceIte]⟩

end RouterProofs.Effect.Interface
