import RouterProofs.Top.BridgePlacesWork
import RouterProofs.Top.BridgeSimple
import RouterProofs.Work.Interface.Mutate
import RouterProofs.Work.Kinds

/-! # Top-level `RouterLink` contract bridge for `Port::new` and `Used::set_ip_addrs`

Discharges `Top.SimplePlacesContract` on `RouterLink` arenas:
- totality and `PlacesLinkInv` preservation for `Used::set_ip_addrs` and `Port::new`,
- counted work bounds for `Used::set_ip_addrs` and `Port::new`,
- numeric budget proofs showing `placesSetIpAddrsCost + 128 ≤ 131072` and
  `placesPortNewCost + 128 ≤ 131072`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `Used::set_ip_addrs` and `Port::new` totality + `PlacesLinkInv` preservation -/

private theorem places_used_withdraw_ok_inv {D : Type} (self : interface.Used D) (now : U64)
    (address : fictionet_core.addresses.Address) (hinv : PlacesLinkInv self.link) :
    ∃ l', interface.Used.withdraw self now address = ok { self with link := l' } ∧
      PlacesLinkInv l' := by
  unfold interface.Used.withdraw
  cases address with
  | V4 a =>
    simp only [Std.lift, Std.bind_ok]
    obtain ⟨_, l', hl, hlInv, _⟩ := places_call_address_ok_inv self.link now
      (.Address4 (.Withdraw (core.num.U32.from_be_bytes a))) hinv (Or.inl ⟨_, rfl⟩)
    exact ⟨l', by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair], hlInv⟩
  | V6 a =>
    simp only [Std.lift, Std.bind_ok]
    obtain ⟨_, l', hl, hlInv, _⟩ := places_call_address_ok_inv self.link now
      (.Address (.Withdraw (core.num.U128.from_be_bytes a))) hinv (Or.inr ⟨_, rfl⟩)
    exact ⟨l', by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair], hlInv⟩

private theorem places_used_install_ok_inv {D : Type} (self : interface.Used D) (now : U64)
    (address : fictionet_core.addresses.Address) (anycast : Bool)
    (hinv : PlacesLinkInv self.link) :
    ∃ l', interface.Used.install self now address anycast = ok { self with link := l' } ∧
      PlacesLinkInv l' := by
  unfold interface.Used.install
  cases address with
  | V4 a =>
    simp only [Std.lift, Std.bind_ok]
    obtain ⟨_, l', hl, hlInv, _⟩ := places_call_address_ok_inv self.link now
      (.Address4 (.Install (core.num.U32.from_be_bytes a))) hinv (Or.inl ⟨_, rfl⟩)
    exact ⟨l', by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair], hlInv⟩
  | V6 a =>
    simp only [Std.lift, Std.bind_ok]
    obtain ⟨_, l', hl, hlInv, _⟩ := places_call_address_ok_inv self.link now
      (.Address (.Install (core.num.U128.from_be_bytes a) anycast none none)) hinv (Or.inr ⟨_, rfl⟩)
    exact ⟨l', by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair], hlInv⟩

private theorem places_used_replace_loop0_ok_inv {D : Type} (self : interface.Used D) (now : U64)
    (old new : Slice fictionet_core.addresses.Cidr) (at_ : Usize)
    (hinv : PlacesLinkInv self.link) :
    ∃ l', interface.Used.replace_loop0 self now old new at_ = ok { self with link := l' } ∧
      PlacesLinkInv l' := by
  generalize hrem : (Slice.len old).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hrem
    rw [interface.Used.replace_loop0]
    by_cases hlt : at_ < Slice.len old
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < old.length := by scalar_tac
      have hidx : Slice.index_usize old at_ = ok old.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨b, hb⟩ := Effect.Interface.listed_ok Effect.Interface.kindsTotal new (old.val[at_.val]).address
      simp only [hidx, fictionet_core.addresses.Cidr.impl.address, Std.bind_ok, hb]
      obtain ⟨l1, hl1, hl1Inv⟩ : ∃ l1,
          (if b then ok self else interface.Used.withdraw self now (old.val[at_.val]).address) =
            ok { self with link := l1 } ∧ PlacesLinkInv l1 := by
        cases b with
        | true => exact ⟨self.link, rfl, hinv⟩
        | false => exact places_used_withdraw_ok_inv self now _ hinv
      simp only [hl1, Std.bind_ok]
      obtain ⟨o, ho⟩ := Effect.Kinds.anycast_of_ok old.val[at_.val]
      simp only [ho, Std.bind_ok]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len old) (by scalar_tac)
      cases o with
      | none =>
        simp only [hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) { self with link := l1 } nxt hl1Inv rfl
      | some anycast =>
        obtain ⟨b1, hb1⟩ := Effect.Interface.listed_ok Effect.Interface.kindsTotal old anycast
        simp only [hb1, Std.bind_ok]
        cases b1 with
        | true =>
          simp only [↓reduceIte, hnxt, Std.bind_ok]
          exact ih _ (by scalar_tac) { self with link := l1 } nxt hl1Inv rfl
        | false =>
          obtain ⟨b2, hb2⟩ := Effect.Interface.lists_anycast_ok Effect.Interface.kindsTotal new anycast
          simp only [Bool.false_eq_true, ↓reduceIte, hb2, Std.bind_ok]
          cases b2 with
          | true =>
            simp only [↓reduceIte, hnxt, Std.bind_ok]
            exact ih _ (by scalar_tac) { self with link := l1 } nxt hl1Inv rfl
          | false =>
            obtain ⟨l2, hl2, hl2Inv⟩ := places_used_withdraw_ok_inv { self with link := l1 } now anycast hl1Inv
            simp only [Bool.false_eq_true, ↓reduceIte, hl2, hnxt, Std.bind_ok]
            exact ih _ (by scalar_tac) { self with link := l2 } nxt hl2Inv rfl
    · exact ⟨self.link, by simp [hlt], hinv⟩

private theorem places_used_replace_loop1_ok_inv {D : Type} (self : interface.Used D) (now : U64)
    (old new : Slice fictionet_core.addresses.Cidr) (at_ : Usize)
    (hinv : PlacesLinkInv self.link) :
    ∃ l', interface.Used.replace_loop1 self now old new at_ = ok { self with link := l' } ∧
      PlacesLinkInv l' := by
  generalize hrem : (Slice.len new).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hrem
    rw [interface.Used.replace_loop1]
    by_cases hlt : at_ < Slice.len new
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < new.length := by scalar_tac
      have hidx : Slice.index_usize new at_ = ok new.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨b, hb⟩ := Effect.Interface.listed_ok Effect.Interface.kindsTotal old (new.val[at_.val]).address
      have hpref : ∃ s, core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice fictionet_core.addresses.Cidr)
          new { «end» := at_ } = ok s := by
        have hle : at_.val ≤ new.length := by scalar_tac
        simp only [core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice.index, hle, ↓reduceIte]
        exact ⟨_, rfl⟩
      obtain ⟨s, hs⟩ := hpref
      obtain ⟨b1, hb1⟩ := Effect.Interface.listed_ok Effect.Interface.kindsTotal s (new.val[at_.val]).address
      simp only [hidx, fictionet_core.addresses.Cidr.impl.address, Std.bind_ok, hb, hs, hb1]
      obtain ⟨l1, hl1, hl1Inv⟩ : ∃ l1,
          (if (¬ b) && (¬ b1) then interface.Used.install self now (new.val[at_.val]).address false
           else ok self) = ok { self with link := l1 } ∧ PlacesLinkInv l1 := by
        split
        · exact places_used_install_ok_inv self now _ false hinv
        · exact ⟨self.link, rfl, hinv⟩
      simp only [hl1, Std.bind_ok]
      obtain ⟨o, ho⟩ := Effect.Kinds.anycast_of_ok new.val[at_.val]
      simp only [ho, Std.bind_ok]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len new) (by scalar_tac)
      cases o with
      | none =>
        simp only [hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) { self with link := l1 } nxt hl1Inv rfl
      | some anycast =>
        obtain ⟨b2, hb2⟩ := Effect.Interface.listed_ok Effect.Interface.kindsTotal new anycast
        simp only [hb2, Std.bind_ok]
        cases b2 with
        | true =>
          simp only [↓reduceIte, hnxt, Std.bind_ok]
          exact ih _ (by scalar_tac) { self with link := l1 } nxt hl1Inv rfl
        | false =>
          obtain ⟨l2, hl2, hl2Inv⟩ := places_used_install_ok_inv { self with link := l1 } now anycast true hl1Inv
          simp only [Bool.false_eq_true, ↓reduceIte, hl2, hnxt, Std.bind_ok]
          exact ih _ (by scalar_tac) { self with link := l2 } nxt hl2Inv rfl
    · exact ⟨self.link, by simp [hlt], hinv⟩

private theorem array_range_to_ok {T : Type _} {N : Usize} (a : Std.Array T N) (n : Usize)
    (k : Nat) (hn : n.val ≤ k) (hN : k ≤ N.val) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := n } = ok s ∧
      s.length ≤ k := by
  have hl : n.val ≤ a.to_slice.length := by
    have := a.property; simp only [Slice.length, Array.val_to_slice]; scalar_tac
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq, exists_eq_left']
  simp only [Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice, a.property]
  scalar_tac

/-- `Used::set_ip_addrs` is total and preserves `PlacesLinkInv` on `RouterLink`. -/
theorem places_used_set_ip_addrs_ok_inv {D : Type} (self : interface.Used D) (now : U64)
    (cidrs : Slice IpCidr) (hinv : PlacesLinkInv self.link) :
    ∃ ok_ after, interface.Used.set_ip_addrs self now cidrs = ok (ok_, after) ∧
      PlacesLinkInv after.link ∧ (ok_ = false → after = self) ∧
      after.device = self.device ∧ after.device_mtu = self.device_mtu := by
  unfold interface.Used.set_ip_addrs
  by_cases hgt : 8 < cidrs.length
  · have hnone := (IpGiven.given_addrs_of_spec cidrs).1 hgt
    exact ⟨false, self, by simp only [hnone, Std.bind_ok], hinv, fun _ => rfl, rfl, rfl⟩
  · have hclen : cidrs.length ≤ 8 := by omega
    obtain ⟨own, hown, _⟩ := (IpGiven.given_addrs_of_spec cidrs).2 hclen
    obtain ⟨v4, n4, v6, n6, hsplit, _⟩ := IpGiven.given_addrs_split_spec own
    have hdis : ∃ dis, Link.ipv6_disabled Effect.Places.placesMem self.link = ok dis := by
      unfold Link.ipv6_disabled; exact ⟨_, rfl⟩
    obtain ⟨dis, hdis⟩ := hdis
    simp only [hown, hsplit, hdis, Std.bind_ok, Std.uncurry_apply_pair]
    by_cases hbad :
        (n4 > memory.Config.DEFAULT.addresses || n6 > memory.Config.DEFAULT.addresses6) ||
        (n6 > 0#usize && dis)
    · exact ⟨false, self, by simp only [hbad, ↓reduceIte], hinv, fun _ => rfl, rfl, rfl⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hn4 : n4.val ≤ 4 := by
        simp only [memory.Config.DEFAULT, ADDRESSES] at hbad; scalar_tac
      have hn6 : n6.val ≤ 4 := by
        simp only [memory.Config.DEFAULT, nd.ADDRESSES6] at hbad; scalar_tac
      obtain ⟨s2, hs2, _⟩ := array_range_to_ok v4 n4 4 hn4 (by scalar_tac)
      obtain ⟨s3, hs3, _⟩ := array_range_to_ok v6 n6 4 hn6 (by scalar_tac)
      obtain ⟨b1, hb1⟩ := Effect.Kinds.may_hold_ok s2 s3
      simp only [hs2, hs3, hb1, Std.bind_ok]
      cases b1 with
      | false => exact ⟨false, self, by simp only [Bool.false_eq_true, ↓reduceIte], hinv, fun _ => rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨old, hold, _⟩ := IpGiven.given_addrs_as_slice self.own
        obtain ⟨new, hnew, _⟩ := IpGiven.given_addrs_as_slice own
        obtain ⟨l1, hl1, hl1Inv⟩ := places_used_replace_loop0_ok_inv self now old new 0#usize hinv
        obtain ⟨l2, hl2, hl2Inv⟩ :=
          places_used_replace_loop1_ok_inv { self with link := l1 } now old new 0#usize hl1Inv
        have hrep : interface.Used.replace self now own = ok { self with link := l2, own } := by
          unfold interface.Used.replace; simp only [hold, hnew, hl1, hl2, Std.bind_ok]
        obtain ⟨l3, hl3⟩ := Effect.Interface.used_answer_broadcasts_ok { self with link := l2, own } s2
          (fun b _ => by
            obtain ⟨l', hl', _⟩ :=
              Effect.Interface.link_set_ipv4_broadcasts_places_ok l2 b hl2Inv.neighbours_used_le
            exact ⟨l', hl'⟩)
        have hl3Inv : PlacesLinkInv l3 := by
          unfold interface.Used.answer_broadcasts at hl3
          obtain ⟨⟨_, _⟩, _, hl3⟩ := Library.bind_ok_inv hl3
          simp only [Std.uncurry_apply_pair] at hl3
          obtain ⟨_, _, hl3⟩ := Library.bind_ok_inv hl3
          obtain ⟨l', hb, hl3⟩ := Library.bind_ok_inv hl3
          have hrec := Library.ok_inj hl3
          have hlEq : l3 = l' := (congrArg interface.Used.link hrec).symm
          rw [hlEq]
          exact Effect.Interface.places_set_ipv4_broadcasts_inv hl2Inv hb
        exact ⟨true, { self with link := l3, own }, by simp only [hrep, hl3, Std.bind_ok],
          hl3Inv, (fun h => by cases h), rfl, rfl⟩

/-- `Used::set_ip_addrs` preserves `PlacesLinkInv`. -/
theorem places_used_set_ip_addrs_inv {D : Type} {self after : interface.Used D} {now : U64}
    {cidrs : Slice IpCidr} {ok_ : Bool} (hinv : PlacesLinkInv self.link)
    (hrun : interface.Used.set_ip_addrs self now cidrs = ok (ok_, after)) :
    PlacesLinkInv after.link := by
  obtain ⟨_, _, hok, hinv', _⟩ := places_used_set_ip_addrs_ok_inv self now cidrs hinv
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hrun.symm.trans hok)
  exact hinv'

/-- `Port::new` is total whenever `driver.capabilities device` succeeds. -/
theorem places_port_new_ok {D : Type} (driver : fictionet_stack.device.Device D)
    (device : D) (caps : fictionet_stack.device.DeviceCapabilities)
    (hw : fictionet_net.address.HardwareAddress) (secrets : interface.LinkSecrets) (ip_addrs : Slice IpCidr)
    (hcap : driver.capabilities device = ok caps) :
    ∃ res, interface.Port.new driver device hw secrets ip_addrs = ok res := by
  let srcs : Sources := { nd := ⟨secrets.neighbor_times⟩, dad := ⟨secrets.duplicate_address_nonces⟩ }
  have hsrcs : interface.LinkSecrets.into_sources secrets = ok srcs :=
    Effect.Interface.link_secrets_into_sources_eq secrets
  have hst : ∀ a : Std.Array U8 6#usize, ∃ b, station_allowed .Ethernet a = ok b := fun a => by
    unfold station_allowed
    have h0 : Array.index_usize a 0#usize = ok a.val[0] := by simp [Array.index_usize, a.property]
    have h1 : Array.index_usize a 1#usize = ok a.val[1] := by simp [Array.index_usize, a.property]
    have h2 : Array.index_usize a 2#usize = ok a.val[2] := by simp [Array.index_usize, a.property]
    have h3 : Array.index_usize a 3#usize = ok a.val[3] := by simp [Array.index_usize, a.property]
    have h4 : Array.index_usize a 4#usize = ok a.val[4] := by simp [Array.index_usize, a.property]
    have h5 : Array.index_usize a 5#usize = ok a.val[5] := by simp [Array.index_usize, a.property]
    simp only [h0, h1, h2, h3, h4, h5, Std.lift, Std.bind_ok]; exact ⟨_, rfl⟩
  unfold interface.Port.new
  simp only [hcap, Std.bind_ok]
  cases hmed : caps.medium with
  | Ethernet =>
    cases hw with
    | Ip => exact ⟨.Err .HardwareAddress, rfl⟩
    | Ethernet a =>
      obtain ⟨b, hb⟩ := hst a
      simp only [hb, Std.bind_ok]
      cases b with
      | false => exact ⟨.Err .HardwareAddress, by simp only [Bool.false_eq_true, ↓reduceIte]⟩
      | true =>
        obtain ⟨i, hi⟩ : ∃ i, fictionet_stack.device.DeviceCapabilities.ip_mtu caps = ok i := by
          unfold fictionet_stack.device.DeviceCapabilities.ip_mtu; rw [hmed]; exact ⟨_, rfl⟩
        obtain ⟨r, hr, _⟩ := Library.ok_of_spec
          (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
        simp only [↓reduceIte, hi, hr, Std.bind_ok]
        cases r with
        | Err _ => exact ⟨.Err .Device, rfl⟩
        | Ok mtu =>
          obtain ⟨arenas, harenas⟩ := Effect.Places.places_empty_ok
          obtain ⟨made, hmade, _⟩ :=
            Effect.Interface.link_new_places_ok arenas .Ethernet a srcs mtu
          simp only [Effect.Places.places_config_ok, harenas, hsrcs, hmade, Std.bind_ok]
          cases made with
          | none => exact ⟨.Err .Device, rfl⟩
          | some link1 =>
            have hlinv := (Effect.Interface.places_link_new_inv arenas .Ethernet a srcs _ hmade).1
            have hlim : fictionet_layer_ip.icmp.Limit.new = ok ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩ := rfl
            obtain ⟨ok_, used, hset, _⟩ := places_used_set_ip_addrs_ok_inv
              ⟨device, link1, i, fictionet_layer_ip.given.GivenAddrs.NONE,
                ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩, Counts.NONE, 0#usize, core.num.U64.MAX,
                false, false⟩ 0#u64 ip_addrs hlinv
            simp only [hlim, hset, Std.bind_ok, Std.uncurry_apply_pair]
            cases ok_ with
            | false => exact ⟨.Err .Address, by simp only [Bool.false_eq_true, ↓reduceIte]⟩
            | true => exact ⟨.Ok { used := some used }, by simp only [↓reduceIte]⟩
  | Ip =>
    cases hw with
    | Ethernet _ => exact ⟨.Err .HardwareAddress, rfl⟩
    | Ip =>
      have hb : station_allowed .Ip (Array.repeat 6#usize 0#u8) = ok true := rfl
      obtain ⟨i, hi⟩ : ∃ i, fictionet_stack.device.DeviceCapabilities.ip_mtu caps = ok i := by
        unfold fictionet_stack.device.DeviceCapabilities.ip_mtu; rw [hmed]; exact ⟨_, rfl⟩
      obtain ⟨r, hr, _⟩ := Library.ok_of_spec
        (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
      simp only [hb, ↓reduceIte, hi, hr, Std.bind_ok]
      cases r with
      | Err _ => exact ⟨.Err .Device, rfl⟩
      | Ok mtu =>
        obtain ⟨arenas, harenas⟩ := Effect.Places.places_empty_ok
        obtain ⟨made, hmade, _⟩ :=
          Effect.Interface.link_new_places_ok arenas .Ip (Array.repeat 6#usize 0#u8) srcs mtu
        simp only [Effect.Places.places_config_ok, harenas, hsrcs, hmade, Std.bind_ok]
        cases made with
        | none => exact ⟨.Err .Device, rfl⟩
        | some link1 =>
          have hlinv := (Effect.Interface.places_link_new_inv arenas .Ip _ srcs _ hmade).1
          have hlim : fictionet_layer_ip.icmp.Limit.new = ok ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩ := rfl
          obtain ⟨ok_, used, hset, _⟩ := places_used_set_ip_addrs_ok_inv
            ⟨device, link1, i, fictionet_layer_ip.given.GivenAddrs.NONE,
              ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩, Counts.NONE, 0#usize, core.num.U64.MAX,
              false, false⟩ 0#u64 ip_addrs hlinv
          simp only [hlim, hset, Std.bind_ok, Std.uncurry_apply_pair]
          cases ok_ with
          | false => exact ⟨.Err .Address, by simp only [Bool.false_eq_true, ↓reduceIte]⟩
          | true => exact ⟨.Ok { used := some used }, by simp only [↓reduceIte]⟩

/-- `Port::new` establishes `PlacesLinkInv` on every constructed port. -/
theorem places_port_new_inv {D : Type} (driver : fictionet_stack.device.Device D) (device : D)
    (hw : fictionet_net.address.HardwareAddress) (secrets : interface.LinkSecrets) (ip_addrs : Slice IpCidr)
    {port : interface.Port D}
    (h : interface.Port.new driver device hw secrets ip_addrs = ok (.Ok port)) :
    ∃ used, port.used = some used ∧ PlacesLinkInv used.link := by
  unfold interface.Port.new at h
  obtain ⟨caps, _, h⟩ := Library.bind_ok_inv h
  cases hmed : caps.medium with
  | Ethernet =>
    rw [hmed] at h; dsimp only at h; cases hw with
    | Ip => cases Library.ok_inj h
    | Ethernet a =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; split at h
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨r, _, h⟩ := Library.bind_ok_inv h
        cases r with
        | Err _ => cases Library.ok_inj h
        | Ok mtu =>
          obtain ⟨_, hcfg, h⟩ := Library.bind_ok_inv h; rw [Effect.Places.places_config_ok] at hcfg; obtain rfl := Library.ok_inj hcfg
          obtain ⟨arenas, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨srcs, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨made, hmade, h⟩ := Library.bind_ok_inv h
          cases made with
          | none => cases Library.ok_inj h
          | some link1 =>
            have hlinv := (Effect.Interface.places_link_new_inv arenas .Ethernet a srcs mtu hmade).1
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨⟨_, used⟩, hset, h⟩ := Library.bind_ok_inv h
            simp only [Std.uncurry_apply_pair] at h; split at h
            · cases Library.ok_inj h; exact ⟨used, rfl, places_used_set_ip_addrs_inv hlinv hset⟩
            · cases Library.ok_inj h
      · cases Library.ok_inj h
  | Ip =>
    rw [hmed] at h; dsimp only at h; cases hw with
    | Ethernet _ => cases Library.ok_inj h
    | Ip =>
      dsimp only at h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; split at h
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨r, _, h⟩ := Library.bind_ok_inv h
        cases r with
        | Err _ => cases Library.ok_inj h
        | Ok mtu =>
          obtain ⟨_, hcfg, h⟩ := Library.bind_ok_inv h; rw [Effect.Places.places_config_ok] at hcfg; obtain rfl := Library.ok_inj hcfg
          obtain ⟨arenas, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨srcs, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨made, hmade, h⟩ := Library.bind_ok_inv h
          cases made with
          | none => cases Library.ok_inj h
          | some link1 =>
            have hlinv := (Effect.Interface.places_link_new_inv arenas .Ip (Array.repeat 6#usize 0#u8) srcs mtu hmade).1
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨⟨_, used⟩, hset, h⟩ := Library.bind_ok_inv h
            simp only [Std.uncurry_apply_pair] at h; split at h
            · cases Library.ok_inj h; exact ⟨used, rfl, places_used_set_ip_addrs_inv hlinv hset⟩
            · cases Library.ok_inj h
      · cases Library.ok_inj h

/-! ## 2. Counted work bounds for `Used::set_ip_addrs`, `Port::new`, and `SimplePlacesContract` -/

private theorem places_used_withdraw_work {D : Type} (self : interface.Used D) (now : U64)
    (address : fictionet_core.addresses.Address) (hinv : PlacesLinkInv self.link) :
    Bounded (Counted.interface.Used.withdraw self now address) (1 + placesCallAddressCost) := by
  unfold Counted.interface.Used.withdraw
  apply Bounded.bind_tick
  cases address with
  | V4 _ =>
    simp only [Counted.c_bind_assoc, Counted.c_pure_bind_value]
    apply Bounded.bind_lift; intro _ _
    exact (Bounded.bind (places_call_address_work_cur self.link now _ hinv.owed_len_le
      (Or.inl ⟨_, rfl⟩)) fun _ => Bounded.pure _).mono (by omega)
  | V6 _ =>
    simp only [Counted.c_bind_assoc, Counted.c_pure_bind_value]
    apply Bounded.bind_lift; intro _ _
    exact (Bounded.bind (places_call_address_work_cur self.link now _ hinv.owed_len_le
      (Or.inr ⟨_, rfl⟩)) fun _ => Bounded.pure _).mono (by omega)

private theorem places_used_install_work {D : Type} (self : interface.Used D) (now : U64)
    (address : fictionet_core.addresses.Address) (anycast : Bool)
    (hinv : PlacesLinkInv self.link) :
    Bounded (Counted.interface.Used.install self now address anycast) (1 + placesCallAddressCost) := by
  unfold Counted.interface.Used.install
  apply Bounded.bind_tick
  cases address with
  | V4 _ =>
    simp only [Counted.c_bind_assoc, Counted.c_pure_bind_value]
    apply Bounded.bind_lift; intro _ _
    exact (Bounded.bind (places_call_address_work_cur self.link now _ hinv.owed_len_le
      (Or.inl ⟨_, rfl⟩)) fun _ => Bounded.pure _).mono (by omega)
  | V6 _ =>
    simp only [Counted.c_bind_assoc, Counted.c_pure_bind_value]
    apply Bounded.bind_lift; intro _ _
    exact (Bounded.bind (places_call_address_work_cur self.link now _ hinv.owed_len_le
      (Or.inr ⟨_, rfl⟩)) fun _ => Bounded.pure _).mono (by omega)

private theorem places_used_replace_loop0_work {D : Type} (self : interface.Used D) (now : U64)
    (old new : Slice fictionet_core.addresses.Cidr) (at_ : Usize)
    (hold : old.length ≤ 8) (hnew : new.length ≤ 8) (hinv : PlacesLinkInv self.link) :
    Bounded (Counted.interface.Used.replace_loop0 self now old new at_)
      (((Slice.len old).val - at_.val) * Work.Interface.replaceLoop0StepCost placesCallAddressCost) := by
  generalize hk : (Slice.len old).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.replace_loop0]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len old) (by scalar_tac)
      have hrem : (Slice.len old).val - at_.val = 1 + ((Slice.len old).val - nxt.val) := by scalar_tac
      rw [hrem, Nat.add_mul, Nat.one_mul]
      refine Bounded.bind_tick_sub ?_ (by unfold Work.Interface.replaceLoop0StepCost; omega)
      apply Bounded.bind_lift; intro gc _
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.address.bounded gc)
        (fun addr _ _ => ?_) (by unfold Work.Interface.replaceLoop0StepCost; omega)
      refine Bounded.bind_sub ((Work.Interface.listed_work new addr).mono
        (K' := 1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost))
        (by have := Nat.mul_le_mul_right (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost) hnew; omega))
        (fun b _ _ => ?_) (by unfold Work.Interface.replaceLoop0StepCost; omega)
      have hstep1 : Bounded (if b then C.pure self else Counted.interface.Used.withdraw self now addr)
          (1 + placesCallAddressCost) := by
        cases b with
        | true => exact Bounded.pure_le _ _
        | false => exact places_used_withdraw_work self now addr hinv
      refine Bounded.bind_sub hstep1 (fun u1 c1 hr1 => ?_)
        (by unfold Work.Interface.replaceLoop0StepCost; omega)
      have hu1inv : PlacesLinkInv u1.link := by
        cases b with
        | true =>
          have heq := (Counted.run_pure_value_ok hr1).1; subst u1; exact hinv
        | false =>
          have hnat := (Counted.interface.Used.withdraw.erase self now addr u1).mpr ⟨c1, hr1⟩
          obtain ⟨l1, hl1, hl1Inv⟩ := places_used_withdraw_ok_inv self now addr hinv
          obtain rfl := Library.ok_inj (hnat.symm.trans hl1); exact hl1Inv
      refine Bounded.bind_sub (Counted.kinds.anycast_of.bounded gc)
        (fun o _ _ => ?_) (by unfold Work.Interface.replaceLoop0StepCost; omega)
      have hstep2 : Bounded (match o with
          | none => C.pure u1
          | some anycast => C.bind (Counted.interface.listed old anycast) fun b1 =>
              if b1 then C.pure u1
              else C.bind (Counted.interface.lists_anycast new anycast) fun b2 =>
                if b2 then C.pure u1 else Counted.interface.Used.withdraw u1 now anycast)
          ((1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost)) +
            (1 + 8 * (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost)) +
            (1 + placesCallAddressCost)) := by
        cases o with
        | none => exact Bounded.pure_le _ _
        | some anycast =>
          refine Bounded.bind_sub ((Work.Interface.listed_work old anycast).mono
            (K' := 1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost))
            (by have := Nat.mul_le_mul_right (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost) hold; omega))
            (fun b1 _ _ => ?_) (by omega)
          cases b1 with
          | true => exact Bounded.pure_le _ _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Bounded.bind_sub ((Work.Interface.lists_anycast_work new anycast).mono
              (K' := 1 + 8 * (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost))
              (by have := Nat.mul_le_mul_right (1 + Counted.kinds.anycast_of.cost +
                Counted.kinds.same.cost) hnew; omega)) (fun b2 _ _ => ?_) (by omega)
            cases b2 with
            | true => exact Bounded.pure_le _ _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact (places_used_withdraw_work u1 now anycast hu1inv).mono (by omega)
      refine Bounded.bind_sub hstep2 (fun u2 c2 hr2 => ?_)
        (by unfold Work.Interface.replaceLoop0StepCost; omega)
      have hu2inv : PlacesLinkInv u2.link := by
        cases o with
        | none =>
          have heq := (Counted.run_pure_value_ok hr2).1; subst u2; exact hu1inv
        | some anycast =>
          obtain ⟨b1, _, _, _, hr2, _⟩ := Counted.run_bind_inv_explicit hr2
          cases b1 with
          | true =>
            have heq := (Counted.run_pure_value_ok hr2).1; subst u2; exact hu1inv
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hr2
            obtain ⟨b2, _, _, _, hr2, _⟩ := Counted.run_bind_inv_explicit hr2
            cases b2 with
            | true =>
              have heq := (Counted.run_pure_value_ok hr2).1; subst u2; exact hu1inv
            | false =>
              have hnat := (Counted.interface.Used.withdraw.erase u1 now anycast u2).mpr ⟨_, hr2⟩
              obtain ⟨l2, hl2, hl2Inv⟩ := places_used_withdraw_ok_inv u1 now anycast hu1inv
              obtain rfl := Library.ok_inj (hnat.symm.trans hl2); exact hl2Inv
      refine Bounded.lift_known hnxt ?_
      exact (ih _ (by scalar_tac) u2 nxt hu2inv rfl).mono
        (by unfold Work.Interface.replaceLoop0StepCost; omega)
    · exact Bounded.pure_le _ _

private theorem places_used_replace_loop1_work {D : Type} (self : interface.Used D) (now : U64)
    (old new : Slice fictionet_core.addresses.Cidr) (at_ : Usize)
    (hold : old.length ≤ 8) (hnew : new.length ≤ 8) (hinv : PlacesLinkInv self.link) :
    Bounded (Counted.interface.Used.replace_loop1 self now old new at_)
      (((Slice.len new).val - at_.val) * Work.Interface.replaceLoop1StepCost placesCallAddressCost) := by
  generalize hk : (Slice.len new).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.replace_loop1]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len new) (by scalar_tac)
      have hrem : (Slice.len new).val - at_.val = 1 + ((Slice.len new).val - nxt.val) := by scalar_tac
      rw [hrem, Nat.add_mul, Nat.one_mul]
      refine Bounded.bind_tick_sub ?_ (by unfold Work.Interface.replaceLoop1StepCost; omega)
      apply Bounded.bind_lift; intro gc _
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.address.bounded gc)
        (fun addr _ _ => ?_) (by unfold Work.Interface.replaceLoop1StepCost; omega)
      refine Bounded.bind_sub ((Work.Interface.listed_work old addr).mono
        (K' := 1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost))
        (by have := Nat.mul_le_mul_right (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost) hold; omega))
        (fun b _ _ => ?_) (by unfold Work.Interface.replaceLoop1StepCost; omega)
      apply Bounded.bind_lift; intro pref hpref
      have hplen : pref.length ≤ 8 := by
        simp only [core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice.index] at hpref
        split at hpref
        · obtain rfl := Result.ok_injective hpref
          simp only [Slice.length, Slice.from_val, List.slice_length]; omega
        · simp at hpref
      refine Bounded.bind_sub ((Work.Interface.listed_work pref addr).mono
        (K' := 1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost))
        (by have := Nat.mul_le_mul_right (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost) hplen; omega))
        (fun b1 _ _ => ?_) (by unfold Work.Interface.replaceLoop1StepCost; omega)
      have hstep1 : Bounded (if (¬ b) && (¬ b1)
          then Counted.interface.Used.install self now addr false else C.pure self)
          (1 + placesCallAddressCost) := by
        split
        · exact places_used_install_work self now addr false hinv
        · exact Bounded.pure_le _ _
      refine Bounded.bind_sub hstep1 (fun u1 c1 hr1 => ?_)
        (by unfold Work.Interface.replaceLoop1StepCost; omega)
      have hu1inv : PlacesLinkInv u1.link := by
        split at hr1
        · have hnat := (Counted.interface.Used.install.erase self now addr false u1).mpr ⟨c1, hr1⟩
          obtain ⟨l1, hl1, hl1Inv⟩ := places_used_install_ok_inv self now addr false hinv
          obtain rfl := Library.ok_inj (hnat.symm.trans hl1); exact hl1Inv
        · have heq := (Counted.run_pure_value_ok hr1).1; subst u1; exact hinv
      refine Bounded.bind_sub (Counted.kinds.anycast_of.bounded gc)
        (fun o _ _ => ?_) (by unfold Work.Interface.replaceLoop1StepCost; omega)
      have hstep2 : Bounded (match o with
          | none => C.pure u1
          | some anycast => C.bind (Counted.interface.listed new anycast) fun b2 =>
              if b2 then C.pure u1 else Counted.interface.Used.install u1 now anycast true)
          ((1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost)) +
            (1 + placesCallAddressCost)) := by
        cases o with
        | none => exact Bounded.pure_le _ _
        | some anycast =>
          refine Bounded.bind_sub ((Work.Interface.listed_work new anycast).mono
            (K' := 1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost))
            (by have := Nat.mul_le_mul_right (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost) hnew; omega))
            (fun b2 _ _ => ?_) (by omega)
          cases b2 with
          | true => exact Bounded.pure_le _ _
          | false => exact (places_used_install_work u1 now anycast true hu1inv).mono (by omega)
      refine Bounded.bind_sub hstep2 (fun u2 c2 hr2 => ?_)
        (by unfold Work.Interface.replaceLoop1StepCost; omega)
      have hu2inv : PlacesLinkInv u2.link := by
        cases o with
        | none =>
          have heq := (Counted.run_pure_value_ok hr2).1; subst u2; exact hu1inv
        | some anycast =>
          obtain ⟨b2, _, _, _, hr2, _⟩ := Counted.run_bind_inv_explicit hr2
          cases b2 with
          | true =>
            have heq := (Counted.run_pure_value_ok hr2).1; subst u2; exact hu1inv
          | false =>
            have hnat := (Counted.interface.Used.install.erase u1 now anycast true u2).mpr ⟨_, hr2⟩
            obtain ⟨l2, hl2, hl2Inv⟩ := places_used_install_ok_inv u1 now anycast true hu1inv
            obtain rfl := Library.ok_inj (hnat.symm.trans hl2); exact hl2Inv
      refine Bounded.lift_known hnxt ?_
      exact (ih _ (by scalar_tac) u2 nxt hu2inv rfl).mono
        (by unfold Work.Interface.replaceLoop1StepCost; omega)
    · exact Bounded.pure_le _ _

noncomputable def placesSetIpAddrsCost : Nat :=
  Work.Interface.usedSetIpAddrsCost (2 + 4 * (2 + 4 * 2) + 4) placesCallAddressCost
    placesSetBroadcastsCost

/-- Constant step bound for `Used::set_ip_addrs` on `RouterLink`. -/
theorem places_used_set_ip_addrs_work {D : Type} (self : interface.Used D) (now : U64)
    (cidrs : Slice IpCidr) (hinv : PlacesLinkInv self.link) :
    Bounded (Counted.interface.Used.set_ip_addrs self now cidrs) placesSetIpAddrsCost := by
  unfold Counted.interface.Used.set_ip_addrs placesSetIpAddrsCost Work.Interface.usedSetIpAddrsCost
  apply Bounded.bind_tick
  refine Bounded.bind_sub (Work.Interface.given_addrs_of_work cidrs) (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some own =>
    refine Bounded.bind_sub (Work.Interface.given_addrs_split_work own)
      (fun sp _ _ => ?_) (by omega)
    rcases sp with ⟨v4, n4, v6, n6⟩
    refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem self.link)
      (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · rename_i hok
      have hn4 : n4.val ≤ 4 := by
        simp only [memory.Config.DEFAULT, ADDRESSES] at hok; scalar_tac
      have hn6 : n6.val ≤ 4 := by
        simp only [memory.Config.DEFAULT, nd.ADDRESSES6] at hok; scalar_tac
      apply Bounded.bind_lift; intro s2 hs2
      have hs2len : s2.length ≤ 4 := by
        simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs2
        split at hs2
        · obtain rfl := Result.ok_injective hs2
          simp only [Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice,
            v4.property]; omega
        · simp at hs2
      apply Bounded.bind_lift; intro s3 hs3
      have hs3len : s3.length ≤ 4 := by
        simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs3
        split at hs3
        · obtain rfl := Result.ok_injective hs3
          simp only [Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice,
            v6.property]; omega
        · simp at hs3
      refine Bounded.bind_sub (Work.Kinds.may_hold_work_le s2 s3 hs2len hs3len)
        (fun _ _ _ => ?_) (by omega)
      bound_ite
      · have hrepW : Bounded (Counted.interface.Used.replace self now own)
            (Work.Interface.usedReplaceCost placesCallAddressCost) := by
          unfold Counted.interface.Used.replace Work.Interface.usedReplaceCost
          apply Bounded.bind_tick
          refine Bounded.bind_sub
            (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded self.own)
            (fun old c1 r1 => ?_) (by omega)
          have hold := Work.Interface.given_addrs_as_slice_len_le self.own old c1 r1
          refine Bounded.bind_sub
            (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded own)
            (fun new c2 r2 => ?_) (by omega)
          have hnew := Work.Interface.given_addrs_as_slice_len_le own new c2 r2
          refine Bounded.bind_sub
            ((places_used_replace_loop0_work self now old new 0#usize hold hnew hinv).mono (by
              have hzero : (0#usize : Usize).val = 0 := rfl
              simp only [hzero, Nat.sub_zero]
              have h1 : (Slice.len old).val ≤ 8 := by rw [Slice.len_val]; exact hold
              have := Nat.mul_le_mul_right
                (Work.Interface.replaceLoop0StepCost placesCallAddressCost) h1; omega))
            (fun self1 cr0 hr0 => ?_) (by omega)
          have hinv1 : PlacesLinkInv self1.link := by
            have hnat := (Counted.interface.Used.replace_loop0.erase self now old new 0#usize
              self1).mpr ⟨cr0, hr0⟩
            obtain ⟨l1, hl1, hl1Inv⟩ :=
              places_used_replace_loop0_ok_inv self now old new 0#usize hinv
            obtain rfl := Library.ok_inj (hnat.symm.trans hl1); exact hl1Inv
          exact (Bounded.bind
            ((places_used_replace_loop1_work self1 now old new 0#usize hold hnew hinv1).mono (by
              have hzero : (0#usize : Usize).val = 0 := rfl
              simp only [hzero, Nat.sub_zero]
              have h2 : (Slice.len new).val ≤ 8 := by rw [Slice.len_val]; exact hnew
              have := Nat.mul_le_mul_right
                (Work.Interface.replaceLoop1StepCost placesCallAddressCost) h2; omega))
            fun _ => Bounded.pure _).mono (by omega)
        refine Bounded.bind_sub hrepW (fun self1 cr hr => ?_) (by omega)
        have hinv1 : PlacesLinkInv self1.link := by
          have hnat := (Counted.interface.Used.replace.erase self now own self1).mpr ⟨cr, hr⟩
          obtain ⟨old, hold, _⟩ := IpGiven.given_addrs_as_slice self.own
          obtain ⟨new, hnew, _⟩ := IpGiven.given_addrs_as_slice own
          obtain ⟨l1, hl1, hl1Inv⟩ :=
            places_used_replace_loop0_ok_inv self now old new 0#usize hinv
          obtain ⟨l2, hl2, hl2Inv⟩ :=
            places_used_replace_loop1_ok_inv { self with link := l1 } now old new 0#usize hl1Inv
          have hrepOk : interface.Used.replace self now own = ok { self with link := l2, own } := by
            unfold interface.Used.replace; simp only [hold, hnew, hl1, hl2, Std.bind_ok]
          obtain rfl := Library.ok_inj (hnat.symm.trans hrepOk); exact hl2Inv
        exact (Bounded.bind (Work.Interface.used_answer_broadcasts_work self1 s2
          (fun b hb => places_set_ipv4_broadcasts_work self1.link b hb hinv1.neighbours_used_le))
          fun _ => Bounded.pure _).mono (by
            have := Nat.mul_le_mul_right (1 + fictionet_layer_ip.Counted.mask4.cost) hs2len
            omega)
      · exact Bounded.pure_le _ _

noncomputable def placesPortNewCost : Nat :=
  Work.Interface.portNewCost placesLinkNewCost placesSetIpAddrsCost

/-- Constant step bound for `Port::new` on `RouterLink`. -/
theorem places_port_new_work {D : Type} (driver : fictionet_stack.device.Device D)
    (device : D) (hw : fictionet_net.address.HardwareAddress) (secrets : interface.LinkSecrets)
    (ip_addrs : Slice IpCidr) :
    Bounded (Counted.interface.Port.new driver device hw secrets ip_addrs) placesPortNewCost := by
  unfold Counted.interface.Port.new placesPortNewCost Work.Interface.portNewCost
  apply Bounded.bind_tick
  apply Bounded.bind_storage; intro caps _
  cases caps.medium <;> cases hw
  all_goals
    try exact Bounded.pure_le _ _
  all_goals
    refine Bounded.bind_sub (fictionet_layer_link.Counted.station_allowed.bounded _ _)
      (fun _ _ _ => ?_) (by omega)
    bound_ite
    · refine Bounded.bind_sub (fictionet_stack.Counted.device.DeviceCapabilities.ip_mtu.bounded caps)
        (fun _ _ _ => ?_) (by omega)
      apply Bounded.bind_lift; intro r _
      cases r with
      | Err _ => exact Bounded.pure_le _ _
      | Ok mtu =>
        refine Bounded.bind_sub Counted.places.CONFIG.bounded (fun cfg ccfg hcfg => ?_) (by omega)
        have hcfgNat := (Counted.places.CONFIG.erase cfg).mpr ⟨ccfg, hcfg⟩
        rw [Effect.Places.places_config_ok] at hcfgNat
        obtain rfl := Library.ok_inj hcfgNat
        refine Bounded.bind_sub fictionet_layer_link.Counted.memory.ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.router.bounded (fun arenas _ _ => ?_) (by omega)
        refine Bounded.bind_sub (Counted.interface.LinkSecrets.into_sources.bounded secrets)
          (fun srcs _ _ => ?_) (by omega)
        refine Bounded.bind_sub (places_link_new_work Effect.Places.routerConfig arenas _ _ srcs mtu)
          (fun made cm hm => ?_) (by omega)
        cases made with
        | none => exact Bounded.pure_le _ _
        | some link1 =>
          have hmadeNat := (fictionet_layer_link.Counted.Link.new.erase Effect.Places.placesMem
            Effect.Places.routerConfig arenas _ _ srcs mtu (some link1)).mpr ⟨cm, hm⟩
          have hlinv := (Effect.Interface.places_link_new_inv arenas _ _ srcs mtu hmadeNat).1
          refine Bounded.bind_sub fictionet_layer_ip.Counted.icmp.Limit.new.bounded
            (fun _ _ _ => ?_) (by omega)
          exact (Bounded.bind (K₂ := 0) (places_used_set_ip_addrs_work _ 0#u64 ip_addrs hlinv)
            (fun p => by
              rcases p with ⟨b1, _⟩
              cases b1 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure _
              | true => simp only [↓reduceIte]; exact Bounded.pure _)).mono (by omega)
    · exact Bounded.pure_le _ _

private theorem placesSetIpAddrsCost_tight : placesSetIpAddrsCost ≤ 126848 := by
  have hcall : max placesAddr4Cost placesReq6Cost = placesReq6Cost ∨
      max placesAddr4Cost placesReq6Cost = placesAddr4Cost := by omega
  unfold placesSetIpAddrsCost Work.Interface.usedSetIpAddrsCost
    Work.Interface.givenAddrsOfCost Work.Interface.givenAddrsSplitCost
    Work.Interface.usedReplaceCost Work.Interface.replaceLoop0StepCost
    Work.Interface.replaceLoop1StepCost placesCallAddressCost
  rcases hcall with hm | hm <;> (rw [hm]; clear hm)
  · unfold placesReq6Cost placesDropNaCost placesDueCostCur placesSetBroadcastsCost
      fictionet_layer_link.Counted.Link.rearmWork
    cost_norm; omega
  · unfold placesAddr4Cost fictionet_layer_link.Counted.Link.withdraw4Work placesSetBroadcastsCost
      fictionet_layer_link.Counted.Link.rearmWork
    cost_norm; omega

theorem placesSetIpAddrsCost_le : placesSetIpAddrsCost + 128 ≤ 131072 := by
  have := placesSetIpAddrsCost_tight
  omega

theorem placesPortNewCost_le : placesPortNewCost + 128 ≤ 131072 := by
  have hnew : placesLinkNewCost + 1 + 1 + fictionet_layer_link.Counted.station_allowed.cost +
      fictionet_stack.Counted.device.DeviceCapabilities.ip_mtu.cost +
      Counted.places.CONFIG.cost + fictionet_layer_link.Counted.memory.ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.router.cost +
      Counted.interface.LinkSecrets.into_sources.cost +
      fictionet_layer_ip.Counted.icmp.Limit.new.cost ≤ 4096 := by
    unfold placesLinkNewCost placesNdNewCost
    cost_norm; omega
  have := placesSetIpAddrsCost_tight
  unfold placesPortNewCost Work.Interface.portNewCost
  omega

/-- Complete `SimplePlacesContract` on `RouterLink` arenas with concrete constant budgets
well below `131072 - 128`. -/
theorem simplePlacesContract {D : Type} (driver : fictionet_stack.device.Device D) :
    SimplePlacesContract driver placesPortNewCost placesSetIpAddrsCost where
  port_new_ok := fun device set addrs hcap _ =>
    places_port_new_ok (recording driver) (.new device) set.device set.hardware set.random addrs hcap
  set_ip_addrs_ok := fun u now cidrs hinv => by
    obtain ⟨b, u', hok, _⟩ := places_used_set_ip_addrs_ok_inv u now cidrs hinv
    exact ⟨b, u', hok⟩
  port_new_work := fun device set addrs _ _ =>
    places_port_new_work (recording driver) (.new device) set.hardware set.random addrs
  set_ip_addrs_work := fun u now cidrs hinv =>
    places_used_set_ip_addrs_work u now cidrs hinv

end RouterProofs.Top
