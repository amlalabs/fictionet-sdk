import RouterProofs.Contained.Link.PlacesState
import RouterProofs.Top.GluePlacesWrap
import RouterProofs.Top.GlueSettleApply
import LinkLayer.Effect.Destination
import LinkLayer.Effect.Ipv6Disabled
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Lemmas.StationSend.DestinationSlot
import CodecMeaning.Checksum.Folding
import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # Proofs for clock/deferral updates and IPv4 broadcast updates on `Places`

Proves two of the three discharged `PlacesLinkBehavioral` obligations
(the third, `places_header_wrap`, lives in `PlacesLinkHeader.lean`):
1. `places_dest_preserved_by_clock_deferral` and `places_clock_deferral_preserves`
   (clock and deferral updates preserve destination reachability and `PlacesLinkStateRel`).
2. `places_set_ipv4_broadcasts` (updating configured IPv4 broadcasts preserves
   `PlacesLinkStateRel` whenever every supplied address is a broadcast address
   of the port). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Destination reachability and slice helpers on router `Places` -/

private theorem ofWire_inj : Function.Injective Link.ofWire := fun _ _ h =>
  UScalar.eq_of_val_eq (congrArg UInt8.toNat h)

private theorem u8_and_127_eq_mod (b : U8) : b &&& 127#u8 = Wire.byte (b.val % 128) := by
  apply UScalar.eq_of_val_eq
  rw [Wire.byte_val, UScalar.val_and, show (127#u8 : U8).val = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem map_ofWire_eq_255 {a : Std.Array U8 4#usize}
    (h : a.val.map Link.ofWire = [255, 255, 255, 255]) :
    a.val = [255#u8, 255#u8, 255#u8, 255#u8] := by
  have h255 : [255, 255, 255, 255] = ([255#u8, 255#u8, 255#u8, 255#u8]).map Link.ofWire := rfl
  exact List.map_injective_iff.mpr ofWire_inj (h.trans h255)

private theorem limited_broadcast_reaches {R : Type} (v : View R) (p : Nat)
    {a : Std.Array U8 4#usize} (ha : a.val = [255#u8, 255#u8, 255#u8, 255#u8]) :
    v.Reaches p a.val BROADCAST.val :=
  Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl (by rw [ha]; exact ⟨rfl, Or.inl ⟨rfl, Or.inr (by decide)⟩, rfl⟩)),
    by rw [LinkEffect.broadcast_eq]; rfl⟩))

theorem places_slice_get_eq {α : Type} {N : Usize}
    (a : Std.Array α N) {i : Usize} {x : α} (hidx : Slice.index_usize a.to_slice i = ok x) :
    i.val < a.val.length ∧ a.val[i.val]? = some x := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hidx
  cases hg : a.to_slice.val[i.val]? with
  | none => rw [hg] at hidx; simp at hidx
  | some y =>
    rw [hg] at hidx; obtain rfl := Library.ok_inj hidx
    exact ⟨by simpa [Array.val_to_slice] using (List.getElem?_eq_some_iff.mp hg).1,
      by simpa [Array.val_to_slice] using hg⟩

theorem places_slice_index_mut_set {α : Type} {N : Usize}
    (a : Std.Array α N) {at_ : Usize} {row : α} {put : α → Slice α}
    (himut : Slice.index_mut_usize a.to_slice at_ = ok (row, put)) (x : α) :
    at_.val < a.val.length ∧ a.val[at_.val]? = some row ∧
      (LinkLayerState.arrayMutBack a (put x)).val = a.val.set at_.val x := by
  unfold Slice.index_mut_usize at himut
  obtain ⟨x0, hx0, hrest⟩ := Library.bind_ok_inv himut
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrest
  obtain ⟨hlt', hget⟩ := places_slice_get_eq a hx0
  have hputval : (a.to_slice.set at_ x).val = a.val.set at_.val x := by
    simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
  exact ⟨hlt', hget,
    by rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact a.property), hputval]⟩

theorem places_dest_link_local_eq (l : PLink) {a : Std.Array U8 4#usize}
    (ha : a.val = [169#u8, 254#u8, 255#u8, 255#u8]) :
    Link.destination Effect.Places.placesMem l (.V4 a) = ok (some BROADCAST) := by
  have haeq : a = Std.Array.make 4#usize [169#u8, 254#u8, 255#u8, 255#u8] := by
    apply (Std.Array.eq_iff _ _).mpr; exact ha
  exact (LinkEffect.destination_effect Effect.Places.placesMem l (.V4 a) (some BROADCAST)).mpr
    ⟨core.num.Usize.MAX, LinkEffect.destination_slot_link_local Effect.Places.placesMem l a
      (by rw [haeq, LinkEffect.link_local_broadcast_eq]; decide)⟩

theorem places_link_local_reaches {R : Type} (v : View R) (p : Nat)
    (l : PLink) (a : Std.Array U8 4#usize) (mac : Std.Array U8 6#usize)
    (ha : a.val = [169#u8, 254#u8, 255#u8, 255#u8])
    (hd : Link.destination Effect.Places.placesMem l (.V4 a) = ok (some mac)) :
    v.Reaches p a.val mac.val := by
  rw [places_dest_link_local_eq l ha] at hd; obtain rfl := Option.some.inj (Library.ok_inj hd)
  exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr ha), by rw [LinkEffect.broadcast_eq]; rfl⟩))

theorem places_dest_v6_eq_of_fields {l l' : PLink}
    (hmtu : l'.device_mtu = l.device_mtu) (hnd : l'.nd = l.nd) (a : Std.Array U8 16#usize) :
    Link.destination Effect.Places.placesMem l' (.V6 a) = Link.destination Effect.Places.placesMem l (.V6 a) := by
  unfold Link.destination Link.destination_slot Link.ipv6_disabled; rw [hmtu, hnd]

/-- Any IPv6 destination returned by `Link::destination` on a `Places` link
satisfies `View.Reaches` whenever `nd::Nd::resolved` does. -/
theorem places_dest_v6_reaches_of_resolved {R : Type} {p : Nat} {v : View R} {l : PLink}
    (hv6 : ∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
      nd.Nd.resolved Effect.Places.placesMem l.nd (core.num.U128.from_be_bytes a) = ok (some mac) →
      v.Reaches p a.val mac.val)
    (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize)
    (hd : Link.destination Effect.Places.placesMem l (.V6 a) = ok (some mac)) :
    v.Reaches p a.val mac.val := by
  by_cases hdis : l.device_mtu < nd.MIN_LINK_MTU
  · obtain ⟨_, hslot⟩ :=
      (LinkEffect.destination_effect Effect.Places.placesMem l (.V6 a) (some mac)).mp hd
    unfold Link.destination_slot at hslot; dsimp only at hslot
    rw [LinkEffect.ipv6_disabled_eq, decide_eq_true hdis, Std.bind_ok, ite_eq_left rfl] at hslot
    cases (Library.ok_pair_inj hslot).1
  · have hon : Link.ipv6_disabled Effect.Places.placesMem l = ok false := by
      rw [LinkEffect.ipv6_disabled_eq, decide_eq_false hdis]
    by_cases hmc : a.val[0]'(by rw [a.property]; decide) = 255#u8
    · have h1 := (LinkEffect.destination_effect Effect.Places.placesMem l (.V6 a) _).mpr
        ⟨core.num.Usize.MAX, LinkEffect.destination_slot_v6_group Effect.Places.placesMem l a hon hmc⟩
      rw [h1] at hd; obtain rfl := Option.some.inj (Library.ok_inj hd)
      refine Or.inr (Or.inl ⟨Or.inr ⟨a.property, ?_⟩, a.property, ?_⟩)
      · unfold byte
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [a.property]; decide),
          Option.getD_some, hmc]
        rfl
      · apply List.ext_getElem
        · simp [a.property]
        · intro i hi _
          have hi6 : i < 6 := by simpa using hi
          rcases i with _ | _ | _ | _ | _ | _ | i
          · rfl
          · rfl
          · simp [List.getElem_drop]
          · simp [List.getElem_drop]
          · simp [List.getElem_drop]
          · simp [List.getElem_drop]
          · omega
    · obtain ⟨_, hslot⟩ :=
        (LinkEffect.destination_effect Effect.Places.placesMem l (.V6 a) (some mac)).mp hd
      unfold Link.destination_slot at hslot
      obtain ⟨b0, hb0, hb0v⟩ := LinkStationSend.ok_of_spec
        (Array.index_usize_spec a 0#usize (by simp [a.property]))
      have hb0ne : b0 ≠ 255#u8 := by rw [hb0v]; exact hmc
      simp only [hon, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hb0, hb0ne, lift] at hslot
      obtain ⟨om, hom, hslot⟩ := Library.bind_ok_inv hslot
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj hslot
      exact hv6 a mac hom

/-- Any IPv4 destination returned by `Link::destination` on a coherent `Places` link
satisfies `View.Reaches`. -/
theorem places_dest_v4_reaches_of_coherent {R : Type} {p : Nat} {v : View R} {l : PLink}
    (hinv : PlacesLinkInv l) (hcoh : PlacesCacheCoherent p v l)
    (a : Std.Array U8 4#usize) (mac : Std.Array U8 6#usize)
    (hdest : Link.destination Effect.Places.placesMem l (.V4 a) = ok (some mac)) :
    v.Reaches p a.val mac.val := by
  obtain ⟨_, hslotted⟩ := (LinkEffect.destination_effect Effect.Places.placesMem l (.V4 a) (some mac)).mp hdest
  obtain ⟨res, hres, _, hpost⟩ := LinkStationSend.ok_of_spec (LinkStationSend.destination_slot_v4_spec
    Effect.Places.placesMem l l.neighbours.to_slice (LinkLayerState.array_as_ref_eq l.neighbours)
    l.ipv4_broadcasts.to_slice (LinkLayerState.array_as_ref_eq l.ipv4_broadcasts)
    (by simp [Slice.length, Array.val_to_slice, l.neighbours.property]; exact hinv.neighbours_used_le)
    (fun hnz => by simpa [Array.val_to_slice] using hcoh.hint_coherent hnz) a)
  obtain rfl := Library.ok_inj (hslotted.symm.trans hres)
  rcases hpost mac rfl with ⟨hbcast, rfl⟩ | ⟨hmc, hmac⟩ | ⟨n, hn, hna, hresn, hlt, rfl⟩
  · rcases hbcast with h255 | ⟨a', ha', hcases⟩
    · exact limited_broadcast_reaches v p (map_ofWire_eq_255 h255)
    · obtain rfl : a = a' := (Std.Array.eq_iff a a').mpr (List.map_injective_iff.mpr ofWire_inj ha')
      rcases hcases with hmax | ⟨hlow, hmem⟩ | hlinkloc
      · exact limited_broadcast_reaches v p (by rw [AddressOctets.u32_from_be_bytes_inj a
          (Std.Array.make 4#usize [255#u8, 255#u8, 255#u8, 255#u8]) (by rw [hmax]; decide)]; rfl)
      · have hbc := hcoh.broadcasts_valid (core.num.U32.from_be_bytes a) (by simpa [Array.val_to_slice] using hmem) hlow
        rw [AddressOctets.u32_to_from] at hbc
        exact Or.inr (Or.inr (Or.inl ⟨Or.inl hbc, by rw [LinkEffect.broadcast_eq]; rfl⟩))
      · exact places_link_local_reaches v p l a BROADCAST (by rw [AddressOctets.u32_from_be_bytes_inj a
          (Std.Array.make 4#usize [169#u8, 254#u8, 255#u8, 255#u8])
          (by rw [hlinkloc, LinkEffect.link_local_broadcast_eq]; decide)]; rfl) hdest
  · refine Or.inl ⟨Or.inl ⟨a.property, Or.inl (by unfold byte; exact hmc)⟩, a.property, by unfold byte; exact hmc, ?_⟩
    match hval : a.val, a.property with
    | [x0, x1, x2, x3], _ => rw [hval] at hmac; simpa [byte, u8_and_127_eq_mod] using hmac
  · have hr := hcoh.neighbours_reaches n (by simpa [Array.val_to_slice] using hn) hresn hlt
    rw [hna, AddressOctets.u32_to_from] at hr; exact broadcastFreeReaches_to_reaches rfl hr

theorem places_not_pending_of_dest_some {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet)
    {hop : fictionet_core.addresses.Address} {mac : Std.Array U8 6#usize}
    (hd : Link.destination Effect.Places.placesMem l hop = ok (some mac)) :
    (∀ n ∈ l.neighbours.val, (n.kept = .Wanted ∨ n.kept = .Unresolved) →
      (core.num.U32.to_be_bytes n.address).val ≠ octetsOf hop) ∧
    (∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Incomplete →
      (core.num.U128.to_be_bytes n.address).val ≠ octetsOf hop) := by
  have hcoh := h.coh heth
  have hlk := h.lookup_inv heth
  cases hop with
  | V4 a =>
    refine ⟨fun n hn hp heq => ?_, fun n _ _ _ _ heq => ?_⟩
    · have haeq : core.num.U32.to_be_bytes n.address = a := (Std.Array.eq_iff _ _).mpr heq
      have hna : n.address = core.num.U32.from_be_bytes a := by rw [← haeq, AddressOctets.u32_from_to]
      obtain ⟨_, _, _, hbh, hmc_n, _⟩ := hlk.v4_lookups n hn hp
      obtain ⟨_, hslotted⟩ := (LinkEffect.destination_effect Effect.Places.placesMem l (.V4 a) (some mac)).mp hd
      obtain ⟨res, hres, _, hpost⟩ := LinkStationSend.ok_of_spec (LinkStationSend.destination_slot_v4_spec
        Effect.Places.placesMem l l.neighbours.to_slice (LinkLayerState.array_as_ref_eq l.neighbours)
        l.ipv4_broadcasts.to_slice (LinkLayerState.array_as_ref_eq l.ipv4_broadcasts)
        (by simp [Slice.length, Array.val_to_slice, l.neighbours.property]; exact h.inv.neighbours_used_le)
        (fun hnz => by simpa [Array.val_to_slice] using hcoh.hint_coherent hnz) a)
      obtain rfl := Library.ok_inj (hslotted.symm.trans hres)
      obtain ⟨b, hb, hbp⟩ := LinkStationSend.ok_of_spec (LinkStationSend.broadcast_hop4_spec
        Effect.Places.placesMem l l.ipv4_broadcasts.to_slice (LinkLayerState.array_as_ref_eq l.ipv4_broadcasts) n.address)
      have hbf : b = false := Library.ok_inj (hb.symm.trans hbh)
      rcases hpost mac rfl with ⟨hbcast, _⟩ | ⟨hmc, _⟩ | ⟨m, hm, hma, hresm, _, _⟩
      · have htrue : b = true := hbp.mpr <| by
          rcases hbcast with h255 | ⟨a', ha', hcases⟩
          · left; have h255' := map_ofWire_eq_255 h255
            have ha' : a = Std.Array.make 4#usize [255#u8, 255#u8, 255#u8, 255#u8] := (Std.Array.eq_iff _ _).mpr h255'
            rw [hna, ha']; decide
          · obtain rfl : a = a' := (Std.Array.eq_iff a a').mpr (List.map_injective_iff.mpr ofWire_inj ha')
            rw [hna]; exact hcases
        rw [hbf] at htrue; cases htrue
      · rw [haeq] at hmc_n; exact hmc_n hmc
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (by simpa [Array.val_to_slice] using hm : m ∈ l.neighbours.val)
        have hi8 : i < 8 := by rw [l.neighbours.property] at hi; exact hi
        have hj8 : j < 8 := by rw [l.neighbours.property] at hj; exact hj
        by_cases hij : i = j
        · subst hij; rw [hresm] at hp; rcases hp with h1 | h1 <;> cases h1
        · exact hlk.v4_nb_nodup i j hi8 hj8 hij _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
            (by rcases hp with h1 | h1 <;> simp [h1]) (by simp [hresm]) (hna.trans hma.symm)
    · have h16 : (core.num.U128.to_be_bytes n.address).val.length = 16 := (core.num.U128.to_be_bytes n.address).property
      rw [heq] at h16; simp [octetsOf, a.property] at h16
  | V6 a =>
    refine ⟨fun n _ _ heq => ?_, fun n hn ha0 hf hinc heq => ?_⟩
    · have h4 : (core.num.U32.to_be_bytes n.address).val.length = 4 := (core.num.U32.to_be_bytes n.address).property
      rw [heq] at h4; simp [octetsOf, a.property] at h4
    · have haeq : core.num.U128.to_be_bytes n.address = a := (Std.Array.eq_iff _ _).mpr heq
      have hna : n.address = core.num.U128.from_be_bytes a := by rw [← haeq, AddressOctets.u128_from_to]
      obtain ⟨_, _, _, hmc_n, _⟩ := hlk.v6_lookups n hn ha0 hf hinc
      obtain ⟨_, hslotted⟩ := (LinkEffect.destination_effect Effect.Places.placesMem l (.V6 a) (some mac)).mp hd
      unfold Link.destination_slot at hslotted
      obtain ⟨dis, hdis, hslotted⟩ := Library.bind_ok_inv hslotted
      cases dis with
      | true => rw [ite_eq_left rfl] at hslotted; cases (Library.ok_pair_inj hslotted).1
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hslotted
        obtain ⟨b0, hb0, hb0v⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 0#usize (by simp [a.property]))
        rw [hb0, Std.bind_ok] at hslotted
        have hne255 : b0 ≠ 255#u8 := by
          rw [hb0v]; intro h255; rw [haeq] at hmc_n
          exact hmc_n (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [a.property]), Option.getD_some]; exact h255)
        rw [ite_eq_right hne255] at hslotted; simp only [lift, Std.bind_ok] at hslotted
        obtain ⟨om, hom, hslotted⟩ := Library.bind_ok_inv hslotted
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hslotted
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
        have hi8 : i < 8 := by rw [l.nd.cache.property] at hi; exact hi
        unfold nd.Nd.resolved at hom
        obtain ⟨oent, hoent, hom⟩ := Library.bind_ok_inv hom
        unfold nd.Nd.entry at hoent
        obtain ⟨pl, hpl, hoent⟩ := Library.bind_ok_inv hoent
        have hpl_eq : pl.val = i := congrArg UScalar.val
          (Top.places_nd_place_eq_of_nodup h.extra (j := UScalar.ofNatCore i (by scalar_tac)) hi8
            (List.getElem?_eq_getElem hi) ha0 (hna ▸ hpl))
        change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache) _ = _ at hoent
        rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hoent
        have hlen8 : Slice.len l.nd.cache.to_slice = 8#usize :=
          UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, l.nd.cache.property])
        rw [hlen8, ite_eq_right (fun h8 => by have := congrArg UScalar.val h8; change pl.val = 8 at this; omega)] at hoent
        obtain ⟨n0, hn0, hoent⟩ := Library.bind_ok_inv hoent
        have hn0_eq : n0 = l.nd.cache.val[i]'hi := by
          have hg := (places_slice_get_eq l.nd.cache hn0).2
          rw [hpl_eq, List.getElem?_eq_getElem hi] at hg; exact (Option.some.inj hg).symm
        rw [hn0_eq, hf, ite_eq_right Bool.false_ne_true] at hoent
        obtain rfl := Library.ok_inj hoent
        dsimp only at hom; rw [hinc, Std.bind_ok, ite_eq_left rfl] at hom
        cases Library.ok_inj hom

theorem places_rel_of_same_nd_fields {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l l' : PLink}
    (h : PlacesLinkStateRel p set v l) (hinv' : PlacesLinkInv l') (hextra' : Top.ExtraSettleInv l')
    (hbare' : l'.medium = .Ip → PlacesBareIpQuiet l')
    (hcoh' : l'.medium = .Ethernet → PlacesCacheCoherent p v l')
    (hown' : l'.medium = .Ethernet → PlacesOwnInv p v l')
    (huntested' : l'.medium = .Ethernet → PlacesUntestedInv p v l')
    (howed' : l'.medium = .Ethernet → PlacesOwedInv p v l')
    (hwanted' : l'.medium = .Ethernet → PlacesWantedInv p v l')
    (hasked' : l'.medium = .Ethernet → PlacesAskedInv p v l')
    (hlookup' : l'.medium = .Ethernet → PlacesLookupInv p v l')
    (hmed : l'.medium = l.medium) (haddr : l'.address = l.address)
    (hmtu : l'.device_mtu = l.device_mtu) (hnd : l'.nd = l.nd) :
    PlacesLinkStateRel p set v l' := by
  have hdest : l'.medium = .Ethernet →
      ∀ hop mac, Link.destination Effect.Places.placesMem l' hop = ok (some mac) →
      v.Reaches p (Ways.addrOctets hop) mac.val := by
    intro heth hop mac hd
    cases hop with
    | V4 a =>
      exact places_dest_v4_reaches_of_coherent hinv' (hcoh' heth) a mac hd
    | V6 a =>
      rw [places_dest_v6_eq_of_fields hmtu hnd] at hd
      exact h.dest_reaches (hmed.symm.trans heth) (.V6 a) mac hd
  exact
    { at_port := h.at_port
      inv := hinv'
      extra := hextra'
      bare_quiet := hbare'
      bare_no_lookups := fun hip => h.bare_no_lookups (hmed.symm.trans hip)
      coh := hcoh'
      medium_eq := by rw [hmed, haddr]; exact h.medium_eq
      mtu_eq := by rw [hmtu]; exact h.mtu_eq
      nd_mtu_eq := by rw [hnd, hmtu]; exact h.nd_mtu_eq
      v6_resolved_reaches := fun heth => by rw [hnd]; exact h.v6_resolved_reaches (hmed.symm.trans heth)
      dest_reaches := hdest
      own_inv := hown'
      untested_inv := huntested'
      owed_inv := howed'
      wanted_inv := hwanted'
      asked_inv := hasked'
      lookup_inv := hlookup' }

/-! ## 2. Clock and deferral updates -/

private theorem places_coh_of_clock_deferral {R : Type} {p : Nat} {v : View R} {l l' : PLink}
    (hcoh : PlacesCacheCoherent p v l)
    (hframe : l' =
      { l with
        now := l'.now, deferred := l'.deferred,
        last_deferral := l'.last_deferral, prior_deferral := l'.prior_deferral })
    (hle : l.now.val ≤ l'.now.val) :
    PlacesCacheCoherent p v l' :=
  ⟨by
      unfold HintCoherent
      rw [show l'.neighbours = l.neighbours by rw [hframe],
        show l'.neighbour_hint = l.neighbour_hint by rw [hframe]]
      exact hcoh.hint_coherent,
   fun n hn hres hlt => by
      rw [show l'.neighbours = l.neighbours by rw [hframe]] at hn
      exact hcoh.neighbours_reaches n hn hres (Nat.lt_of_le_of_lt hle hlt),
   by
      rw [show l'.ipv4_broadcasts = l.ipv4_broadcasts by rw [hframe],
        show l'.broadcasts_len = l.broadcasts_len by rw [hframe]]
      exact hcoh.broadcasts_valid,
   by rw [show l'.nd = l.nd by rw [hframe]]; exact hcoh.nd_failed_not_stale⟩

/-- Clock/deferral updates preserve `PlacesLinkStateRel`. -/
theorem places_clock_deferral_preserves {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l l' : PLink}
    (h : PlacesLinkStateRel p set v l)
    (hinv' : PlacesLinkInv l') (hextra' : Top.ExtraSettleInv l')
    (hframe : l' =
      { l with
        now := l'.now, deferred := l'.deferred,
        last_deferral := l'.last_deferral, prior_deferral := l'.prior_deferral })
    (hle : l.now.val ≤ l'.now.val) (hle_ms : l'.medium = .Ethernet → l'.now.val ≤ v.ms) :
    PlacesLinkStateRel p set v l' :=
  places_rel_of_same_nd_fields h hinv' hextra'
    (fun hip => by
      have hq := h.bare_quiet (by rw [hframe] at hip; exact hip)
      exact ⟨hip, (by rw [hframe]; exact hq.neighbours_empty),
        (by rw [hframe]; exact hq.neighbours_failed_zero),
        (by rw [hframe]; exact hq.neighbours_used_zero),
        (by rw [hframe]; exact hq.own_assigned),
        (by rw [hframe]; exact hq.owed_len_zero),
        (by rw [hframe]; exact hq.owed_up_no_unreach)⟩)
    (fun heth => places_coh_of_clock_deferral (h.coh (by rw [hframe] at heth; exact heth)) hframe hle)
    (fun heth => placesOwnInv_of_eq (h.own_inv (by rw [hframe] at heth; exact heth))
      (by rw [hframe]) (by rw [hframe]) (by rw [hframe]) (by rw [hframe]) (by rw [hframe]) (by rw [hframe]) (by rw [hframe]))
    (fun heth => placesUntestedInv_of_own_eq (h.untested_inv (by rw [hframe] at heth; exact heth))
      (by rw [hframe]) (by rw [hframe]))
    (fun heth => by
      have ho := h.owed_inv (by rw [hframe] at heth; exact heth)
      unfold PlacesOwedInv owedList at ho ⊢
      rw [show l'.owed_len = l.owed_len by rw [hframe], show l'.owed = l.owed by rw [hframe],
        show l'.owed_start = l.owed_start by rw [hframe]]; exact ho)
    (fun heth => by
      have hw := h.wanted_inv (by rw [hframe] at heth; exact heth)
      exact ⟨by rw [hframe]; exact hw.delay_wanted, by rw [hframe]; exact hw.probe_wanted,
        by rw [hframe]; exact hw.unicast_ns_probe, by rw [hframe]; exact hw.cache_valid⟩)
    (fun heth => by
      have ha := h.asked_inv (by rw [hframe] at heth; exact heth)
      exact ⟨ha.spacing,
        fun a t hm h4 => (ha.v4_backed a t hm h4).elim (fun hle' => Or.inl (Nat.le_trans hle' hle))
          (fun hrow => Or.inr (by rw [hframe]; exact hrow)),
        fun a t hm h16 => (ha.v6_backed a t hm h16).elim (fun hle' => Or.inl (Nat.le_trans hle' hle))
          (fun hrow => Or.inr (by rw [hframe]; exact hrow)),
        fun n hn t ht => Nat.le_trans (ha.v4_asked_le_now n (by rw [show l'.neighbours = l.neighbours by rw [hframe]] at hn; exact hn) t ht) hle,
        ⟨fun n hn t ht => Nat.le_trans (ha.v6_asked_le_now.1 n (by rw [show l'.nd = l.nd by rw [hframe]] at hn; exact hn) t ht) hle,
         by rw [show l'.nd = l.nd by rw [hframe]]; exact ha.v6_asked_le_now.2.mono hle⟩,
        hle_ms heth⟩)
    (fun heth => by
      have heth0 : l.medium = .Ethernet := by rw [hframe] at heth; exact heth
      have hl := h.lookup_inv heth0
      exact ⟨by rw [hframe]; exact hl.v4_used_tail,
        by rw [hframe]; exact hl.v4_nb_nodup,
        by rw [hframe]; exact hl.v4_empty_asked,
        fun n hn => by
          rw [show l'.neighbours = l.neighbours by rw [hframe]] at hn
          exact ⟨Nat.le_trans (hl.v4_failed_le n hn).1 (by omega), (hl.v4_failed_le n hn).2⟩,
        fun n hn hp => by
          rw [show l'.neighbours = l.neighbours by rw [hframe]] at hn
          obtain ⟨hw, hs, ha, hbh, rest⟩ := hl.v4_lookups n hn hp
          exact ⟨hw, hs, ha, by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢; rw [show l'.ipv4_broadcasts = l.ipv4_broadcasts by rw [hframe], show l'.broadcasts_len = l.broadcasts_len by rw [hframe]]; exact hbh, rest⟩,
        fun n hn ha hf hr => by
          rw [show l'.nd = l.nd by rw [hframe]] at hn
          rw [show l'.device_mtu = l.device_mtu by rw [hframe]]
          exact hl.v6_lookups n hn ha hf hr⟩)
    (by rw [hframe]) (by rw [hframe]) (by rw [hframe]) (by rw [hframe])

/-! ## 3. Standalone proof 2: `Link::set_ipv4_broadcasts` -/

private theorem failureForgotten_preserves {R : Type} {p : Nat} {v : View R}
    {cur start : PLink} {at_ : Usize}
    (hf : LinkEffect.FailureForgotten Effect.Places.placesMem cur at_ start)
    (hhint : HintCoherent cur) (hreach : NeighboursReaches p v cur) :
    HintCoherent start ∧ NeighboursReaches p v start := by
  cases hf with
  | kept _ _ _ => exact ⟨hhint, hreach⟩
  | @cleared _ _ _ _ row put _ _ _ hmut himut =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut cur.neighbours = ok _ at hmut
    rw [LinkLayerState.array_as_mut_eq] at hmut
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
    obtain ⟨hlt, hget, hback⟩ :=
      places_slice_index_mut_set cur.neighbours himut { row with failed := NO_NEIGHBOUR.failed }
    refine ⟨fun hnz => ?_, fun n hn hres hlt' => ?_⟩
    · obtain ⟨n0, hn0, hres0, hna0, hnl0, hnu0⟩ := hhint hnz
      dsimp only; rw [hback]
      by_cases hja : cur.neighbour_hint.at.val = at_.val
      · rw [hja, List.getElem?_set_self hlt]
        rw [hja, hget] at hn0; obtain rfl := Option.some.inj hn0
        exact ⟨_, rfl, hres0, hna0, hnl0, hnu0⟩
      · rw [List.getElem?_set_ne (Ne.symm hja)]; exact ⟨n0, hn0, hres0, hna0, hnl0, hnu0⟩
    · dsimp only at hn hlt'; rw [hback] at hn
      rcases List.mem_or_eq_of_mem_set hn with hmem | rfl
      · exact hreach n hmem hres hlt'
      · exact hreach row (List.mem_of_getElem? hget) hres hlt'

private theorem failureForgotten_slot {cur start : PLink} {at_ : Usize}
    (hf : LinkEffect.FailureForgotten Effect.Places.placesMem cur at_ start) :
    ∀ j < 8, ∀ n', start.neighbours.val[j]? = some n' →
      ∃ n, cur.neighbours.val[j]? = some n ∧
        (j ≠ at_.val → n' = n) ∧
        (n' = n ∨ n' = { n with failed := NO_NEIGHBOUR.failed }) := by
  intro j hj n' hn'
  cases hf with
  | kept _ _ _ => exact ⟨n', hn', fun _ => rfl, Or.inl rfl⟩
  | @cleared _ _ _ _ row put _ _ _ hmut himut =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut cur.neighbours = ok _ at hmut
    rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
    obtain ⟨hlt, hget, hback⟩ := places_slice_index_mut_set cur.neighbours himut { row with failed := NO_NEIGHBOUR.failed }
    dsimp only at hn'; rw [hback] at hn'
    by_cases hja : j = at_.val
    · subst hja; rw [List.getElem?_set_self hlt] at hn'; obtain rfl := Option.some.inj hn'
      exact ⟨row, hget, fun h => absurd rfl h, Or.inr rfl⟩
    · rw [List.getElem?_set_ne (Ne.symm hja)] at hn'
      exact ⟨n', hn', fun _ => rfl, Or.inl rfl⟩

private def BcastLoopSlotRel (cur : PLink) (at_ : Usize) (j : Nat) (n n' : Neighbour) : Prop :=
  ((j < at_.val ∨ cur.neighbours_used.val ≤ j) → n' = n) ∧
  n'.failed.until.val ≤ n.failed.until.val ∧
  (((n' = n ∨ n' = { n with failed := NO_NEIGHBOUR.failed }) ∧
      (at_.val ≤ j → j < cur.neighbours_used.val → Link.broadcast_hop4 Effect.Places.placesMem cur n.address = ok false)) ∨
    (n'.kept = .Empty ∧ n'.asked = .Never ∧ ∀ t, n.asked = .At t → t.val + 1000 ≤ cur.now.val) ∨
    (n'.kept = .Resolved ∧ n'.address = n.address ∧ n'.asked = n.asked ∧ n'.want = .No ∧ ∃ t, n.asked = .At t))

private theorem set_ipv4_broadcasts_loop_preserves {R : Type} {p : Nat} {v : View R}
    {cur final : PLink} {at_ : Usize}
    (hr : LinkEffect.SetIpv4BroadcastsLoopRun Effect.Places.placesMem cur at_ final)
    (hhint : HintCoherent cur) (hreach : NeighboursReaches p v cur) :
    (final.medium = cur.medium ∧ final.address = cur.address ∧ final.device_mtu = cur.device_mtu ∧
      final.nd = cur.nd ∧ final.now = cur.now ∧ final.addresses = cur.addresses ∧
      final.addresses_len = cur.addresses_len ∧ final.unreachable_ms = cur.unreachable_ms ∧
      final.owed = cur.owed ∧ final.owed_start = cur.owed_start ∧ final.owed_len = cur.owed_len ∧
      final.ipv4_broadcasts = cur.ipv4_broadcasts ∧ final.broadcasts_len = cur.broadcasts_len ∧
      final.receive_limit = cur.receive_limit) ∧
    HintCoherent final ∧ NeighboursReaches p v final ∧
    (∀ j < 8, ∀ n', final.neighbours.val[j]? = some n' →
      ∃ n, cur.neighbours.val[j]? = some n ∧ BcastLoopSlotRel cur at_ j n n') := by
  induction hr with
  | @done cur a0 hge =>
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hhint, hreach, fun j _ n' hn' => ?_⟩
    exact ⟨n', hn', fun _ => rfl, Nat.le_refl _, Or.inl ⟨Or.inl rfl, fun h1 h2 => by scalar_tac⟩⟩
  | @clear cur st mid final a1 aNext _ _ _ _ row put hlt hforgot _ _ _ hforg hmut himut hadd _ ih =>
    obtain ⟨hh1, hr1⟩ := failureForgotten_preserves hforgot hhint hreach
    have hstf := hforgot.frame
    have hnext_val : aNext.val = a1.val + 1 := by rw [Library.add_val hadd]; rfl
    rw [LinkEffect.forget_neighbour_hint_eq] at hforg; obtain rfl := Library.ok_inj hforg
    change Array.Insts.CoreConvertAsMutSlice.as_mut st.neighbours = ok _ at hmut
    rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
    obtain ⟨hlt_s, hget_s, hback⟩ :=
      places_slice_index_mut_set st.neighbours himut (LinkEffect.clearedRow row st.now)
    obtain ⟨hcfg, hhf, hrf, hslots⟩ := ih
      (by
        unfold HintCoherent; dsimp only [LinkEffect.forgottenHintLink, LinkEffect.forgottenHint]
        by_cases heq : st.neighbour_hint.at = a1
        · rw [ite_eq_left heq]; intro h0; exact absurd rfl h0
        · rw [ite_eq_right heq]; intro hnz
          obtain ⟨n0, hn0, hres0, hna0, hnl0, hnu0⟩ := hh1 hnz
          rw [hback, List.getElem?_set_ne (fun h => heq (UScalar.eq_of_val_eq h.symm))]
          exact ⟨n0, hn0, hres0, hna0, hnl0, hnu0⟩)
      (by
        intro n hn hres hlt'
        dsimp only [LinkEffect.forgottenHintLink] at hn hlt'
        rw [hback] at hn
        rcases List.mem_or_eq_of_mem_set hn with hmem | rfl
        · exact hr1 n hmem hres hlt'
        · rcases LinkEffect.clearedRow_cases row st.now with ⟨hcl, _⟩ | ⟨hcl, _⟩
          · rw [hcl] at hres; cases hres
          · rw [hcl] at hlt'; exact absurd hlt' (Nat.lt_irrefl _))
    dsimp only [LinkEffect.forgottenHintLink] at hcfg
    have hcfg' : final.medium = cur.medium ∧ final.address = cur.address ∧ final.device_mtu = cur.device_mtu ∧
        final.nd = cur.nd ∧ final.now = cur.now ∧ final.addresses = cur.addresses ∧
        final.addresses_len = cur.addresses_len ∧ final.unreachable_ms = cur.unreachable_ms ∧
        final.owed = cur.owed ∧ final.owed_start = cur.owed_start ∧ final.owed_len = cur.owed_len ∧
        final.ipv4_broadcasts = cur.ipv4_broadcasts ∧ final.broadcasts_len = cur.broadcasts_len ∧
        final.receive_limit = cur.receive_limit :=
      ⟨hcfg.1.trans (by rw [hstf]), hcfg.2.1.trans (by rw [hstf]), hcfg.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (by rw [hstf])⟩
    refine ⟨hcfg', hhf, hrf, fun j hj n' hn' => ?_⟩
    obtain ⟨n_mid, hmid, hrel_mid⟩ := hslots j hj n' hn'
    dsimp only [LinkEffect.forgottenHintLink] at hmid hrel_mid
    rw [hback] at hmid
    by_cases hja : j = a1.val
    · subst hja
      rw [List.getElem?_set_self hlt_s] at hmid; obtain rfl := Option.some.inj hmid
      have hne_eq : n' = LinkEffect.clearedRow row st.now := hrel_mid.1 (Or.inl (by omega))
      obtain ⟨n0, hn0, _, hfg_c⟩ := failureForgotten_slot hforgot a1.val hj row hget_s
      have hf_le0 : row.failed.until.val ≤ n0.failed.until.val := by
        rcases hfg_c with rfl | rfl
        · exact Nat.le_refl _
        · simp [LinkEffect.no_neighbour_eq]
      have hask0 : row.asked = n0.asked := by rcases hfg_c with rfl | rfl <;> rfl
      have haddr0 : row.address = n0.address := by rcases hfg_c with rfl | rfl <;> rfl
      have hnow0 : st.now = cur.now := by rw [hstf]
      refine ⟨n0, hn0, fun hbad => by have hlt' : a1.val < cur.neighbours_used.val := hlt; rcases hbad with h1 | h2 <;> omega, ?_, ?_⟩
      · rw [hne_eq]; rcases LinkEffect.clearedRow_cases row st.now with ⟨hcl, _⟩ | ⟨hcl, _⟩
        · rw [hcl]; simp only [LinkEffect.emptiedRow]; exact hf_le0
        · rw [hcl]; exact hf_le0
      · rw [hne_eq]; rcases LinkEffect.clearedRow_cases row st.now with ⟨hcl, hsp⟩ | ⟨hcl, t, ht, _⟩
        · exact Or.inr (Or.inl ⟨by rw [hcl]; simp [LinkEffect.emptiedRow],
            by rw [hcl]; simp [LinkEffect.emptiedRow],
            fun t ht => hnow0 ▸ hsp t (hask0.trans ht)⟩)
        · exact Or.inr (Or.inr ⟨by rw [hcl], by rw [hcl]; exact haddr0, by rw [hcl]; exact hask0, by rw [hcl], t, hask0.symm.trans ht⟩)
    · rw [List.getElem?_set_ne (Ne.symm hja)] at hmid
      obtain ⟨n0, hn0, hfg_ne, _⟩ := failureForgotten_slot hforgot j hj n_mid hmid
      obtain rfl := hfg_ne hja
      have hused0 : st.neighbours_used = cur.neighbours_used := by rw [hstf]
      have hnow0 : st.now = cur.now := by rw [hstf]
      have hbh_eq : ∀ a, Link.broadcast_hop4 Effect.Places.placesMem st a = Link.broadcast_hop4 Effect.Places.placesMem cur a :=
        fun a => by unfold Link.broadcast_hop4 Link.broadcast4; rw [show st.ipv4_broadcasts = cur.ipv4_broadcasts by rw [hstf], show st.broadcasts_len = cur.broadcasts_len by rw [hstf]]
      refine ⟨n_mid, hn0, fun hor => hrel_mid.1 (hor.elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by rw [hused0]; exact h2))),
        hrel_mid.2.1, ?_⟩
      rcases hrel_mid.2.2 with ⟨heq, hbh⟩ | ⟨he, hae, hsp⟩ | hres
      · exact Or.inl ⟨heq, fun hge1 hlt1 => by rw [← hbh_eq]; exact hbh (by omega) (by rw [hused0]; exact hlt1)⟩
      · exact Or.inr (Or.inl ⟨he, hae, fun t ht => hnow0 ▸ hsp t ht⟩)
      · exact Or.inr (Or.inr hres)
  | @keep cur st final a1 aNext _ entry hlt hforgot hasRef hread hbh_f hadd _ ih =>
    obtain ⟨hh1, hr1⟩ := failureForgotten_preserves hforgot hhint hreach
    have hstf := hforgot.frame
    have hnext_val : aNext.val = a1.val + 1 := by rw [Library.add_val hadd]; rfl
    change Array.Insts.CoreConvertAsRefSlice.as_ref st.neighbours = ok _ at hasRef
    rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
    have hget_e : st.neighbours.val[a1.val]? = some entry := (places_slice_get_eq st.neighbours hread).2
    obtain ⟨hcfg, hhf, hrf, hslots⟩ := ih hh1 hr1
    have hcfg' : final.medium = cur.medium ∧ final.address = cur.address ∧ final.device_mtu = cur.device_mtu ∧
        final.nd = cur.nd ∧ final.now = cur.now ∧ final.addresses = cur.addresses ∧
        final.addresses_len = cur.addresses_len ∧ final.unreachable_ms = cur.unreachable_ms ∧
        final.owed = cur.owed ∧ final.owed_start = cur.owed_start ∧ final.owed_len = cur.owed_len ∧
        final.ipv4_broadcasts = cur.ipv4_broadcasts ∧ final.broadcasts_len = cur.broadcasts_len ∧
        final.receive_limit = cur.receive_limit :=
      ⟨hcfg.1.trans (by rw [hstf]), hcfg.2.1.trans (by rw [hstf]), hcfg.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]), hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hstf]),
       hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (by rw [hstf])⟩
    have hused0 : st.neighbours_used = cur.neighbours_used := by rw [hstf]
    have hnow0 : st.now = cur.now := by rw [hstf]
    have hbh_eq : ∀ a, Link.broadcast_hop4 Effect.Places.placesMem st a = Link.broadcast_hop4 Effect.Places.placesMem cur a :=
      fun a => by unfold Link.broadcast_hop4 Link.broadcast4; rw [show st.ipv4_broadcasts = cur.ipv4_broadcasts by rw [hstf], show st.broadcasts_len = cur.broadcasts_len by rw [hstf]]
    refine ⟨hcfg', hhf, hrf, fun j hj n' hn' => ?_⟩
    obtain ⟨n_st, hst_j, hrel_st⟩ := hslots j hj n' hn'
    obtain ⟨n0, hn0, hfg_ne, hfg_c⟩ := failureForgotten_slot hforgot j hj n_st hst_j
    by_cases hja : j = a1.val
    · subst hja
      rw [hget_e] at hst_j; obtain rfl := Option.some.inj hst_j
      have hne_eq : n' = entry := hrel_st.1 (Or.inl (by omega))
      have hf_le0 : entry.failed.until.val ≤ n0.failed.until.val := by
        rcases hfg_c with rfl | rfl
        · exact Nat.le_refl _
        · simp [LinkEffect.no_neighbour_eq]
      have haddr0 : entry.address = n0.address := by rcases hfg_c with rfl | rfl <;> rfl
      refine ⟨n0, hn0, fun hbad => by have : a1.val < cur.neighbours_used.val := hlt; omega, hne_eq ▸ hf_le0,
        Or.inl ⟨hne_eq ▸ hfg_c, fun _ _ => by rw [← hbh_eq, ← haddr0]; exact hbh_f⟩⟩
    · obtain rfl := hfg_ne hja
      refine ⟨n_st, hn0, fun hor => hrel_st.1 (hor.elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by rw [hused0]; exact h2))),
        hrel_st.2.1, ?_⟩
      rcases hrel_st.2.2 with ⟨heq, hbh⟩ | ⟨he, hae, hsp⟩ | hres
      · exact Or.inl ⟨heq, fun hge1 hlt1 => by rw [← hbh_eq]; exact hbh (by omega) (by rw [hused0]; exact hlt1)⟩
      · exact Or.inr (Or.inl ⟨he, hae, fun t ht => hnow0 ▸ hsp t ht⟩)
      · exact Or.inr (Or.inr hres)

private theorem set_ipv4_broadcasts_loop_of_used_zero {cur final : PLink}
    (hz : cur.neighbours_used = 0#usize)
    (hr : LinkEffect.SetIpv4BroadcastsLoopRun Effect.Places.placesMem cur 0#usize final) :
    final = cur := by
  cases hr with
  | done _ => rfl
  | clear hlt _ _ _ _ _ _ _ _ _ => rw [hz] at hlt; exact absurd hlt (by scalar_tac)
  | keep hlt _ _ _ _ _ _ => rw [hz] at hlt; exact absurd hlt (by scalar_tac)

private theorem trim_neighbours_loop_tail {arr : Std.Array Neighbour 8#usize} {i iFinal : Usize}
    (htr : LinkEffect.TrimNeighboursLoopRun arr.to_slice i iFinal)
    (htail : ∀ j, i.val ≤ j → j < 8 → ∀ n, arr.val[j]? = some n → n.kept = .Empty) :
    ∀ j, iFinal.val ≤ j → j < 8 → ∀ n, arr.val[j]? = some n → n.kept = .Empty := by
  induction htr with
  | zero | stopNonEmpty _ _ _ _ | stopCooldown _ _ _ _ _ => exact htail
  | @step i iPrev _ last _ hsub hread hemp _ _ ih =>
    refine ih fun j hj hj8 n hn => ?_
    have hp : iPrev.val + 1 = i.val := by have := Library.sub_ok_val hsub; scalar_tac
    by_cases heq : j = iPrev.val
    · subst heq
      have hg := (places_slice_get_eq arr hread).2
      rw [hg] at hn; obtain rfl := Option.some.inj hn; exact hemp
    · exact htail j (by omega) hj8 n hn

private theorem trim_neighbours_loop_of_zero {rows : Slice Neighbour} {used' : Usize}
    (hr : LinkEffect.TrimNeighboursLoopRun rows 0#usize used') : used' = 0#usize := by
  cases hr with
  | zero => rfl
  | stopNonEmpty nz _ _ _ | stopCooldown nz _ _ _ _ | step nz _ _ _ _ _ => exact absurd rfl nz

/-- `Link::set_ipv4_broadcasts` establishes `PlacesLinkStateRel` from the fields
independent of the old `ipv4_broadcasts` table whenever every supplied broadcast
address belongs to `View.Broadcast p`. -/
theorem places_set_ipv4_broadcasts_of_fields {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l : PLink} (broadcasts : Slice U32)
    (hat : v.At p set) (hinv : PlacesLinkInv l) (hextra : Top.ExtraSettleInv l)
    (hbare : l.medium = .Ip → PlacesBareIpQuiet l)
    (hbare_lk : l.medium = .Ip → ∀ lk ∈ v.lookups, lk.hop.1 ≠ p)
    (hhint : l.medium = .Ethernet → HintCoherent l)
    (hreach : l.medium = .Ethernet → NeighboursReaches p v l)
    (hns : l.medium = .Ethernet → ∀ n ∈ l.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale)
    (hmed : (l.medium = .Ip ∧ set.device.medium = .Ip) ∨
      (l.medium = .Ethernet ∧ set.device.medium = .Ethernet ∧
        ∃ own : Std.Array U8 6#usize, set.hardware = .Ethernet own ∧ l.address = own))
    (hmtu : ∃ dm, set.device.ip_mtu = ok dm ∧ dm.val = l.device_mtu.val)
    (hnd_mtu : l.nd.link_mtu = l.device_mtu)
    (hv6 : l.medium = .Ethernet → ∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
      nd.Nd.resolved Effect.Places.placesMem l.nd (core.num.U128.from_be_bytes a) = ok (some mac) →
      BroadcastFreeReaches p v a.val mac.val)
    (hown : l.medium = .Ethernet → PlacesOwnInv p v l)
    (huntested : l.medium = .Ethernet → PlacesUntestedInv p v l)
    (howed : l.medium = .Ethernet → PlacesOwedInv p v l)
    (hwanted : l.medium = .Ethernet → PlacesWantedInv p v l)
    (hasked : l.medium = .Ethernet → PlacesAskedInv p v l)
    (hlookup_tail : l.medium = .Ethernet →
      ∀ j, l.neighbours_used.val ≤ j → j < 8 → ∀ n, l.neighbours.val[j]? = some n → n.kept = .Empty)
    (hlookup_nb : l.medium = .Ethernet →
      ∀ i j, i < 8 → j < 8 → i ≠ j →
        ∀ n1 n2, l.neighbours.val[i]? = some n1 → l.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hlookup_ea : l.medium = .Ethernet → ∀ n ∈ l.neighbours.val, n.kept = .Empty → n.asked = .Never)
    (hlookup_fl : l.medium = .Ethernet →
      ∀ n ∈ l.neighbours.val, n.failed.until.val ≤ l.now.val + 1 ∧
        (∀ t, n.asked = .At t → n.failed.until.val ≤ t.val + 1))
    (hlookup_v4 : l.medium = .Ethernet →
      ∀ n ∈ l.neighbours.val, (n.kept = .Wanted ∨ n.kept = .Unresolved) →
        n.want = .Yes ∧ n.sent.val ≤ 3 ∧ (n.asked = .Never → n.sent = 0#u8) ∧
        ((core.num.U32.to_be_bytes n.address).val.getD 0 0#u8).val / 16 ≠ 14 ∧
        ∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U32.to_be_bytes n.address).val) ∧
          lk.left = 3 - n.sent.val ∧
          (∀ t, n.asked = .At t → t.val ≤ lk.last ∧ (0 < n.sent.val → lk.last ≤ t.val)))
    (hlookup_v6 : l.medium = .Ethernet →
      ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Incomplete →
        n.sent.val ≤ 3 ∧ (n.want_ns = .Nothing → 0 < n.sent.val) ∧ (n.want_ns ≠ .Nothing → n.sent.val < 3) ∧
        (core.num.U128.to_be_bytes n.address).val.getD 0 0#u8 ≠ 255#u8 ∧
        ∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U128.to_be_bytes n.address).val) ∧
          lk.left = 3 - n.sent.val ∧
          (n.want_ns = .Nothing → n.since.val = lk.last ∧ n.deadline.val = n.since.val + 1000) ∧
          (∀ t, n.ns_spaced_from = .At t → t.val ≤ lk.last) ∧
          n.address ≠ 1#u128 ∧ 1280 ≤ l.device_mtu.val ∧
          (n.sent = 0#u8 → n.since.val ≤ lk.last) ∧
          (0 < n.sent.val → ∃ t, n.ns_spaced_from = .At t))
    (hbvalid : ∀ a ∈ broadcasts.val, v.Broadcast p (core.num.U32.to_be_bytes a).val) :
    ∃ l', Link.set_ipv4_broadcasts Effect.Places.placesMem l broadcasts = ok l' ∧
      PlacesLinkStateRel p set v l' := by
  obtain ⟨l', hrun, _⟩ :=
    Effect.Interface.link_set_ipv4_broadcasts_places_ok l broadcasts hinv.neighbours_used_le
  obtain ⟨w, hw⟩ := LinkEffect.set_ipv4_broadcasts_to_run Effect.Places.placesMem l broadcasts l' hrun
  have htrim := (LinkEffect.trim_neighbours_effect Effect.Places.placesMem _ _).mp hw.trimCall
  generalize hAT : w.afterTrim = afterTrim at htrim
  cases htrim with
  | @ok _ used' htrimRef htrimLoop =>
    obtain ⟨_, hrearm⟩ := LinkLayerArp.rearm_arp_frame Effect.Places.placesMem hw.rearmCall
    have hout : l' = { w.afterLoop with neighbours_used := l'.neighbours_used, arp_due := l'.arp_due } := by
      rw [hw.outEq, hrearm, hAT]
    have hused_trim : l'.neighbours_used = used' := by rw [hw.outEq, hrearm, hAT]
    have hloop_used : w.afterLoop.neighbours_used = l.neighbours_used := by
      have h : ∀ {a b : PLink} {i : Usize}, LinkEffect.SetIpv4BroadcastsLoopRun Effect.Places.placesMem a i b →
          b.neighbours_used = a.neighbours_used := by
        intro a b i hlr; induction hlr with
        | done _ => rfl
        | clear _ hforg _ _ _ hfh _ _ _ _ ih =>
          rw [LinkEffect.forget_neighbour_hint_eq] at hfh; obtain rfl := Library.ok_inj hfh
          exact ih.trans (by dsimp only [LinkEffect.forgottenHintLink]; rw [hforg.frame])
        | keep _ hforg _ _ _ _ _ ih => exact ih.trans (by rw [hforg.frame])
      simpa using h hw.loopRun
    have hinv' := Effect.Interface.places_set_ipv4_broadcasts_inv hinv hrun
    have hextra' := Top.places_set_ipv4_broadcasts_extra_inv hextra hrun
    cases hm : l.medium with
    | Ip =>
      have hq := hbare hm
      have hloop_eq : w.afterLoop = { l with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } :=
        set_ipv4_broadcasts_loop_of_used_zero hq.neighbours_used_zero hw.loopRun
      rw [show w.afterLoop.neighbours_used = 0#usize by rw [hloop_eq]; exact hq.neighbours_used_zero] at htrimLoop
      have htr0 := trim_neighbours_loop_of_zero htrimLoop
      have hout0 : l' = { l with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen, neighbours_used := 0#usize, arp_due := w.arpDue } := by
        rewrite [hw.outEq, hAT, hloop_eq, htr0]; rfl
      refine ⟨l', hrun,
        { at_port := hat, inv := hinv', extra := hextra',
          bare_quiet := fun hip => ⟨hip, (by rw [hout0]; exact hq.neighbours_empty),
            (by rw [hout0]; exact hq.neighbours_failed_zero), (by rw [hout0]),
            (by rw [hout0]; exact hq.own_assigned), (by rw [hout0]; exact hq.owed_len_zero),
            (by rw [hout0]; exact hq.owed_up_no_unreach)⟩,
          bare_no_lookups := fun _ => hbare_lk hm,
          coh := (fun heth => by rw [hout0, hm] at heth; cases heth),
          medium_eq := by rw [hout0]; exact hmed,
          mtu_eq := by rw [hout0]; exact hmtu,
          nd_mtu_eq := by rw [hout0]; exact hnd_mtu,
          v6_resolved_reaches := (fun heth => by rw [hout0, hm] at heth; cases heth),
          dest_reaches := (fun heth => by rw [hout0, hm] at heth; cases heth),
          own_inv := (fun heth => by rw [hout0, hm] at heth; cases heth),
          untested_inv := (fun heth => by rw [hout0, hm] at heth; cases heth),
          owed_inv := (fun heth => by rw [hout0, hm] at heth; cases heth),
          wanted_inv := (fun heth => by rw [hout0, hm] at heth; cases heth),
          asked_inv := (fun heth => by rw [hout0, hm] at heth; cases heth),
          lookup_inv := (fun heth => by rw [hout0, hm] at heth; cases heth) }⟩
    | Ethernet =>
      obtain ⟨hcfg, hh1, hr1, hslots⟩ :=
        set_ipv4_broadcasts_loop_preserves hw.loopRun (hhint hm) (hreach hm)
      obtain ⟨_, places1, hread1, _, _, htake, _, _, _⟩ :=
        LinkEffect.set_ipv4_broadcasts_prefix_and_tail Effect.Places.placesMem l l' broadcasts hrun
          (fun a s s' back hmut hlen => by
            change Array.Insts.CoreConvertAsMutSlice.as_mut a = ok (s, back) at hmut
            rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
            change Array.Insts.CoreConvertAsRefSlice.as_ref (LinkLayerState.arrayMutBack a s') = ok s'
            rw [LinkLayerState.array_as_ref_eq]
            have hs' : s'.val.length = 4 := by rw [hlen]; simp [Array.val_to_slice, a.property]
            congr 1; apply Slice.ext; simp [Array.val_to_slice, hs'])
      change Array.Insts.CoreConvertAsRefSlice.as_ref l'.ipv4_broadcasts = ok places1 at hread1
      rw [LinkLayerState.array_as_ref_eq] at hread1; obtain rfl := Library.ok_inj hread1
      have hmed' : l'.medium = l.medium := by rw [hout]; exact hcfg.1
      have haddr' : l'.address = l.address := by rw [hout]; exact hcfg.2.1
      have hmtu' : l'.device_mtu = l.device_mtu := by rw [hout]; exact hcfg.2.2.1
      have hnd' : l'.nd = l.nd := by rw [hout]; exact hcfg.2.2.2.1
      have hnow' : l'.now = l.now := by rw [hout]; exact hcfg.2.2.2.2.1
      have hnb' : l'.neighbours = w.afterLoop.neighbours := by rw [hout]
      have hbc_eq : l'.ipv4_broadcasts = w.placesBack w.places1 ∧ l'.broadcasts_len = w.broadcastsLen :=
        ⟨by rw [hout]; exact hcfg.2.2.2.2.2.2.2.2.2.2.2.1, by rw [hout]; exact hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      have hcoh' : PlacesCacheCoherent p v l' :=
        ⟨by unfold HintCoherent; rw [hnb', show l'.neighbour_hint = w.afterLoop.neighbour_hint by rw [hout]]; exact hh1,
         by unfold NeighboursReaches; rw [hnb', hnow', ← hcfg.2.2.2.2.1]; exact hr1,
         fun a ha _ => hbvalid a (List.mem_of_mem_take (by rw [← htake]; simpa [Array.val_to_slice] using ha)),
         by rw [hnd']; exact hns hm⟩
      have hv6' : ∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
          nd.Nd.resolved Effect.Places.placesMem l'.nd (core.num.U128.from_be_bytes a) = ok (some mac) →
          BroadcastFreeReaches p v a.val mac.val := by rw [hnd']; exact hv6 hm
      have hown0 := hown hm
      have hask0 := hasked hm
      refine ⟨l', hrun,
        { at_port := hat, inv := hinv', extra := hextra',
          bare_quiet := (fun hip => by rw [hmed', hm] at hip; cases hip),
          bare_no_lookups := (fun hip => by rw [hmed', hm] at hip; cases hip),
          coh := fun _ => hcoh',
          medium_eq := by rw [hmed', haddr']; exact hmed,
          mtu_eq := by rw [hmtu']; exact hmtu,
          nd_mtu_eq := by rw [hnd', hmtu']; exact hnd_mtu,
          v6_resolved_reaches := fun _ => hv6',
          dest_reaches := fun _ hop mac hd => by
            cases hop with
            | V4 a => exact places_dest_v4_reaches_of_coherent hinv' hcoh' a mac hd
            | V6 a => exact places_dest_v6_reaches_of_resolved (fun a0 mac0 hr0 => broadcastFreeReaches_to_reaches rfl (hv6' a0 mac0 hr0)) a mac hd,
          own_inv := fun _ => placesOwnInv_of_eq hown0
            (by rw [hout]; exact hcfg.2.2.2.2.2.1)
            (by rw [hout]; exact hcfg.2.2.2.2.2.2.1)
            (by rw [hnd']) (by rw [hnd']) (by rw [hnd'])
            (by rw [hout]; exact hcfg.2.2.2.2.2.2.2.1)
            (by rw [hout]; exact hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2),
          untested_inv := fun _ => placesUntestedInv_of_own_eq (huntested hm) (by rw [hnd']) (by rw [hnd']),
          owed_inv := fun _ => by
            have ho := howed hm; unfold PlacesOwedInv owedList at ho ⊢
            rw [show l'.owed = l.owed by rw [hout]; exact hcfg.2.2.2.2.2.2.2.2.1,
                show l'.owed_start = l.owed_start by rw [hout]; exact hcfg.2.2.2.2.2.2.2.2.2.1,
                show l'.owed_len = l.owed_len by rw [hout]; exact hcfg.2.2.2.2.2.2.2.2.2.2.1]; exact ho,
          wanted_inv := fun _ =>
            ⟨by rw [hnd']; exact (hwanted hm).delay_wanted,
             by rw [hnd']; exact (hwanted hm).probe_wanted,
             by rw [hnd']; exact (hwanted hm).unicast_ns_probe,
             by rw [hnd']; exact (hwanted hm).cache_valid⟩,
          asked_inv := fun _ =>
            ⟨hask0.spacing,
             (fun a t hmem h4 => (hask0.v4_backed a t hmem h4).elim
               (fun hle => Or.inl (by rw [hnow']; exact hle))
               (fun ⟨n, hn, hne, hna, ta, hask, htle⟩ => by
                 obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
                 have hj8 : j < 8 := by rw [l.neighbours.property] at hj; exact hj
                 let x := l'.neighbours.val[j]'(by rw [l'.neighbours.property]; exact hj8)
                 have hgj' : l'.neighbours.val[j]? = some x := List.getElem?_eq_getElem (by rw [l'.neighbours.property]; exact hj8)
                 obtain ⟨n0, hn0, hrel_j⟩ := hslots j hj8 x (hnb' ▸ hgj')
                 dsimp only at hn0; rw [List.getElem?_eq_getElem hj] at hn0; obtain rfl := Option.some.inj hn0
                 rcases hrel_j.2.2 with ⟨heq, _⟩ | ⟨_, _, hsp⟩ | ⟨hres, haddr, hask', _, _⟩
                 · right; refine ⟨x, List.mem_of_getElem? hgj', ?_, ?_, ta, ?_, htle⟩
                   · rcases heq with h1 | h1 <;> rw [h1] <;> exact hne
                   · rcases heq with h1 | h1 <;> rw [h1] <;> exact hna
                   · rcases heq with h1 | h1 <;> rw [h1] <;> exact hask
                 · left; rw [hnow']; have hsp' := hsp ta hask; have hltm := hextra.now_lt_max; dsimp only at hsp'; omega
                 · right; exact ⟨x, List.mem_of_getElem? hgj', (by rw [hres]; intro hc; cases hc), by rw [haddr]; exact hna, ta, by rw [hask']; exact hask, htle⟩)),
             (fun a t hmem h16 => by rw [hnow', hnd']; exact hask0.v6_backed a t hmem h16),
             (fun x hx t ht => by
               obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
               have hj8 : j < 8 := by rw [l'.neighbours.property] at hj; exact hj
               have hgj' : l'.neighbours.val[j]? = some x := by rw [List.getElem?_eq_getElem hj, hxj]
               obtain ⟨n0, hn0, hrel_j⟩ := hslots j hj8 x (hnb' ▸ hgj')
               dsimp only at hn0
               have hm0 : n0 ∈ l.neighbours.val := List.mem_of_getElem? hn0
               rw [hnow']
               rcases hrel_j.2.2 with ⟨h1 | h1, _⟩ | ⟨_, hna, _⟩ | ⟨_, _, hask', _, _⟩
               · rw [h1] at ht; exact hask0.v4_asked_le_now n0 hm0 t ht
               · rw [h1] at ht; exact hask0.v4_asked_le_now n0 hm0 t ht
               · rw [hna] at ht; cases ht
               · rw [hask'] at ht; exact hask0.v4_asked_le_now n0 hm0 t ht),
             (by rw [hnow', hnd']; exact hask0.v6_asked_le_now),
             (by rw [hnow']; exact hask0.now_le_ms)⟩,
          lookup_inv := fun _ =>
            ⟨(fun j hj hj8 n' hn' => by
                change Array.Insts.CoreConvertAsRefSlice.as_ref w.afterLoop.neighbours = ok _ at htrimRef
                rw [LinkLayerState.array_as_ref_eq] at htrimRef; obtain rfl := Library.ok_inj htrimRef
                have htail_after : ∀ k, w.afterLoop.neighbours_used.val ≤ k → k < 8 →
                    ∀ m, w.afterLoop.neighbours.val[k]? = some m → m.kept = .Empty := by
                  intro k hk hk8 m hmk
                  obtain ⟨n0, hn0, hrk⟩ := hslots k hk8 m hmk
                  dsimp only at hn0
                  have hsame : m = n0 := hrk.1 (Or.inr (by dsimp only; rw [← hloop_used]; exact hk))
                  rw [hsame]; exact hlookup_tail hm k (by rw [← hloop_used]; exact hk) hk8 n0 hn0
                exact trim_neighbours_loop_tail htrimLoop htail_after j (by rw [← hused_trim]; exact hj) hj8 n' (hnb' ▸ hn')),
             (fun i j hi hj hij n1' n2' hg1 hg2 hne1 hne2 => by
               obtain ⟨n1, hn1, hr1'⟩ := hslots i hi n1' (hnb' ▸ hg1)
               obtain ⟨n2, hn2, hr2'⟩ := hslots j hj n2' (hnb' ▸ hg2)
               dsimp only at hn1 hn2
               have hstep : ∀ {cur : PLink} {k : Nat} {x x' : Neighbour}, x ∈ l.neighbours.val → BcastLoopSlotRel cur 0#usize k x x' →
                   x'.kept ≠ .Empty → x'.address = x.address ∧ x.kept ≠ .Empty := by
                 intro _ _ x x' hx hr hne
                 rcases hr.2.2 with ⟨h1 | h1, _⟩ | ⟨he, _, _⟩ | ⟨_, ha, _, _, t, ht⟩
                 · rw [h1] at hne ⊢; exact ⟨rfl, hne⟩
                 · rw [h1] at hne ⊢; exact ⟨rfl, hne⟩
                 · exact absurd he hne
                 · exact ⟨ha, fun he => by rw [hlookup_ea hm x hx he] at ht; cases ht⟩
               have ⟨ha1, h1ne⟩ := hstep (List.mem_of_getElem? hn1) hr1' hne1
               have ⟨ha2, h2ne⟩ := hstep (List.mem_of_getElem? hn2) hr2' hne2
               rw [ha1, ha2]; exact hlookup_nb hm i j hi hj hij n1 n2 hn1 hn2 h1ne h2ne),
             (fun n' hn' he' => by
               obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn'
               have hj8 : j < 8 := by rw [l'.neighbours.property] at hj; exact hj
               have hgj' : l'.neighbours.val[j]? = some n' := by rw [List.getElem?_eq_getElem hj, hnj]
               obtain ⟨n, hn, hrj⟩ := hslots j hj8 n' (hnb' ▸ hgj')
               dsimp only at hn
               rcases hrj.2.2 with ⟨h1 | h1, _⟩ | ⟨_, hae, _⟩ | ⟨hres, _, _, _, _⟩
               · rw [h1] at he' ⊢; exact hlookup_ea hm n (List.mem_of_getElem? hn) he'
               · rw [h1] at he' ⊢; exact hlookup_ea hm n (List.mem_of_getElem? hn) he'
               · exact hae
               · rw [hres] at he'; cases he'),
             (fun n' hn' => by
               obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn'
               have hj8 : j < 8 := by rw [l'.neighbours.property] at hj; exact hj
               have hgj' : l'.neighbours.val[j]? = some n' := by rw [List.getElem?_eq_getElem hj, hnj]
               obtain ⟨n, hn, hrj⟩ := hslots j hj8 n' (hnb' ▸ hgj')
               dsimp only at hn
               have hf0 := hlookup_fl hm n (List.mem_of_getElem? hn)
               refine ⟨Nat.le_trans hrj.2.1 (by rw [hnow']; exact hf0.1), fun t ht => ?_⟩
               rcases hrj.2.2 with ⟨h1 | h1, _⟩ | ⟨_, hae, _⟩ | ⟨_, _, hna, _, _⟩
               · rw [h1] at ht ⊢; exact hf0.2 t ht
               · rw [h1]; simp [LinkEffect.no_neighbour_eq]
               · rw [hae] at ht; cases ht
               · exact Nat.le_trans hrj.2.1 (hf0.2 t (hna ▸ ht))),
             (fun n' hn' hp' => by
               obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn'
               have hj8 : j < 8 := by rw [l'.neighbours.property] at hj; exact hj
               have hgj' : l'.neighbours.val[j]? = some n' := by rw [List.getElem?_eq_getElem hj, hnj]
               obtain ⟨n, hn, hrj⟩ := hslots j hj8 n' (hnb' ▸ hgj')
               dsimp only at hn
               rcases hrj.2.2 with ⟨h1 | h1, hbh⟩ | ⟨he, _, _⟩ | ⟨hres, _, _, _, _⟩
               · have hp0 : n.kept = .Wanted ∨ n.kept = .Unresolved := by rw [h1] at hp'; exact hp'
                 have hj_lt : j < l.neighbours_used.val := by
                   by_contra hge
                   have he := hlookup_tail hm j (by omega) hj8 n hn
                   rw [he] at hp0; rcases hp0 with h2 | h2 <;> cases h2
                 have hbh' : Link.broadcast_hop4 Effect.Places.placesMem l' n.address = ok false := by
                   have h0 := hbh (Nat.zero_le _) hj_lt
                   unfold Link.broadcast_hop4 Link.broadcast4 at h0 ⊢
                   rw [hbc_eq.1, hbc_eq.2]; exact h0
                 rw [h1]; obtain ⟨hw, hs, ha, hmc, rest⟩ := hlookup_v4 hm n (List.mem_of_getElem? hn) hp0
                 exact ⟨hw, hs, ha, hbh', hmc, rest⟩
               · have hp0 : n.kept = .Wanted ∨ n.kept = .Unresolved := by rw [h1] at hp'; exact hp'
                 have hj_lt : j < l.neighbours_used.val := by
                   by_contra hge
                   have he := hlookup_tail hm j (by omega) hj8 n hn
                   rw [he] at hp0; rcases hp0 with h2 | h2 <;> cases h2
                 have hbh' : Link.broadcast_hop4 Effect.Places.placesMem l' n.address = ok false := by
                   have h0 := hbh (Nat.zero_le _) hj_lt
                   unfold Link.broadcast_hop4 Link.broadcast4 at h0 ⊢
                   rw [hbc_eq.1, hbc_eq.2]; exact h0
                 rw [h1]; obtain ⟨hw, hs, ha, hmc, rest⟩ := hlookup_v4 hm n (List.mem_of_getElem? hn) hp0
                 exact ⟨hw, hs, ha, hbh', hmc, rest⟩
               · rw [he] at hp'; rcases hp' with h1 | h1 <;> cases h1
               · rw [hres] at hp'; rcases hp' with h1 | h1 <;> cases h1),
             (fun n hn ha0 hf hr => by rw [hnd'] at hn; rw [hmtu']; exact hlookup_v6 hm n hn ha0 hf hr)⟩ }⟩

/-- `Link::set_ipv4_broadcasts` preserves `PlacesLinkStateRel` whenever every
supplied broadcast address belongs to `View.Broadcast p`. -/
theorem places_set_ipv4_broadcasts {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l : PLink} (broadcasts : Slice U32)
    (h : PlacesLinkStateRel p set v l)
    (hbvalid : ∀ a ∈ broadcasts.val, v.Broadcast p (core.num.U32.to_be_bytes a).val) :
    ∃ l', Link.set_ipv4_broadcasts Effect.Places.placesMem l broadcasts = ok l' ∧
      PlacesLinkStateRel p set v l' :=
  places_set_ipv4_broadcasts_of_fields broadcasts h.at_port h.inv h.extra h.bare_quiet h.bare_no_lookups
    (fun heth => (h.coh heth).hint_coherent) (fun heth => (h.coh heth).neighbours_reaches)
    (fun heth => (h.coh heth).nd_failed_not_stale) h.medium_eq h.mtu_eq h.nd_mtu_eq
    h.v6_resolved_reaches h.own_inv h.untested_inv h.owed_inv h.wanted_inv h.asked_inv
    (fun heth => (h.lookup_inv heth).v4_used_tail)
    (fun heth => (h.lookup_inv heth).v4_nb_nodup)
    (fun heth => (h.lookup_inv heth).v4_empty_asked)
    (fun heth => (h.lookup_inv heth).v4_failed_le)
    (fun heth => fun n hn hp => let ⟨hw, hs, ha, _, hmc, rest⟩ := (h.lookup_inv heth).v4_lookups n hn hp; ⟨hw, hs, ha, hmc, rest⟩)
    (fun heth => (h.lookup_inv heth).v6_lookups)
    hbvalid

theorem places_nd_resolved_congr {n1 n2 : Effect.Places.PNd} (hc : n1.cache = n2.cache) (a : U128) :
    nd.Nd.resolved Effect.Places.placesMem n1 a = nd.Nd.resolved Effect.Places.placesMem n2 a := by
  unfold nd.Nd.resolved nd.Nd.entry nd.Nd.place; rw [hc]

theorem places_nd_resolved_none_of_zero_cache {l : PLink}
    (hzero : l.nd.cache.val = List.replicate 8 nd.NO_NEIGHBOUR6) (addr : U128) :
    nd.Nd.resolved Effect.Places.placesMem l.nd addr = ok none := by
  obtain ⟨at_, hplace, _⟩ := Top.places_nd_place_ok l.nd addr
  obtain ⟨hle, hfound, _⟩ := Top.places_nd_place_spec hplace
  have hat8 : at_ = 8#usize := by
    by_contra hne
    have hlt : at_.val < 8 := by have : at_.val ≠ 8 := fun h8 => hne (UScalar.eq_of_val_eq h8); omega
    obtain ⟨ha0, hmap⟩ := hfound hlt
    rw [hzero, List.getElem?_replicate, ite_eq_left hlt] at hmap
    exact ha0 ((Option.some.inj hmap).symm.trans (by simp [LinkEffect.no_neighbour6_eq]))
  subst hat8
  unfold nd.Nd.resolved nd.Nd.entry; rw [hplace, Std.bind_ok]
  change Std.bind (Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache) _) _ = _
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  have hlen8 : Slice.len l.nd.cache.to_slice = 8#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; simp only [Slice.length, Array.val_to_slice, l.nd.cache.property])
  rw [hlen8, ite_eq_left rfl, Std.bind_ok]

end RouterProofs.Contained.Link
