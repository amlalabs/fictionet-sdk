import RouterProofs.Contained.Link.PlacesEthReplace
import RouterProofs.Contained.Link.PlacesBareIpProofs
import LinkLayer.Effect.NdNew
import LinkLayer.Effect.New
import IpLayer.Top.Given.Split
import IpLayer.Top.HostAddresses
import IpLayer.Lemmas.Host.IsDirect4Loop
import FictionetRouter.Groups.interface_Port_new
import FictionetRouter.Groups.interface_Used_set_ip_addrs
import FictionetRouter.Groups.interface_Used_answer_broadcasts_loop
import FictionetRouter.Groups.kinds_may_hold

/-! # Ethernet `Link::new`, `Used::set_ip_addrs`, and `Port::new` on `Places`

Proves:
1. Unconditional Ethernet `Link::new` on `Effect.Places.routerConfig` establishing
   the full `PlacesLinkStateRel` (including all six Ethernet sync invariants).
2. `Used::set_ip_addrs` and `Port::new` link invariants for both bare IP and
   Ethernet. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv PlacesArenas)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Ethernet `Link::new` on `Effect.Places.routerConfig` -/

private theorem places_eth_array_fill_val {α : Type} {N : Usize}
    (cl : core.clone.Clone α) (a : Std.Array α N) (x : α) (hcl : cl.clone x ⦃ v' => v' = x ⦄)
    {sl filled : Slice α} {back : Slice α → Std.Array α N}
    (hmut : Array.Insts.CoreConvertAsMutSlice.as_mut a = ok (sl, back))
    (hfill : core.slice.Slice.fill cl sl x = ok filled) :
    (back filled).val = List.replicate N.val x := by
  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  obtain ⟨f1, hf1, _, hf1v⟩ := LinkStationSend.ok_of_spec (core.slice.Slice.fill.spec cl a.to_slice x hcl)
  obtain rfl := Library.ok_inj (hfill.symm.trans hf1)
  have hlen : a.to_slice.length = N.val := by simp [Slice.length, Array.val_to_slice, a.property]
  rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hf1v, List.length_replicate, hlen]), hf1v, hlen]

/-- Ethernet `Link::new` on `Effect.Places.routerConfig` unconditionally
establishes `PlacesLinkStateRel` (with all six Ethernet sync invariants) and
empty neighbour caches with zero open blockers. -/
theorem places_new_eth_full {R : Type} {p : Nat} {set : PortSet} {v : View R}
    (arenas : PlacesArenas) (station : Array U8 6#usize) (sources : Sources) (device_mtu : U32) (dm : Usize)
    (hat : v.At p set) (hfresh : PortFresh p v) (hmed : MediumMatches set.device.medium .Ethernet)
    (hst : StationMatches set station) (hdm : set.device.ip_mtu = ok dm) (hdmv : dm.val = device_mtu.val) :
    ∃ o, Link.new Effect.Places.placesMem Effect.Places.routerConfig arenas .Ethernet station sources device_mtu = ok o ∧
      ∀ l, o = some l →
        let set0 : PortSet := { set with addrs := [] }
        let v0 : View R := { v with ports := v.ports.set p (some set0) }
        PlacesLinkStateRel p set0 v0 l ∧
        l.neighbours.val = List.replicate 8 NO_NEIGHBOUR ∧
        l.nd.cache.val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
  obtain ⟨o, hnew, _⟩ := Effect.Interface.link_new_places_ok arenas .Ethernet station sources device_mtu
  refine ⟨o, hnew, fun l hl => ?_⟩; subst hl
  obtain ⟨hinv, hextra, hlmed, hladdr, hlmtu, hndmtu, _, howed, _⟩ :=
    places_link_new_bridge arenas .Ethernet station sources device_mtu hnew
  have hset_eth : set.device.medium = .Ethernet := by
    rcases hmed with ⟨he, _⟩ | ⟨_, hi⟩
    · exact he
    · cases hi
  obtain ⟨own, hhw, hownEq⟩ : ∃ own : Std.Array U8 6#usize, set.hardware = .Ethernet own ∧ l.address = own := by
    rcases hst with hip | ⟨_, own, hhw, hstEq⟩
    · rw [hset_eth] at hip; cases hip
    · exact ⟨own, hhw, hladdr.trans (Aeneas.Std.Array.ext station own hstEq)⟩
  cases LinkEffect.link_new_to_run Effect.Places.placesMem Effect.Places.routerConfig
      arenas .Ethernet station sources device_mtu (some l) hnew with
  | created _ _ _ _ _ _ hnd hnbMut hnbFill _ _ hfields =>
    obtain ⟨_, hw⟩ := LinkEffect.nd_new_to_run Effect.Places.placesMem sources.nd sources.dad
      arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 device_mtu _ hnd
    have hnb_val : l.neighbours.val = List.replicate 8 NO_NEIGHBOUR := by
      rw [hfields.neighboursEq]
      exact places_eth_array_fill_val Neighbour.Insts.CoreCloneClone arenas.neighbours NO_NEIGHBOUR (LinkLayerState.nb_clone_eq _) hnbMut hnbFill
    have hc6_val : l.nd.cache.val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
      rw [hfields.ndEq, hw.cacheEq]
      exact places_eth_array_fill_val nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6 nd.NO_NEIGHBOUR6 (LinkLayerState.nb6_clone_eq _) hw.cacheMut hw.cacheFill
    have hown0 : l.nd.own_len = 0#usize := by rw [hfields.ndEq, hw.ownLenEq]
    let set0 : PortSet := { set with addrs := [] }
    let v0 : View R := { v with ports := v.ports.set p (some set0) }
    have hat0 : v0.At p set0 := List.getElem?_set_self (List.getElem?_eq_some_iff.mp hat).1
    have hown_v0 : v0.own p = [] := by unfold View.own; rw [hat0]; rfl
    have hv6 : ∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
        nd.Nd.resolved Effect.Places.placesMem l.nd (core.num.U128.from_be_bytes a) = ok (some mac) →
        BroadcastFreeReaches p v0 a.val mac.val := fun _ _ hr => by
      rw [places_nd_resolved_none_of_zero_cache hc6_val] at hr; cases Library.ok_inj hr
    have hcoh : PlacesCacheCoherent p v0 l :=
      ⟨(fun hnz => by rw [hfields.neighbourHintEq] at hnz; exact absurd (show NeighbourHint.EMPTY.until = 0#u64 by simp [LinkEffect.empty_hint_eq]) hnz),
       (fun n hn hres => by rw [hnb_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; simp [LinkEffect.no_neighbour_eq] at hres),
       (fun _ ha _ => by rw [hfields.broadcastsLenEq, show (0#usize : Usize).val = 0 from rfl, List.take_zero] at ha; cases ha),
       (fun n hn hf => by rw [hc6_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; simp [LinkEffect.no_neighbour6_eq] at hf)⟩
    refine ⟨
      { at_port := hat0, inv := hinv, extra := hextra
        bare_quiet := (fun hip => by rw [hlmed] at hip; cases hip)
        bare_no_lookups := (fun hip => by rw [hlmed] at hip; cases hip)
        coh := fun _ => hcoh, medium_eq := Or.inr ⟨hlmed, hset_eth, own, hhw, hownEq⟩
        mtu_eq := ⟨dm, hdm, hdmv.trans (congrArg UScalar.val hlmtu.symm)⟩
        nd_mtu_eq := hndmtu.trans hlmtu.symm, v6_resolved_reaches := fun _ => hv6
        dest_reaches := fun _ hop mac hd => by
          cases hop with
          | V4 a => exact places_dest_v4_reaches_of_coherent hinv hcoh a mac hd
          | V6 a => exact places_dest_v6_reaches_of_resolved (fun a0 mac0 hr0 => broadcastFreeReaches_to_reaches rfl (hv6 a0 mac0 hr0)) a mac hd
        own_inv := fun _ =>
          { v4_own := fun _ ha => by rw [hfields.addressesLenEq, show (0#usize : Usize).val = 0 from rfl, List.take_zero] at ha; cases ha
            v4_nodup := by rw [hfields.addressesLenEq, show (0#usize : Usize).val = 0 from rfl, List.take_zero]; exact List.nodup_nil
            v4_mem := fun _ ha => by rw [hown_v0] at ha; cases ha
            v6_own := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            v6_mem := fun _ ha => by rw [hown_v0] at ha; cases ha
            v6_anycast_mem := fun s hs c hc => by
              unfold View.At at hs; rw [hat0] at hs; obtain rfl := Option.some.inj (Option.some.inj hs); cases hc
            v6_answers := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            v6_valid := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            tentative_non_anycast := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            own_nodup := fun _ _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            retrans_ms_eq := by rw [hfields.ndEq, hw.retransEq]; exact LinkEffect.retrans_timer_ms_eq
            unreachable_ms_eq := by rw [hfields.unreachableMsEq]; rfl
            receive_limit_eq := hfields.receiveLimitEq }
        untested_inv := fun _ =>
          { tentative_untested := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            tentative_tested := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            tested_in_own := fun x hx hxp => absurd hxp (hfresh.2.2.2.2.2.1 x hx)
            tested_nonce_eq := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            tentative_nonce_lt := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            duplicate_failed := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            failed_in_own := fun x hx hxp => absurd hxp (hfresh.2.2.2.2.2.2.1 x hx)
            non_duplicate_not_failed := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)
            assigned_tested := fun _ hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac) }
        owed_inv := fun _ => ⟨[], List.nil_sublist _, by unfold owedList; rw [howed]; simp⟩
        wanted_inv := fun _ =>
          { delay_wanted := fun n hn ha => by rw [hc6_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha
            probe_wanted := fun n hn ha => by rw [hc6_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha
            unicast_ns_probe := fun n hn ha => by rw [hc6_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha
            cache_valid := fun n hn ha => by rw [hc6_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha }
        asked_inv := fun _ =>
          { spacing := fun a times hsub => by
              cases times with
              | nil => simp [Link.Arp.RequestSpacing]
              | cons t _ => exact absurd rfl (hfresh.2.2.2.2.1 (p, a, t) (hsub.subset (List.mem_cons_self ..)))
            v4_backed := fun a t hm _ => absurd rfl (hfresh.2.2.2.2.1 (p, a, t) hm)
            v6_backed := fun a t hm _ => absurd rfl (hfresh.2.2.2.2.1 (p, a, t) hm)
            v4_asked_le_now := fun n hn _ ht => by
              rw [hnb_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; simp [LinkEffect.no_neighbour_eq] at ht
            v6_asked_le_now :=
              ⟨fun n hn _ ht => by rw [hc6_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; simp [LinkEffect.no_neighbour6_eq] at ht,
               by rw [hfields.ndEq, hw.nsUnheldEq]; exact LinkLayerState.NotAfter.none _⟩
            now_le_ms := by rw [hfields.nowEq]; exact Nat.zero_le _ }
        lookup_inv := fun _ =>
          { v4_used_tail := fun _ _ _ n hg => by
              have hm := List.mem_of_getElem? hg; rw [hnb_val] at hm
              obtain rfl := List.eq_of_mem_replicate hm; simp [LinkEffect.no_neighbour_eq]
            v4_nb_nodup := fun _ _ _ _ _ n1 _ hg1 _ hne1 => by
              have hm := List.mem_of_getElem? hg1; rw [hnb_val] at hm
              obtain rfl := List.eq_of_mem_replicate hm; exact absurd (by simp [LinkEffect.no_neighbour_eq]) hne1
            v4_empty_asked := fun n hn _ => by rw [hnb_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; simp [LinkEffect.no_neighbour_eq]
            v4_failed_le := fun n hn => by
              rw [hnb_val] at hn; obtain rfl := List.eq_of_mem_replicate hn
              exact ⟨by simp [LinkEffect.no_neighbour_eq], fun _ ht => by simp [LinkEffect.no_neighbour_eq] at ht⟩
            v4_lookups := fun n hn hp => by rw [hnb_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; simp [LinkEffect.no_neighbour_eq] at hp
            v6_lookups := fun n hn ha => by rw [hc6_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha } },
      hnb_val, hc6_val⟩

/-! ## 2. `Used::set_ip_addrs` and `Port::new` link invariants on `Places` -/

private theorem places_array_range_to_val {α : Type} {N : Usize} (a : Std.Array α N) (n : Usize) (hn : n.val ≤ N.val) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := n } = ok s ∧ s.val = a.val.take n.val := by
  have hl : n.val ≤ a.to_slice.length := by simp [a.property]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq, exists_eq_left']
  simp [Array.to_slice, List.slice]

theorem places_used_replace_preserves {D : Type} {P : PLink → Prop} {now : U64}
    (hstep : ∀ l call ans l', P l → Link.call Effect.Places.placesMem l now call = ok (ans, l') → P l')
    {self after : interface.Used D} {own : fictionet_layer_ip.given.GivenAddrs}
    (h0 : P self.link) (hrun : interface.Used.replace self now own = ok after) : P after.link := by
  have hwd : ∀ {u1 u2 : interface.Used D} {addr : fictionet_core.addresses.Address},
      P u1.link → interface.Used.withdraw u1 now addr = ok u2 → P u2.link := by
    intro u1 u2 addr hp hw; unfold interface.Used.withdraw at hw
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hw; obtain ⟨⟨_, _⟩, hc, h2⟩ := Library.bind_ok_inv h1
    simp only [uncurry_apply_pair] at h2; obtain rfl := Library.ok_inj h2; exact hstep _ _ _ _ hp hc
  have hins : ∀ {u1 u2 : interface.Used D} {addr : fictionet_core.addresses.Address} {any : Bool},
      P u1.link → interface.Used.install u1 now addr any = ok u2 → P u2.link := by
    intro u1 u2 addr any hp hi; unfold interface.Used.install at hi
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hi; obtain ⟨⟨_, _⟩, hc, h2⟩ := Library.bind_ok_inv h1
    simp only [uncurry_apply_pair] at h2; obtain rfl := Library.ok_inj h2; exact hstep _ _ _ _ hp hc
  have hl0 : ∀ (old new : Slice IpCidr) (k : Nat) (u1 u2 : interface.Used D) (at_ : Usize),
      Usize.max - at_.val = k → P u1.link → interface.Used.replace_loop0 u1 now old new at_ = ok u2 → P u2.link := by
    intro old new k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u1 u2 at_ hk hp hr; subst hk; rw [interface.Used.replace_loop0.eq_def] at hr; dsimp only at hr
      by_cases hlt : at_ < Slice.len old
      · rw [ite_eq_left hlt] at hr; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨s1, hs1, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨s2, hs2, h6⟩ := Library.bind_ok_inv h5
        obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len old) hlt; rw [hat1, bind_ok] at h6
        have hp1 : P s1.link := by
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs1; exact hwd hp hs1
          | true => simp only [↓reduceIte] at hs1; obtain rfl := Library.ok_inj hs1; exact hp
        have hp2 : P s2.link := by
          cases o with
          | none => obtain rfl := Library.ok_inj hs2; exact hp1
          | some _ =>
            dsimp only at hs2; obtain ⟨b1, _, h7⟩ := Library.bind_ok_inv hs2
            cases b1 with
            | true => simp only [↓reduceIte] at h7; obtain rfl := Library.ok_inj h7; exact hp1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h7; obtain ⟨b2, _, h8⟩ := Library.bind_ok_inv h7
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h8; exact hwd hp1 h8
              | true => simp only [↓reduceIte] at h8; obtain rfl := Library.ok_inj h8; exact hp1
        exact ih (Usize.max - at1.val) (by scalar_tac) s2 u2 at1 rfl hp2 h6
      · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact hp
  have hl1 : ∀ (old new : Slice IpCidr) (k : Nat) (u1 u2 : interface.Used D) (at_ : Usize),
      Usize.max - at_.val = k → P u1.link → interface.Used.replace_loop1 u1 now old new at_ = ok u2 → P u2.link := by
    intro old new k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u1 u2 at_ hk hp hr; subst hk; rw [interface.Used.replace_loop1.eq_def] at hr; dsimp only at hr
      by_cases hlt : at_ < Slice.len new
      · rw [ite_eq_left hlt] at hr; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨b1, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨s1, hs1, h6⟩ := Library.bind_ok_inv h5
        obtain ⟨o, _, h7⟩ := Library.bind_ok_inv h6; obtain ⟨s2, hs2, h8⟩ := Library.bind_ok_inv h7
        obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len new) hlt; rw [hat1, bind_ok] at h8
        have hp1 : P s1.link := by
          cases hc : ((¬ b) && (¬ b1)) with
          | false => rw [hc] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1; obtain rfl := Library.ok_inj hs1; exact hp
          | true => rw [hc] at hs1; simp only [↓reduceIte] at hs1; exact hins hp hs1
        have hp2 : P s2.link := by
          cases o with
          | none => obtain rfl := Library.ok_inj hs2; exact hp1
          | some _ =>
            dsimp only at hs2; obtain ⟨b2, _, h9⟩ := Library.bind_ok_inv hs2
            cases b2 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h9; exact hins hp1 h9
            | true => simp only [↓reduceIte] at h9; obtain rfl := Library.ok_inj h9; exact hp1
        exact ih (Usize.max - at1.val) (by scalar_tac) s2 u2 at1 rfl hp2 h8
      · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact hp
  unfold interface.Used.replace at hrun
  obtain ⟨old, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨new, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨u1, hr0, h3⟩ := Library.bind_ok_inv h2; obtain ⟨u2, hr1, h4⟩ := Library.bind_ok_inv h3
  obtain rfl := Library.ok_inj h4
  exact hl1 old new _ u1 u2 0#usize rfl (hl0 old new _ self u1 0#usize rfl h0 hr0) hr1

private theorem places_directed_broadcastOf (o : Array U8 4#usize) (n : U8) (m : U32)
    (hn : n.val < 31) (hm : m.bv = IpLayerHost.maskOf n.val) :
    BroadcastOf o.val n.val (core.num.U32.to_be_bytes (core.num.U32.from_be_bytes o ||| ~~~m)).val := by
  set b : U32 := core.num.U32.from_be_bytes o ||| ~~~m
  have hlenA : (core.num.U32.to_be_bytes b).val.length = 4 := (core.num.U32.to_be_bytes b).property
  have hx : (core.num.U32.from_be_bytes o).bv.toNat = Wire.beNat o.val := CodecMeaning.u32_from_be_bytes o
  have hy : b.bv.toNat = Wire.beNat (core.num.U32.to_be_bytes b).val := by
    have h := CodecMeaning.u32_from_be_bytes (core.num.U32.to_be_bytes b); rwa [AddressOctets.u32_from_to] at h
  have hmask : ∀ i, (IpLayerHost.maskOf n.val).getLsbD i = decide (32 - n.val ≤ i ∧ i < 32) := fun i => by
    unfold IpLayerHost.maskOf RfcFormIpReading.ipMask4
    by_cases h0 : n.val = 0
    · rw [h0]; simp only [↓reduceIte, BitVec.getLsbD_zero]; exact (decide_eq_false (by omega)).symm
    · simp only [h0, show ¬ (32 ≤ n.val) by omega, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
      by_cases hi1 : i < 32
      · by_cases hi2 : 32 - n.val ≤ i
        · simp [hi1, hi2, show ¬ i < 32 - n.val by omega, show i - (32 - n.val) < 32 by omega]
        · simp [hi1, hi2, show i < 32 - n.val by omega]
      · simp [hi1]
  have hdiv : b.bv.toNat / 2 ^ (32 - n.val) = (core.num.U32.from_be_bytes o).bv.toNat / 2 ^ (32 - n.val) := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    show ((core.num.U32.from_be_bytes o).bv ||| ~~~m.bv).getLsbD (32 - n.val + i) = (core.num.U32.from_be_bytes o).bv.getLsbD (32 - n.val + i)
    rw [BitVec.getLsbD_or, BitVec.getLsbD_not, hm, hmask]
    by_cases hi : 32 - n.val + i < 32 <;> simp [hi, show 32 - n.val ≤ 32 - n.val + i by omega]
  have hmod : b.bv.toNat % 2 ^ (32 - n.val) = 2 ^ (32 - n.val) - 1 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    show (((core.num.U32.from_be_bytes o).bv ||| ~~~m.bv).getLsbD i && decide (i < 32 - n.val)) = decide (i < 32 - n.val)
    rw [BitVec.getLsbD_or, BitVec.getLsbD_not, hm, hmask]
    by_cases hi : i < 32 - n.val
    · simp [hi, show i < 32 by omega, show ¬ (32 - n.val ≤ i) by omega]
    · simp [hi]
  refine ⟨hlenA, hn, ?_, Or.inl (hy ▸ hmod)⟩
  have hltA : Wire.beNat (core.num.U32.to_be_bytes b).val < 2 ^ 32 := by rw [← hy]; exact b.bv.isLt
  have hltO : Wire.beNat o.val < 2 ^ 32 := by rw [← hx]; exact (core.num.U32.from_be_bytes o).bv.isLt
  have hlenO : o.val.length = 4 := o.property
  refine ⟨hlenO.trans hlenA.symm, ?_⟩
  simp only [FictionetSpec.Router.Route.covers, hlenA, show 8 * 4 = 32 from rfl,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltO]
  exact ⟨by omega, by rw [← hx, ← hy]; exact hdiv⟩

private theorem places_answer_broadcasts_loop_valid (v4 : Slice fictionet_layer_ip.Cidr4) (P : U32 → Prop)
    (hv4 : ∀ c ∈ v4.val, c.prefix.val < 31 → ∀ m : U32, m.bv = IpLayerHost.maskOf c.prefix.val → P (c.address ||| ~~~m)) :
    ∀ (k : Nat) (bcasts bcasts' : Array U32 4#usize) (count count' at_ : Usize),
      (Slice.len v4).val - at_.val ≤ k → count.val ≤ 4 → (∀ x ∈ bcasts.val.take count.val, P x) →
      interface.Used.answer_broadcasts_loop v4 bcasts count at_ = ok (bcasts', count') →
      count'.val ≤ 4 ∧ ∀ x ∈ bcasts'.val.take count'.val, P x := by
  intro k; induction k with
  | zero =>
    intro bcasts bcasts' count count' at_ hk hc hpre hrun
    rw [interface.Used.answer_broadcasts_loop.eq_def] at hrun; simp only [lift, bind_ok] at hrun
    have hnot : ¬ (((at_ < Slice.len v4) && (count < Slice.len bcasts.to_slice)) = true) := fun h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; have : at_.val < (Slice.len v4).val := h.1; omega
    rw [ite_eq_right hnot] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun; exact ⟨hc, hpre⟩
  | succ k ih =>
    intro bcasts bcasts' count count' at_ hk hc hpre hrun
    rw [interface.Used.answer_broadcasts_loop.eq_def] at hrun; simp only [lift, bind_ok] at hrun
    by_cases hcond : ((at_ < Slice.len v4) && (count < Slice.len bcasts.to_slice)) = true
    · rw [ite_eq_left hcond] at hrun
      have hboth : at_ < Slice.len v4 ∧ count < Slice.len bcasts.to_slice := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hcond
      have hat_s : at_.val < (Slice.len v4).val := hboth.1
      have hat_lt : at_.val < v4.val.length := by rwa [Slice.len_val] at hat_s
      have hcnt_lt : count.val < 4 := by
        have hlen4 : (Slice.len bcasts.to_slice).val = 4 := by rw [Slice.len_val, Slice.length, Array.val_to_slice, bcasts.property]; rfl
        have : count.val < (Slice.len bcasts.to_slice).val := hboth.2; omega
      obtain ⟨c, hc_idx, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨c0, hc0, hc0v⟩ := Library.ok_of_spec (Slice.index_usize_spec v4 at_ hat_lt); obtain rfl := Library.ok_inj (hc_idx.symm.trans hc0)
      have hc_mem : c ∈ v4.val := by rw [hc0v]; exact List.getElem_mem hat_lt
      obtain ⟨⟨bcasts1, count1⟩, hstep, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
      obtain ⟨hc1, hpre1⟩ : count1.val ≤ 4 ∧ ∀ x ∈ bcasts1.val.take count1.val, P x := by
        by_cases hp : c.prefix < 31#u8
        · rw [ite_eq_left hp] at hstep
          obtain ⟨m, hm, hstep⟩ := Library.bind_ok_inv hstep; obtain ⟨m0, hm0, hm0bv⟩ := Library.ok_of_spec (IpLayerHost.mask4_spec c.prefix)
          obtain rfl := Library.ok_inj (hm.symm.trans hm0); obtain ⟨a, ha, hstep⟩ := Library.bind_ok_inv hstep
          obtain ⟨a0, ha0, ha0v⟩ := Library.ok_of_spec (Array.update_spec bcasts count (c.address ||| ~~~m) (by simpa [bcasts.property] using hcnt_lt))
          obtain rfl := Library.ok_inj (ha.symm.trans ha0); obtain ⟨count2, hcnt2, hstep⟩ := Library.bind_ok_inv hstep
          obtain ⟨c2, hc2, hc2v⟩ := Library.ok_of_spec (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
          obtain rfl := Library.ok_inj (hcnt2.symm.trans hc2)
          have hc2_eq : count2.val = count.val + 1 := by rw [hc2v]; rfl
          have ha_val : a.val = bcasts.val.set count.val (c.address ||| ~~~m) := by simp [ha0v]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hstep
          refine ⟨by omega, fun x hx => ?_⟩
          rw [hc2_eq, ha_val, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
            List.getElem?_set_self (by rw [bcasts.property]; exact hcnt_lt), Option.toList_some, List.mem_append, List.mem_singleton] at hx
          exact hx.elim (hpre x) (fun hx => hx.symm ▸ hv4 c hc_mem hp m hm0bv)
        · rw [ite_eq_right hp] at hstep; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hstep; exact ⟨hc, hpre⟩
      obtain ⟨at1, hat1, hrec⟩ := Library.bind_ok_inv hrun; obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len v4) hat_s
      obtain rfl := Library.ok_inj (hat1.symm.trans hnxt); exact ih bcasts1 bcasts' count1 count' at1 (by omega) hc1 hpre1 hrec
    · rw [ite_eq_right hcond] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun; exact ⟨hc, hpre⟩

/-- `Used::set_ip_addrs` establishes `PlacesLinkStateRel` at port `p : Nat` on any
target view `v'` whose port `p` is updated to `{ set with addrs := ipAddrs.val }`,
whose traffic/lookup lists match `v`, and whose `untested` preserves `v.untested`
and includes every newly added own address on port `p`. -/
theorem places_used_set_ip_addrs_link_at {D R : Type} {p : Nat} {set : PortSet} {v v' : View R}
    {used used1 : interface.Used D} {now : U64} {ipAddrs : Slice IpCidr}
    (hown_old : List.Forall₂ Ways.CidrMatch used.own.list set.addrs)
    (h : PlacesLinkStateRel p set v used.link)
    (hports' : v'.ports = v.ports.set p (some { set with addrs := ipAddrs.val }))
    (hheard' : v'.heard = v.heard) (howed' : v'.owed = v.owed)
    (hwanted' : v'.wanted = v.wanted) (hasked' : v'.asked = v.asked) (hlookups' : v'.lookups = v.lookups)
    (hms_le : v.ms ≤ v'.ms) (hnow_le : now.val ≤ v'.ms)
    (hunt_keep : ∀ a, a ∈ v'.own p → (p, a) ∈ v.untested → (p, a) ∈ v'.untested)
    (hunt_new : ∀ a, a ∈ v'.own p → a ∉ v.own p → (p, a) ∈ v'.untested)
    (htest_iff : ∀ a t optN, (p, a, t, optN) ∈ v'.tested ↔ a ∈ v'.own p ∧ (p, a, t, optN) ∈ v.tested)
    (hfail_iff : ∀ a, (p, a) ∈ v'.failed ↔ a ∈ v'.own p ∧ (p, a) ∈ v.failed)
    (hrun : interface.Used.set_ip_addrs used now ipAddrs = ok (true, used1)) :
    PlacesLinkStateRel p { set with addrs := ipAddrs.val } v' used1.link := by
  let set' : PortSet := { set with addrs := ipAddrs.val }
  have hat' : v'.At p set' := by
    change v'.ports[p]? = some (some set'); rw [hports']
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h.at_port).1
  unfold interface.Used.set_ip_addrs at hrun
  by_cases hgt : 8 < ipAddrs.length
  · rw [(IpGiven.given_addrs_of_spec ipAddrs).1 hgt, bind_ok] at hrun; dsimp only at hrun; cases (Library.ok_pair_inj hrun).1
  · obtain ⟨own, hown, _, hlist⟩ := (IpGiven.given_addrs_of_spec ipAddrs).2 (by omega)
    obtain ⟨v4, n4, v6, n6, hsplit, hv4_take, _, _, hv6_take, _, _⟩ := IpGiven.given_addrs_split_spec own
    rw [hown, bind_ok] at hrun; dsimp only at hrun; rw [hsplit, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
    obtain ⟨dis, hdis, h1⟩ := Library.bind_ok_inv hrun
    by_cases hbad : ((n4 > fictionet_layer_link.memory.Config.DEFAULT.addresses || n6 > fictionet_layer_link.memory.Config.DEFAULT.addresses6) || (n6 > 0#usize && dis)) = true
    · rw [ite_eq_left hbad] at h1; cases (Library.ok_pair_inj h1).1
    · rw [ite_eq_right hbad] at h1
      have hn4_le4 : n4.val ≤ 4 := by
        simp only [fictionet_layer_link.memory.Config.DEFAULT, fictionet_layer_link.ADDRESSES] at hbad; scalar_tac
      have hn6_le4 : n6.val ≤ 4 := by
        simp only [fictionet_layer_link.memory.Config.DEFAULT, fictionet_layer_link.nd.ADDRESSES6] at hbad; scalar_tac
      have hn4 : n4.val ≤ 8 := by omega
      have hn6 : n6.val ≤ 8 := by omega
      obtain ⟨s4, hs4, hs4_val⟩ := places_array_range_to_val v4 n4 hn4; obtain ⟨s6, hs6, hs6_val⟩ := places_array_range_to_val v6 n6 hn6
      rw [hs4, bind_ok, hs6, bind_ok] at h1; obtain ⟨b1, hmay_hold, h2⟩ := Library.bind_ok_inv h1
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2; cases (Library.ok_pair_inj h2).1
      | true =>
        simp only [↓reduceIte] at h2; obtain ⟨self1, hrep, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨self2, hbcast, h4⟩ := Library.bind_ok_inv h3; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4
        unfold interface.Used.answer_broadcasts at hbcast
        obtain ⟨⟨bcasts1, cnt⟩, hloop, hb1⟩ := Library.bind_ok_inv hbcast; simp only [uncurry_apply_pair] at hb1
        obtain ⟨bcast, hidx, hb2⟩ := Library.bind_ok_inv hb1; obtain ⟨l', hsetb, hb3⟩ := Library.bind_ok_inv hb2
        obtain rfl := Library.ok_inj hb3
        have hv4_mem : ∀ c ∈ s4.val, ∃ c0 ∈ set'.addrs, ∃ o : Array U8 4#usize,
            c0.address = .V4 o ∧ c.address = core.num.U32.from_be_bytes o ∧ c.prefix = c0.length := by
          intro c hc_s4; rw [hs4_val, hv4_take, hlist] at hc_s4; unfold IpGiven.fours at hc_s4
          obtain ⟨c0, hc0, hmap⟩ := List.mem_filterMap.mp hc_s4
          cases haddr : c0.address with
          | V4 o => rw [haddr] at hmap; dsimp only at hmap; obtain rfl := Option.some.inj hmap; exact ⟨c0, hc0, o, haddr, rfl, rfl⟩
          | V6 _ => rw [haddr] at hmap; cases hmap
        obtain ⟨hcnt_le, hvalid⟩ := places_answer_broadcasts_loop_valid s4
          (fun a => v'.Broadcast p (core.num.U32.to_be_bytes a).val)
          (fun c hc hp_lt m hmbv => by
            obtain ⟨c0, hc0, o, haddr, hca, hcp⟩ := hv4_mem c hc
            refine ⟨o.val, c0.length.val, ⟨set', hat', c0, hc0, by rw [haddr]; rfl, rfl⟩, ?_⟩
            rw [hca]; exact places_directed_broadcastOf o c0.length m (hcp ▸ hp_lt) (hcp ▸ hmbv))
          (Slice.len s4).val (Array.repeat 4#usize 0#u32) bcasts1 0#usize cnt 0#usize
          (by omega) (by decide) (fun _ hx => by rw [show (0#usize : Usize).val = 0 from rfl, List.take_zero] at hx; cases hx) hloop
        obtain ⟨bcast0, hbcast0, hbcast0_val⟩ := places_array_range_to_val bcasts1 cnt hcnt_le
        obtain rfl := Library.ok_inj (hidx.symm.trans hbcast0)
        cases hm : used.link.medium with
        | Ip =>
          let v0 : View R := { v with ports := [some set'], lookups := [] }
          have hset_ip : set'.device.medium = .Ip := by
            rcases h.medium_eq with ⟨_, hs⟩ | ⟨he, _⟩
            · exact hs
            · rw [hm] at he; cases he
          have hrel0 : PlacesLinkStateRel 0 set' v0 used.link ∧ used.link.medium = .Ip :=
            ⟨{ at_port := rfl, inv := h.inv, extra := h.extra, bare_quiet := h.bare_quiet,
               bare_no_lookups := (fun _ _ hlk => by cases hlk),
               coh := (fun heth => by rw [hm] at heth; cases heth), medium_eq := h.medium_eq, mtu_eq := h.mtu_eq,
               nd_mtu_eq := h.nd_mtu_eq, v6_resolved_reaches := (fun heth => by rw [hm] at heth; cases heth),
               dest_reaches := (fun heth => by rw [hm] at heth; cases heth),
               own_inv := (fun heth => by rw [hm] at heth; cases heth),
               untested_inv := (fun heth => by rw [hm] at heth; cases heth),
               owed_inv := (fun heth => by rw [hm] at heth; cases heth),
               wanted_inv := (fun heth => by rw [hm] at heth; cases heth),
               asked_inv := (fun heth => by rw [hm] at heth; cases heth),
               lookup_inv := (fun heth => by rw [hm] at heth; cases heth) }, hm⟩
          obtain ⟨hrel1_0, hlip1⟩ := places_used_replace_preserves
            (P := fun l => PlacesLinkStateRel 0 set' v0 l ∧ l.medium = .Ip)
            (fun l call ans l2 ⟨hl, hlip⟩ hc => by
              obtain ⟨_, l0, hc0, hr0⟩ := places_call_bare_ip (p := 0#usize) (set' := set') now call hl hlip rfl rfl
              obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hc.symm.trans hc0)
              have hl2ip : l2.medium = .Ip := by
                rcases hr0.medium_eq with ⟨hi, _⟩ | ⟨_, he, _⟩
                · exact hi
                · rw [hset_ip] at he; cases he
              exact ⟨
                { at_port := rfl, inv := hr0.inv, extra := hr0.extra, bare_quiet := hr0.bare_quiet,
                  bare_no_lookups := (fun _ _ hlk => by cases hlk),
                  coh := (fun heth => by rw [hl2ip] at heth; cases heth), medium_eq := hr0.medium_eq, mtu_eq := hr0.mtu_eq,
                  nd_mtu_eq := hr0.nd_mtu_eq, v6_resolved_reaches := (fun heth => by rw [hl2ip] at heth; cases heth),
                  dest_reaches := (fun heth => by rw [hl2ip] at heth; cases heth),
                  own_inv := (fun heth => by rw [hl2ip] at heth; cases heth),
                  untested_inv := (fun heth => by rw [hl2ip] at heth; cases heth),
                  owed_inv := (fun heth => by rw [hl2ip] at heth; cases heth),
                  wanted_inv := (fun heth => by rw [hl2ip] at heth; cases heth),
                  asked_inv := (fun heth => by rw [hl2ip] at heth; cases heth),
                  lookup_inv := (fun heth => by rw [hl2ip] at heth; cases heth) },
                hl2ip⟩)
            hrel0 hrep
          have hrel1 : PlacesLinkStateRel p set' v' self1.link :=
            { at_port := hat', inv := hrel1_0.inv, extra := hrel1_0.extra, bare_quiet := hrel1_0.bare_quiet,
              bare_no_lookups := fun _ => hlookups' ▸ h.bare_no_lookups hm,
              coh := (fun heth => by rw [hlip1] at heth; cases heth), medium_eq := hrel1_0.medium_eq, mtu_eq := hrel1_0.mtu_eq,
              nd_mtu_eq := hrel1_0.nd_mtu_eq, v6_resolved_reaches := (fun heth => by rw [hlip1] at heth; cases heth),
              dest_reaches := (fun heth => by rw [hlip1] at heth; cases heth),
              own_inv := (fun heth => by rw [hlip1] at heth; cases heth),
              untested_inv := (fun heth => by rw [hlip1] at heth; cases heth),
              owed_inv := (fun heth => by rw [hlip1] at heth; cases heth),
              wanted_inv := (fun heth => by rw [hlip1] at heth; cases heth),
              asked_inv := (fun heth => by rw [hlip1] at heth; cases heth),
              lookup_inv := (fun heth => by rw [hlip1] at heth; cases heth) }
          obtain ⟨l0, hsetb0, hrel_f⟩ := places_set_ipv4_broadcasts bcast hrel1 (fun a ha => hvalid a (hbcast0_val ▸ ha))
          obtain rfl := Library.ok_inj (hsetb.symm.trans hsetb0); exact hrel_f
        | Ethernet =>
          have hfours_len : (IpGiven.fours set'.addrs).length ≤ 4 := by
            have h1 := congrArg List.length hv4_take
            have hv4l : v4.val.length = 8 := v4.property
            rw [hlist, List.length_take, hv4l, Nat.min_eq_left hn4] at h1
            have : (IpGiven.fours set'.addrs).length = n4.val := h1.symm
            omega
          have hsixes_eq : (IpGiven.sixes set'.addrs).length = n6.val := by
            have h1 := congrArg List.length hv6_take
            have hv6l : v6.val.length = 8 := v6.property
            rw [hlist, List.length_take, hv6l, Nat.min_eq_left hn6] at h1
            exact h1.symm
          have hmtu_v6 : 0 < (IpGiven.sixes set'.addrs).length → 1280 ≤ used.link.device_mtu.val := fun hpos => by
            have hdis_f : dis = false := by
              cases hdv : dis with
              | false => rfl
              | true =>
                exfalso; apply hbad
                have hn6_pos : (n6 > 0#usize) = true := by scalar_tac
                simp [hn6_pos, hdv]
            unfold Link.ipv6_disabled at hdis; rw [hdis_f] at hdis
            have hnot_lt : ¬ (used.link.device_mtu < nd.MIN_LINK_MTU) := of_decide_eq_false (Library.ok_inj hdis)
            have h1280 : nd.MIN_LINK_MTU.val = 1280 := by rw [LinkEffect.min_link_mtu_eq]; rfl
            scalar_tac
          have hv6_valid : ∀ c ∈ set'.addrs, ∀ o : Std.Array U8 16#usize, c.address = .V6 o →
              let a := core.num.U128.from_be_bytes o
              a ≠ 0#u128 ∧ a ≠ 1#u128 ∧ (core.num.U128.to_be_bytes a).val.getD 0 0#u8 ≠ 255#u8 := by
            unfold kinds.may_hold at hmay_hold
            obtain ⟨ans, hans, hiff⟩ := IpLayerTop.addrs_valid_answers _ s4 s6
            obtain rfl := Library.ok_inj (hmay_hold.symm.trans hans)
            have hnot_bad : ∀ c6 ∈ s6.val, ¬ IpLayerTop.NotForHosts6 c6 := fun c6 hc6 hnf => by
              cases hiff.mpr (Or.inr ⟨c6, hc6, hnf⟩)
            intro c hc o hco
            let c6 : fictionet_layer_ip.Cidr6 := ⟨core.num.U128.from_be_bytes o, c.length⟩
            have hc6_mem : c6 ∈ s6.val := by
              rw [hs6_val, hv6_take, hlist]
              exact List.mem_filterMap.mpr ⟨c, hc, by simp [hco, c6]⟩
            have hok6 := hnot_bad c6 hc6_mem
            unfold IpLayerTop.NotForHosts6 at hok6; dsimp only [c6] at hok6
            have hne0 : core.num.U128.from_be_bytes o ≠ 0#u128 := fun h0 =>
              hok6 (Or.inr (Or.inl (by rw [h0]; decide)))
            have hne1 : core.num.U128.from_be_bytes o ≠ 1#u128 := fun h1 =>
              hok6 (Or.inr (Or.inl (by rw [h1]; decide)))
            have hnmc : (core.num.U128.to_be_bytes (core.num.U128.from_be_bytes o)).val.getD 0 0#u8 ≠ 255#u8 := fun h255 => by
              apply hok6; right; right
              rw [CodecMeaning.u128_to_be_bytes] at h255
              have hbyte0 : ((Wire.beBytes 16 (core.num.U128.from_be_bytes o).val).getD 0 0#u8).val =
                  ((core.num.U128.from_be_bytes o).val / 2 ^ 120) % 256 := by
                simp [Wire.beBytes, Wire.byte]; exact BitVec.toNat_ofNat _ 8
              have hlt128 : (core.num.U128.from_be_bytes o).val < 2 ^ 128 := by
                have := (core.num.U128.from_be_bytes o).hBounds; simp [UScalarTy.numBits] at this; exact this
              have h255v : ((Wire.beBytes 16 (core.num.U128.from_be_bytes o).val).getD 0 0#u8).val = 255 := congrArg UScalar.val h255
              omega
            exact ⟨hne0, hne1, hnmc⟩
          obtain ⟨hi1, hx1, hb1, hown1, hunt1, howed1, hnow1⟩ := places_used_replace_eth h.at_port hat'
            hheard' howed' hunt_keep hunt_new htest_iff hfail_iff hms_le h.inv h.extra hm (cidrMatch_list_eq hown_old) hlist
            hfours_len (hsixes_eq ▸ hn6_le4) hmtu_v6 hv6_valid (h.own_inv hm) (h.untested_inv hm) (h.owed_inv hm)
            (Nat.le_trans (h.asked_inv hm).now_le_ms hms_le) hnow_le hrep
          have hcoh0 := h.coh hm; have hw0 := h.wanted_inv hm; have ha0 := h.asked_inv hm; have hl0 := h.lookup_inv hm
          have hbfr_conv : ∀ {a mac}, BroadcastFreeReaches p v a mac → BroadcastFreeReaches p v' a mac := by
            intro a mac hr
            rcases hr with h1 | h2 | h3 | ⟨f, hf, hcl⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨f, hheard' ▸ hf, hcl⟩))
          obtain ⟨l0, hsetb0, hrel0⟩ := places_set_ipv4_broadcasts_of_fields bcast hat' hi1 hx1
            (fun hip => by rw [hb1.medium] at hip; cases hip)
            (fun hip => by rw [hb1.medium] at hip; cases hip)
            (fun _ => by unfold HintCoherent; rw [hb1.neighbours, hb1.neighbour_hint]; exact hcoh0.hint_coherent)
            (fun _ n hn hres hlt => by rw [hb1.neighbours] at hn; exact hbfr_conv (hcoh0.neighbours_reaches n hn hres (Nat.lt_of_le_of_lt hb1.now_ge hlt)))
            (fun _ => by rw [hb1.nd_cache]; exact hcoh0.nd_failed_not_stale)
            (by rw [hb1.medium, hb1.address]; exact h.medium_eq.imp (fun ⟨h1, h2⟩ => ⟨(by rw [hm] at h1; cases h1), h2⟩) (fun ⟨_, h2, h3⟩ => ⟨rfl, h2, h3⟩))
            (by rw [hb1.device_mtu]; exact h.mtu_eq)
            (by rw [hb1.nd_link_mtu, hb1.device_mtu]; exact h.nd_mtu_eq)
            (fun _ a mac hr => hbfr_conv (h.v6_resolved_reaches hm a mac (by rw [places_nd_resolved_congr hb1.nd_cache] at hr; exact hr)))
            (fun _ => hown1) (fun _ => hunt1) (fun _ => howed1)
            (fun _ => ⟨by rw [hb1.nd_cache, hwanted']; exact hw0.delay_wanted,
                       by rw [hb1.nd_cache, hwanted']; exact hw0.probe_wanted,
                       by rw [hb1.nd_cache]; exact hw0.unicast_ns_probe,
                       by rw [hb1.nd_cache]; exact hw0.cache_valid⟩)
            (fun _ => ⟨hasked' ▸ ha0.spacing,
                       fun a t hmem h4 => (ha0.v4_backed a t (hasked' ▸ hmem) h4).elim
                         (fun hle => Or.inl (Nat.le_trans hle hb1.now_ge))
                         (fun hex => Or.inr (by rw [hb1.neighbours]; exact hex)),
                       fun a t hmem h16 => (ha0.v6_backed a t (hasked' ▸ hmem) h16).elim
                         (fun hle => Or.inl (Nat.le_trans hle hb1.now_ge))
                         (fun hex => Or.inr (by rw [hb1.nd_cache, hb1.nd_ns_unheld]; exact hex)),
                       fun n hn t ht => Nat.le_trans (ha0.v4_asked_le_now n (hb1.neighbours ▸ hn) t ht) hb1.now_ge,
                       ⟨fun n hn t ht => Nat.le_trans (ha0.v6_asked_le_now.1 n (hb1.nd_cache ▸ hn) t ht) hb1.now_ge,
                        hb1.nd_ns_unheld ▸ ha0.v6_asked_le_now.2.mono hb1.now_ge⟩,
                       hnow1⟩)
            (fun _ => by rw [hb1.neighbours, hb1.neighbours_used]; exact hl0.v4_used_tail)
            (fun _ => by rw [hb1.neighbours]; exact hl0.v4_nb_nodup)
            (fun _ => by rw [hb1.neighbours]; exact hl0.v4_empty_asked)
            (fun _ n hn => by
              rw [hb1.neighbours] at hn
              have hf0 := hl0.v4_failed_le n hn
              exact ⟨Nat.le_trans hf0.1 (Nat.add_le_add_right hb1.now_ge _), hf0.2⟩)
            (fun _ n hn hp => by
              rw [hb1.neighbours] at hn
              obtain ⟨hw, hs, ha, _, hmc, lk, hlk, rest⟩ := hl0.v4_lookups n hn hp
              exact ⟨hw, hs, ha, hmc, lk, hlookups' ▸ hlk, rest⟩)
            (fun _ n hn ha0' hf hr => by
              rw [hb1.nd_cache] at hn; rw [hb1.device_mtu]
              obtain ⟨hs, hn1, hn2, hmc, lk, hlk, rest⟩ := hl0.v6_lookups n hn ha0' hf hr
              exact ⟨hs, hn1, hn2, hmc, lk, hlookups' ▸ hlk, rest⟩)
            (fun a ha => hvalid a (hbcast0_val ▸ ha))
          obtain rfl := Library.ok_inj (hsetb.symm.trans hsetb0); exact hrel0

/-- Exact `PortConfigContract.used_set_ip_addrs_link` discharge for concrete
router `Places` links (unconditional on bare IP; isolates only the live
anycast-source bug on Ethernet). -/
theorem places_used_set_ip_addrs_link {D R : Type} {p : Usize} {set : PortSet} {v : View R}
    {used used1 : interface.Used D} {now : U64} {ipAddrs : Slice IpCidr}
    (hown_old : List.Forall₂ Ways.CidrMatch used.own.list set.addrs)
    (h : PlacesLinkStateRel p.val set v used.link) (hnow : now.val = v.ms)
    (hrun : interface.Used.set_ip_addrs used now ipAddrs = ok (true, used1)) :
    PlacesLinkStateRel p.val { set with addrs := ipAddrs.val }
      (v.set p (some { set with addrs := ipAddrs.val })) used1.link :=
  places_used_set_ip_addrs_link_at hown_old h rfl rfl rfl rfl rfl rfl (le_refl _) (by rw [hnow]; exact le_refl _)
    (fun a ha_in ha => List.mem_append_left _ (List.mem_filter.mpr ⟨ha, by simp only [View.set, View.own] at ha_in ⊢; simp [ha_in]⟩))
    (fun a ha hnot => List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [hnot]⟩, rfl⟩))
    (fun a t optN => by
      simp only [View.set, View.own, List.mem_filter, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem]
      constructor
      · rintro ⟨hm, hne | hown⟩
        · exact absurd rfl hne
        · exact ⟨hown, hm⟩
      · rintro ⟨hown, hm⟩; exact ⟨hm, Or.inr hown⟩)
    (fun a => by
      simp only [View.set, View.own, List.mem_filter, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem]
      constructor
      · rintro ⟨hm, hne | hown⟩
        · exact absurd rfl hne
        · exact ⟨hown, hm⟩
      · rintro ⟨hown, hm⟩; exact ⟨hm, Or.inr hown⟩)
    hrun

/-- Exact `PortConfigContract.port_new_link` discharge for concrete router
`Places` links (both bare IP and Ethernet). -/
theorem places_port_new_link {D R : Type} {driver : fictionet_stack.device.Device D}
    {p : Nat} {device : D} {set : PortSet} {addrs : Slice IpCidr}
    {port : interface.Port (Recorded D)} {used : interface.Used (Recorded D)} {v : View R}
    (hcap : driver.capabilities device = ok set.device) (hsame : addrs.val = set.addrs)
    (hat : v.At p set) (hfresh : PortFresh p v)
    (hnew : interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok (.Ok port))
    (hu : port.used = some used) :
    PlacesLinkStateRel p set v used.link := by
  obtain ⟨caps, med, station, dm, mtu, arenas, link1, u1, hcap', hmatch, _, hdm, hdm_eq, _, hl, hset, rfl⟩ :=
    Effect.Interface.port_new_ok_inv hnew
  obtain rfl := Option.some.inj hu
  have hcaps : caps = set.device := by
    have hrec : (recording driver).capabilities (.new device) = ok set.device := by
      unfold recording Recorded.new; dsimp only; exact hcap
    exact Library.ok_inj (hcap'.symm.trans hrec)
  subst hcaps
  have hports_set : v.ports.set p (some set) = v.ports := by
    apply List.ext_getElem?; intro j
    by_cases hj : j = p
    · subst hj; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hat).1, hat]
    · rw [List.getElem?_set_ne (Ne.symm hj)]
  have hset_eq : ({ { set with addrs := [] } with addrs := addrs.val } : PortSet) = set := by cases set; simp only [hsame]
  have hnone_list : fictionet_layer_ip.given.GivenAddrs.NONE.list = [] := by
    simp [fictionet_layer_ip.given.GivenAddrs.NONE, fictionet_layer_ip.given.GivenAddrs.list]
  rcases hmatch with ⟨hmed, hhw, rfl⟩ | ⟨hmed, _, rfl, rfl⟩
  · obtain ⟨o0, ho0, hfull⟩ := places_new_eth_full arenas station _ mtu dm hat hfresh
      (Or.inl ⟨hmed, rfl⟩) (Or.inr ⟨hmed, station, hhw, rfl⟩) hdm hdm_eq
    obtain rfl := Library.ok_inj (hl.symm.trans ho0); obtain ⟨hrel0, _, _⟩ := hfull link1 rfl
    have hres := places_used_set_ip_addrs_link_at (set := { set with addrs := [] })
      (v := { v with ports := v.ports.set p (some { set with addrs := [] }) }) (v' := v)
      (by change List.Forall₂ Ways.CidrMatch fictionet_layer_ip.given.GivenAddrs.NONE.list []; rw [hnone_list]; exact .nil) hrel0
      (by dsimp only; rw [hset_eq, List.set_set, hports_set]) rfl rfl rfl rfl rfl (le_refl _) (Nat.zero_le _)
      (fun _ _ ha => ha)
      (fun a0 ha0 _ => hfresh.2.2.2.2.2.2.2 a0 ha0)
      (fun a0 t optN => ⟨fun hm => absurd rfl (hfresh.2.2.2.2.2.1 _ hm), fun ⟨_, hm⟩ => hm⟩)
      (fun a0 => ⟨fun hm => absurd rfl (hfresh.2.2.2.2.2.2.1 _ hm), fun ⟨_, hm⟩ => hm⟩) hset
    rw [hset_eq] at hres; exact hres
  · obtain ⟨o0, ho0, hrel0Fn⟩ := places_new_bare_ip arenas (Array.repeat 6#usize 0#u8) _ mtu dm
      hat hfresh (Or.inr ⟨hmed, rfl⟩) (Or.inl hmed) hdm hdm_eq
    obtain rfl := Library.ok_inj (hl.symm.trans ho0); have hrel0 := hrel0Fn link1 rfl
    have hres := places_used_set_ip_addrs_link_at (set := { set with addrs := [] })
      (v := { v with ports := v.ports.set p (some { set with addrs := [] }) }) (v' := v)
      (by change List.Forall₂ Ways.CidrMatch fictionet_layer_ip.given.GivenAddrs.NONE.list []; rw [hnone_list]; exact .nil) hrel0
      (by dsimp only; rw [hset_eq, List.set_set, hports_set]) rfl rfl rfl rfl rfl (le_refl _) (Nat.zero_le _)
      (fun _ _ ha => ha)
      (fun a0 ha0 _ => hfresh.2.2.2.2.2.2.2 a0 ha0)
      (fun a0 t optN => ⟨fun hm => absurd rfl (hfresh.2.2.2.2.2.1 _ hm), fun ⟨_, hm⟩ => hm⟩)
      (fun a0 => ⟨fun hm => absurd rfl (hfresh.2.2.2.2.2.2.1 _ hm), fun ⟨_, hm⟩ => hm⟩) hset
    rw [hset_eq] at hres; exact hres

end RouterProofs.Contained.Link
