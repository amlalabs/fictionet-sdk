import LinkLayer.Effect.New
import LinkLayer.Effect.NdNew
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.Source
import LinkLayer.Record.Clause.Calls
import LinkLayer.Inv.State.DeferredNowFresh
import LinkLayer.Effect.Constants

/-! # Link layer verification: state invariant, readings, and low-level helpers

This file: `new_ok_refines_eth`, `new_ok_bare_ip`, `new_resolution_capacity`, `runs_append`, `bind_success`, `emit_owed_up_eq`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

set_option hygiene false in
/-- After `cases` on `Link::new`'s run (`hnd_run`, `hnb_mut`, `hnb_fill`, `hup_mut`, `hup_fill`, `fields`), with the
stream `r0` (`hinto`), the sample (`hsam`), the fills `ho1`, `hc1`, `hr1`, `hnb1`, `hup1` and `nd₀`
built from them: `s₀` is the link `Link::new` builds over `Arrays`, read from the effect
relations of `Link::new` and `nd::Nd::new`. -/
local macro "new_link_record" : tactic => `(tactic| (
  have hnd : nd.Nd.new Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6
      arenas.destinations6 deviceMtu = ok nd₀ :=
    (LinkEffect.nd_new_effect Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6
        arenas.destinations6 deviceMtu nd₀).mpr
      ⟨{ stream := r0, reachableMs := rm, nextStream := st', nonceStream := ns0
         ownSlice := arenas.own.to_slice, ownFilled := o1, ownBack := arrayMutBack arenas.own
         cacheSlice := arenas.neighbours6.to_slice, cacheFilled := c1
         cacheBack := arrayMutBack arenas.neighbours6
         routersSlice := arenas.routers6.to_slice, routersFilled := r1
         routersBack := arrayMutBack arenas.routers6
         destsSlice := arenas.destinations6.to_slice, destsFilled := ds1
         destsBack := arrayMutBack arenas.destinations6, isRouter := false },
       { intoStream := hinto, sampleCall := hsam, dadIntoStream := hdad, ownMut := rfl, ownFill := ho1, cacheMut := rfl
         cacheFill := hc1, routersMut := rfl, routersFill := hr1, destsMut := rfl,
         destsFill := hds1, ownEq := rfl, ownLenEq := rfl
         cacheEq := rfl, routersEq := rfl, baseReachableEq := rfl, reachableEq := rfl
         retransEq := rfl, curHopLimitEq := rfl, linkMtuEq := rfl, routerToldEq := rfl, routerNextEq := rfl, dadTransmitsEq := rfl
         solicitationsEq := rfl, solicitAtEq := rfl, randomEq := rfl, noncesEq := rfl
         generationEq := rfl, destsEq := rfl, enabledEq := rfl, enabledAtEq := rfl
         rsDelayEq := rfl, lastRsEq := rfl, nsUnheldEq := rfl, destNextEq := rfl
         isRouterEq := mem_is_router }⟩
  have hnd_eq := Result.ok_injective (hnd_run.symm.trans hnd)
  simp only [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hnb_mut
  obtain ⟨hnb_slice, hnb_back⟩ := hnb_mut
  subst hnb_slice hnb_back
  have hnb_eq := Result.ok_injective (hnb_fill.symm.trans hnb1)
  simp only [mem_owed_up_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hup_mut
  obtain ⟨hup_slice, hup_back⟩ := hup_mut
  subst hup_slice hup_back
  have hup_eq := Result.ok_injective (hup_fill.symm.trans hup1)
  have hs₀ := fields.eq_newLink
  rw [hnd_eq, hnb_eq, hup_eq] at hs₀
  subst hs₀
  unfold LinkEffect.newLink))

/-- Arenas that fit leave at most half the notice queue to ordinary notices. -/
theorem upward_notices_le_of_fit {config : memory.Config} {arenas : ArrayArenas}
    {layout : memory.Layout}
    (hlay : memory.layout config = ok layout)
    (hfit : memory.Arenas.fit Mem arenas layout = ok true) :
    config.upward_notices.val ≤ 16 := by
  unfold memory.layout at hlay
  obtain ⟨_, -, hlay⟩ := Library.bind_ok_inv hlay
  obtain ⟨_, -, hlay⟩ := Library.bind_ok_inv hlay
  obtain ⟨_, -, hlay⟩ := Library.bind_ok_inv hlay
  obtain ⟨_, -, hlay⟩ := Library.bind_ok_inv hlay
  obtain ⟨_, -, hlay⟩ := Library.bind_ok_inv hlay
  rw [ok.injEq] at hlay; subst hlay
  unfold memory.Arenas.fit at hfit
  simp only [array_as_ref_eq, Std.bind_ok] at hfit
  split_ifs at hfit
  · simp only [ok.injEq, Bool.false_eq_true] at hfit
  · simp only [ok.injEq, Bool.false_eq_true] at hfit
  · simp only [ok.injEq, Bool.false_eq_true] at hfit
  · simp only [ok.injEq, Bool.false_eq_true] at hfit
  · simp only [ok.injEq, Bool.false_eq_true] at hfit
  · simp only [ok.injEq, Bool.false_eq_true] at hfit
  · simp only [ok.injEq, Bool.false_eq_true] at hfit
  unfold memory.owed_up_places at hfit
  simp only [lift, Std.bind_ok, ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at hfit
  have hnb : (Slice.len arenas.neighbours.to_slice).val = 8 := by
    simp [Slice.len, Array.val_to_slice, arenas.neighbours.property]
  have hnb6 : (Slice.len arenas.neighbours6.to_slice).val = 8 := by
    simp [Slice.len, Array.val_to_slice, arenas.neighbours6.property]
  have hup : (Slice.len arenas.owed_up.to_slice).val = 32 := by
    simp [Slice.len, Array.val_to_slice, arenas.owed_up.property]
  have hge : (core.num.Usize.saturating_add (core.num.Usize.saturating_add config.upward_notices
      arenas.neighbours.to_slice.len) arenas.neighbours6.to_slice.len).val ≤
      (Slice.len arenas.owed_up.to_slice).val := hfit.2
  rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq,
    UScalar.max_USize_eq, hnb, hnb6, hup] at hge
  have hb : 32 < Usize.max := by scalar_tac
  omega

/-- What `new_ok_refines_eth` gives about `individual`. -/
structure NewOkRefinesEthPost (address : Std.Array U8 6#usize)
    (source : fictionet_core.entropy.NdSource)
    (deviceMtu : U32) (s₀ : ArrayLink)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false) : Prop where
  reachable_ok : _root_.Link.Nd.Host.ReachableTimeOk 30000 s₀.nd.reachable_ms.val
  solicit_at_max : s₀.nd.solicit_at = core.num.U64.MAX
  reachable_ms : (∀ rm st', (do let r ← source.into_stream; nd.sample_from r nd.REACHABLE_TIME_MS) =
      ok (rm, st') → s₀.nd.reachable_ms = rm)
  rel : LinkRel (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
      s₀.upward_notices.val deviceMtu.val) s₀ [] []

/-- Extracting `individual`, `ReachableTimeOk`, `solicit_at = U64.MAX`,
`reachable_ms = rm`, and `LinkRel` directly from a successful Ethernet
`Link.new` whose `deviceMtu` is at least the IPv6 minimum link MTU (1280). -/
theorem new_ok_refines_eth (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32) (h1280 : 1280 ≤ deviceMtu.val) (s₀ : ArrayLink)
    (hnew : fictionet_layer_link.Link.new Mem config arenas .Ethernet address sources deviceMtu = ok (some s₀)) :
    ∃ (individual : _root_.Link.Eth.isGroup (macOf address) = false),
      NewOkRefinesEthPost address sources.nd deviceMtu s₀ individual := by
  match (LinkEffect.link_new_effect Mem config arenas .Ethernet address sources deviceMtu (some s₀)).mp hnew with
  | .created (layoutCall := hlay) (fitCall := hfit) (holdPos := hhold_pos) (mtuLe := hmtu_le)
      (valid := hvalid) (ndCall := hnd_run) (nbMut := hnb_mut) (nbFill := hnb_fill)
      (upMut := hup_mut) (upFill := hup_fill) (fields := fields) .. =>
          have hup_le := upward_notices_le_of_fit hlay hfit
          have hb0 : address.val.getD 0 0#u8 = address.val[0]'(by rw [address.property]; decide) := by
            simp [List.getD_eq_getElem?_getD]
          have hi1_zero : (address.val.getD 0 0#u8 &&& 1#u8) = 0#u8 := by
            rw [hb0]
            by_contra hne
            have hinvalid : LinkEffect.isInvalidEthAddress .Ethernet address = true := by
              unfold LinkEffect.isInvalidEthAddress
              simp only [Bool.true_and, Bool.or_eq_true, bne_iff_ne]
              exact Or.inl hne
            rw [hinvalid] at hvalid
            exact Bool.noConfusion hvalid
          have individual : _root_.Link.Eth.isGroup (macOf address) = false :=
            individual_of_and_one_zero address hi1_zero
          have hrt : nd.REACHABLE_TIME_MS.val = 30000 := by simp [LinkEffect.reachable_time_ms_eq]
          obtain ⟨r0, hinto, hr0inv⟩ := LinkEffect.Nd.into_stream_spec sources.nd
          obtain ⟨rm, st', hsam, hrun⟩ := LinkEffect.Nd.sample_from_spec r0 nd.REACHABLE_TIME_MS
            (by simp [LinkEffect.reachable_time_ms_eq, U32.max, U32.numBits, UScalarTy.numBits])
            hr0inv
          obtain ⟨ns0, hdad, hns0inv⟩ := LinkEffect.Nd.dad_into_stream_spec sources.dad
          have hrok := hrun.inRange
          have hrok' : _root_.Link.Nd.Host.ReachableTimeOk 30000 rm.val := by rwa [hrt] at hrok
          obtain ⟨o1, ho1, -, ho1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN
              (own_clone_eq _))
          obtain ⟨c1, hc1, -, hc1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
              nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
          obtain ⟨r1, hr1, -, hr1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
              nd.NO_ROUTER6 (router6_clone_eq _))
          obtain ⟨ds1, hds1, -, hds1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec nd.Dest6.Insts.CoreCloneClone arenas.destinations6.to_slice
              nd.NO_DEST6 (dest6_clone_eq _))
          obtain ⟨nb1, hnb1, -, hnb1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice
              NO_NEIGHBOUR (nb_clone_eq _))
          obtain ⟨up1, hup1, -, -⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone arenas.owed_up.to_slice
              NOTHING_UP (up_clone_eq _))
          simp only [Slice.length, Array.val_to_slice, arenas.own.property] at ho1v
          simp only [Slice.length, Array.val_to_slice, arenas.neighbours6.property] at hc1v
          simp only [Slice.length, Array.val_to_slice, arenas.routers6.property] at hr1v
          simp only [Slice.length, Array.val_to_slice, arenas.destinations6.property] at hds1v
          simp only [Slice.length, Array.val_to_slice, arenas.neighbours.property] at hnb1v
          let nd₀ : ArrayNd :=
            { own := arrayMutBack arenas.own o1
              own_len := 0#usize
              cache := arrayMutBack arenas.neighbours6 c1
              routers := arrayMutBack arenas.routers6 r1
              base_reachable_ms := nd.REACHABLE_TIME_MS
              reachable_ms := rm
              retrans_ms := nd.RETRANS_TIMER_MS
              cur_hop_limit := 0#u8
              link_mtu := deviceMtu
              router_told := 0#u128
              router_next := 0#usize
              dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS
              solicitations := 0#u8
              solicit_at := core.num.U64.MAX
              random := st'
              nonces := ns0
              generation := 0#u64
              dests := arrayMutBack arenas.destinations6 ds1
              enabled := .No
              enabled_at := 0#u64
              rs_delay := 0#u64
              last_rs := .Never
              ns_unheld := unheld.Unheld.NONE
              dest_next := 0#usize }
          new_link_record
          refine ⟨individual, hrok', rfl, fun rm' st'' hsam' => by
            rw [hinto, Std.bind_ok, hsam, ok.injEq, Prod.mk.injEq] at hsam'; exact hsam'.1,
            _root_.Link.Calls.State.initial _, .nil rfl, ⟨⟨_, .nil rfl⟩, rfl, rfl, .nil, .nil⟩, ?_⟩
          have hnbv : (arrayMutBack arenas.neighbours nb1).val = List.replicate 8 NO_NEIGHBOUR := by
            rw [arrayMutBack_val _ _ (by rw [hnb1v]; simp)]; simpa using hnb1v
          have hcv : (arrayMutBack arenas.neighbours6 c1).val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
            rw [arrayMutBack_val _ _ (by rw [hc1v]; simp)]; simpa using hc1v
          have hrv : (arrayMutBack arenas.routers6 r1).val = List.replicate 2 nd.NO_ROUTER6 := by
            rw [arrayMutBack_val _ _ (by rw [hr1v]; simp)]; simpa using hr1v
          have hdsv : (arrayMutBack arenas.destinations6 ds1).val = List.replicate 8 nd.NO_DEST6 := by
            rw [arrayMutBack_val _ _ (by rw [hds1v]; simp)]; simpa using hds1v
          have hno_nb_kept : NO_NEIGHBOUR.kept = .Empty := by simp [LinkEffect.no_neighbour_eq]
          have hno_nb6_addr : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [LinkEffect.no_neighbour6_eq]
          have hno_r6_addr : nd.NO_ROUTER6.address = 0#u128 := by simp [LinkEffect.no_router6_eq]
          have hno_d6_dest : nd.NO_DEST6.destination = 0#u128 := by simp [LinkEffect.no_dest6_eq]
          refine
            { medium := rfl
              station_hrd := rfl
              station_hw := rfl
              station_mac := rfl
              station_active := rfl
              station_promisc := rfl
              station_timeout := rfl
              station_broadcasts := by simp [ArpBroadcastsAgree, readArpBroadcasts, linkCfg]
              keep_ms_eq := rfl
              unreachable_eq := rfl
              unreachable_pos := hhold_pos
              device_mtu_eq := rfl
              station_device_mtu_eq := rfl
              device_mtu_bounds := ⟨h1280, hmtu_le⟩
              configured_mtu_bound := rfl
              transmits_eq := by simp [linkCfg, nd₀, nd.DUP_ADDR_DETECT_TRANSMITS]
              dad_one := by simp [nd₀, nd.DUP_ADDR_DETECT_TRANSMITS]
              enhancedDad_c := rfl
              timerSlack_eq := rfl
              bareIp_false := rfl
              maxAddrs4_eq := rfl
              maxAddrs6_eq := rfl
              maxRouters_eq := rfl
              maxOwedUp_eq := rfl
              maxResolutionOwedUp_eq := rfl
              upward_notices_le := hup_le
              supportsLifetimes_eq := rfl
              answerOnlyKnownNs_eq := rfl
              allowClaimEviction_eq := rfl
              clock_eq := rfl
              addrs4_len := by simp
              addrs4_nodup := by simp
              addrs4_perm := by simp [_root_.Link.Calls.State.initial, linkCfg]
              nb_nodup := by
                intro i j hi _ _ n1 _ hn1 _ hne
                change (arrayMutBack arenas.neighbours nb1).val[i]? = some n1 at hn1
                rw [hnbv] at hn1
                have := List.mem_replicate.mp (List.mem_of_getElem? hn1)
                exact absurd (by rw [this.2, hno_nb_kept]) hne
              nb_unfailed := by intro _ _ _ _ found; simp [_root_.Link.Calls.State.initial] at found
              nb_resolved_in_table := by
                intro n hn hres
                change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                simp [hno_nb_kept] at hres
              table_pro := by intro ea hea; simp [_root_.Link.Calls.State.initial] at hea
              table_nodup := by simp [_root_.Link.Calls.State.initial]
              asked_bound := by intro p hp; simp [_root_.Link.Calls.State.initial] at hp
              asked_spacing := by intro target; simp [_root_.Link.Calls.State.initial, _root_.Link.Arp.RequestSpacing]
              nb_asked_le := by
                intro n hn a ha
                change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                simp [LinkEffect.no_neighbour_eq] at ha
              nb_empty_cleared := by
                intro n hn _
                change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                simp [LinkEffect.no_neighbour_eq]
              arp_due_bound := by intro h0; simp at h0
              nb_want_unicast := by
                intro n hn hu
                change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                simp [hno_nb_kept] at hu
              nb_arp_unresolved_wanted := by
                intro row member unresolved
                change row ∈ (arrayMutBack arenas.neighbours nb1).val at member
                rw [hnbv] at member
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                simp [hno_nb_kept] at unresolved
              nb_arp_attempts := by
                intro row member unresolved
                change row ∈ (arrayMutBack arenas.neighbours nb1).val at member
                rw [hnbv] at member
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                simp [hno_nb_kept] at unresolved
              nb_arp_counted := fun _ => .inl rfl
              nb_hold_ends := by
                intro row member
                change row ∈ (arrayMutBack arenas.neighbours nb1).val at member
                rw [hnbv] at member
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                simp [HoldEnds, LinkEffect.no_neighbour_eq]
              nb_arp_waiting := by
                intro row member unresolved
                change row ∈ (arrayMutBack arenas.neighbours nb1).val at member
                rw [hnbv] at member
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                simp [hno_nb_kept] at unresolved
              nb_arp_cooldown := by
                intro address expiry active
                change (bytes4 address, expiry) ∈ ([] : List (_root_.Link.Bytes × Nat)) ↔
                  ∃ row ∈ (arrayMutBack arenas.neighbours nb1).val, _
                rw [hnbv]
                simp only [List.not_mem_nil, false_iff]
                rintro ⟨row, member, -, time⟩
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                have zero : NO_NEIGHBOUR.failed.until.val = 0 := by simp [LinkEffect.no_neighbour_eq]
                omega
              nb_used_bound := by
                refine ⟨by simp, ?_⟩
                intro j _ _ n hn
                change (arrayMutBack arenas.neighbours nb1).val[j]? = some n at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? hn)
                exact ⟨hno_nb_kept, by simp [LinkEffect.no_neighbour_eq]⟩
              nb_hint_valid := by
                intro hnz
                exact absurd (by simp [LinkEffect.empty_hint_eq]) hnz
              owed_start_lt := by simp
              owed_len_le := by simp
              deferred_le := fun _ ht => by cases ht
              deferred_last := fun _ ht => by cases ht
              last_deferral_le := fun _ ht => by cases ht
              prior_deferral_lt := fun _ ht => by cases ht
              deferrals_rel := fun _ _ told => by simp [LinkEffect.whenAt] at told
              deferred_now_fresh := ⟨nofun, fun _ _ some_ => by simp [_root_.Link.Calls.State.initial] at some_⟩
              owed_arp_rel := by simp [ringElems, owedArps, _root_.Link.Calls.State.initial]
              owed_nd_rel := ⟨[], [], .refl _, by simp, by simp [ringElems, owedNds]⟩
              owed_up_start_lt := by simp
              owed_up_len_le := by simp
              owed_up_eq := by simp [ringElems, _root_.Link.Calls.State.initial]
              ipv6_enabled := by
                change decide (deviceMtu.val < 1280) = false
                rw [decide_eq_false_iff_not]
                omega
              own_len_le := by simp [nd₀]
              own_nonzero := by intro i hi; simp [nd₀] at hi
              own_nodup := by simp [nd₀]
              own_eq := by simp [nd₀, _root_.Link.Calls.State.initial]
              dups_mem := by intro a; simp [nd₀, _root_.Link.Calls.State.initial]
              dups_false := by intro p hp; simp [_root_.Link.Calls.State.initial] at hp
              own_dad_inv := by intro i hi; simp [nd₀] at hi
              own_refused_inv := by intro i hi; simp [nd₀] at hi
              own_nonce_inv := by intro i hi; simp [nd₀] at hi
              cache_nodup := by
                intro i j hi _ _ n1 _ hn1 _ hne
                change (arrayMutBack arenas.neighbours6 c1).val[i]? = some n1 at hn1
                rw [hcv] at hn1
                have := List.mem_replicate.mp (List.mem_of_getElem? hn1)
                exact absurd (by rw [this.2, hno_nb6_addr]) hne
              cache_nonmcast := by
                intro n hn hnz
                change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                rw [hcv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                exact absurd hno_nb6_addr hnz
              cache_eq := by
                intro a
                change none = ((arrayMutBack arenas.neighbours6 c1).val.find? _).bind _
                simp [hcv, hno_nb6_addr]
              resolution_serial_eq := rfl
              resolution_serial_nonzero := by change (1#u64) ≠ 0#u64; decide
              cache_tokens := by
                intro row member nonzero
                change row ∈ (arrayMutBack arenas.neighbours6 c1).val at member
                rw [hcv] at member
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                exact absurd hno_nb6_addr nonzero
              cache_fields := by
                intro n hn hnz
                change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                rw [hcv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                exact absurd hno_nb6_addr hnz
              cache_failed := by
                intro n hn hnz
                change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                rw [hcv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                exact absurd hno_nb6_addr hnz
              nd_cooldown := by
                intro address _ deadline _
                change (none : Option Nat) = some deadline ↔
                  ∃ row ∈ (arrayMutBack arenas.neighbours6 c1).val,
                    row.address = address ∧ row.failed = true ∧ row.deadline.val = deadline
                simp [hcv, LinkEffect.no_neighbour6_eq]
              owedNs_perm := by
                change [].Perm ((arrayMutBack arenas.neighbours6 c1).val.filterMap _)
                simp [hcv, hno_nb6_addr]
              nsTimes_bound := by intro a t ht; simp [_root_.Link.Calls.State.initial] at ht
              ns_unheld_le := .none _
              ns_sourced := by
                refine ⟨⟨fun _ _ => rfl, fun _ _ at_ => nomatch at_⟩, .none _, fun n hn hnz => ?_⟩
                change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                rw [hcv] at hn
                exact absurd ((List.mem_replicate.mp hn).2 ▸ hno_nb6_addr) hnz
              cache_spaced_le_since := by
                intro n hn hnz
                change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                rw [hcv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                exact absurd hno_nb6_addr hnz
              retransChangedAt_le := by simp [_root_.Link.Calls.State.initial]
              routers_nodup := by
                intro i j hi _ _ rt1 _ hr1 _ hne
                change (arrayMutBack arenas.routers6 r1).val[i]? = some rt1 at hr1
                rw [hrv] at hr1
                have := List.mem_replicate.mp (List.mem_of_getElem? hr1)
                exact absurd (by rw [this.2, hno_r6_addr]) hne
              routers_eq := by
                intro a
                change none = ((arrayMutBack arenas.routers6 r1).val.find? _).map _
                simp [hrv, hno_r6_addr]
              routers_fields := by
                intro r hr hnz
                change r ∈ (arrayMutBack arenas.routers6 r1).val at hr
                rw [hrv] at hr
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr
                exact absurd hno_r6_addr hnz
              router_told := by simp [routerOf, _root_.Link.Calls.State.initial, nd₀]
              router_places := by
                change List.replicate 2 none =
                  (arrayMutBack arenas.routers6 r1).val.map (fun r => routerOf r.address)
                rw [hrv]
                simp [routerOf, hno_r6_addr]
              router_next := by simp [_root_.Link.Calls.State.initial, nd₀]
              dests_nodup := by
                intro i j hi _ _ d1 _ hd1 _ hne
                change (arrayMutBack arenas.destinations6 ds1).val[i]? = some d1 at hd1
                rw [hdsv] at hd1
                have := List.mem_replicate.mp (List.mem_of_getElem? hd1)
                exact absurd (by rw [this.2, hno_d6_dest]) hne
              dests_nonmcast := by
                intro d hd hnz
                change d ∈ (arrayMutBack arenas.destinations6 ds1).val at hd
                rw [hdsv] at hd
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hd
                exact absurd hno_d6_dest hnz
              dest_next_lt := by simp [nd₀]
              dests_eq := by
                intro a
                change none = ((arrayMutBack arenas.destinations6 ds1).val.find? _).map _
                simp [hdsv, hno_d6_dest]
              vars_eq := by
                simp [_root_.Link.Calls.State.initial, linkCfg, nd₀,
                  LinkEffect.reachable_time_ms_eq, LinkEffect.retrans_timer_ms_eq]
              mtu_bounds := ⟨h1280, le_refl _⟩
              retrans_bounds := by simp [nd₀, LinkEffect.retrans_timer_ms_eq, U32.max, U32.numBits, UScalarTy.numBits]
              reachable_bounds := by
                refine ⟨?_, by simp [nd₀, LinkEffect.reachable_time_ms_eq, U32.max, U32.numBits, UScalarTy.numBits], by simpa [nd₀, hrt] using hrok'⟩
                unfold _root_.Link.Nd.Host.ReachableTimeOk at hrok'
                simp only [nd₀]; omega
              enabled_eq := by simp [_root_.Link.Calls.State.initial, nd₀]
              enabled_inv := ⟨fun _ => rfl, fun h => by cases h⟩
              rs_len := by simp [_root_.Link.Calls.State.initial, nd₀]
              rs_last := ⟨fun _ _ ha => (by cases ha), fun h => absurd rfl h⟩
              rs_solicit_at := fun h => absurd rfl h
              rs_asked := fun h => by cases h
              due_bound := by
                refine ⟨le_refl _, fun i hi => by simp [nd₀] at hi, ?_, ?_⟩
                · intro n hn hnz; change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                  rw [hcv] at hn; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                  exact absurd hno_nb6_addr hnz
                · intro r hr hnz; change r ∈ (arrayMutBack arenas.routers6 r1).val at hr
                  rw [hrv] at hr; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr
                  exact absurd hno_r6_addr hnz
              random := hrun.ok
              nonces := hns0inv }

/-- Initial state facts for a newly constructed bare-IP `Link<Arrays>`. -/
structure NewOkBareIpPost (deviceMtu : U32) (s₀ : ArrayLink) : Prop where
  medium : s₀.medium = .Ip
  receive_limit : s₀.receive_limit = core.num.Usize.MAX
  device_mtu : s₀.device_mtu = deviceMtu
  device_mtu_le : deviceMtu.val ≤ 65535
  addresses_len : s₀.addresses_len = 0#usize
  owed_start : s₀.owed_start = 0#usize
  owed_len : s₀.owed_len = 0#usize
  owed_up_start : s₀.owed_up_start = 0#usize
  owed_up_len : s₀.owed_up_len = 0#usize
  upward_notices_le : s₀.upward_notices.val ≤ 16
  now : s₀.now = 0#u64
  due : s₀.due = core.num.U64.MAX
  arp_due : s₀.arp_due = core.num.U64.MAX
  keep_ms : s₀.keep_ms = KEEP_MS
  own_len : s₀.nd.own_len = 0#usize
  link_mtu : s₀.nd.link_mtu = deviceMtu
  cur_hop_limit : s₀.nd.cur_hop_limit = 0#u8
  retrans_ms : s₀.nd.retrans_ms = nd.RETRANS_TIMER_MS
  enabled : s₀.nd.enabled = .No
  solicit_at : s₀.nd.solicit_at = core.num.U64.MAX
  solicitations : s₀.nd.solicitations = 0#u8
  neighbours_empty : ∀ n ∈ s₀.neighbours.val, n = NO_NEIGHBOUR
  cache_empty : ∀ n ∈ s₀.nd.cache.val, n.address = 0#u128
  routers_empty : ∀ r ∈ s₀.nd.routers.val, r.address = 0#u128
  router_next_zero : s₀.nd.router_next = 0#usize
  reachable_pos : 0 < s₀.nd.reachable_ms.val

/-- Extracting the initial state fields from a successful bare-IP `Link.new`. -/
theorem new_ok_bare_ip (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32) (s₀ : ArrayLink)
    (hnew : fictionet_layer_link.Link.new Mem config arenas .Ip address sources deviceMtu = ok (some s₀)) :
    NewOkBareIpPost deviceMtu s₀ := by
  match (LinkEffect.link_new_effect Mem config arenas .Ip address sources deviceMtu (some s₀)).mp hnew with
  | .created (layoutCall := hlay) (fitCall := hfit) (mtuLe := hmtu_le) (ndCall := hnd_run)
      (nbMut := hnb_mut) (nbFill := hnb_fill) (upMut := hup_mut) (upFill := hup_fill)
      (fields := fields) .. =>
        have hup_le := upward_notices_le_of_fit hlay hfit
        obtain ⟨r0, hinto, hr0inv⟩ := LinkEffect.Nd.into_stream_spec sources.nd
        obtain ⟨rm, st', hsam, hrun⟩ := LinkEffect.Nd.sample_from_spec r0 nd.REACHABLE_TIME_MS
          (by simp [LinkEffect.reachable_time_ms_eq, U32.max, U32.numBits, UScalarTy.numBits])
          hr0inv
        obtain ⟨ns0, hdad, _⟩ := LinkEffect.Nd.dad_into_stream_spec sources.dad
        obtain ⟨o1, ho1, -, -⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN (own_clone_eq _))
        obtain ⟨c1, hc1, -, hc1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
        obtain ⟨r1, hr1, -, hr1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice nd.NO_ROUTER6 (router6_clone_eq _))
        obtain ⟨ds1, hds1, -, -⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Dest6.Insts.CoreCloneClone arenas.destinations6.to_slice nd.NO_DEST6 (dest6_clone_eq _))
        obtain ⟨nb1, hnb1, -, hnb1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice NO_NEIGHBOUR (nb_clone_eq _))
        obtain ⟨up1, hup1, -, -⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone arenas.owed_up.to_slice NOTHING_UP (up_clone_eq _))
        simp only [Slice.length, Array.val_to_slice, arenas.neighbours6.property] at hc1v
        simp only [Slice.length, Array.val_to_slice, arenas.routers6.property] at hr1v
        simp only [Slice.length, Array.val_to_slice, arenas.neighbours.property] at hnb1v
        let nd₀ : ArrayNd :=
          { own := arrayMutBack arenas.own o1, own_len := 0#usize,
            cache := arrayMutBack arenas.neighbours6 c1, routers := arrayMutBack arenas.routers6 r1,
            base_reachable_ms := nd.REACHABLE_TIME_MS, reachable_ms := rm, retrans_ms := nd.RETRANS_TIMER_MS,
            cur_hop_limit := 0#u8, link_mtu := deviceMtu, router_told := 0#u128, router_next := 0#usize,
            dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS,
            solicitations := 0#u8, solicit_at := core.num.U64.MAX, random := st', nonces := ns0,
            generation := 0#u64, dests := arrayMutBack arenas.destinations6 ds1, enabled := .No, enabled_at := 0#u64,
            rs_delay := 0#u64, last_rs := .Never, ns_unheld := unheld.Unheld.NONE, dest_next := 0#usize }
        new_link_record
        have hnbv : (arrayMutBack arenas.neighbours nb1).val = List.replicate 8 NO_NEIGHBOUR := by
          rw [arrayMutBack_val _ _ (by rw [hnb1v]; simp)]; simpa using hnb1v
        have hcv : (arrayMutBack arenas.neighbours6 c1).val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
          rw [arrayMutBack_val _ _ (by rw [hc1v]; simp)]; simpa using hc1v
        have hrv : (arrayMutBack arenas.routers6 r1).val = List.replicate 2 nd.NO_ROUTER6 := by
          rw [arrayMutBack_val _ _ (by rw [hr1v]; simp)]; simpa using hr1v
        refine ⟨rfl, rfl, rfl, hmtu_le, rfl, rfl, rfl, rfl, rfl, hup_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩
        · intro n hn; change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
          rw [hnbv] at hn; exact (List.mem_replicate.mp hn).2
        · intro n hn; change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
          rw [hcv] at hn; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn; simp [LinkEffect.no_neighbour6_eq]
        · intro r hr; change r ∈ (arrayMutBack arenas.routers6 r1).val at hr
          rw [hrv] at hr; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr; simp [LinkEffect.no_router6_eq]
        · have most := hrun.inRange
          rw [LinkEffect.reachable_time_ms_eq] at most
          exact Nat.pos_of_ne_zero fun none_ => by
            unfold _root_.Link.Nd.Host.ReachableTimeOk at most
            change rm.val = 0 at none_
            simp [none_] at most

/-- A newly constructed Link has the entire upward ring available for notices. -/
theorem new_resolution_capacity (config : memory.Config) (arenas : ArrayArenas)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32) (s : ArrayLink)
    (run : fictionet_layer_link.Link.new Mem config arenas medium address sources deviceMtu = ok (some s)) :
    ResolutionCapacity s := by
  match (LinkEffect.link_new_effect Mem config arenas medium address sources deviceMtu (some s)).mp run with
  | .created (fields := fields) .. =>
    exact resolution_capacity_of_ordinary_length s (by rw [fields.owedUpLenEq]; decide)

/-! ## Clock advancement (`tick`) and ARP table expiry flushing -/

end LinkLayerState
