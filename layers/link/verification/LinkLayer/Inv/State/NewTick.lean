import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Link layer verification: state invariant, readings, and low-level helpers

This file: `new_ok_refines_eth`, `new_ok_bare_ip`, `new_resolution_capacity`, `runs_append`, `bind_success`, `emit_owed_up_eq`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerState

/-- What `new_ok_refines_eth` gives about `individual`. -/
structure NewOkRefinesEthPost (address : Std.Array U8 6#usize) (seed : U64) (s₀ : ArrayLink) (individual : _root_.Link.Eth.isGroup (macOf address) = false) : Prop where
  reachable_ok : _root_.Link.Nd.Host.ReachableTimeOk 30000 s₀.nd.reachable_ms.val
  solicit_at_max : s₀.nd.solicit_at = core.num.U64.MAX
  reachable_ms : (∀ rm st', nd.sample_from (seed ||| 1#u64) nd.REACHABLE_TIME_MS = ok (rm, st') →
      s₀.nd.reachable_ms = rm)
  rel : LinkRel (linkCfg address individual s₀.nd.reachable_ms.val) s₀ [] []

/-- Extracting `individual`, `ReachableTimeOk`, `solicit_at = U64.MAX`,
`reachable_ms = rm`, and `LinkRel` directly from a successful Ethernet
`Link.new`. -/
theorem new_ok_refines_eth (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (seed : U64) (s₀ : ArrayLink)
    (hnew : fictionet_layer_link.Link.new Mem config arenas .Ethernet address seed = ok (some s₀)) :
    ∃ (individual : _root_.Link.Eth.isGroup (macOf address) = false), NewOkRefinesEthPost address seed s₀ individual := by
  have hidx : ∀ (k : Nat) (hk : k < 6),
      Array.index_usize address (UScalar.ofNatCore k (by scalar_tac)) = ok (address.val.getD k 0#u8) := by
    intro k hk
    have hlt : k < address.val.length := by rw [address.property]; exact hk
    obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec
      (Std.Array.index_usize_spec address (UScalar.ofNatCore k (by scalar_tac)) (by simp [address.property]; exact hk))
    rw [hb, hbv]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  unfold fictionet_layer_link.Link.new at hnew
  cases hl : memory.layout config with
  | vis _ _ => simp [hl] at hnew
  | div => simp [hl] at hnew
  | ret l =>
    simp only [hl, bind_tc_ok, Std.bind_ok] at hnew
    cases hf : memory.Arenas.fit Mem arenas l with
    | vis _ _ => simp [hf] at hnew
    | div => simp [hf] at hnew
    | ret b =>
      simp only [hf, bind_tc_ok, Std.bind_ok] at hnew
      cases b with
      | false => simp at hnew
      | true =>
        simp only [↓reduceIte, Std.bind_ok, lift] at hnew
        have h0 := hidx 0 (by omega)
        have h1 := hidx 1 (by omega)
        have h2 := hidx 2 (by omega)
        have h3 := hidx 3 (by omega)
        have h4 := hidx 4 (by omega)
        have h5 := hidx 5 (by omega)
        change Array.index_usize address 0#usize = ok (address.val.getD 0 0#u8) at h0
        change Array.index_usize address 1#usize = ok (address.val.getD 1 0#u8) at h1
        change Array.index_usize address 2#usize = ok (address.val.getD 2 0#u8) at h2
        change Array.index_usize address 3#usize = ok (address.val.getD 3 0#u8) at h3
        change Array.index_usize address 4#usize = ok (address.val.getD 4 0#u8) at h4
        change Array.index_usize address 5#usize = ok (address.val.getD 5 0#u8) at h5
        rw [h0, Std.bind_ok, h1, Std.bind_ok, h2, Std.bind_ok, h3, Std.bind_ok, h4, Std.bind_ok,
          h5, Std.bind_ok] at hnew
        split at hnew
        · simp at hnew
        · rename_i hmac_ok
          have hi1_zero : (address.val.getD 0 0#u8 &&& 1#u8) = 0#u8 := by
            by_contra hne
            apply hmac_ok
            simp only [Bool.true_and, Bool.or_eq_true, bne_iff_ne]
            exact Or.inl hne
          have individual : _root_.Link.Eth.isGroup (macOf address) = false :=
            individual_of_and_one_zero address hi1_zero
          have hrt : nd.REACHABLE_TIME_MS.val = 30000 := by simp [nd.REACHABLE_TIME_MS]
          obtain ⟨rm, st', hsam, hrok⟩ := sample_from_spec (seed ||| 1#u64) nd.REACHABLE_TIME_MS
            (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits])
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
          obtain ⟨nb1, hnb1, -, hnb1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice
              NO_NEIGHBOUR (nb_clone_eq _))
          simp only [Slice.length, Array.val_to_slice, arenas.own.property] at ho1v
          simp only [Slice.length, Array.val_to_slice, arenas.neighbours6.property] at hc1v
          simp only [Slice.length, Array.val_to_slice, arenas.routers6.property] at hr1v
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
              link_mtu := nd.MAX_ETHERNET_MTU
              dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS
              loopback := .No
              solicitations := 0#u8
              solicit_at := core.num.U64.MAX
              seed := st'
              generation := 0#u64
              dests := Array.repeat 8#usize nd.NO_DEST6
              enabled := .No
              enabled_at := 0#u64
              rs_delay := 0#u64
              last_rs := .Never
              ns_unheld := .Never
              dest_next := 0#usize }
          have hnd : nd.Nd.new Mem seed arenas.own arenas.neighbours6 arenas.routers6 = ok nd₀ := by
            unfold nd.Nd.new
            simp [lift, hsam, mem_own_mut, mem_cache_mut, mem_routers_mut, array_as_mut_eq, ho1, hc1, hr1, nd₀]
          simp [hnd, mem_nb_mut, array_as_mut_eq, hnb1] at hnew
          subst hnew
          refine ⟨individual, hrok', rfl, fun rm' st'' hsam' => by
            rw [hsam, ok.injEq, Prod.mk.injEq] at hsam'; exact hsam'.1,
            _root_.Link.Calls.State.initial _, .nil rfl, ⟨⟨_, .nil rfl⟩, rfl, rfl, .nil, .nil⟩, ?_⟩
          have hnbv : (arrayMutBack arenas.neighbours nb1).val = List.replicate 8 NO_NEIGHBOUR := by
            rw [arrayMutBack_val _ _ (by rw [hnb1v]; simp)]; simpa using hnb1v
          have hcv : (arrayMutBack arenas.neighbours6 c1).val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
            rw [arrayMutBack_val _ _ (by rw [hc1v]; simp)]; simpa using hc1v
          have hrv : (arrayMutBack arenas.routers6 r1).val = List.replicate 2 nd.NO_ROUTER6 := by
            rw [arrayMutBack_val _ _ (by rw [hr1v]; simp)]; simpa using hr1v
          have hno_nb_kept : NO_NEIGHBOUR.kept = .Empty := by simp [NO_NEIGHBOUR]
          have hno_nb6_addr : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
          have hno_r6_addr : nd.NO_ROUTER6.address = 0#u128 := by simp [nd.NO_ROUTER6]
          have hno_d6_dest : nd.NO_DEST6.destination = 0#u128 := by simp [nd.NO_DEST6]
          refine
            { medium := rfl
              station_hrd := rfl
              station_hw := rfl
              station_mac := rfl
              station_active := rfl
              station_promisc := rfl
              station_timeout := rfl
              station_broadcasts := by
                intro target mask
                change bytes4 target ∈ ([] : List _root_.Link.Bytes) ↔
                  target ∈ (Std.Array.repeat 5#usize 0#u32).val
                simp only [List.not_mem_nil, false_iff]
                intro member
                have zero : target = 0#u32 := by simpa [Std.Array.repeat] using member
                rw [zero] at mask
                exact (by decide : (0#u32 &&& 3#u32) ≠ 3#u32) mask
              keep_ms_eq := rfl
              transmits_eq := by simp [linkCfg, nd₀, nd.DUP_ADDR_DETECT_TRANSMITS]
              dad_one := by simp [nd₀, nd.DUP_ADDR_DETECT_TRANSMITS]
              loopback_c := rfl
              loopback_s := rfl
              timerSlack_eq := rfl
              bareIp_false := rfl
              maxAddrs4_eq := rfl
              maxAddrs6_eq := rfl
              maxOwedUp_eq := rfl
              maxResolutionOwedUp_eq := rfl
              supportsLifetimes_eq := rfl
              clock_eq := rfl
              addrs4_len := by simp
              addrs4_nodup := by simp
              addrs4_eq := by simp [_root_.Link.Calls.State.initial, linkCfg]
              nb_nodup := by
                intro i j hi _ _ n1 _ hn1 _ hne
                change (arrayMutBack arenas.neighbours nb1).val[i]? = some n1 at hn1
                rw [hnbv] at hn1
                have := List.mem_replicate.mp (List.mem_of_getElem? hn1)
                exact absurd (by rw [this.2, hno_nb_kept]) hne
              nb_resolved_in_table := by
                intro n hn hres
                change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                simp [hno_nb_kept] at hres
              table_in_nb := by intro ea hea; simp [_root_.Link.Calls.State.initial] at hea
              table_pro := by intro ea hea; simp [_root_.Link.Calls.State.initial] at hea
              table_nodup := by simp [_root_.Link.Calls.State.initial]
              asked_bound := by intro p hp; simp [_root_.Link.Calls.State.initial] at hp
              asked_spacing := by intro target; simp [_root_.Link.Calls.State.initial, _root_.Link.Arp.RequestSpacing]
              nb_asked_le := by
                intro n hn a ha
                change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                simp [NO_NEIGHBOUR] at ha
              unheld_le := ⟨fun u hu => (by cases hu), rfl⟩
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
                rintro ⟨row, member, -, -, time⟩
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                have zero : NO_NEIGHBOUR.until.val = 0 := by unfold NO_NEIGHBOUR; rfl
                omega
              owed_start_lt := by simp
              owed_len_le := by simp
              owed_arp_rel := by simp [ringElems, owedArps, _root_.Link.Calls.State.initial]
              owed_nd_rel := ⟨[], [], .refl _, by simp, by simp [ringElems, owedNds]⟩
              owed_up_start_lt := by simp
              owed_up_len_le := by simp
              owed_up_eq := by simp [ringElems, _root_.Link.Calls.State.initial]
              ipv6_enabled := rfl
              own_len_le := by simp [nd₀]
              own_nonzero := by intro i hi; simp [nd₀] at hi
              own_nodup := by simp [nd₀]
              own_eq := by simp [nd₀, _root_.Link.Calls.State.initial]
              dups_mem := by intro a; simp [nd₀, _root_.Link.Calls.State.initial]
              dups_false := by intro p hp; simp [_root_.Link.Calls.State.initial] at hp
              own_dad_inv := by intro i hi; simp [nd₀] at hi
              own_refused_inv := by intro i hi; simp [nd₀] at hi
              active_count_lt := by
                change activeCount (arrayMutBack arenas.neighbours6 c1).val < 8
                simp [activeCount, hcv, hno_nb6_addr]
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
                simp [hcv, nd.NO_NEIGHBOUR6]
              owedNs_perm := by
                change [].Perm ((arrayMutBack arenas.neighbours6 c1).val.filterMap _)
                simp [hcv, hno_nb6_addr]
              nsTimes_bound := by intro a t ht; simp [_root_.Link.Calls.State.initial] at ht
              ns_unheld_le := by intro u hu; cases hu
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
              dests_nodup := by
                intro i j hi _ _ d1 _ hd1 _ hne
                change (Array.repeat 8#usize nd.NO_DEST6).val[i]? = some d1 at hd1
                rw [Array.repeat_val] at hd1
                have := List.mem_replicate.mp (List.mem_of_getElem? hd1)
                exact absurd (by rw [this.2, hno_d6_dest]) hne
              dests_nonmcast := by
                intro d hd hnz
                change d ∈ (Array.repeat 8#usize nd.NO_DEST6).val at hd
                rw [Array.repeat_val] at hd
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hd
                exact absurd hno_d6_dest hnz
              dest_next_lt := by simp [nd₀]
              dests_eq := by
                intro a
                change none = ((Array.repeat 8#usize nd.NO_DEST6).val.find? _).map _
                simp [hno_d6_dest]
              vars_eq := by
                simp [_root_.Link.Calls.State.initial, linkCfg, nd₀, nd.MAX_ETHERNET_MTU,
                  nd.REACHABLE_TIME_MS, nd.RETRANS_TIMER_MS]
              mtu_bounds := by simp [nd₀, nd.MAX_ETHERNET_MTU]
              retrans_bounds := by simp [nd₀, nd.RETRANS_TIMER_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits]
              reachable_bounds := by
                refine ⟨?_, by simp [nd₀, nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits], by simpa [nd₀, hrt] using hrok'⟩
                unfold _root_.Link.Nd.Host.ReachableTimeOk at hrok'
                simp only [nd₀]; omega
              enabled_eq := by simp [_root_.Link.Calls.State.initial, nd₀]
              enabled_inv := ⟨fun _ => rfl, fun h => by cases h⟩
              rs_len := by simp [_root_.Link.Calls.State.initial, nd₀]
              rs_last := ⟨fun _ => rfl, fun h => absurd rfl h⟩
              rs_solicit_at := fun h => absurd rfl h
              due_bound := by
                refine ⟨le_refl _, fun i hi => by simp [nd₀] at hi, ?_, ?_⟩
                · intro n hn hnz; change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                  rw [hcv] at hn; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                  exact absurd hno_nb6_addr hnz
                · intro r hr hnz; change r ∈ (arrayMutBack arenas.routers6 r1).val at hr
                  rw [hrv] at hr; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr
                  exact absurd hno_r6_addr hnz }

/-- Initial state facts for a newly constructed bare-IP `Link<Arrays>`. -/
structure NewOkBareIpPost (s₀ : ArrayLink) : Prop where
  medium : s₀.medium = .Ip
  addresses_len : s₀.addresses_len = 0#usize
  owed_start : s₀.owed_start = 0#usize
  owed_len : s₀.owed_len = 0#usize
  owed_up_start : s₀.owed_up_start = 0#usize
  owed_up_len : s₀.owed_up_len = 0#usize
  now : s₀.now = 0#u64
  due : s₀.due = core.num.U64.MAX
  arp_due : s₀.arp_due = core.num.U64.MAX
  unheld_since : s₀.unheld_since = .Never
  keep_ms : s₀.keep_ms = KEEP_MS
  own_len : s₀.nd.own_len = 0#usize
  link_mtu : s₀.nd.link_mtu = 1500#u32
  cur_hop_limit : s₀.nd.cur_hop_limit = 0#u8
  retrans_ms : s₀.nd.retrans_ms = nd.RETRANS_TIMER_MS
  enabled : s₀.nd.enabled = .No
  solicit_at : s₀.nd.solicit_at = core.num.U64.MAX
  solicitations : s₀.nd.solicitations = 0#u8
  neighbours_empty : ∀ n ∈ s₀.neighbours.val, n = NO_NEIGHBOUR
  cache_empty : ∀ n ∈ s₀.nd.cache.val, n.address = 0#u128
  routers_empty : ∀ r ∈ s₀.nd.routers.val, r.address = 0#u128

/-- Extracting the initial state fields from a successful bare-IP `Link.new`. -/
theorem new_ok_bare_ip (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (seed : U64) (s₀ : ArrayLink)
    (hnew : fictionet_layer_link.Link.new Mem config arenas .Ip address seed = ok (some s₀)) :
    NewOkBareIpPost s₀ := by
  have hidx : ∀ (k : Nat) (hk : k < 6),
      Array.index_usize address (UScalar.ofNatCore k (by scalar_tac)) = ok (address.val.getD k 0#u8) := by
    intro k hk
    have hlt : k < address.val.length := by rw [address.property]; exact hk
    obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec
      (Std.Array.index_usize_spec address (UScalar.ofNatCore k (by scalar_tac)) (by simp [address.property]; exact hk))
    rw [hb, hbv]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  unfold fictionet_layer_link.Link.new at hnew
  cases hl : memory.layout config with
  | vis _ _ => simp [hl] at hnew
  | div => simp [hl] at hnew
  | ret l =>
    simp only [hl, bind_tc_ok, Std.bind_ok] at hnew
    cases hf : memory.Arenas.fit Mem arenas l with
    | vis _ _ => simp [hf] at hnew
    | div => simp [hf] at hnew
    | ret b =>
      simp only [hf, bind_tc_ok, Std.bind_ok] at hnew
      cases b with
      | false => simp at hnew
      | true =>
        simp only [↓reduceIte, Std.bind_ok, lift] at hnew
        have h0 := hidx 0 (by omega); have h1 := hidx 1 (by omega); have h2 := hidx 2 (by omega)
        have h3 := hidx 3 (by omega); have h4 := hidx 4 (by omega); have h5 := hidx 5 (by omega)
        change Array.index_usize address 0#usize = ok (address.val.getD 0 0#u8) at h0
        change Array.index_usize address 1#usize = ok (address.val.getD 1 0#u8) at h1
        change Array.index_usize address 2#usize = ok (address.val.getD 2 0#u8) at h2
        change Array.index_usize address 3#usize = ok (address.val.getD 3 0#u8) at h3
        change Array.index_usize address 4#usize = ok (address.val.getD 4 0#u8) at h4
        change Array.index_usize address 5#usize = ok (address.val.getD 5 0#u8) at h5
        rw [h0, Std.bind_ok, h1, Std.bind_ok, h2, Std.bind_ok, h3, Std.bind_ok, h4, Std.bind_ok,
          h5, Std.bind_ok] at hnew
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnew
        obtain ⟨rm, st', hsam, -⟩ := sample_from_spec (seed ||| 1#u64) nd.REACHABLE_TIME_MS
          (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits])
        obtain ⟨o1, ho1, -, -⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN (own_clone_eq _))
        obtain ⟨c1, hc1, -, hc1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
        obtain ⟨r1, hr1, -, hr1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice nd.NO_ROUTER6 (router6_clone_eq _))
        obtain ⟨nb1, hnb1, -, hnb1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice NO_NEIGHBOUR (nb_clone_eq _))
        simp only [Slice.length, Array.val_to_slice, arenas.neighbours6.property] at hc1v
        simp only [Slice.length, Array.val_to_slice, arenas.routers6.property] at hr1v
        simp only [Slice.length, Array.val_to_slice, arenas.neighbours.property] at hnb1v
        let nd₀ : ArrayNd :=
          { own := arrayMutBack arenas.own o1, own_len := 0#usize,
            cache := arrayMutBack arenas.neighbours6 c1, routers := arrayMutBack arenas.routers6 r1,
            base_reachable_ms := nd.REACHABLE_TIME_MS, reachable_ms := rm, retrans_ms := nd.RETRANS_TIMER_MS,
            cur_hop_limit := 0#u8, link_mtu := nd.MAX_ETHERNET_MTU, dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS,
            loopback := .No, solicitations := 0#u8, solicit_at := core.num.U64.MAX, seed := st',
            generation := 0#u64, dests := Array.repeat 8#usize nd.NO_DEST6, enabled := .No, enabled_at := 0#u64,
            rs_delay := 0#u64, last_rs := .Never, ns_unheld := .Never, dest_next := 0#usize }
        have hnd : nd.Nd.new Mem seed arenas.own arenas.neighbours6 arenas.routers6 = ok nd₀ := by
          unfold nd.Nd.new
          simp [lift, hsam, mem_own_mut, mem_cache_mut, mem_routers_mut, array_as_mut_eq, ho1, hc1, hr1, nd₀]
        simp [hnd, mem_nb_mut, array_as_mut_eq, hnb1] at hnew
        subst hnew
        have hnbv : (arrayMutBack arenas.neighbours nb1).val = List.replicate 8 NO_NEIGHBOUR := by
          rw [arrayMutBack_val _ _ (by rw [hnb1v]; simp)]; simpa using hnb1v
        have hcv : (arrayMutBack arenas.neighbours6 c1).val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
          rw [arrayMutBack_val _ _ (by rw [hc1v]; simp)]; simpa using hc1v
        have hrv : (arrayMutBack arenas.routers6 r1).val = List.replicate 2 nd.NO_ROUTER6 := by
          rw [arrayMutBack_val _ _ (by rw [hr1v]; simp)]; simpa using hr1v
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [nd₀, nd.MAX_ETHERNET_MTU], rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
        · intro n hn; change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
          rw [hnbv] at hn; exact (List.mem_replicate.mp hn).2
        · intro n hn; change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
          rw [hcv] at hn; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn; simp [nd.NO_NEIGHBOUR6]
        · intro r hr; change r ∈ (arrayMutBack arenas.routers6 r1).val at hr
          rw [hrv] at hr; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr; simp [nd.NO_ROUTER6]

/-- A newly constructed Link has the entire upward ring available for notices. -/
theorem new_resolution_capacity (config : memory.Config) (arenas : ArrayArenas)
    (medium : Medium) (address : Std.Array U8 6#usize) (seed : U64) (s : ArrayLink)
    (run : fictionet_layer_link.Link.new Mem config arenas medium address seed = ok (some s)) :
    ResolutionCapacity s := by
  cases medium with
  | Ip =>
    have empty := (new_ok_bare_ip config arenas address seed s run).owed_up_len
    exact resolution_capacity_of_ordinary_length s (by rw [empty]; decide)
  | Ethernet =>
    obtain ⟨individual, _, _, _, q, steps, _, inv⟩ := new_ok_refines_eth config arenas address seed s run
    have initial : q = _root_.Link.Calls.State.initial (linkCfg address individual s.nd.reachable_ms.val) := by
      generalize trace : ([] : List _root_.Link.Calls.Ev) = events at steps
      cases steps with
      | nil start => exact start
      | snoc _ _ => simp at trace
    have empty : q.nd.owedUp = [] := by rw [initial]; rfl
    have len := congrArg List.length inv.owed_up_eq
    rw [empty] at len
    have zero : s.owed_up_len.val = 0 := by simpa [ringElems] using len.symm
    exact resolution_capacity_of_ordinary_length s (by omega)

#print axioms new_resolution_capacity

/-! ## Clock advancement (`tick`) and ARP table expiry flushing -/

/-- Advancing `s.now` to `now'` (`s.now ≤ now'`) preserves `StateInv` via `State.at`. -/
theorem StateInv.tick {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now' : U64) (hle : s.now.val ≤ now'.val) :
    StateInv c { s with now := now' } (q.at now'.val) := by
  refine
    { medium := inv.medium
      station_hrd := inv.station_hrd
      station_hw := inv.station_hw
      station_mac := inv.station_mac
      station_active := inv.station_active
      station_promisc := inv.station_promisc
      station_timeout := inv.station_timeout
      station_broadcasts := inv.station_broadcasts
      keep_ms_eq := inv.keep_ms_eq
      transmits_eq := inv.transmits_eq
      dad_one := inv.dad_one
      loopback_c := inv.loopback_c
      loopback_s := inv.loopback_s
      timerSlack_eq := inv.timerSlack_eq
      bareIp_false := inv.bareIp_false
      maxAddrs4_eq := inv.maxAddrs4_eq
      maxAddrs6_eq := inv.maxAddrs6_eq
      maxOwedUp_eq := inv.maxOwedUp_eq
      maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
      supportsLifetimes_eq := inv.supportsLifetimes_eq
      clock_eq := rfl
      addrs4_len := inv.addrs4_len
      addrs4_nodup := inv.addrs4_nodup
      addrs4_eq := inv.addrs4_eq
      nb_nodup := inv.nb_nodup
      nb_resolved_in_table := fun n hn hr hlt =>
        inv.nb_resolved_in_table n hn hr (Nat.lt_of_le_of_lt hle hlt)
      table_in_nb := fun ea hea hlt =>
        inv.table_in_nb ea hea (Nat.lt_of_le_of_lt hle hlt)
      table_pro := fun ea hea =>
        let ⟨h1, h2, h3, h4⟩ := inv.table_pro ea hea
        ⟨h1, h2, h3, Nat.le_trans h4 hle⟩
      table_nodup := inv.table_nodup
      asked_bound := fun p hp => by
        rcases inv.asked_bound p hp with h | h
        · exact Or.inl h
        · exact Or.inr (Nat.le_trans h hle)
      nb_arp_unresolved_wanted := inv.nb_arp_unresolved_wanted
      nb_arp_attempts := inv.nb_arp_attempts
      nb_arp_waiting := fun row member unresolved => by
        obtain ⟨cooldown, table⟩ := inv.nb_arp_waiting row member unresolved
        exact ⟨fun expiry prior => (cooldown expiry prior).trans hle,
          fun counted entry found same => (table counted entry found same).trans hle⟩
      nb_arp_cooldown := fun address expiry active => inv.nb_arp_cooldown address expiry (Nat.lt_of_le_of_lt hle active)
      asked_spacing := inv.asked_spacing
      nb_asked_le := fun n hn a ha => Nat.le_trans (inv.nb_asked_le n hn a ha) hle
      unheld_le := ⟨fun u hu => Nat.le_trans (inv.unheld_le.1 u hu) hle, inv.unheld_le.2⟩
      arp_due_bound := inv.arp_due_bound
      nb_want_unicast := inv.nb_want_unicast
      owed_start_lt := inv.owed_start_lt
      owed_len_le := inv.owed_len_le
      owed_arp_rel := inv.owed_arp_rel
      owed_nd_rel := by
        obtain ⟨dropped, live, heq, hdrop, hlive⟩ := inv.owed_nd_rel
        refine ⟨dropped, live, heq, fun x hx => ?_, hlive.imp fun {out sol} h => ?_⟩
        · rcases hdrop x hx with hmd | ⟨h1, h2, h3⟩
          · exact Or.inl hmd
          · exact Or.inr ⟨h1, h2, Nat.lt_of_lt_of_le h3 hle⟩
        · refine { h with received_le := Nat.le_trans h.received_le ?_ }
          change q.arp.clock ≤ now'.val
          rw [inv.clock_eq]; exact hle
      owed_up_start_lt := inv.owed_up_start_lt
      owed_up_len_le := inv.owed_up_len_le
      owed_up_eq := inv.owed_up_eq
      ipv6_enabled := inv.ipv6_enabled
      own_len_le := inv.own_len_le
      own_nonzero := inv.own_nonzero
      own_nodup := inv.own_nodup
      own_eq := inv.own_eq
      dups_mem := inv.dups_mem
      dups_false := inv.dups_false
      own_dad_inv := fun i hi o ho ht => by
        obtain ⟨h1, h1r, h2, h3, h4⟩ := inv.own_dad_inv i hi o ho ht
        exact ⟨h1, h1r, Nat.le_trans h2 hle, h3, fun h =>
          let ⟨a, b, c⟩ := h4 h; ⟨a, Nat.le_trans b hle, c⟩⟩
      own_refused_inv := fun i hi o ho ht => by
        obtain ⟨h1, h2⟩ := inv.own_refused_inv i hi o ho ht
        exact ⟨h1, fun t ht => let ⟨a, b, c⟩ := h2 t ht; ⟨a, b, Nat.le_trans c hle⟩⟩
      active_count_lt := inv.active_count_lt
      cache_nodup := inv.cache_nodup
      cache_nonmcast := inv.cache_nonmcast
      cache_eq := inv.cache_eq
      cache_fields := fun n hn hnz => by
        obtain ⟨h1, h2, h3, h4, h5, h5a, h5b, h5c, h6, h7⟩ := inv.cache_fields n hn hnz
        exact ⟨h1, Nat.le_trans h2 hle, h3, h4, h5, h5a, h5b, h5c, h6, fun t ht => Nat.le_trans (h7 t ht) hle⟩
      cache_failed := inv.cache_failed
      nd_cooldown := inv.nd_cooldown.later hle
      owedNs_perm := inv.owedNs_perm
      nsTimes_bound := inv.nsTimes_bound
      ns_unheld_le := fun u hu => Nat.le_trans (inv.ns_unheld_le u hu) hle
      cache_spaced_le_since := inv.cache_spaced_le_since
      retransChangedAt_le := Nat.le_trans inv.retransChangedAt_le hle
      routers_nodup := inv.routers_nodup
      routers_eq := inv.routers_eq
      routers_fields := fun r hr hnz =>
        let ⟨h1, h2⟩ := inv.routers_fields r hr hnz
        ⟨Nat.le_trans h1 hle, h2⟩
      dests_nodup := inv.dests_nodup
      dests_nonmcast := inv.dests_nonmcast
      dest_next_lt := inv.dest_next_lt
      dests_eq := inv.dests_eq
      vars_eq := inv.vars_eq
      mtu_bounds := inv.mtu_bounds
      retrans_bounds := inv.retrans_bounds
      reachable_bounds := inv.reachable_bounds
      enabled_eq := inv.enabled_eq
      enabled_inv := ⟨inv.enabled_inv.1, fun he =>
        let ⟨h1, h2, h3⟩ := inv.enabled_inv.2 he
        ⟨Nat.le_trans h1 hle, h2, h3⟩⟩
      rs_len := ⟨inv.rs_len.1, inv.rs_len.2.1, fun a ha => Nat.le_trans (inv.rs_len.2.2 a ha) hle⟩
      rs_last := ⟨inv.rs_last.1, fun h =>
        let ⟨l, h1, h2, h3⟩ := inv.rs_last.2 h
        ⟨l, h1, Nat.le_trans h2 hle, h3⟩⟩
      rs_solicit_at := inv.rs_solicit_at
      due_bound := inv.due_bound }

/-- Updating `q.nd.missedDeadline` monotonically preserves `StateInv`. -/
theorem StateInv.with_missedDeadline {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (m : Bool)
    (hmono : q.nd.missedDeadline = true → m = true) :
    StateInv c s { q with nd := { q.nd with missedDeadline := m } } :=
  { inv with
    owed_nd_rel := by
      obtain ⟨dropped, live, heq, hdrop, hlive⟩ := inv.owed_nd_rel
      refine ⟨dropped, live, heq, fun x hx => ?_,
        hlive.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
      rcases hdrop x hx with hmd | hrest
      · exact Or.inl (hmono hmd)
      · exact Or.inr hrest }

/-- Erasing one expired ARP table entry preserves `StateInv`. -/
theorem StateInv.flush_one {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (e : _root_.Link.Arp.Entry) (a : Nat)
    (hmem : (e, a) ∈ q.arp.table) (hexp : a + c.station.timeout ≤ q.arp.clock) :
    ∃ m,
      _root_.Link.Calls.Step c q (.station (.flush q.arp.clock e a))
        { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
                 nd := { q.nd with missedDeadline := m } } ∧
      StateInv c s
        { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
                 nd := { q.nd with missedDeadline := m } } := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd q.arp.clock
  have hstep : _root_.Link.Calls.Step c q (.station (.flush q.arp.clock e a))
      { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
               nd := { q.nd with missedDeadline := m } } := by
    refine LinkStep.station_iff.mpr ⟨{ q.arp with table := q.arp.table.erase (e, a) }, m,
      { station := ⟨le_refl _, hmem, hexp, rfl⟩, missed := hm, next := rfl,
        ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
  refine ⟨m, hstep, ?_⟩
  have hne_ea : ∀ ea : _root_.Link.Arp.Entry × Nat,
      q.arp.clock < ea.2 + c.station.timeout → ea ≠ (e, a) := by
    intro ea hlt heq; subst heq; omega
  have hmem_erase : ∀ ea : _root_.Link.Arp.Entry × Nat,
      q.arp.clock < ea.2 + c.station.timeout →
      (ea ∈ q.arp.table.erase (e, a) ↔ ea ∈ q.arp.table) := by
    intro ea hlt
    exact List.mem_erase_of_ne (hne_ea ea hlt)
  refine (StateInv.with_missedDeadline (q := { q with arp := { q.arp with table := q.arp.table.erase (e, a) } }) ?_ m (fun h => hm.mpr (Or.inl h)))
  exact
    { inv with
      nb_resolved_in_table := fun n hn hr hlt => by
        obtain ⟨a', hmem', ha'⟩ := inv.nb_resolved_in_table n hn hr hlt
        refine ⟨a', (hmem_erase _ ?_).mpr hmem', ha'⟩
        have hkeq : c.station.timeout = s.keep_ms.val := inv.station_timeout
        have hclk : q.arp.clock = s.now.val := inv.clock_eq
        omega
      table_in_nb := fun ea hea hlt =>
        inv.table_in_nb ea (List.mem_of_mem_erase hea) hlt
      nb_arp_waiting := fun row member unresolved => by
        obtain ⟨cooldown, table⟩ := inv.nb_arp_waiting row member unresolved
        exact ⟨cooldown, fun counted entry found same =>
          table counted entry (List.mem_of_mem_erase found) same⟩
      table_pro := fun ea hea => inv.table_pro ea (List.mem_of_mem_erase hea)
      table_nodup := by
        have hsub : (q.arp.table.erase (e, a)).Sublist q.arp.table := List.erase_sublist
        exact (hsub.map (·.1.spa)).nodup inv.table_nodup }

/-- Concatenating two runs. -/
theorem runs_append {S E : Type} {init : S → Prop} {step : S → E → S → Prop}
    {l₁ l₂ : List E} {q₁ q₂ : S}
    (h₁ : Machines.Rfc.Runs init step l₁ q₁)
    (h₂ : Machines.Rfc.Runs (fun x => x = q₁) step l₂ q₂) :
    Machines.Rfc.Runs init step (l₁ ++ l₂) q₂ := by
  induction h₂ with
  | nil h => subst h; simpa using h₁
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact .snoc ih hstep

/-- What `flush_expired_with_nd` gives about `es`, `q'`. -/
structure FlushExpiredWithNdPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es,
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      (_root_.Link.Calls.rfc c).time e = some q.arp.clock)
  clock_eq : q'.arp.clock = q.arp.clock
  inv : StateInv c s q'
  fresh : (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout)
  nd_kept : (q.nd.missedDeadline = false → ¬ q.nd.Overdue c q.arp.clock → q'.nd = q.nd)

/-- Flush all expired ARP table entries via a silent sequence of `.station (.flush ...)` events. -/
private theorem StateInv.flush_expired_nd_aux (n : Nat) {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hlen : q.arp.table.length ≤ n) :
    ∃ es q', FlushExpiredWithNdPost c s q es q' := by
  induction n generalizing q with
  | zero =>
    have hemp : q.arp.table = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨[], q, { runs := .nil rfl, silent := by simp, clock_eq := rfl, inv := inv,
                    fresh := by simp [hemp], nd_kept := fun _ _ => rfl }⟩
  | succ k ih =>
    by_cases hall : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout
    · exact ⟨[], q, { runs := .nil rfl, silent := by simp, clock_eq := rfl, inv := inv,
                      fresh := hall, nd_kept := fun _ _ => rfl }⟩
    · have hex : ∃ ea ∈ q.arp.table, ea.2 + c.station.timeout ≤ q.arp.clock := by
        by_contra hno
        apply hall
        intro ea hea
        by_contra hle
        exact hno ⟨ea, hea, by omega⟩
      obtain ⟨⟨e, a⟩, hmem, hexp⟩ := hex
      obtain ⟨m, hstep, inv1⟩ := inv.flush_one e a hmem hexp
      have hlen1 : (q.arp.table.erase (e, a)).length ≤ k := by
        have hlt := List.length_erase_of_mem hmem
        omega
      obtain ⟨es, q', post⟩ := ih inv1 hlen1
      have hruns := post.runs
      have hsil := post.silent
      have quiet := post.nd_kept
      refine ⟨.station (.flush q.arp.clock e a) :: es, q', { runs := ?_, silent := ?_,
                                                             clock_eq := post.clock_eq, inv := post.inv, fresh := post.fresh, nd_kept := ?_ }⟩
      · have h0 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [] q :=
          .nil rfl
        have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
            [.station (.flush q.arp.clock e a)]
            { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
                     nd := { q.nd with missedDeadline := m } } :=
          .snoc h0 hstep
        simpa using runs_append h1 hruns
      · intro ev hev
        rcases List.mem_cons.mp hev with rfl | hrest
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact hsil ev hrest
      · intro missed overdue
        replace hstep := LinkStep.station_iff.mp hstep
        obtain ⟨_, reported, hstep⟩ := hstep
        have recorded := hstep.missed
        have assembled := hstep.next
        have same : reported = m := (congrArg (fun state => state.nd.missedDeadline) assembled).symm
        have clear : m = false := by
          cases value : m with
          | false => rfl
          | true =>
            exfalso
            rw [← same] at value
            rcases recorded.mp value with prior | late
            · rw [missed] at prior
              cases prior
            · exact overdue late
        have unchanged : { q.nd with missedDeadline := m } = q.nd := by
          rw [clear, ← missed]
        have quiet' := quiet (by rw [unchanged]; exact missed) (by rw [unchanged]; exact overdue)
        rw [unchanged] at quiet'
        exact quiet'

/-- Clearing expired ARP entries preserves neighbor discovery when its deadlines are current. -/
theorem StateInv.flush_expired_with_nd {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ es q', FlushExpiredWithNdPost c s q es q' :=
  inv.flush_expired_nd_aux q.arp.table.length (le_refl _)


/-- What `flush_expired` gives about `es`, `q'`. -/
structure FlushExpiredPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es,
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      (_root_.Link.Calls.rfc c).time e = some q.arp.clock)
  clock_eq : q'.arp.clock = q.arp.clock
  inv : StateInv c s q'
  fresh : (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout)

theorem StateInv.flush_expired {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ es q', FlushExpiredPost c s q es q' :=
  by
    obtain ⟨es, final, post⟩ := inv.flush_expired_with_nd
    exact ⟨es, final, { runs := post.runs,
                        silent := post.silent,
                        clock_eq := post.clock_eq,
                        inv := post.inv,
                        fresh := post.fresh }⟩

/-- What `forget_unkept` gives about `es`, `q'`. -/
structure ForgetUnkeptPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (x : U32) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun y => y = q) (_root_.Link.Calls.Step c) es q'
  quiet : (∀ e ∈ es,
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      (_root_.Link.Calls.rfc c).time e = none)
  clock_eq : q'.arp.clock = q.arp.clock
  addrs4_eq : q'.addrs4 = q.addrs4
  nd_eq : q'.nd = q.nd
  inv : StateInv c s q'
  fresh : (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout)
  spa_ne : (∀ ea ∈ q'.arp.table, ea.1.spa ≠ bytes4 x)

/-- With every entry within its timeout and the hold-back over, the pair of
an address `x` the cache does not hold is dropped (`Station.Ev.forget`, the
bounded-memory relaxation), so RFC 826's table holds no pair for `x`. -/
theorem StateInv.forget_unkept {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (x : U32)
    (hover : ∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val)
    (hnot : ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val → n.address ≠ x)
    (hfresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout) :
    ∃ es q', ForgetUnkeptPost c s q x es q' := by
  by_cases hex : ∃ ea ∈ q.arp.table, ea.1.spa = bytes4 x
  swap
  · exact ⟨[], q, { runs := .nil rfl,
                    quiet := by simp,
                    clock_eq := rfl,
                    addrs4_eq := rfl,
                    nd_eq := rfl,
                    inv := inv,
                    fresh := hfresh,
                    spa_ne := fun ea hea h => hex ⟨ea, hea, h⟩ }⟩
  obtain ⟨⟨e, a⟩, hmem, hspa⟩ := hex
  have hkeq : c.station.timeout = s.keep_ms.val := inv.station_timeout
  have hclk : q.arp.clock = s.now.val := inv.clock_eq
  have hlive : s.now.val < a + s.keep_ms.val := by
    have := hfresh _ hmem; rw [hclk, hkeq] at this; exact this
  have hover' : _root_.Link.Station.HoldBackOver c.station.timeout q.arp.heldBack q.arp.clock := by
    rcases inv.table_in_nb _ hmem hlive with ⟨n, hn, hnr, hne, -, hnu⟩ | ⟨u, hu⟩
    · exfalso
      apply hnot n hn hnr (by rw [hnu]; exact hlive)
      apply bytes4_inj
      rw [← hspa]
      simp only at hne
      rw [hne]
    · refine ⟨u.val, ?_, ?_⟩
      · rw [inv.unheld_le.2, hu]; rfl
      · rw [hkeq, hclk]; exact hover u hu
  let q' : _root_.Link.Calls.State :=
    { q with arp := { q.arp with table := q.arp.table.erase (e, a) } }
  have hstep : _root_.Link.Calls.Step c q (.station (.forget e a)) q' :=
    LinkStep.station_iff.mpr ⟨{ q.arp with table := q.arp.table.erase (e, a) }, q.nd.missedDeadline, { station := ⟨hmem, hover', rfl⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
  have hnodup : q.arp.table.Nodup := List.Nodup.of_map _ inv.table_nodup
  have hmem_erase : ∀ ea, ea.1.spa ≠ bytes4 x →
      (ea ∈ q.arp.table.erase (e, a) ↔ ea ∈ q.arp.table) := by
    intro ea hne
    refine List.mem_erase_of_ne (fun h => hne ?_)
    rw [h]; exact hspa
  have hinv' : StateInv c s q' :=
    { inv with
      nb_resolved_in_table := fun n hn hr hlt => by
        obtain ⟨a', hmem', ha'⟩ := inv.nb_resolved_in_table n hn hr hlt
        refine ⟨a', (hmem_erase _ ?_).mpr hmem', ha'⟩
        intro h
        exact hnot n hn hr hlt (bytes4_inj h)
      table_in_nb := fun ea hea hlt =>
        inv.table_in_nb ea (List.mem_of_mem_erase hea) hlt
      nb_arp_waiting := fun row member unresolved => by
        obtain ⟨cooldown, table⟩ := inv.nb_arp_waiting row member unresolved
        exact ⟨cooldown, fun counted entry found same =>
          table counted entry (List.mem_of_mem_erase found) same⟩
      table_pro := fun ea hea => inv.table_pro ea (List.mem_of_mem_erase hea)
      table_nodup := by
        have hsub : (q.arp.table.erase (e, a)).Sublist q.arp.table := List.erase_sublist
        exact (hsub.map (·.1.spa)).nodup inv.table_nodup }
  refine ⟨[.station (.forget e a)], q', { runs := .snoc (log := []) (.nil rfl) hstep,
                                          quiet := ?_,
                                          clock_eq := rfl,
                                          addrs4_eq := rfl,
                                          nd_eq := rfl,
                                          inv := hinv',
                                          fresh := fun ea hea => hfresh ea (List.mem_of_mem_erase hea),
                                          spa_ne := ?_ }⟩
  · intro ev hev
    simp only [List.mem_singleton] at hev
    subst hev
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro ea hea heq
    obtain ⟨hne, hin⟩ := (List.Nodup.mem_erase_iff hnodup).mp hea
    exact hne (List.inj_on_of_nodup_map inv.table_nodup hin hmem (by rw [heq, hspa]))

/-- Invert a successful Result bind. -/
theorem bind_success {α β : Type} {r : Result α} {f : α → Result β} {y : β}
    (h : (r >>= f) = ok y) : ∃ x, r = ok x ∧ f x = ok y := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa only [bind_tc_ok] using h⟩
  | vis e k => simp only [bind_tc_vis, vis_not_ok] at h
  | div => simp only [bind_tc_div, div_not_ok] at h

private theorem emit_dad_owed_up_eq (s next : ArrayLink) (now : U64) (idx : Usize)
    (out written : Slice U8) (run : discovery.Link.emit_dad Mem s now idx out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.emit_dad at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem emit_ns_owed_up_eq (s next : ArrayLink) (now : U64) (idx : Usize)
    (out written : Slice U8) (run : discovery.Link.emit_ns Mem s now idx out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.emit_ns at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem emit_rs_owed_up_eq (s next : ArrayLink) (now : U64)
    (out written : Slice U8) (run : discovery.Link.emit_rs Mem s now out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.emit_rs at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem write_nd_ready_owed_up_eq (s next : ArrayLink) (now : U64)
    (out written : Slice U8) (ready : Bool)
    (run : discovery.Link.write_nd_ready Mem s now out = ok (ready, next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.write_nd_ready at run
  obtain ⟨idx, _, run⟩ := bind_success run
  split at run
  · obtain ⟨⟨after, wire⟩, emitted, finished⟩ := bind_success run
    have same : after = next := congrArg (fun result => result.2.1) (Result.ok_injective finished)
    rw [← same]
    exact emit_dad_owed_up_eq s after now idx out wire emitted
  · obtain ⟨idx, _, run⟩ := bind_success run
    obtain ⟨_, _, run⟩ := bind_success run
    split at run
    · obtain ⟨⟨after, wire⟩, emitted, finished⟩ := bind_success run
      have same : after = next := congrArg (fun result => result.2.1) (Result.ok_injective finished)
      rw [← same]
      exact emit_ns_owed_up_eq s after now idx out wire emitted
    · obtain ⟨_, _, run⟩ := bind_success run
      split at run
      · obtain ⟨⟨after, wire⟩, emitted, finished⟩ := bind_success run
        have same : after = next := congrArg (fun result => result.2.1) (Result.ok_injective finished)
        rw [← same]
        exact emit_rs_owed_up_eq s after now out wire emitted
      · exact (congrArg (fun result => result.2.1.owed_up_len) (Result.ok_injective run)).symm

private theorem write_request_owed_up_eq (s next : ArrayLink) (out written : Slice U8)
    (run : Link.write_request Mem s out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold Link.write_request at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  split at run
  · exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm
  · repeat' obtain ⟨_, _, run⟩ := bind_success run
    exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem pop_owed_up_eq (s next : ArrayLink) (offset : Usize) (item : Owed)
    (run : Link.pop_owed Mem s offset = ok (item, next)) :
    next.owed_up_len = s.owed_up_len := by
  unfold Link.pop_owed at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.2.owed_up_len) (Result.ok_injective run)).symm

/-- A Link control emission itself neither enqueues nor removes upward records. -/
theorem emit_owed_up_eq (s next : ArrayLink) (now : U64) (out written : Slice U8)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Mem s now out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at run
  rw [advance_spec, Std.bind_ok] at run
  generalize clocked : (if callNow now > s.now then callNow now else s.now) = clock at run
  obtain ⟨_, _, run⟩ := bind_success run
  split at run
  · obtain ⟨⟨ready, after, wire⟩, emitted, run⟩ := bind_success run
    simp only [uncurry_apply_pair] at run
    have sameUp := write_nd_ready_owed_up_eq _ after _ out wire ready emitted
    split at run
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact sameUp
    · exact (write_request_owed_up_eq _ _ _ _ run).trans sameUp
  · obtain ⟨⟨item, after⟩, popped, run⟩ := bind_success run
    simp only [uncurry_apply_pair] at run
    have sameUp := pop_owed_up_eq _ after _ item popped
    cases item <;>
      (repeat' obtain ⟨_, _, run⟩ := bind_success run)
    all_goals
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact sameUp

#print axioms emit_owed_up_eq

end LinkLayerState
