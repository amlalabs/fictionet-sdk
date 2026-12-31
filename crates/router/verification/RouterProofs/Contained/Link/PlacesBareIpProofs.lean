import RouterProofs.Contained.Link.PlacesLinkProofs
import RouterProofs.Top.GlueNonPoll
import LinkLayer.Top.BareArrive
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Elapsed
import LinkLayer.Effect.OweUp
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.Pull
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Wanted

/-! # Bare-IP (`Medium.Ip`) proofs for router `Places` link operations

Discharges all eight bare-IP (`Medium.Ip`) link operations (`arrive`,
`resolving`, `want`, `timers`, `pull`, `prepare`, `new` on `routerConfig`,
and `call`) directly on `PlacesLinkStateRel` for `PlacesBridge`. -/
open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv PlacesArenas)
set_option autoImplicit false
namespace RouterProofs.Contained.Link

/-! ## 1. Shared array, lookup, timer, ARP-failure, and `wanted` helpers -/

private theorem places_array_fill_val {α : Type} {N : Usize}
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

theorem places_array_update_val {α : Type} {N : Usize}
    (a : Std.Array α N) {i : Usize} {x : α} {sl s' : Slice α} {back : Slice α → Std.Array α N}
    (hlt : i.val < N.val) (hmut : Array.Insts.CoreConvertAsMutSlice.as_mut a = ok (sl, back))
    (hupd : Slice.update sl i x = ok s') :
    (back s').val = a.val.set i.val x := by
  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  obtain ⟨s1, hs1, hs1v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec a.to_slice i x (by simp [Slice.length, Array.val_to_slice, a.property]; exact hlt))
  obtain rfl := Library.ok_inj (hupd.symm.trans hs1)
  have hs : s'.val = a.val.set i.val x := by rw [hs1v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
  rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hs, List.length_set]; exact a.property), hs]

private theorem places_nd_place_eq_8_of_ip {l : PLink}
    (hextra : Top.ExtraSettleInv l) (hip : l.medium = .Ip) (addr : U128) :
    nd.Nd.place Effect.Places.placesMem l.nd addr = ok 8#usize := by
  obtain ⟨at_, hplace, _⟩ := Top.places_nd_place_ok l.nd addr
  obtain ⟨hle, hfound, _⟩ := Top.places_nd_place_spec hplace
  have hat8 : at_ = 8#usize := by
    by_contra hne
    have hlt : at_.val < 8 := by have : at_.val ≠ 8 := fun h8 => hne (UScalar.eq_of_val_eq h8); omega
    obtain ⟨ha0, hmap⟩ := hfound hlt
    cases hg : l.nd.cache.val[at_.val]? with
    | none => rw [hg] at hmap; cases hmap
    | some n => rw [hg] at hmap; exact ha0 ((Option.some.inj hmap).symm.trans (hextra.ip_cache_empty hip at_.val hlt n hg))
  exact hat8 ▸ hplace

private theorem places_nd_entry_none_of_ip {l : PLink} (hextra : Top.ExtraSettleInv l) (hip : l.medium = .Ip) (addr : U128) :
    nd.Nd.entry Effect.Places.placesMem l.nd addr = ok none := by
  unfold nd.Nd.entry; rw [places_nd_place_eq_8_of_ip hextra hip addr, Std.bind_ok]
  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache) _ = _; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  have hlen8 : Slice.len l.nd.cache.to_slice = 8#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; simp only [Slice.length, Array.val_to_slice, l.nd.cache.property])
  rw [hlen8, ite_eq_left rfl]

theorem places_nd_resolved_none_of_ip {l : PLink} (hextra : Top.ExtraSettleInv l) (hip : l.medium = .Ip) (addr : U128) :
    nd.Nd.resolved Effect.Places.placesMem l.nd addr = ok none := by
  unfold nd.Nd.resolved; rw [places_nd_entry_none_of_ip hextra hip addr, Std.bind_ok]

private theorem places_resolving_v6_false_of_ip {l : PLink} (hextra : Top.ExtraSettleInv l) (hip : l.medium = .Ip) (a : Std.Array U8 16#usize) :
    Link.resolving Effect.Places.placesMem l (.V6 a) = ok false := by
  unfold Link.resolving; simp only [lift, places_nd_entry_none_of_ip hextra hip, Std.bind_ok]

private theorem places_resolving_v4_false_of_empty {l : PLink}
    (hinv : PlacesLinkInv l) (hempty : ∀ n ∈ l.neighbours.val, n.kept = .Empty) (a : Std.Array U8 4#usize) :
    Link.resolving Effect.Places.placesMem l (.V4 a) = ok false := by
  unfold Link.resolving; simp only [lift, Std.bind_ok]
  obtain ⟨at_, hat⟩ := Top.places_place_of_ok l (core.num.U32.from_be_bytes a) hinv.neighbours_used_le
  rw [hat, Std.bind_ok, Effect.Interface.places_neighbours_len_eq, Std.bind_ok]
  by_cases hge : at_ >= 8#usize
  · rw [ite_eq_left hge]
  · rw [ite_eq_right hge]
    change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.neighbours) _ = _; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec l.neighbours.to_slice at_ (by simp [Slice.length, Array.val_to_slice, l.neighbours.property]; scalar_tac))
    rw [hn, Std.bind_ok, LinkEffect.pending_eq, hempty n (List.mem_of_getElem? (places_slice_get_eq l.neighbours hn).2),
      LinkEffect.isPending_empty, Std.bind_ok]
    cases n.want <;> simp only [Std.bind_ok, Bool.false_and]

private theorem places_fail_due_arp_id_of_empty {l : PLink}
    (hempty : ∀ n ∈ l.neighbours.val, n.kept = .Empty) (t : U64) :
    Link.fail_due_arp Effect.Places.placesMem l t = ok l := by
  have hloop : ∀ (k : Nat) (idx : Usize), 8 - idx.val = k → idx.val ≤ 8 →
      Link.fail_due_arp_loop Effect.Places.placesMem l t idx = ok l := by
    intro k; induction k with
    | zero => intro idx _ _; rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok, ite_eq_right (by scalar_tac)]
    | succ k ih =>
      intro idx _ _; rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok, ite_eq_left (by scalar_tac)]
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.neighbours) _ = _; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, l.neighbours.property]; scalar_tac))
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next idx 8#usize (by scalar_tac)
      rw [hn, Std.bind_ok, LinkEffect.pending_eq, hempty n (List.mem_of_getElem? (places_slice_get_eq l.neighbours hn).2),
        LinkEffect.isPending_empty, Std.bind_ok, ite_eq_right Bool.false_ne_true, Std.bind_ok, hnxt, Std.bind_ok]
      exact ih nxt (by omega) (by omega)
  unfold Link.fail_due_arp; exact hloop 8 0#usize rfl (by decide)

private theorem places_wanted_eq_8_of_empty {l : PLink} {now : U64} {idx : Usize}
    (hempty : ∀ n ∈ l.neighbours.val, n.kept = .Empty) (hw : Link.wanted Effect.Places.placesMem l now = ok idx) :
    idx = 8#usize := by
  cases (LinkEffect.wanted_effect Effect.Places.placesMem l now idx).mp hw with
  | unaddressed hlen _ => rw [Effect.Interface.places_neighbours_len_eq] at hlen; exact (Library.ok_inj hlen).symm
  | scan hlen _ hfirst =>
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    cases hfirst with
    | none _ => rfl
    | hit _ _ _ hhit =>
      cases hhit with
      | hit hasRef hread hasks =>
        change Array.Insts.CoreConvertAsRefSlice.as_ref l.neighbours = ok _ at hasRef
        rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
        have hp := ((LinkEffect.asksNow_eq_true _ now).mp hasks).1
        rw [hempty _ (List.mem_of_getElem? (places_slice_get_eq l.neighbours hread).2), LinkEffect.isPending_empty] at hp; cases hp

private theorem places_next_due_max_of_bare_ip {l : PLink}
    (hinv : PlacesLinkInv l) (hextra : Top.ExtraSettleInv l) (hq : PlacesBareIpQuiet l) :
    discovery.Link.next_due Effect.Places.placesMem l = ok core.num.U64.MAX := by
  obtain ⟨owned, howned, _⟩ := Top.places_nd_owned_ok l.nd hinv.own_len_le
  obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hinv.own_len_le howned
  have h8 : l.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, l.nd.cache.property]
  have h2 : l.nd.routers.to_slice.length = 2 := by simp [Slice.length, Array.val_to_slice, l.nd.routers.property]
  have hloop0 : ∀ (k : Nat) (at_ : Usize), owned.length - at_.val = k → at_.val ≤ owned.length →
      discovery.Link.next_due_loop0 core.num.U64.MAX owned at_ = ok core.num.U64.MAX := by
    intro k; induction k with
    | zero => intro at_ _ _; rw [discovery.Link.next_due_loop0.eq_1, ite_eq_right (by scalar_tac)]
    | succ k ih =>
      intro at_ _ _; rw [discovery.Link.next_due_loop0.eq_1, ite_eq_left (by scalar_tac)]
      obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
      have hget : l.nd.own.val[at_.val]? = some o := by
        rw [← hoget at_.val (by omega), List.getElem?_eq_getElem (show at_.val < owned.val.length by simpa [Slice.length] using (by omega : at_.val < owned.length))]
        exact congrArg some hov.symm
      obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len owned) (by scalar_tac)
      rw [ho, Std.bind_ok, hq.own_assigned at_.val (by omega) o hget]
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]; exact ih at1 (by omega) (by omega)
  have hloop1 : ∀ (k : Nat) (p : Usize), 8 - p.val = k → p.val ≤ 8 →
      discovery.Link.next_due_loop1 Effect.Places.placesMem l.medium l.receive_limit l.device_mtu l.address
        l.addresses l.addresses_len l.ipv4_broadcasts l.broadcasts_capacity l.broadcasts_len l.neighbours
        l.neighbours_used l.neighbour_hint l.keep_ms l.unreachable_ms l.nd.own l.nd.own_len l.nd.cache
        l.nd.routers l.nd.base_reachable_ms l.nd.reachable_ms l.nd.retrans_ms l.nd.cur_hop_limit l.nd.link_mtu
        l.nd.dad_transmits l.nd.solicitations core.num.U64.MAX l.nd.random l.nd.nonces l.nd.generation
        l.nd.router_told l.nd.router_next l.nd.dests l.nd.enabled l.nd.enabled_at l.nd.rs_delay l.nd.last_rs
        l.nd.ns_unheld l.nd.dest_next l.owed l.owed_start l.owed_len l.owed_up l.owed_up_start l.owed_up_len
        l.upward_notices l.now l.due l.arp_due l.deferred l.last_deferral l.prior_deferral
        core.num.U64.MAX l.nd.cache.to_slice p = ok core.num.U64.MAX := by
    intro k; induction k with
    | zero => intro p _ _; rw [discovery.Link.next_due_loop1.eq_1, ite_eq_right (by have := Slice.len_val l.nd.cache.to_slice; simp only [Slice.length] at h8; scalar_tac)]
    | succ k ih =>
      intro p _ _; rw [discovery.Link.next_due_loop1.eq_1, ite_eq_left (by have := Slice.len_val l.nd.cache.to_slice; simp only [Slice.length] at h8; scalar_tac)]
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l.nd.cache.to_slice p (by omega))
      obtain ⟨p1, hp1, hp1v⟩ := Loop.loopIndex_next p 8#usize (by scalar_tac)
      rw [hn, Std.bind_ok, hextra.ip_cache_empty hq.medium_ip p.val (by omega) n (places_slice_get_eq l.nd.cache hn).2]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hp1]; exact ih p1 (by omega) (by omega)
  have hloop2 : ∀ (k : Nat) (r : Usize), 2 - r.val = k → r.val ≤ 2 →
      discovery.Link.next_due_loop2 core.num.U64.MAX l.nd.routers.to_slice r = ok core.num.U64.MAX := by
    intro k; induction k with
    | zero => intro r _ _; rw [discovery.Link.next_due_loop2.eq_1, ite_eq_right (by have := Slice.len_val l.nd.routers.to_slice; simp only [Slice.length] at h2; scalar_tac)]
    | succ k ih =>
      intro r _ _; rw [discovery.Link.next_due_loop2.eq_1, ite_eq_left (by have := Slice.len_val l.nd.routers.to_slice; simp only [Slice.length] at h2; scalar_tac)]
      obtain ⟨rt, hrt, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l.nd.routers.to_slice r (by omega))
      have hrt0 : rt.address = 0#u128 := by have hg := hinv.routers_empty r.val (by omega); rw [(places_slice_get_eq l.nd.routers hrt).2] at hg; exact Option.some.inj hg
      obtain ⟨r1, hr1, hr1v⟩ := Loop.loopIndex_next r 2#usize (by scalar_tac)
      rw [hrt, Std.bind_ok, hrt0]; simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hr1]
      exact ih r1 (by omega) (by omega)
  unfold discovery.Link.next_due
  rw [howned, Std.bind_ok, hextra.solicit_at_max, hloop0 owned.length 0#usize (by scalar_tac) (Nat.zero_le _), Std.bind_ok]
  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache) _ = _; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok, hloop1 8 0#usize rfl (by decide), Std.bind_ok]
  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.routers) _ = _; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok, hloop2 2 0#usize rfl (by decide)]

/-- On a quiet bare-IP `Places` link, `discovery::Link::timers` only sets `due`
to `u64::MAX` and leaves every other field unchanged. -/
theorem places_timers_bare_ip_eq {l : PLink}
    (hinv : PlacesLinkInv l) (hextra : Top.ExtraSettleInv l) (hq : PlacesBareIpQuiet l) (now : U64) :
    discovery.Link.timers Effect.Places.placesMem l now = ok { l with due := core.num.U64.MAX } := by
  have hl0 : ∀ (k : Nat) (at_ : Usize), l.nd.own_len.val - at_.val = k → at_.val ≤ l.nd.own_len.val →
      discovery.Link.timers_loop0 Effect.Places.placesMem l now at_ = ok (LinkEffect.row49Of l) := by
    intro k; induction k with
    | zero => intro at_ _ _; rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (by scalar_tac)]; rfl
    | succ k ih =>
      intro at_ _ _; rw [discovery.Link.timers_loop0.eq_1, ite_eq_left (by scalar_tac)]
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.own) _ = _; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
      obtain ⟨o, ho, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l.nd.own.to_slice at_ (by have := hinv.own_len_le; simp [Slice.length, Array.val_to_slice, l.nd.own.property]; scalar_tac))
      obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ l.nd.own_len (by omega)
      rw [ho, Std.bind_ok, hq.own_assigned at_.val (by omega) o (places_slice_get_eq l.nd.own ho).2]
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]; exact ih at1 (by omega) (by omega)
  have hl1 : ∀ (k : Nat) (p : Usize), 8 - p.val = k → p.val ≤ 8 →
      discovery.Link.timers_loop1 Effect.Places.placesMem l now p = ok (LinkMarkFree.rowOf l) := by
    intro k; induction k with
    | zero => intro p _ _; rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok, ite_eq_right (by scalar_tac)]; rfl
    | succ k ih =>
      intro p _ _; rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok, ite_eq_left (by scalar_tac)]
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache) _ = _; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l.nd.cache.to_slice p (by simp [Slice.length, Array.val_to_slice, l.nd.cache.property]; scalar_tac))
      obtain ⟨p1, hp1, hp1v⟩ := Loop.loopIndex_next p 8#usize (by scalar_tac)
      rw [hn, Std.bind_ok, hextra.ip_cache_empty hq.medium_ip p.val (by omega) n (places_slice_get_eq l.nd.cache hn).2]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hp1]; exact ih p1 (by omega) (by omega)
  have hl2 : ∀ (k : Nat) (r : Usize), 2 - r.val = k → r.val ≤ 2 →
      discovery.Link.timers_loop2 Effect.Places.placesMem l now r = ok (LinkMarkFree.rowOf l) := by
    intro k; induction k with
    | zero => intro r _ _; rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok, ite_eq_right (by scalar_tac)]; rfl
    | succ k ih =>
      intro r _ _; rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok, ite_eq_left (by scalar_tac)]
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.routers) _ = _; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
      obtain ⟨rt, hrt, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l.nd.routers.to_slice r (by simp [Slice.length, Array.val_to_slice, l.nd.routers.property]; scalar_tac))
      have hrt0 : rt.address = 0#u128 := by have hg := hinv.routers_empty r.val (by omega); rw [(places_slice_get_eq l.nd.routers hrt).2] at hg; exact Option.some.inj hg
      obtain ⟨r1, hr1, hr1v⟩ := Loop.loopIndex_next r 2#usize (by scalar_tac)
      rw [hrt, Std.bind_ok, LinkLayerState.elapsed_spec, Std.bind_ok, hrt0]
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hr1]; exact ih r1 (by omega) (by omega)
  exact LinkEffect.timers_of_steps Effect.Places.placesMem
    (hl0 l.nd.own_len.val 0#usize (by scalar_tac) (Nat.zero_le _)) (hl1 8 0#usize rfl (by decide))
    (hl2 2 0#usize rfl (by decide)) (places_next_due_max_of_bare_ip hinv hextra hq)

private def bareTimerLink (l l' : PLink) : PLink :=
  { l with now := l'.now, due := l'.due, arp_due := l'.arp_due, owed_up_start := l'.owed_up_start, owed_up_len := l'.owed_up_len }

private theorem places_bare_ip_timer_frame_preserves {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l l' : PLink} (h : PlacesLinkStateRel p set v l) (hip : l.medium = .Ip)
    (hinv' : PlacesLinkInv l') (hextra' : Top.ExtraSettleInv l')
    (hfr : l' = bareTimerLink l l')
    (hnu' : ∀ k < l'.owed_up_len.val, ∀ x, l'.owed_up.val[(l'.owed_up_start.val + k) % 32]? = some x → OwedUpNotUnreachable x) :
    PlacesLinkStateRel p set v l' :=
  have hip' : l'.medium = .Ip := by rw [hfr]; exact hip
  let hq := h.bare_quiet hip
  places_rel_of_same_nd_fields h hinv' hextra'
    (fun _ => ⟨(by rw [hfr]; exact hq.medium_ip), (by rw [hfr]; exact hq.neighbours_empty),
      (by rw [hfr]; exact hq.neighbours_failed_zero), (by rw [hfr]; exact hq.neighbours_used_zero),
      (by rw [hfr]; exact hq.own_assigned), (by rw [hfr]; exact hq.owed_len_zero), hnu'⟩)
    (fun heth => by rw [hip'] at heth; cases heth)
    (fun heth => by rw [hip'] at heth; cases heth)
    (fun heth => by rw [hip'] at heth; cases heth)
    (fun heth => by rw [hip'] at heth; cases heth)
    (fun heth => by rw [hip'] at heth; cases heth)
    (fun heth => by rw [hip'] at heth; cases heth)
    (fun heth => by rw [hip'] at heth; cases heth)
    (by rw [hfr]; rfl) (by rw [hfr]; rfl) (by rw [hfr]; rfl) (by rw [hfr]; rfl)

/-! ## 2. Bare-IP discharges on `PlacesLinkStateRel`: `arrive`, `resolving`, `want`, `timers`, `pull`, `prepare` -/

/-- Bare-IP (`Medium.Ip`) discharge of `LinkContainedContract.arrive`. -/
theorem places_arrive_bare_ip {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (now : U64) (wire : fictionet_interface_frames.Wire (Slice U8)) (more : List Octets)
    (h : PlacesLinkStateRel p set v l) (hip : l.medium = .Ip) (_hms : now.val = v.ms) (_hcom : v.coming p = wire.bytes.val :: more) :
    ∃ arr l', Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        Effect.Places.placesMem l now wire = ok (arr, l') ∧ ArrivalPayload set wire.bytes.val arr ∧
      PlacesLinkStateRel p set { v with
        coming := Function.update v.coming p more
        heard := v.heard ++ [(p, wire.bytes.val)]
        owed := v.owed ++ [(p, wire.bytes.val)]
        failed := v.failed ++ readFailed v p set wire.bytes.val } l' := by
  have hset_ip : set.device.medium = .Ip := by
    rcases h.medium_eq with ⟨_, hs⟩ | ⟨he, _⟩
    · exact hs
    · rw [hip] at he; cases he
  refine ⟨_, l, LinkLayerTop.bare_arrive_eq Effect.Places.placesMem hip now wire, ?_,
    { at_port := h.at_port, inv := h.inv, extra := h.extra, bare_quiet := h.bare_quiet,
      bare_no_lookups := h.bare_no_lookups,
      coh := (fun heth => by rw [hip] at heth; cases heth),
      medium_eq := h.medium_eq, mtu_eq := h.mtu_eq, nd_mtu_eq := h.nd_mtu_eq,
      v6_resolved_reaches := (fun heth => by rw [hip] at heth; cases heth),
      dest_reaches := (fun heth => by rw [hip] at heth; cases heth),
      own_inv := (fun heth => by rw [hip] at heth; cases heth),
      untested_inv := (fun heth => by rw [hip] at heth; cases heth),
      owed_inv := (fun heth => by rw [hip] at heth; cases heth),
      wanted_inv := (fun heth => by rw [hip] at heth; cases heth),
      asked_inv := (fun heth => by rw [hip] at heth; cases heth),
      lookup_inv := (fun heth => by rw [hip] at heth; cases heth) }⟩
  by_cases hlim : wire.bytes.length ≤ l.receive_limit.val
  · simp only [hlim, ↓reduceIte]
    generalize wire.bytes.val.head? = hd
    cases hd with
    | none => trivial
    | some first =>
      by_cases h4 : first.val / 16 = 4
      · simp only [h4, ↓reduceIte]; exact Or.inl ⟨hset_ip, List.prefix_refl _⟩
      · simp only [h4, ↓reduceIte]
        by_cases h6 : first.val / 16 = 6 ∧ 1280 ≤ l.device_mtu.val
        · simp only [h6]; exact Or.inl ⟨hset_ip, List.prefix_refl _⟩
        · simp only [h6, ↓reduceIte]; trivial
  · simp only [hlim, ↓reduceIte]; trivial

theorem places_want_bare_ip_eq {l : PLink} (hip : l.medium = .Ip) (now : U64) (req : fictionet_interface_packets.Frame U32) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Effect.Places.placesMem l now req = ok l := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  rw [hip]; simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]; congr 1; cases l; simp only at hip; subst hip; rfl

theorem places_want_bare_ip {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (now : U64) (req : fictionet_interface_packets.Frame U32) (h : PlacesLinkStateRel p set v l)
    (hip : l.medium = .Ip) (_hms : now.val = v.ms) :
    ∃ l', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Effect.Places.placesMem l now req = ok l' ∧
      ∃ b, Link.resolving Effect.Places.placesMem l' req.next_hop = ok b ∧
        (b = true → ∃ lookups, v.Looks (p, octetsOf req.next_hop) lookups ∧ PlacesLinkStateRel p set { v with lookups } l') ∧
        (b = false → PlacesLinkStateRel p set v l') :=
  let hq := h.bare_quiet hip
  ⟨l, places_want_bare_ip_eq hip now req, false,
    (by cases req.next_hop with | V4 a => exact places_resolving_v4_false_of_empty h.inv hq.neighbours_empty a | V6 a => exact places_resolving_v6_false_of_ip h.extra hip a),
    (fun hf => by cases hf), fun _ => h⟩

/-- Bare-IP (`Medium.Ip`) discharge of `LinkContainedContract.pull`. -/
theorem places_pull_bare_ip {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    {IsKnown6 : U128 → Prop}
    (now : U64) (h : PlacesLinkStateRel p set v l) (hip : l.medium = .Ip) (_hms : now.val = v.ms) :
    ∃ pulled l' lookups',
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Effect.Places.placesMem l now = ok (pulled, l') ∧
      UnawaitedLookupShrink p v lookups' ∧
      (pulled = .Nothing ∨ pulled = .Taken → l'.owed_up_len = 0#usize) ∧
      (∀ u, pulled = .Up (.Unreachable u) →
        match u.reason with
        | .NoAnswer =>
          (∃ lk ∈ lookups', lk.hop = (p, octetsOf u.next_hop) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∨
          match u.next_hop with
          | .V4 _ => ∀ own ∈ v.own p, own.length ≠ 4
          | .V6 _ => fictionet_layer_link.nd.Nd.assigned_source Effect.Places.placesMem l'.nd = ok 0#u128
        | .NoSource =>
          set.device.medium = .Ethernet ∧
          ∃ a : Std.Array U8 16#usize, u.next_hop = .V6 a ∧
            core.num.U128.from_be_bytes a ≠ 0#u128 ∧
            (((∃ k ∈ v.held, k.Asked (p, a.val)) → ∃ lk ∈ lookups', lk.hop = (p, a.val)) ∨
              IsKnown6 (core.num.U128.from_be_bytes a))
        | .PlaceNeeded => True) ∧
      PlacesLinkStateRel p set { v with lookups := lookups' } l' := by
  have hq := h.bare_quiet hip
  obtain ⟨pulled, l', hpull, hl'inv, hl'extra, _, _, _⟩ := places_pull_bridge l now h.inv h.extra
  have hres : l' = bareTimerLink l l' ∧
      (pulled = .Nothing ∨ pulled = .Taken → l'.owed_up_len = 0#usize) ∧
      (∀ u, pulled = .Up (.Unreachable u) → False) ∧
      (∀ k < l'.owed_up_len.val, ∀ x, l'.owed_up.val[(l'.owed_up_start.val + k) % 32]? = some x → OwedUpNotUnreachable x) := by
    by_cases hquiet : LinkEffect.Quiet l now
    · rw [LinkEffect.pull_quiet Effect.Places.placesMem hquiet] at hpull; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hpull
      exact ⟨rfl, (fun _ => by simp [LinkEffect.Quiet] at hquiet; exact hquiet.1), (fun _ hu => by cases hu), hq.owed_up_no_unreach⟩
    · rw [LinkEffect.pull_busy Effect.Places.placesMem hquiet] at hpull
      have hpasses : ∀ {timed swept : PLink}, LinkEffect.Swept Effect.Places.placesMem l now timed swept →
          swept = { l with now := (LinkEffect.advancedLink l now).now, due := timed.due } := by
        intro timed swept passes
        let l1 := LinkEffect.advancedLink l now; have hadv := LinkEffect.advance_eq Effect.Places.placesMem l now
        have htimed : timed = { l1 with due := timed.due } := by
          have ht := passes.timers; split at ht
          · rw [places_timers_bare_ip_eq (Effect.Interface.places_advance_inv h.inv hadv) (Top.places_advance_extra_inv h.extra hadv) (hq.advance now) l1.now] at ht
            obtain rfl := Library.ok_inj ht; rfl
          · obtain rfl := Library.ok_inj ht; rfl
        have hswept : swept = timed := by
          have ha := passes.arp; split at ha
          · rw [places_fail_due_arp_id_of_empty (by rw [htimed]; exact hq.neighbours_empty)] at ha; exact (Library.ok_inj ha).symm
          · exact (Library.ok_inj ha).symm
        exact hswept.trans htimed
      cases (LinkEffect.pull_owed_effect Effect.Places.placesMem l now pulled l').mp hpull with
      | nothing passes hemp =>
        have hs := hpasses passes
        refine ⟨(by unfold bareTimerLink; rewrite [hs]; rfl), (fun _ => hemp), (fun _ hu => by cases hu), ?_⟩
        rw [hs]; exact hq.owed_up_no_unreach
      | @up _ swept _ ring item capacity start len passes read found places hnext hcount retry =>
        have hs := hpasses passes
        have hs_up : swept.owed_up = l.owed_up := by rw [hs]
        have hs_st : swept.owed_up_start = l.owed_up_start := by rw [hs]
        have hs_len : swept.owed_up_len = l.owed_up_len := by rw [hs]
        have hret := LinkEffect.retryAfterPop_bare Effect.Places.placesMem (before := swept)
          (popped := { swept with owed_up_start := start, owed_up_len := len }) (by rw [hs]; exact hq.medium_ip) rfl
        rw [hret] at retry
        obtain rfl := Library.ok_inj retry
        have hcap32 : capacity = 32#usize := Library.ok_inj (places.symm.trans (Effect.Interface.places_up_capacity_eq swept))
        subst hcap32
        have hstart_lt : l.owed_up_start.val < 32 := h.inv.owed_up_start_lt
        have hread_eq : ring = swept.owed_up.to_slice := by
          change Array.Insts.CoreConvertAsRefSlice.as_ref swept.owed_up = ok ring at read
          rw [LinkLayerState.array_as_ref_eq] at read; exact (Library.ok_inj read).symm
        subst hread_eq
        have hitem_get : l.owed_up.val[(l.owed_up_start.val + 0) % 32]? = some item := by
          have hg := (places_slice_get_eq swept.owed_up found).2
          rw [hs_up, hs_st] at hg
          simpa only [Nat.add_zero, Nat.mod_eq_of_lt hstart_lt] using hg
        have hitem_ok : OwedUpNotUnreachable item :=
          hq.owed_up_no_unreach 0 (by rw [hs_len] at hcount; omega) item hitem_get
        have hstart_val : start.val = (l.owed_up_start.val + 1) % 32 := by
          unfold after at hnext
          obtain ⟨i1, hi1, hnext⟩ := Library.bind_ok_inv hnext
          have hi1v : i1.val = l.owed_up_start.val + 1 := by
            have := Library.add_val hi1; rw [hs_st] at this; simpa using this
          by_cases hlt : i1 < 32#usize
          · rw [ite_eq_left hlt] at hnext; obtain rfl := Library.ok_inj hnext
            have h32 : i1.val < 32 := hlt
            rw [hi1v, Nat.mod_eq_of_lt (by omega)]
          · rw [ite_eq_right hlt] at hnext; obtain rfl := Library.ok_inj hnext
            have h32 : 32 ≤ i1.val := by scalar_tac
            have h32' : l.owed_up_start.val + 1 = 32 := by omega
            rw [h32']; rfl
        refine ⟨(by unfold bareTimerLink; rewrite [hs]; rfl), (fun hnt => by rcases hnt with hc | hc <;> cases hc), ?_, ?_⟩
        · intro u hu; cases item with
          | Address _ | Parameters _ => cases hu
          | Unreachable _ | NoSource _ | GivenUp _ | Unreachable4 _ => exact hitem_ok
        · intro k hk x hget; dsimp only at hk hget
          rw [hstart_val, hs_up] at hget; rw [hs_len] at hcount
          have hmod : ((l.owed_up_start.val + 1) % 32 + k) % 32 = (l.owed_up_start.val + (k + 1)) % 32 := by omega
          rw [hmod] at hget
          exact hq.owed_up_no_unreach (k + 1) (by omega) x hget
  exact ⟨pulled, l', v.lookups, hpull, ⟨List.Sublist.refl _, fun _ hm hnm => absurd hm hnm⟩,
    hres.2.1, (fun u hu => False.elim (hres.2.2.1 u hu)),
    places_bare_ip_timer_frame_preserves h hip hl'inv hl'extra hres.1 hres.2.2.2⟩

/-- Bare-IP (`Medium.Ip`) discharge of `LinkContainedContract.prepare`; always answers `none`. -/
theorem places_prepare_bare_ip {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (now : U64) (h : PlacesLinkStateRel p set v l) (hip : l.medium = .Ip) (_hms : now.val = v.ms) :
    ∃ o l', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Effect.Places.placesMem l now = ok (o, l') ∧
      PlacesLinkStateRel p set v l' ∧
      ∀ own, o = some own → ∀ out : Slice U8, out.length = own.len.val →
        ∃ l'' out' v',
          Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Effect.Places.placesMem l' now out = ok (l'', out') ∧
          out'.length = own.len.val ∧ LinkEmittedMove p out'.val v v' ∧ PlacesLinkStateRel p set v' l'' := by
  have hq := h.bare_quiet hip
  obtain ⟨o, l', hprep, hl'inv, hl'extra, _, _⟩ := places_prepare_emit_bridge l now h.inv h.extra
  have hsettle : ∀ {s1 s2 s3 : PLink}, LinkEffect.PrepareSettle Effect.Places.placesMem l now s1 s2 s3 →
      s1 = LinkEffect.advancedLink l now ∧ s3 = { s1 with due := s3.due } ∧ ¬ (s1.now >= s3.due) ∧ s3.owed_len = 0#usize := by
    intro s1 s2 s3 ps
    have hs1 : s1 = LinkEffect.advancedLink l now := Library.ok_inj (ps.advance.symm.trans (LinkEffect.advance_eq Effect.Places.placesMem l now))
    subst hs1
    have hltMax := Top.advancedNow_lt_max (now := now) h.extra.now_lt_max
    have hs2 : s2 = { LinkEffect.advancedLink l now with due := s2.due } ∧ ¬ ((LinkEffect.advancedLink l now).now >= s2.due) := by
      cases ps.timers with
      | early hne => exact ⟨rfl, hne⟩
      | due _ htim =>
        rw [places_timers_bare_ip_eq (Effect.Interface.places_advance_inv h.inv ps.advance) (Top.places_advance_extra_inv h.extra ps.advance) (hq.advance now)] at htim
        obtain rfl := Library.ok_inj htim
        exact ⟨rfl, fun hge => by have hge' : core.num.U64.MAX.val ≤ (LinkEffect.advancedNow l.now now).val := hge; have := LinkLayerState.u64_max_val; omega⟩
    have hs3 : s3 = s2 := by
      cases ps.prune with
      | empty _ => rfl
      | owed hgt _ =>
        have h0 : s2.owed_len = 0#usize := by rw [hs2.1]; exact hq.owed_len_zero
        rw [h0] at hgt; exact absurd hgt (by scalar_tac)
    subst hs3; exact ⟨rfl, hs2.1, hs2.2, (by rw [hs2.1]; exact hq.owed_len_zero)⟩
  have hres : o = none ∧ l' = { l with now := l'.now, due := l'.due, arp_due := l'.arp_due } := by
    cases (LinkEffect.prepare_effect Effect.Places.placesMem l now o l').mp hprep with
    | owed ps _ hne _ _ _ => exact absurd (hsettle ps).2.2.2 hne
    | nd ps _ _ hge _ _ | due ps _ _ hge _ _ _ _ => exact absurd hge (hsettle ps).2.2.1
    | held ps _ hheld =>
      obtain ⟨hs1, hs3, hndue, how0⟩ := hsettle ps
      cases hheld with
      | owed hne => exact absurd how0 hne
      | nd _ hge _ _ | due _ hge _ _ _ => exact absurd hge hndue
      | idle _ _ => exact ⟨rfl, (by rewrite [hs3, hs1]; rfl)⟩
    | idle ps _ _ _ harp =>
      obtain ⟨hs1, hs3, _, _⟩ := hsettle ps
      cases harp with
      | quiet _ => exact ⟨rfl, (by rewrite [hs3, hs1]; rfl)⟩
      | request _ hreq =>
        cases (LinkEffect.request_header_effect Effect.Places.placesMem _ _ _).mp hreq with
        | early _ => exact ⟨rfl, (by rewrite [hs3, hs1]; rfl)⟩
        | scanned _ hfail hscan =>
          rw [places_fail_due_arp_id_of_empty (by rw [hs3, hs1]; exact hq.neighbours_empty)] at hfail; obtain rfl := Library.ok_inj hfail
          cases hscan with
          | ready hw hlen hne =>
            have h8 := places_wanted_eq_8_of_empty (by rw [hs3, hs1]; exact hq.neighbours_empty) hw
            rw [Effect.Interface.places_neighbours_len_eq] at hlen; exact absurd (h8.trans (Library.ok_inj hlen)) hne
          | idle _ _ _ _ _ => exact ⟨rfl, (by rewrite [hs3, hs1]; rfl)⟩
  exact ⟨o, l', hprep,
    places_bare_ip_timer_frame_preserves h hip hl'inv hl'extra
      (by unfold bareTimerLink; rewrite [hres.2]; rfl) (by rw [hres.2]; exact hq.owed_up_no_unreach),
    fun _ hsome => by rw [hres.1] at hsome; cases hsome⟩

/-! ## 3. Bare-IP `Link::new` and `Link::call` -/

/-- Bare-IP (`Medium.Ip`) discharge of `LinkContainedContract.new` on `Effect.Places.routerConfig`. -/
theorem places_new_bare_ip {R : Type} {p : Nat} {set : PortSet} {v : View R}
    (arenas : PlacesArenas) (station : Array U8 6#usize) (sources : Sources) (device_mtu : U32) (dm : Usize)
    (hat : v.At p set) (hfresh : PortFresh p v) (hmed : MediumMatches set.device.medium .Ip)
    (_hst : StationMatches set station) (hdm : set.device.ip_mtu = ok dm) (hdmv : dm.val = device_mtu.val) :
    ∃ o, Link.new Effect.Places.placesMem Effect.Places.routerConfig arenas .Ip station sources device_mtu = ok o ∧
      ∀ l, o = some l →
        PlacesLinkStateRel p { set with addrs := [] }
          { v with ports := v.ports.set p (some { set with addrs := [] }) } l := by
  obtain ⟨o, hnew, _⟩ := Effect.Interface.link_new_places_ok arenas .Ip station sources device_mtu
  refine ⟨o, hnew, fun l hl => ?_⟩; subst hl
  obtain ⟨hinv, hextra, hlmed, _, hlmtu, hndmtu, _, howed, howedUp⟩ := places_link_new_bridge arenas .Ip station sources device_mtu hnew
  have hset_ip : set.device.medium = .Ip := by
    rcases hmed with ⟨_, he⟩ | ⟨hi, _⟩
    · cases he
    · exact hi
  cases LinkEffect.link_new_to_run Effect.Places.placesMem Effect.Places.routerConfig arenas .Ip station sources device_mtu (some l) hnew with
  | created _ _ _ _ _ _ hnd hnbMut hnbFill _ _ hfields =>
    obtain ⟨_, hw⟩ := LinkEffect.nd_new_to_run Effect.Places.placesMem sources.nd sources.dad
      arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 device_mtu _ hnd
    have hnb_val : l.neighbours.val = List.replicate 8 NO_NEIGHBOUR := by
      rw [hfields.neighboursEq]; exact places_array_fill_val Neighbour.Insts.CoreCloneClone arenas.neighbours NO_NEIGHBOUR (LinkLayerState.nb_clone_eq _) hnbMut hnbFill
    have hnb_empty : ∀ n ∈ l.neighbours.val, n.kept = .Empty := fun n hn => by
      rw [hnb_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; simp [LinkEffect.no_neighbour_eq]
    have hnb_failed : ∀ n ∈ l.neighbours.val, n.failed.until = 0#u64 := fun n hn => by
      rw [hnb_val] at hn; obtain rfl := List.eq_of_mem_replicate hn; simp [LinkEffect.no_neighbour_eq]
    have hown0 : l.nd.own_len = 0#usize := by rw [hfields.ndEq, hw.ownLenEq]
    exact {
      at_port := List.getElem?_set_self (List.getElem?_eq_some_iff.mp hat).1,
      inv := hinv, extra := hextra,
      bare_quiet := (fun _ => ⟨hlmed, hnb_empty, hnb_failed, hfields.neighboursUsedEq, (fun j hj => by rw [hown0] at hj; exact absurd hj (by scalar_tac)), howed, (fun k hk => by rw [howedUp] at hk; exact absurd hk (by scalar_tac))⟩),
      bare_no_lookups := (fun _ => hfresh.2.2.1),
      coh := (fun heth => by rw [hlmed] at heth; cases heth),
      medium_eq := Or.inl ⟨hlmed, hset_ip⟩,
      mtu_eq := ⟨dm, hdm, hdmv.trans (congrArg UScalar.val hlmtu.symm)⟩,
      nd_mtu_eq := hndmtu.trans hlmtu.symm,
      v6_resolved_reaches := (fun heth => by rw [hlmed] at heth; cases heth),
      dest_reaches := (fun heth => by rw [hlmed] at heth; cases heth),
      own_inv := (fun heth => by rw [hlmed] at heth; cases heth),
      untested_inv := (fun heth => by rw [hlmed] at heth; cases heth),
      owed_inv := (fun heth => by rw [hlmed] at heth; cases heth),
      wanted_inv := (fun heth => by rw [hlmed] at heth; cases heth),
      asked_inv := (fun heth => by rw [hlmed] at heth; cases heth),
      lookup_inv := (fun heth => by rw [hlmed] at heth; cases heth) }

private structure BareIpCallKeeps (s s' : PLink) : Prop where
  quiet : PlacesBareIpQuiet s'
  device_mtu : s'.device_mtu = s.device_mtu
  nd_link_mtu : s'.nd.link_mtu = s.nd.link_mtu

private theorem BareIpCallKeeps.refl {s : PLink} (hq : PlacesBareIpQuiet s) : BareIpCallKeeps s s := ⟨hq, rfl, rfl⟩

private theorem BareIpCallKeeps.advance {s : PLink} (hq : PlacesBareIpQuiet s) (now : U64) :
    BareIpCallKeeps s (LinkEffect.advancedLink s now) := ⟨hq.advance now, rfl, rfl⟩

private theorem BareIpCallKeeps.trans {s1 s2 s3 : PLink} (h12 : BareIpCallKeeps s1 s2) (h23 : BareIpCallKeeps s2 s3) : BareIpCallKeeps s1 s3 :=
  ⟨h23.quiet, h23.device_mtu.trans h12.device_mtu, h23.nd_link_mtu.trans h12.nd_link_mtu⟩

private theorem places_withdraw_own_bare_ip_keeps {s s' : PLink} {addr : U128}
    (hinv : PlacesLinkInv s) (hq : PlacesBareIpQuiet s)
    (h : discovery.Link.withdraw_own Effect.Places.placesMem s addr = ok s') : BareIpCallKeeps s s' := by
  have hshift : ∀ (k : Nat) (arr arr' : Std.Array nd.Own 8#usize) (at_ : Usize),
      s.nd.own_len.val - at_.val = k → at_.val ≤ s.nd.own_len.val →
      (∀ j < s.nd.own_len.val, ∀ o, arr.val[j]? = some o → o.state = .Assigned) →
      discovery.Link.withdraw_own_loop Effect.Places.placesMem arr s.nd.own_len at_ = ok arr' →
      ∀ j < s.nd.own_len.val, ∀ o, arr'.val[j]? = some o → o.state = .Assigned := by
    intro k; induction k with
    | zero =>
      intro arr arr' at_ _ _ hass hr; rw [discovery.Link.withdraw_own_loop.eq_1] at hr
      obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr; have hi1v := Library.add_val hi1; have hone : (1#usize).val = 1 := rfl
      rw [ite_eq_right (by scalar_tac)] at hr; obtain rfl := Library.ok_inj hr; exact hass
    | succ k ih =>
      intro arr arr' at_ _ _ hass hr; rw [discovery.Link.withdraw_own_loop.eq_1] at hr
      obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr; have hi1v := Library.add_val hi1; have hone : (1#usize).val = 1 := rfl
      by_cases hlt : i1 < s.nd.own_len
      · rw [ite_eq_left hlt] at hr; obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
        change Array.Insts.CoreConvertAsRefSlice.as_ref arr = ok sl at hsl; rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
        obtain ⟨nxt, hnxt, hr⟩ := Library.bind_ok_inv hr; obtain ⟨⟨_, back⟩, hmut, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨s2, hupd, hr⟩ := Library.bind_ok_inv hr
        have hback := places_array_update_val arr (by have := hinv.own_len_le; scalar_tac) hmut hupd
        refine ih (back s2) arr' i1 (by omega) (by omega) ?_ hr
        intro j hj o hget; rw [hback] at hget
        by_cases hja : j = at_.val
        · subst hja; rw [List.getElem?_set_self (by rw [arr.property]; have := hinv.own_len_le; scalar_tac)] at hget
          obtain rfl := Option.some.inj hget; exact hass i1.val hlt nxt (places_slice_get_eq arr hnxt).2
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hass j hj o hget
      · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact hass
  unfold discovery.Link.withdraw_own at h; obtain ⟨at_, hplace, h⟩ := Library.bind_ok_inv h
  obtain ⟨at0, hplace0, hat0_le⟩ := Top.places_own_place_ok s.nd addr hinv.own_len_le
  obtain rfl := Library.ok_inj (hplace.symm.trans hplace0)
  split at h
  · obtain rfl := Library.ok_inj h; exact BareIpCallKeeps.refl hq
  · obtain ⟨t, hloop, h⟩ := Library.bind_ok_inv h; obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, back⟩, hmut, h⟩ := Library.bind_ok_inv h; obtain ⟨s1, hupd, h⟩ := Library.bind_ok_inv h
    simp only [lift, Std.bind_ok] at h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj h
    have hiv := Library.sub_val hi; have hone : (1#usize).val = 1 := rfl
    have hback := places_array_update_val t (by have := hinv.own_len_le; scalar_tac) hmut hupd
    have hass_t := hshift (s.nd.own_len.val - at_.val) s.nd.own t at_ rfl hat0_le hq.own_assigned hloop
    refine ⟨⟨hq.medium_ip, hq.neighbours_empty, hq.neighbours_failed_zero, hq.neighbours_used_zero, ?_, hq.owed_len_zero, hq.owed_up_no_unreach⟩, rfl, rfl⟩
    intro j hj o hget; dsimp only at hj; rw [hback, List.getElem?_set_ne (by omega : i.val ≠ j)] at hget; exact hass_t j (by omega) o hget

private theorem places_request_bare_ip_keeps {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.AddressRequest} (hinv : PlacesLinkInv s) (hq : PlacesBareIpQuiet s)
    (h : discovery.Link.request Effect.Places.placesMem s now req = ok s') : BareIpCallKeeps s s' := by
  have hdrop : ∀ {s1 : PLink} {a : U128}, discovery.Link.drop_owed_na Effect.Places.placesMem s a = ok s1 →
      PlacesLinkInv s1 ∧ BareIpCallKeeps s s1 := by
    intro s1 a hd; obtain ⟨s1', hd', hi1, how1⟩ := Top.places_drop_owed_na_ok_inv s a hinv
    obtain rfl := Library.ok_inj (hd.symm.trans hd'); have hk := LinkEffect.drop_owed_na_keeps_parts Effect.Places.placesMem hd
    exact ⟨hi1, ⟨⟨hk.medium.trans hq.medium_ip, hk.neighbours ▸ hq.neighbours_empty, hk.neighbours ▸ hq.neighbours_failed_zero, hk.neighbours_used.trans hq.neighbours_used_zero,
      (by rw [hk.nd_own, hk.nd_own_len]; exact hq.own_assigned), UScalar.eq_of_val_eq (by rw [hq.owed_len_zero] at how1; scalar_tac),
      (by rw [hk.owed_up, hk.owed_up_start, hk.owed_up_len]; exact hq.owed_up_no_unreach)⟩,
      hk.device_mtu, hk.nd_link_mtu⟩⟩
  unfold discovery.Link.request at h
  cases req with
  | Withdraw addr =>
    dsimp only at h; unfold discovery.Link.withdraw at h; obtain ⟨s1, hd, hwd⟩ := Library.bind_ok_inv h
    obtain ⟨hi1, hk1⟩ := hdrop hd; exact hk1.trans (places_withdraw_own_bare_ip_keeps hi1 hk1.quiet hwd)
  | Install addr anycast pref val =>
    dsimp only at h; split at h
    · obtain rfl := Library.ok_inj h; exact BareIpCallKeeps.refl hq
    · unfold discovery.Link.install at h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain rfl := Library.ok_inj h; exact BareIpCallKeeps.refl hq
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
        obtain ⟨hi3, hk3⟩ : PlacesLinkInv s3 ∧ BareIpCallKeeps s s3 := by
          split at hs3
          · obtain rfl := Library.ok_inj hs3; exact ⟨hinv, BareIpCallKeeps.refl hq⟩
          · exact hdrop hs3
        obtain ⟨s4, hwd, h⟩ := Library.bind_ok_inv h
        have hk4 := hk3.trans (places_withdraw_own_bare_ip_keeps hi3 hk3.quiet hwd)
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain rfl := Library.ok_inj h; exact hk4
        · obtain ⟨⟨m, eth⟩, hme, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
          rw [hk4.quiet.medium_ip] at hme; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hme
          obtain ⟨⟨e, b2⟩, heb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
          have he_eq : e = s4.nd.enabled := by cases he0 : s4.nd.enabled <;> rw [he0] at heb <;> exact (Library.ok_pair_inj heb).1.symm
          obtain ⟨s5, hs5, h⟩ := Library.bind_ok_inv h; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs5; obtain rfl := Library.ok_inj hs5
          have hnd4_eq : { s4.nd with enabled := s4.nd.enabled } = s4.nd := rfl
          have hs5_eq : ({ s4 with medium := .Ip, nd := { s4.nd with enabled := e } } : PLink) = s4 := by
            rw [he_eq, hnd4_eq]; have hm4p := hk4.quiet.medium_ip; cases s4; simp only at hm4p; subst hm4p; rfl
          rw [hs5_eq] at h; obtain ⟨⟨own, s6⟩, hnew, h1⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h1
          have hnew_eq : own = { nd.NO_OWN with address := addr, anycast, state := .Assigned } ∧ s6 = s4 := by
            unfold discovery.Link.new_own at hnew; rw [hk4.quiet.medium_ip] at hnew; simp only [Std.bind_ok, Std.uncurry_apply_pair] at hnew
            obtain ⟨_, _, hnew⟩ := Library.bind_ok_inv hnew; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnew
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnew; refine ⟨rfl, ?_⟩; have hm4p := hk4.quiet.medium_ip; cases s4; simp only at hm4p; subst hm4p; rfl
          rw [hnew_eq.1, hnew_eq.2] at h1
          obtain ⟨⟨os, assigned_now⟩, hos, h2⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h2
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hos
          obtain ⟨⟨_, back⟩, hmut, h3⟩ := Library.bind_ok_inv h2
          change Array.Insts.CoreConvertAsMutSlice.as_mut s4.nd.own = ok _ at hmut; rw [LinkLayerState.array_as_mut_eq] at hmut
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut; simp only [Std.uncurry_apply_pair] at h3
          obtain ⟨⟨_, put⟩, himut, h4⟩ := Library.bind_ok_inv h3; simp only [Std.uncurry_apply_pair] at h4
          obtain ⟨i1, hi1, h5⟩ := Library.bind_ok_inv h4
          simp only [lift, Std.bind_ok] at h5
          rw [ite_eq_left trivial, ite_eq_right Bool.false_ne_true, Std.bind_ok] at h5
          obtain ⟨⟨_, s7⟩, howe, h6⟩ := Library.bind_ok_inv h5; simp only [Std.uncurry_apply_pair] at h6; obtain rfl := Library.ok_inj h6
          obtain ⟨hlt_own, _, hback⟩ := places_slice_index_mut_set s4.nd.own himut { nd.NO_OWN with address := addr, anycast, state := .Assigned }
          have hi1v := Library.add_val hi1; have hone : (1#usize).val = 1 := rfl
          let own' := LinkLayerState.arrayMutBack s4.nd.own (put { nd.NO_OWN with address := addr, anycast, state := .Assigned })
          have hwd_up : s4.owed_up_start = s3.owed_up_start ∧ s4.owed_up_len = s3.owed_up_len ∧ s4.upward_notices = s3.upward_notices := by
            unfold discovery.Link.withdraw_own at hwd; obtain ⟨_, _, hwd⟩ := Library.bind_ok_inv hwd
            split at hwd
            · obtain rfl := Library.ok_inj hwd; exact ⟨rfl, rfl, rfl⟩
            · obtain ⟨_, _, hwd⟩ := Library.bind_ok_inv hwd; obtain ⟨_, _, hwd⟩ := Library.bind_ok_inv hwd
              obtain ⟨⟨_, _⟩, _, hwd⟩ := Library.bind_ok_inv hwd; obtain ⟨_, _, hwd⟩ := Library.bind_ok_inv hwd
              simp only [lift, Std.bind_ok] at hwd; obtain ⟨_, _, hwd⟩ := Library.bind_ok_inv hwd
              obtain rfl := Library.ok_inj hwd; exact ⟨rfl, rfl, rfl⟩
          have howe_eq_nu : s7 = { s4 with nd := { s4.nd with own := own', own_len := i1, generation := core.num.U64.wrapping_add s4.nd.generation 1#u64 }, owed_up := s7.owed_up, owed_up_len := s7.owed_up_len } ∧
              (∀ k < s7.owed_up_len.val, ∀ x, s7.owed_up.val[(s7.owed_up_start.val + k) % 32]? = some x → OwedUpNotUnreachable x) := by
            cases (LinkEffect.owe_up_effect Effect.Places.placesMem _ _ _ _).mp howe with
            | full _ => exact ⟨rfl, hk4.quiet.owed_up_no_unreach⟩
            | @queued capacity place len ring ring' back hroom hcap hnext hread hwrite hcount =>
              refine ⟨rfl, fun k hk x hget => ?_⟩
              have hcap32 : capacity = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq _))
              subst hcap32
              dsimp only at hroom hnext hcount hk hget
              have hst32 : s4.owed_up_start.val < 32 := hwd_up.1 ▸ hi3.owed_up_start_lt
              have hup16 : s4.upward_notices = 16#usize := hwd_up.2.2 ▸ hi3.upward_notices_eq
              have hlen16 : s4.owed_up_len.val < 16 := by rw [hup16] at hroom; exact hroom
              obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec s4.owed_up_start s4.owed_up_len 32#usize hst32 (by show s4.owed_up_len.val < 32; omega)
              have hpeq : place = p0 := Library.ok_inj (hnext.symm.trans hp0)
              have hplace_mod : place.val = (s4.owed_up_start.val + s4.owed_up_len.val) % 32 := by
                rw [hpeq, hp0v]; rfl
              have hplace_lt : place.val < 32 := by omega
              have hring_val := places_array_update_val s4.owed_up hplace_lt hread hwrite
              rw [hring_val] at hget
              by_cases hidx : (s4.owed_up_start.val + k) % 32 = place.val
              · rw [hidx, List.getElem?_set_self (by rw [s4.owed_up.property]; exact hplace_lt)] at hget
                obtain rfl := Option.some.inj hget; trivial
              · rw [List.getElem?_set_ne (Ne.symm hidx)] at hget
                have hne_end : k ≠ s4.owed_up_len.val := fun hke => hidx (hke ▸ hplace_mod.symm)
                exact hk4.quiet.owed_up_no_unreach k (by omega) x hget
          have howe_eq := howe_eq_nu.1
          refine hk4.trans ⟨⟨(by rw [howe_eq]; exact hk4.quiet.medium_ip), (by rw [howe_eq]; exact hk4.quiet.neighbours_empty),
            (by rw [howe_eq]; exact hk4.quiet.neighbours_failed_zero), (by rw [howe_eq]; exact hk4.quiet.neighbours_used_zero), ?_, (by rw [howe_eq]; exact hk4.quiet.owed_len_zero), howe_eq_nu.2⟩,
            (by rw [howe_eq]), (by rw [howe_eq])⟩
          intro j hj o hget; rw [howe_eq] at hj hget; dsimp only [own'] at hj hget; rw [hback] at hget
          by_cases hje : j = s4.nd.own_len.val
          · subst hje; rw [List.getElem?_set_self hlt_own] at hget; obtain rfl := Option.some.inj hget; rfl
          · rw [List.getElem?_set_ne (Ne.symm hje)] at hget; exact hk4.quiet.own_assigned j (by omega) o hget

/-- Bare-IP (`Medium.Ip`) discharge of `LinkContainedContract.call` on all five variants. -/
theorem places_call_bare_ip {R : Type} {p : Usize} {set set' : PortSet} {v : View R} {l : PLink}
    (now : U64) (req : fictionet_interface_packets.LinkCall)
    (h : PlacesLinkStateRel p.val set v l) (hip : l.medium = .Ip)
    (hdev : set'.device = set.device) (_hhw : set'.hardware = set.hardware) :
    ∃ ans l', Link.call Effect.Places.placesMem l now req = ok (ans, l') ∧
      PlacesLinkStateRel p.val set' (v.set p (some set')) l' := by
  have hq := h.bare_quiet hip
  have hset_ip : set.device.medium = .Ip := by
    rcases h.medium_eq with ⟨_, hs⟩ | ⟨he, _⟩
    · exact hs
    · rw [hip] at he; cases he
  have hat' : (v.set p (some set')).At p.val set' := by
    unfold View.set View.At; dsimp only; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h.at_port).1
  let s1 := LinkEffect.advancedLink l now
  have hadv : Link.advance Effect.Places.placesMem l now = ok s1 := LinkEffect.advance_eq Effect.Places.placesMem l now
  have hi1 : PlacesLinkInv s1 := Effect.Interface.places_advance_inv h.inv hadv
  have hx1 : Top.ExtraSettleInv s1 := Top.places_advance_extra_inv h.extra hadv
  have hinv_ok : ∀ {l' : PLink}, PlacesLinkInv l' → Top.ExtraSettleInv l' → BareIpCallKeeps l l' →
      PlacesLinkStateRel p.val set' (v.set p (some set')) l' := fun hi' hx' hk' =>
    { at_port := hat', inv := hi', extra := hx',
      bare_quiet := (fun _ => hk'.quiet),
      bare_no_lookups := (fun _ => h.bare_no_lookups hip),
      coh := (fun heth => by rw [hk'.quiet.medium_ip] at heth; cases heth),
      medium_eq := Or.inl ⟨hk'.quiet.medium_ip, hdev ▸ hset_ip⟩,
      mtu_eq := (by rw [hdev, hk'.device_mtu]; exact h.mtu_eq),
      nd_mtu_eq := (by rw [hk'.nd_link_mtu, hk'.device_mtu]; exact h.nd_mtu_eq),
      v6_resolved_reaches := (fun heth => by rw [hk'.quiet.medium_ip] at heth; cases heth),
      dest_reaches := (fun heth => by rw [hk'.quiet.medium_ip] at heth; cases heth),
      own_inv := (fun heth => by rw [hk'.quiet.medium_ip] at heth; cases heth),
      untested_inv := (fun heth => by rw [hk'.quiet.medium_ip] at heth; cases heth),
      owed_inv := (fun heth => by rw [hk'.quiet.medium_ip] at heth; cases heth),
      wanted_inv := (fun heth => by rw [hk'.quiet.medium_ip] at heth; cases heth),
      asked_inv := (fun heth => by rw [hk'.quiet.medium_ip] at heth; cases heth),
      lookup_inv := (fun heth => by rw [hk'.quiet.medium_ip] at heth; cases heth) }
  cases req with
  | Address4 rq =>
    obtain ⟨ans, l', hcall, hi', _⟩ := Top.places_call_address_ok_inv l now (.Address4 rq) h.inv (Or.inl ⟨rq, rfl⟩)
    have ha4 : Link.address4 Effect.Places.placesMem s1 rq = ok l' := by
      have h0 := hcall; unfold Link.call at h0; rw [hadv, Std.bind_ok] at h0
      obtain ⟨l2, h2, hok⟩ := Library.bind_ok_inv h0; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok; exact h2
    have hfr := LinkEffect.address4_frame_none Effect.Places.placesMem (hq.advance now).owed_len_zero ha4
    exact ⟨ans, l', hcall, hinv_ok hi' (Top.places_call_extra_inv h.inv h.extra hcall)
      ((BareIpCallKeeps.advance hq now).trans
        ⟨⟨(by rw [hfr]; exact hq.medium_ip), (by rw [hfr]; exact hq.neighbours_empty),
          (by rw [hfr]; exact hq.neighbours_failed_zero), (by rw [hfr]; exact hq.neighbours_used_zero), (by rw [hfr]; exact hq.own_assigned),
          (by rw [hfr]; exact hq.owed_len_zero), (by rw [hfr]; exact hq.owed_up_no_unreach)⟩, (by rw [hfr]), (by rw [hfr])⟩)⟩
  | Address rq =>
    obtain ⟨ans, l', hcall, hi', _⟩ := Top.places_call_address_ok_inv l now (.Address rq) h.inv (Or.inr ⟨rq, rfl⟩)
    have hreq : discovery.Link.request Effect.Places.placesMem s1 s1.now rq = ok l' := by
      have h0 := hcall; unfold Link.call at h0; rw [hadv, Std.bind_ok] at h0
      obtain ⟨l2, h2, hok⟩ := Library.bind_ok_inv h0; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok; exact h2
    exact ⟨ans, l', hcall, hinv_ok hi' (Top.places_call_extra_inv h.inv h.extra hcall)
      ((BareIpCallKeeps.advance hq now).trans (places_request_bare_ip_keeps hi1 (hq.advance now) hreq))⟩
  | Confirm confirm =>
    have hconf : discovery.Link.confirm6 Effect.Places.placesMem s1 s1.now confirm = ok s1 := by
      unfold discovery.Link.confirm6; rw [LinkEffect.ipv6_disabled_eq, Std.bind_ok]
      by_cases hdis : decide (s1.device_mtu < nd.MIN_LINK_MTU) = true
      · rw [ite_eq_left hdis]
      · rw [ite_eq_right hdis, places_nd_entry_none_of_ip hx1 (hq.advance now).medium_ip, Std.bind_ok, LinkEffect.nud_step_none_confirm, Std.bind_ok, Std.uncurry_apply_pair]
        exact (LinkEffect.apply6_effect Effect.Places.placesMem s1 s1.now confirm.neighbor none nd.NO_ACTIONS .Yes s1).mpr
          (.kept ⟨.keep (by simp [LinkEffect.no_actions_eq]), (by simp [LinkEffect.no_actions_eq]),
            places_nd_place_eq_8_of_ip hx1 (hq.advance now).medium_ip confirm.neighbor, Effect.Interface.places_cache_len_eq s1.nd⟩
            (.absent fun hlt => absurd hlt (by scalar_tac)))
    exact ⟨.Done, s1, (by unfold Link.call; rw [hadv, Std.bind_ok]; dsimp only; rw [hconf, Std.bind_ok]), hinv_ok hi1 hx1 (BareIpCallKeeps.advance hq now)⟩
  | Report addr =>
    obtain ⟨o, ho⟩ : ∃ o, discovery.Link.report Effect.Places.placesMem s1 addr = ok o := by
      unfold discovery.Link.report; obtain ⟨at_, hplace, hat_le⟩ := Top.places_own_place_ok s1.nd addr hi1.own_len_le
      rw [hplace, Std.bind_ok]
      by_cases heq : at_ = s1.nd.own_len
      · exact ⟨none, by rw [ite_eq_left heq]⟩
      · rw [ite_eq_right heq]
        have hlt : at_.val < 8 := by have : at_.val ≠ s1.nd.own_len.val := fun hc => heq (UScalar.eq_of_val_eq hc); have := hi1.own_len_le; omega
        change ∃ o, Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.own) _ = ok o; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
        obtain ⟨own, hown, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s1.nd.own.to_slice at_ (by simp [Slice.length, Array.val_to_slice, s1.nd.own.property]; exact hlt))
        rw [hown, Std.bind_ok]; cases own.state <;> exact ⟨_, rfl⟩
    cases o with
    | none => exact ⟨.Unreported, s1, (by unfold Link.call; rw [hadv, Std.bind_ok]; dsimp only; rw [ho, Std.bind_ok]), hinv_ok hi1 hx1 (BareIpCallKeeps.advance hq now)⟩
    | some rep => exact ⟨.Reported rep, s1, (by unfold Link.call; rw [hadv, Std.bind_ok]; dsimp only; rw [ho, Std.bind_ok]), hinv_ok hi1 hx1 (BareIpCallKeeps.advance hq now)⟩
  | Parameters =>
    have hpar : discovery.Link.parameters Effect.Places.placesMem s1 = ok { link_mtu := s1.nd.link_mtu, cur_hop_limit := s1.nd.cur_hop_limit, router := 0#u128 } := by
      unfold discovery.Link.parameters; rw [Top.places_default_router_zero s1 hi1, Std.bind_ok]
    exact ⟨.Parameters { link_mtu := s1.nd.link_mtu, cur_hop_limit := s1.nd.cur_hop_limit, router := 0#u128 }, s1,
      (by unfold Link.call; rw [hadv, Std.bind_ok]; dsimp only; rw [hpar, Std.bind_ok]), hinv_ok hi1 hx1 (BareIpCallKeeps.advance hq now)⟩

end RouterProofs.Contained.Link
