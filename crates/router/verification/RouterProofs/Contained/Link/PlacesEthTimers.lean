import RouterProofs.Contained.Link.PlacesEthApply6
import LinkLayer.Effect.Discovery.NeighbourTimer
import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Nd.RetransTimeout

/-! # Ethernet ND6 timers and ARP failure pass preservation on `Places`

Proves `PlacesLinkStateRel` preservation across `dad_timer`, `neighbour_timer`,
`unsendable6`, `timers`, `prune_owed`, and `Link::fail_due_arp`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

theorem places_timers_loop2_eq_self {s : PLink} {now : U64} {res}
    (hinv : PlacesLinkInv s)
    (hrun : discovery.Link.timers_loop2 Effect.Places.placesMem s now 0#usize = ok res) :
    LinkEffect.linkOfRow res = s := by
  have hloop : ∀ (k : Nat) (st : PLink) (r : Usize) (out), 2 - r.val = k → r.val ≤ 2 →
      PlacesLinkInv st → discovery.Link.timers_loop2 Effect.Places.placesMem st now r = ok out →
      LinkEffect.linkOfRow out = st := by
    intro k; induction k with
    | zero =>
      intro st r out _ _ _ hr
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr; obtain rfl := Library.ok_inj hr; rfl
    | succ k ih =>
      intro st r out _ _ hst hr
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hr
      obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref st.nd.routers = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨rt, hrt, hr⟩ := Library.bind_ok_inv hr
      have hrt0 : rt.address = 0#u128 := by
        have hget := hst.routers_empty r.val (by omega)
        rw [(places_slice_get_eq st.nd.routers hrt).2] at hget; exact Option.some.inj hget
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨s1, hs1, hr⟩ := Library.bind_ok_inv hr
      simp only [hrt0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1
      obtain rfl := Library.ok_inj hs1
      obtain ⟨r1, hr1, hr⟩ := Library.bind_ok_inv hr
      have hr1v : r1.val = r.val + 1 := by rw [Library.add_val hr1]; rfl
      exact ih st r1 out (by omega) (by omega) hst hr
  exact hloop 2 s 0#usize res rfl (by decide) hinv hrun

/-! ## 4. `dad_timer`, `neighbour_timer`, `unsendable6`, `timers`, and `prune_owed` -/

theorem places_dad_timer_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {at_ : Usize}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hat : at_.val < s.nd.own_len.val)
    (htent : ∀ o, s.nd.own.val[at_.val]? = some o → o.state = .Tentative)
    (hrun : discovery.Link.dad_timer Effect.Places.placesMem s now at_ = ok s')
    (hnow_le : now.val ≤ v.ms) :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  obtain ⟨hinv', hnow', hlen'⟩ := Top.places_dad_timer_inv h.inv hrun
  obtain ⟨hextra', _, _, hc', hret', _, _, hmed', _, _⟩ := Top.places_dad_timer_extra_inv h.extra hrun
  obtain ⟨o1, hat8, hown_get, ⟨rfl, _⟩ | ⟨hver, mid, _, hmid, hown_mid, howe⟩⟩ := places_dad_timer_run hrun
  · exact ⟨h, heth, rfl⟩
  · have hdad_done_info : o1.dad.sent ≠ 0#u32 ∧ o1.last.val + 1000 ≤ now.val := by
      unfold nd.dad_done at hver
      have htr1 : (core.convert.num.FromU32U8.from s.nd.dad_transmits).val = 1 := by
        rw [h.extra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
      have hret1000 : s.nd.retrans_ms.val = 1000 := by rw [(h.own_inv heth).retrans_ms_eq]; rfl
      cases hne : (o1.dad.sent != core.convert.num.FromU32U8.from s.nd.dad_transmits) with
      | true => rw [hne, ite_eq_left rfl] at hver; cases Library.ok_inj hver
      | false =>
        rw [hne, ite_eq_right Bool.false_ne_true] at hver
        have hsent_eq : o1.dad.sent = core.convert.num.FromU32U8.from s.nd.dad_transmits :=
          bne_eq_false_iff_eq.mp hne
        have hsent_nz : o1.dad.sent ≠ 0#u32 := fun hz => by
          have : o1.dad.sent.val = 1 := by rw [hsent_eq, htr1]
          rw [hz] at this; cases this
        by_cases hlt_n : now < o1.last
        · rw [ite_eq_left hlt_n] at hver; cases Library.ok_inj hver
        · rw [ite_eq_right hlt_n] at hver
          obtain ⟨diff, hdiff, hver⟩ := Library.bind_ok_inv hver
          by_cases hge : diff ≥ s.nd.retrans_ms
          · have hdv : now.val = diff.val + o1.last.val := Library.sub_val hdiff
            have : o1.last.val ≤ now.val := Nat.le_of_not_lt hlt_n
            have : s.nd.retrans_ms.val ≤ diff.val := hge
            exact ⟨hsent_nz, by omega⟩
          · rw [ite_eq_right hge] at hver; cases Library.ok_inj hver
    have hkq := LinkEffect.queue_up_keeps_parts Effect.Places.placesMem ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe)
    have hown_val : s'.nd.own.val = s.nd.own.val.set at_.val { o1 with state := .Assigned, deadline := core.num.U64.MAX } := by
      rw [hkq.nd_own, hown_mid]
    have ho := h.own_inv heth; have hu := h.untested_inv heth; have hcoh := h.coh heth
    have hw := h.wanted_inv heth; have ha := h.asked_inv heth; have hl := h.lookup_inv heth
    have ho1_na : o1.anycast = false := ho.tentative_non_anycast at_.val hat o1 hown_get (htent o1 hown_get)
    have ho1_own : (core.num.U128.to_be_bytes o1.address).val ∈ v.own p := ho.v6_own at_.val hat o1 hown_get ho1_na
    refine ⟨places_eth_rel_of_fields h heth hinv' hextra' (hmed'.trans heth)
      (hkq.address.trans (by rw [hmid])) (hkq.device_mtu.trans (by rw [hmid])) (hkq.nd_link_mtu.trans (by rw [hmid]))
      ⟨by unfold HintCoherent; rw [hkq.neighbours, hkq.neighbour_hint, show mid.neighbours = s.neighbours by rw [hmid], show mid.neighbour_hint = s.neighbour_hint by rw [hmid]]; exact hcoh.hint_coherent,
       by unfold NeighboursReaches; rw [hkq.neighbours, show mid.neighbours = s.neighbours by rw [hmid], hnow']; exact hcoh.neighbours_reaches,
       by rw [hkq.ipv4_broadcasts, hkq.broadcasts_len, show mid.ipv4_broadcasts = s.ipv4_broadcasts by rw [hmid], show mid.broadcasts_len = s.broadcasts_len by rw [hmid]]; exact hcoh.broadcasts_valid,
       by rw [hc']; exact hcoh.nd_failed_not_stale⟩
      (fun a mac hr => h.v6_resolved_reaches heth a mac (by rw [places_nd_resolved_congr hc'] at hr; exact hr))
      ⟨by rw [hkq.addresses, hkq.addresses_len, show mid.addresses = s.addresses by rw [hmid], show mid.addresses_len = s.addresses_len by rw [hmid]]; exact ho.v4_own,
       by rw [hkq.addresses, hkq.addresses_len, show mid.addresses = s.addresses by rw [hmid], show mid.addresses_len = s.addresses_len by rw [hmid]]; exact ho.v4_nodup,
       by rw [hkq.addresses, hkq.addresses_len, show mid.addresses = s.addresses by rw [hmid], show mid.addresses_len = s.addresses_len by rw [hmid]]; exact ho.v4_mem,
       fun j hj o hg hna => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg; exact ho1_own
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact ho.v6_own j hj o hg hna,
       fun a ha_mem => by
         obtain ⟨j, hj, ox, hgx, hxa, hxna⟩ := ho.v6_mem a ha_mem
         rw [hlen']
         by_cases hja : j = at_.val
         · subst hja; rw [hown_get] at hgx; obtain rfl := Option.some.inj hgx
           exact ⟨at_.val, hat, { o1 with state := .Assigned, deadline := core.num.U64.MAX },
             by rw [hown_val, List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)], hxa, hxna⟩
         · exact ⟨j, hj, ox, by rw [hown_val, List.getElem?_set_ne (Ne.symm hja)]; exact hgx, hxa, hxna⟩,
       fun s0 hs0 c hc h16 hltc hno h0 h1 hm => by
         obtain ⟨j, hj, ox, hgx, hxa, hxst⟩ := ho.v6_anycast_mem s0 hs0 c hc h16 hltc hno h0 h1 hm
         rw [hlen']
         by_cases hja : j = at_.val
         · subst hja; rw [hown_get] at hgx; obtain rfl := Option.some.inj hgx
           exact ⟨at_.val, hat, { o1 with state := .Assigned, deadline := core.num.U64.MAX },
             by rw [hown_val, List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)], hxa, rfl⟩
         · exact ⟨j, hj, ox, by rw [hown_val, List.getElem?_set_ne (Ne.symm hja)]; exact hgx, hxa, hxst⟩,
       fun j hj o hg => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg; exact ho.v6_answers at_.val hat o1 hown_get
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact ho.v6_answers j hj o hg,
       fun j hj o hg => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg; exact ho.v6_valid at_.val hat o1 hown_get
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact ho.v6_valid j hj o hg,
       fun j hj o hg ht => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg; cases ht
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact ho.tentative_non_anycast j hj o hg ht,
       fun j1 j2 hj1 hj2 hne o1' o2' hg1 hg2 => by
         rw [hlen'] at hj1 hj2; rw [hown_val] at hg1 hg2
         have haddr_of : ∀ j < s.nd.own_len.val, ∀ ox, (s.nd.own.val.set at_.val { o1 with state := .Assigned, deadline := core.num.U64.MAX })[j]? = some ox →
             ∃ oy, s.nd.own.val[j]? = some oy ∧ ox.address = oy.address := fun j _ ox hgx => by
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hgx
             obtain rfl := Option.some.inj hgx; exact ⟨o1, hown_get, rfl⟩
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hgx; exact ⟨ox, hgx, rfl⟩
         obtain ⟨y1, hy1, ha1⟩ := haddr_of j1 hj1 o1' hg1
         obtain ⟨y2, hy2, ha2⟩ := haddr_of j2 hj2 o2' hg2
         rw [ha1, ha2]; exact ho.own_nodup j1 j2 hj1 hj2 hne y1 y2 hy1 hy2,
       by rw [hret']; exact ho.retrans_ms_eq,
       by rw [hkq .unreachableMs (by decide), hmid]; exact ho.unreachable_ms_eq,
       by rw [hkq .receiveLimit (by decide), hmid]; exact ho.receive_limit_eq⟩
      ⟨fun j hj o hg ht h0 => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg; cases ht
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.tentative_untested j hj o hg ht h0,
       fun j hj o hg ht hnz => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg; cases ht
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.tentative_tested j hj o hg ht hnz,
       hu.tested_in_own,
       fun j hj o hg ht t optN hmem => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg; cases ht
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.tested_nonce_eq j hj o hg ht t optN hmem,
       fun j hj o hg ht => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg; cases ht
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.tentative_nonce_lt j hj o hg ht,
       fun j hj o hg hdup => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg; cases hdup
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.duplicate_failed j hj o hg hdup,
       hu.failed_in_own,
       fun j hj o hg hnd => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg
           exact hu.non_duplicate_not_failed at_.val hat o1 hown_get (by rw [htent o1 hown_get]; simp)
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.non_duplicate_not_failed j hj o hg hnd,
       fun j hj o hg has hna => by
         rw [hlen'] at hj; rw [hown_val] at hg
         by_cases hja : j = at_.val
         · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
           obtain rfl := Option.some.inj hg
           refine ⟨⟨o1.last.val, nonceOpt o1.nonce,
             hu.tentative_tested at_.val hat o1 hown_get (htent o1 hown_get) hdad_done_info.1⟩, fun t optN hmem => ?_⟩
           have ht_eq := (hu.tested_nonce_eq at_.val hat o1 hown_get (htent o1 hown_get) t optN hmem).2.2
           omega
         · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.assigned_tested j hj o hg has hna⟩
      (places_owed_inv_of_ring_eq (h.owed_inv heth)
        (hkq.owed.trans (by rw [hmid]))
        (hkq.owed_start.trans (by rw [hmid]))
        (hkq.owed_len.trans (by rw [hmid])))
      ⟨by rw [hc']; exact hw.delay_wanted, by rw [hc']; exact hw.probe_wanted, by rw [hc']; exact hw.unicast_ns_probe,
       by rw [hc']; exact hw.cache_valid⟩
      ⟨ha.spacing, by rw [hnow', hkq .neighbours (by decide), hmid]; exact ha.v4_backed,
       by rw [hnow', hc', hkq .ndNsUnheld (by decide), hmid]; exact ha.v6_backed,
       by rw [hnow', hkq .neighbours (by decide), hmid]; exact ha.v4_asked_le_now,
       by rw [hnow', hc', hkq .ndNsUnheld (by decide), hmid]; exact ha.v6_asked_le_now,
       by rw [hnow']; exact ha.now_le_ms⟩
      ⟨by rw [hkq .neighbours (by decide), hkq .neighboursUsed (by decide), hmid]; exact hl.v4_used_tail,
       by rw [hkq .neighbours (by decide), hmid]; exact hl.v4_nb_nodup,
       by rw [hkq .neighbours (by decide), hmid]; exact hl.v4_empty_asked,
       by rw [hkq .neighbours (by decide), hmid, hnow']; exact hl.v4_failed_le,
       fun n hn hp => by
         rw [hkq .neighbours (by decide), hmid] at hn
         obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hl.v4_lookups n hn hp
         exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [hkq .ipv4Broadcasts (by decide), hkq .broadcastsLen (by decide), hmid]; exact h4, h5, rest⟩,
       by rw [hc', hkq .deviceMtu (by decide), hmid]; exact hl.v6_lookups⟩,
      hmed'.trans heth, hnow'⟩

theorem places_neighbour_timer_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {place : Usize} {row : nd.Neighbour6}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hp : place.val < 8) (hget : s.nd.cache.val[place.val]? = some row)
    (hne0 : row.address ≠ 0#u128) (hwn : row.want_ns = .Nothing)
    (hrun : discovery.Link.neighbour_timer Effect.Places.placesMem s now row = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  have hrow_mem : row ∈ s.nd.cache.val := List.mem_of_getElem? hget
  have hrow_eq_of_mem : ∀ b ∈ s.nd.cache.val, b.address = row.address → b = row := fun b hb hba => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hjeq : j = place.val := by
      by_contra hne; exact h.extra.cache_nodup j place.val (by rw [s.nd.cache.property] at hj; exact hj) hp hne _ row
        (List.getElem?_eq_getElem hj) hget (hba.symm ▸ hne0) hba
    exact Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hjeq, hget])
  have hrow_reaches : row.failed = false → row.entry.reach ≠ .Incomplete →
      BroadcastFreeReaches p v (core.num.U128.to_be_bytes row.address).val row.entry.link.val := fun hff hni => by
    obtain ⟨pl, hpl, _⟩ := Top.places_nd_place_ok s.nd row.address
    have hpl_eq : pl = place := Top.places_nd_place_eq_of_nodup h.extra hp hget hne0 hpl
    subst hpl_eq
    obtain ⟨r0, hr0, hr0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; exact hp))
    have heq0 : r0 = row := by
      have hg : s.nd.cache.val[pl.val]? = some r0 := by
        rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; exact hp)]; simpa [Array.val_to_slice] using congrArg some hr0v.symm
      rw [hget] at hg; exact (Option.some.inj hg).symm
    rw [heq0] at hr0
    have hent : nd.Nd.entry Effect.Places.placesMem s.nd row.address = ok (some row.entry) := by
      unfold nd.Nd.entry; rw [hpl, Std.bind_ok]
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache) _ = _
      rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]; dsimp only
      rw [show Slice.len s.nd.cache.to_slice = 8#usize from
        UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property]),
        ite_eq_right (fun h8 => by have : pl.val = 8 := congrArg UScalar.val h8; omega),
        hr0, Std.bind_ok, hff, ite_eq_right Bool.false_ne_true]
    have hres : nd.Nd.resolved Effect.Places.placesMem s.nd (core.num.U128.from_be_bytes (core.num.U128.to_be_bytes row.address)) = ok (some row.entry.link) := by
      rw [AddressOctets.u128_from_to]; unfold nd.Nd.resolved; rw [hent, Std.bind_ok]; dsimp only
      cases hrc : row.entry.reach with
      | Incomplete => exact absurd hrc hni
      | Reachable | Stale | Delay | Probe => rw [Std.bind_ok, ite_eq_right Bool.false_ne_true]
    exact h.v6_resolved_reaches heth (core.num.U128.to_be_bytes row.address) row.entry.link hres
  cases places_neighbour_timer_run h.extra hp hget hne0 hrun with
  | noop _ => exact ⟨h, heth, rfl⟩
  | forget _ hfg => exact places_forget6_eth_preserves h heth hp hget hfg
  | reachable hff hr _ happ =>
    exact places_apply6_eth_preserves h heth
      { addr_valid := fun _ _ _ => (h.wanted_inv heth).cache_valid row hrow_mem hne0
        unreach_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        solicit_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        unicast_probe := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        link_reaches := fun en hen _ => by obtain rfl := Option.some.inj hen; exact hrow_reaches hff (by rw [hr]; simp)
        delay_ok := fun en hen hdel => by obtain rfl := Option.some.inj hen; cases hdel
        probe_ok := fun en hen hpr => by obtain rfl := Option.some.inj hen; cases hpr
        inc_ok := fun en hen hinc => by obtain rfl := Option.some.inj hen; cases hinc } happ
  | delay hff hr _ happ =>
    exact places_apply6_eth_preserves h heth
      { addr_valid := fun _ _ _ => (h.wanted_inv heth).cache_valid row hrow_mem hne0
        unreach_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        solicit_ok := fun _ en hen => by obtain rfl := Option.some.inj hen; exact Or.inr rfl
        unicast_probe := fun _ en hen => by obtain rfl := Option.some.inj hen; rfl
        link_reaches := fun en hen _ => by obtain rfl := Option.some.inj hen; exact hrow_reaches hff (by rw [hr]; simp)
        delay_ok := fun en hen hdel => by obtain rfl := Option.some.inj hen; cases hdel
        probe_ok := fun en hen _ => by
          obtain rfl := Option.some.inj hen
          exact ⟨fun b hb hba _ hbp _ => (by rw [hrow_eq_of_mem b hb hba, hr] at hbp; cases hbp),
            fun _ => (h.wanted_inv heth).delay_wanted row hrow_mem hne0 hff hr⟩
        inc_ok := fun en hen hinc => by obtain rfl := Option.some.inj hen; cases hinc } happ
  | incompleteResend hff hr _ hbelow happ =>
    have hlt3 : row.sent.val < 3 := by
      have : row.sent.val < nd.MAX_MULTICAST_SOLICIT.val := hbelow
      simp [LinkEffect.max_multicast_solicit_eq] at this; exact this
    obtain ⟨_, hpos_r, _, hmc_r, _, _, _, _, _, _, hne1_r, hmtu_r, _, _⟩ := (h.lookup_inv heth).v6_lookups row hrow_mem hne0 hff hr
    exact places_apply6_eth_preserves h heth
      { addr_valid := fun _ _ _ => (h.wanted_inv heth).cache_valid row hrow_mem hne0
        unreach_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        solicit_ok := fun _ en hen => by obtain rfl := Option.some.inj hen; exact Or.inl hr
        unicast_probe := fun hc => by simp at hc
        link_reaches := fun en hen hni => by obtain rfl := Option.some.inj hen; exact absurd hr hni
        delay_ok := fun en hen hdel => by obtain rfl := Option.some.inj hen; rw [hr] at hdel; cases hdel
        probe_ok := fun en hen hpr => by obtain rfl := Option.some.inj hen; rw [hr] at hpr; cases hpr
        inc_ok := fun en hen _ => by
          obtain rfl := Option.some.inj hen
          exact ⟨⟨hmc_r, hne1_r, hmtu_r⟩, fun b hb hba _ _ _ => by rw [hrow_eq_of_mem b hb hba]; exact ⟨hlt3, hpos_r hwn⟩,
            fun habs => (habs row hrow_mem rfl hff hr).elim⟩ } happ
  | incompleteFail _ hr _ _ happ =>
    exact places_apply6_eth_preserves h heth
      { addr_valid := fun _ hen => by cases hen
        unreach_ok := fun _ at_ n hpl hgn => by
          obtain rfl := Top.places_nd_place_eq_of_nodup h.extra hp hget hne0 hpl
          rw [hget] at hgn; obtain rfl := Option.some.inj hgn; exact ⟨hwn, by rw [hr]; simp, by rw [hr]; simp⟩
        solicit_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        unicast_probe := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        link_reaches := fun _ hen => by cases hen
        delay_ok := fun _ hen => by cases hen
        probe_ok := fun _ hen => by cases hen
        inc_ok := fun _ hen => by cases hen } happ
  | probeResend hff hr _ hbelow happ =>
    have hlt3 : row.sent.val < 3 := by
      have : row.sent.val < nd.MAX_UNICAST_SOLICIT.val := hbelow
      simp [LinkEffect.max_unicast_solicit_eq] at this; exact this
    exact places_apply6_eth_preserves h heth
      { addr_valid := fun _ _ _ => (h.wanted_inv heth).cache_valid row hrow_mem hne0
        unreach_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        solicit_ok := fun _ en hen => by obtain rfl := Option.some.inj hen; exact Or.inr hr
        unicast_probe := fun _ en hen => by obtain rfl := Option.some.inj hen; exact hr
        link_reaches := fun en hen _ => by obtain rfl := Option.some.inj hen; exact hrow_reaches hff (by rw [hr]; simp)
        delay_ok := fun en hen hdel => by obtain rfl := Option.some.inj hen; rw [hr] at hdel; cases hdel
        probe_ok := fun en hen _ => by
          obtain rfl := Option.some.inj hen
          exact ⟨fun b hb hba _ _ _ => by rw [hrow_eq_of_mem b hb hba]; exact hlt3,
            fun habs => (habs row hrow_mem rfl hff hr).elim⟩
        inc_ok := fun en hen hinc => by obtain rfl := Option.some.inj hen; rw [hr] at hinc; cases hinc } happ
  | probeDrop _ _ _ _ happ =>
    exact places_apply6_eth_preserves h heth
      { addr_valid := fun _ hen => by cases hen
        unreach_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        solicit_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        unicast_probe := fun hc => by simp [LinkEffect.no_actions_eq] at hc
        link_reaches := fun _ hen => by cases hen
        delay_ok := fun _ hen => by cases hen
        probe_ok := fun _ hen => by cases hen
        inc_ok := fun _ hen => by cases hen } happ

theorem places_unsendable6_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {place : Usize}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hp : place.val < 8)
    (hrun : discovery.Link.unsendable6 Effect.Places.placesMem s now place = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  obtain ⟨row, hget, hr⟩ := Top.places_unsendable6_run hrun
  cases hr with
  | stays _ | full _ _ => exact ⟨h, heth, rfl⟩
  | ends _ hgive hforget =>
    obtain ⟨hs1, hs1_eth, hs1_now, hs1_nd⟩ := places_no_source_place_eth_preserves h heth hgive
    obtain ⟨hs', hs'_eth, hs'_now⟩ := places_forget6_eth_preserves hs1 hs1_eth hp (hs1_nd ▸ hget) hforget
    exact ⟨hs', hs'_eth, hs'_now.trans hs1_now⟩

theorem places_timers_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : discovery.Link.timers Effect.Places.placesMem s now = ok s')
    (hnow_le : now.val ≤ v.ms) :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, hnext, rfl⟩ :=
    LinkEffect.timers_steps Effect.Places.placesMem hrun
  obtain ⟨h0, h0_eth, h0_now⟩ :=
    places_timers_loop0_keeps
      (P := fun _ st => PlacesLinkStateRel p set v st ∧ st.medium = .Ethernet ∧ st.now = s.now)
      ⟨h, heth, rfl⟩
      (fun st at_ _ hlt hoget ⟨hst, hst_eth, hst_now⟩ =>
        ⟨fun _ => ⟨hst, hst_eth, hst_now⟩, fun s1 host _ hs1 => by
          obtain ⟨hs1_rel, hs1_eth, hs1_now⟩ := places_dad_timer_eth_preserves hst hst_eth hlt
            (fun o' hg => by rw [hoget] at hg; obtain rfl := Option.some.inj hg; exact host) hs1 hnow_le
          exact ⟨(Top.places_dad_timer_inv hst.inv hs1).2.2, hs1_rel, hs1_eth, hs1_now.trans hst_now⟩⟩) hl0
  obtain ⟨h1, h1_eth, h1_now⟩ :=
    places_timers_loop1_keeps
      (P := fun _ st => PlacesLinkStateRel p set v st ∧ st.medium = .Ethernet ∧ st.now = s.now)
      ⟨h0, h0_eth, h0_now⟩
      (fun st place row hlt8 hget ⟨hst, hst_eth, hst_now⟩ =>
        ⟨fun _ => ⟨hst, hst_eth, hst_now⟩, fun s2 s1 hne0 hstep huns => by
          have h2 : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ s2.now = s.now := by
            rcases hstep with ⟨hwn, _, hs2⟩ | ⟨_, rfl⟩
            · obtain ⟨hr2, he2, hn2⟩ := places_neighbour_timer_eth_preserves hst hst_eth hlt8 hget hne0 hwn hs2
              exact ⟨hr2, he2, hn2.trans hst_now⟩
            · exact ⟨hst, hst_eth, hst_now⟩
          obtain ⟨h3, h3_eth, h3_now⟩ := places_unsendable6_eth_preserves h2.1 h2.2.1 hlt8 huns
          exact ⟨h3, h3_eth, h3_now.trans h2.2.2⟩⟩) hl1
  have h2_eq : LinkEffect.linkOfRow routers = LinkEffect.linkOfRow cache :=
    places_timers_loop2_eq_self h1.inv hl2
  rw [h2_eq] at hnext ⊢
  obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := Top.places_next_due_le_dad_and_ns h1.inv.own_len_le hnext
  exact ⟨places_eth_rel_of_core_eq h1 h1_eth (Top.placesLinkInv_copy h1.inv)
    { h1.extra with due_le_dad := hdue_dad, due_le_cache := hdue_cache, due_le_ns := hdue_ns, due_le_ns_tentative := hdue_ns_t }
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (h1.owed_inv h1_eth),
    h1_eth, h1_now⟩

theorem places_prune_owed_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : discovery.Link.prune_owed Effect.Places.placesMem s now = ok s')
    (hnow_le : now.val ≤ v.ms) :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  rw [LinkEffect.prune_owed_eq] at hrun
  obtain ⟨settled, hset, hexp⟩ := Library.bind_ok_inv hrun
  have h1 : PlacesLinkStateRel p set v settled ∧ settled.medium = .Ethernet ∧ settled.now = s.now := by
    split at hset
    · exact places_timers_eth_preserves h heth hset hnow_le
    · obtain rfl := Library.ok_inj hset; exact ⟨h, heth, rfl⟩
  obtain ⟨h2, h2_eth, h2_now⟩ := places_expire_anycast_owed_eth_preserves h1.1 h1.2.1 hexp
  exact ⟨h2, h2_eth, h2_now.trans h1.2.2⟩

/-! ## 5. `Link::fail_due_arp` preservation -/

theorem places_fail_due_arp_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hnow : now = s.now)
    (hrun : Link.fail_due_arp Effect.Places.placesMem s now = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  subst hnow
  have hloop : ∀ (k : Nat) (st st' : PLink) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 →
      PlacesLinkStateRel p set v st → st.medium = .Ethernet → st.now = s.now →
      Link.fail_due_arp_loop Effect.Places.placesMem st s.now at_ = ok st' →
      PlacesLinkStateRel p set v st' ∧ st'.medium = .Ethernet ∧ st'.now = s.now := by
    intro k; induction k with
    | zero =>
      intro st st' at_ hk hle hst hst_eth hst_now hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; exact ⟨hst, hst_eth, hst_now⟩
    | succ k ih =>
      intro st st' at_ hk hle hst hst_eth hst_now hr
      have hlt : at_ < 8#usize := by scalar_tac
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left hlt] at hr
      obtain ⟨rows, hrows, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref st.neighbours = ok rows at hrows
      rw [LinkLayerState.array_as_ref_eq] at hrows; obtain rfl := Library.ok_inj hrows
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hnget⟩ := places_slice_get_eq st.neighbours hn
      obtain ⟨waits, hwaits, hr⟩ := Library.bind_ok_inv hr
      rw [LinkEffect.pending_eq] at hwaits; obtain rfl := Library.ok_inj hwaits
      obtain ⟨next, hstep, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have h1 : PlacesLinkStateRel p set v next ∧ next.medium = .Ethernet ∧ next.now = s.now := by
        by_cases hpend : LinkEffect.isPending n.kept
        · rw [ite_eq_left hpend] at hstep
          by_cases h3 : n.sent = ARP_ATTEMPTS
          · rw [ite_eq_left h3] at hstep
            obtain ⟨due, hdue, hstep⟩ := Library.bind_ok_inv hstep
            rw [LinkEffect.spaced_eq] at hdue; obtain rfl := Library.ok_inj hdue
            by_cases hsp : LinkEffect.spacedNow n.asked s.now = true
            · rw [ite_eq_left hsp] at hstep
              by_cases hover : s.now ≥ n.failed.until
              · rw [ite_eq_left hover] at hstep
                obtain ⟨cap, hcap, hstep⟩ := Library.bind_ok_inv hstep
                rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
                obtain ⟨⟨went, queued⟩, hqu, hstep⟩ := Library.bind_ok_inv hstep
                simp only [Std.uncurry_apply_pair] at hstep
                have hqinv := Effect.Interface.places_queue_up_inv hst.inv (by decide) hqu
                cases (LinkEffect.queue_up_effect Effect.Places.placesMem st _ 32#usize went queued).mp hqu with
                | full =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hstep; obtain rfl := Library.ok_inj hstep
                  exact ⟨hst, hst_eth, hst_now⟩
                | @queued _ _ len _ ring' qback _ _ _ _ _ _ =>
                  simp only [↓reduceIte] at hstep
                  obtain ⟨⟨s1, back⟩, hmut, hstep⟩ := Library.bind_ok_inv hstep
                  change Array.Insts.CoreConvertAsMutSlice.as_mut st.neighbours = ok (s1, back) at hmut
                  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨⟨row, put⟩, himut, hstep⟩ := Library.bind_ok_inv hstep
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨hold, hhold, hstep⟩ := Library.bind_ok_inv hstep
                  obtain ⟨emp, hemp, hstep⟩ := Library.bind_ok_inv hstep
                  rw [LinkEffect.emptied_eq] at hemp; obtain rfl := Library.ok_inj hemp
                  obtain rfl := Library.ok_inj hstep
                  have hat8 : at_.val < 8 := hlt
                  obtain ⟨⟨row', put'⟩, himut', hrow'v, hputv⟩ :=
                    LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec st.neighbours.to_slice at_
                      (by simp [Slice.length, Array.val_to_slice, st.neighbours.property]; exact hat8))
                  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans himut')
                  have hrow_eq : row = n := by
                    have hg : st.neighbours.val[at_.val]? = some row := by
                      rw [List.getElem?_eq_getElem (by rw [st.neighbours.property]; exact hat8)]
                      simpa [Array.val_to_slice] using congrArg some hrow'v.symm
                    rw [hnget] at hg; exact (Option.some.inj hg).symm
                  subst hrow_eq
                  let empRow := LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }
                  have hback : (LinkLayerState.arrayMutBack st.neighbours (put empRow)).val =
                      st.neighbours.val.set at_.val empRow := by
                    have hp : (put empRow).val = st.neighbours.val.set at_.val empRow := by
                      rw [hputv]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
                    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact st.neighbours.property), hp]
                  have hhold_le : hold.val ≤ st.now.val + 1 := by
                    rw [Std.lift, ok.injEq] at hhold; subst hhold
                    rw [hst_now, (hst.own_inv hst_eth).unreachable_ms_eq]
                    have hsat := Library.u64_saturating_add_val s.now 1#u64
                    have h1v : (1#u64).val = 1 := rfl
                    omega
                  have hcoh := hst.coh hst_eth; have ho := hst.own_inv hst_eth; have hu := hst.untested_inv hst_eth
                  have hw := hst.wanted_inv hst_eth; have ha := hst.asked_inv hst_eth; have hl := hst.lookup_inv hst_eth
                  have hnot_res : row.kept ≠ .Resolved := by
                    unfold LinkEffect.isPending at hpend; cases hk0 : row.kept <;> rw [hk0] at hpend <;> simp at hpend ⊢
                  have hex_next : Top.ExtraSettleInv
                      { st with neighbours := LinkLayerState.arrayMutBack st.neighbours (put empRow),
                                owed_up := qback ring', owed_up_len := len } :=
                    { hst.extra with
                      arp_sent_le := fun j hj r hg => by
                        dsimp only at hg; rw [hback] at hg
                        by_cases hja : j = at_.val
                        · subst hja; rw [List.getElem?_set_self (by rw [st.neighbours.property]; exact hat8)] at hg
                          obtain rfl := Option.some.inj hg; simp [empRow, LinkEffect.emptiedRow]
                        · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hst.extra.arp_sent_le j hj r hg
                      arp_sent_want := fun j hj r hg hp => by
                        dsimp only at hg; rw [hback] at hg
                        by_cases hja : j = at_.val
                        · subst hja; rw [List.getElem?_set_self (by rw [st.neighbours.property]; exact hat8)] at hg
                          obtain rfl := Option.some.inj hg; simp [empRow, LinkEffect.emptiedRow, LinkEffect.isPending] at hp
                        · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hst.extra.arp_sent_want j hj r hg hp
                      arp_due_le_pending := fun haddr j hj r hg hp hwy => by
                        dsimp only at hg; rw [hback] at hg
                        by_cases hja : j = at_.val
                        · subst hja; rw [List.getElem?_set_self (by rw [st.neighbours.property]; exact hat8)] at hg
                          obtain rfl := Option.some.inj hg; simp [empRow, LinkEffect.emptiedRow, LinkEffect.isPending] at hp
                        · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hst.extra.arp_due_le_pending haddr j hj r hg hp hwy }
                  have hne_mem : ∀ r ∈ (LinkLayerState.arrayMutBack st.neighbours (put empRow)).val,
                      r.kept ≠ .Empty → r ∈ st.neighbours.val := fun r hr hne => by
                    rw [hback] at hr
                    rcases List.mem_or_eq_of_mem_set hr with hm | rfl
                    · exact hm
                    · simp [empRow, LinkEffect.emptiedRow] at hne
                  refine ⟨places_eth_rel_of_fields hst hst_eth
                    { hqinv with device_mtu_min := hqinv.device_mtu_min } hex_next hst_eth rfl rfl rfl
                    ⟨fun hne => by
                       obtain ⟨nr, hnr, hres, hae, hle, hue⟩ := hcoh.hint_coherent hne
                       have hja : st.neighbour_hint.at.val ≠ at_.val := fun heq => by
                         rw [heq, hnget] at hnr; obtain rfl := Option.some.inj hnr; exact hnot_res hres
                       exact ⟨nr, by dsimp only; rw [hback, List.getElem?_set_ne (Ne.symm hja)]; exact hnr, hres, hae, hle, hue⟩,
                     fun r hr hres hlt' => hcoh.neighbours_reaches r (hne_mem r hr (by rw [hres]; simp)) hres hlt',
                     hcoh.broadcasts_valid, hcoh.nd_failed_not_stale⟩
                    (hst.v6_resolved_reaches hst_eth)
                    (placesOwnInv_of_eq ho rfl rfl rfl rfl rfl rfl rfl)
                    (placesUntestedInv_of_own_eq hu rfl rfl)
                    (places_owed_inv_of_ring_eq (hst.owed_inv hst_eth) rfl rfl rfl)
                    ⟨hw.delay_wanted, hw.probe_wanted, hw.unicast_ns_probe, hw.cache_valid⟩
                    ⟨ha.spacing,
                     fun a t hmem h4 => (ha.v4_backed a t hmem h4).elim Or.inl fun ⟨r, hr, hne, hab, ta, hta, htle⟩ => by
                       obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
                       by_cases hja : j = at_.val
                       · have hreq : st.neighbours.val[j]'hj = row := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hja, hnget])
                         rw [hreq] at hta
                         have hsp_t : ta.val + 1000 ≤ s.now.val := by
                           rw [hta] at hsp; exact (LinkEffect.spacedNow_iff _ _).mp hsp
                         have hnow_lt : st.now.val < U64.max := hst.extra.now_lt_max
                         rw [hst_now] at hnow_lt
                         left; dsimp only; rw [hst_now]; omega
                       · right; refine ⟨st.neighbours.val[j]'hj, ?_, hne, hab, ta, hta, htle⟩
                         dsimp only; rw [hback]
                         exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hja), List.getElem?_eq_getElem hj]),
                     ha.v6_backed,
                     fun r hr t ht => by
                       dsimp only at hr ⊢; rw [hback] at hr
                       rcases List.mem_or_eq_of_mem_set hr with hm | rfl
                       · exact ha.v4_asked_le_now r hm t ht
                       · simp [empRow, LinkEffect.emptiedRow] at ht,
                     ha.v6_asked_le_now, ha.now_le_ms⟩
                    ⟨fun j hj hj8 r hg => by
                       dsimp only at hg; rw [hback] at hg
                       by_cases hja : j = at_.val
                       · subst hja; rw [List.getElem?_set_self (by rw [st.neighbours.property]; exact hat8)] at hg
                         obtain rfl := Option.some.inj hg; simp [empRow, LinkEffect.emptiedRow]
                       · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hl.v4_used_tail j hj hj8 r hg,
                     fun i j hi hj hij r1 r2 hg1 hg2 hne1 hne2 => by
                       dsimp only at hg1 hg2; rw [hback] at hg1 hg2
                       have hia : i ≠ at_.val := fun heq => by
                         rw [heq, List.getElem?_set_self (by rw [st.neighbours.property]; exact hat8)] at hg1
                         obtain rfl := Option.some.inj hg1; simp [empRow, LinkEffect.emptiedRow] at hne1
                       have hja : j ≠ at_.val := fun heq => by
                         rw [heq, List.getElem?_set_self (by rw [st.neighbours.property]; exact hat8)] at hg2
                         obtain rfl := Option.some.inj hg2; simp [empRow, LinkEffect.emptiedRow] at hne2
                       rw [List.getElem?_set_ne (Ne.symm hia)] at hg1; rw [List.getElem?_set_ne (Ne.symm hja)] at hg2
                       exact hl.v4_nb_nodup i j hi hj hij r1 r2 hg1 hg2 hne1 hne2,
                     fun r hr he => by
                       dsimp only at hr; rw [hback] at hr
                       rcases List.mem_or_eq_of_mem_set hr with hm | rfl
                       · exact hl.v4_empty_asked r hm he
                       · simp [empRow, LinkEffect.emptiedRow],
                     fun r hr => by
                       dsimp only at hr ⊢; rw [hback] at hr
                       rcases List.mem_or_eq_of_mem_set hr with hm | rfl
                       · exact hl.v4_failed_le r hm
                       · exact ⟨by simpa [empRow, LinkEffect.emptiedRow] using hhold_le,
                           fun _ ht => by simp [empRow, LinkEffect.emptiedRow] at ht⟩,
                     fun r hr hp => hl.v4_lookups r (hne_mem r hr (by rcases hp with h0 | h0 <;> rw [h0] <;> simp)) hp,
                     hl.v6_lookups⟩, hst_eth, hst_now⟩
              · rw [ite_eq_right hover] at hstep; obtain rfl := Library.ok_inj hstep; exact ⟨hst, hst_eth, hst_now⟩
            · rw [ite_eq_right hsp] at hstep; obtain rfl := Library.ok_inj hstep; exact ⟨hst, hst_eth, hst_now⟩
          · rw [ite_eq_right h3] at hstep; obtain rfl := Library.ok_inj hstep; exact ⟨hst, hst_eth, hst_now⟩
        · rw [ite_eq_right hpend] at hstep; obtain rfl := Library.ok_inj hstep; exact ⟨hst, hst_eth, hst_now⟩
      exact ih next st' at1 (by omega) (by omega) h1.1 h1.2.1 h1.2.2 hr
  exact hloop 8 s s' 0#usize rfl (by decide) h heth rfl hrun

/-- After running `discovery::Link::timers` at `s.now` (with `s.now.val = v.ms`), every
remaining `Tentative` own address whose DAD probe has already been sent still has
`s'.now.val < o.deadline.val`. -/
theorem places_timers_tentative_fresh {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hnow : s.now.val = v.ms)
    (hrun : discovery.Link.timers Effect.Places.placesMem s s.now = ok s') :
    ∀ j < s'.nd.own_len.val, ∀ o, s'.nd.own.val[j]? = some o →
      o.state = .Tentative → o.dad.sent ≠ 0#u32 → s'.now.val < o.deadline.val := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, rfl⟩ := LinkEffect.timers_steps Effect.Places.placesMem hrun
  have hlt_max : s.now.val < U64.max - 1 := by
    rw [hnow]; unfold View.ms msOf
    have hlt : v.now.micros.val < 2 ^ 63 := by
      have := v.now.micros.hBounds; simp [IScalarTy.numBits] at this; omega
    have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
    omega
  obtain ⟨hrel0, hm0, hnow0, hfresh0⟩ :=
    places_timers_loop0_keeps
      (P := fun k st => PlacesLinkStateRel p set v st ∧ st.medium = .Ethernet ∧ st.now = s.now ∧
        ∀ j < k, ∀ o, st.nd.own.val[j]? = some o → o.state = .Tentative → o.dad.sent ≠ 0#u32 → s.now.val < o.deadline.val)
      ⟨h, heth, rfl, fun _ hj => by omega⟩
      (fun st at_ o hlt hoget ⟨hst, he, hst_now, hpre⟩ =>
        ⟨fun hnot => ⟨hst, he, hst_now, fun j hj ox hgx hstx hnzx => by
          by_cases hja : j = at_.val
          · subst hja; rw [hoget] at hgx; obtain rfl := Option.some.inj hgx; exact hnot hstx
          · exact hpre j (by omega) ox hgx hstx hnzx⟩,
         fun s1 host hdl_le hs1 => by
          obtain ⟨hs1_rel, hs1_eth, hs1_now⟩ := places_dad_timer_eth_preserves hst he hlt
            (fun o' hg => by rw [hoget] at hg; obtain rfl := Option.some.inj hg; exact host) hs1 (hst_now ▸ (hst.asked_inv he).now_le_ms)
          have hlen1 : s1.nd.own_len = st.nd.own_len := (Top.places_dad_timer_inv hst.inv hs1).2.2
          refine ⟨hlen1, hs1_rel, hs1_eth, hs1_now.trans hst_now, fun j hj ox hgx hstx hnzx => ?_⟩
          obtain ⟨o0, hat8, hg0, hdad_res⟩ := places_dad_timer_run hs1
          obtain rfl : o0 = o := Option.some.inj (hg0.symm.trans hoget)
          rcases hdad_res with ⟨hseq, ver, hne_u, hver⟩ | ⟨_, mid, _, _, hown_mid, howe⟩
          · subst s1
            by_cases hja : j = at_.val
            · subst hja; rw [hoget] at hgx; obtain rfl := Option.some.inj hgx
              exfalso
              have hdad := hst.extra.own_dad_inv at_.val hlt o0 hoget host
              have hdt1 : st.nd.dad_transmits = 1#u8 := by
                rw [hst.extra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
              have hret1000 : st.nd.retrans_ms = 1000#u64 := (hst.own_inv he).retrans_ms_eq
              have hpos : 0 < o0.dad.sent.val := by
                have : o0.dad.sent.val ≠ 0 := fun hz => hnzx (UScalar.eq_of_val_eq hz); omega
              have hsent1 : o0.dad.sent = 1#u32 := UScalar.eq_of_val_eq (by
                have hle1 := hdad.2.1; rw [hdt1] at hle1; change o0.dad.sent.val ≤ 1 at hle1
                have h1v : (1#u32).val = 1 := rfl; omega)
              have hdl_eq := hdad.2.2 hpos
              rw [hret1000] at hdl_eq
              have h1000 : (1000#u64).val = 1000 := rfl
              have hlast_le : o0.last.val + 1000 ≤ s.now.val := by rw [h1000] at hdl_eq; omega
              unfold nd.dad_done at hver
              rw [hdt1, hret1000, show (core.convert.num.FromU32U8.from 1#u8) = 1#u32 from rfl, hsent1] at hver
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hver
              have hnot_lt : ¬ (s.now < o0.last) := by scalar_tac
              rw [ite_eq_right hnot_lt] at hver
              obtain ⟨diff, hdiff, hver⟩ := Library.bind_ok_inv hver
              have hdiff_v : diff.val = s.now.val - o0.last.val := by have := Library.sub_val hdiff; omega
              rw [ite_eq_left (by scalar_tac : diff ≥ 1000#u64)] at hver
              exact hne_u (Library.ok_inj hver).symm
            · exact hpre j (by omega) ox hgx hstx hnzx
          · have hkq := LinkEffect.queue_up_keeps_parts Effect.Places.placesMem ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe)
            rw [hkq.nd_own, hown_mid] at hgx
            by_cases hja : j = at_.val
            · subst hja; rw [List.getElem?_set_self (by rw [st.nd.own.property]; exact hat8)] at hgx
              obtain rfl := Option.some.inj hgx; cases hstx
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hgx; exact hpre j (by omega) ox hgx hstx hnzx⟩) hl0
  obtain ⟨hi1, _, _, hown1, hlen1, hnow1⟩ :=
    places_timers_loop1_keeps
      (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ st.medium = .Ethernet ∧
        st.nd.own = (LinkEffect.linkOfRow49 own : PLink).nd.own ∧
        st.nd.own_len = (LinkEffect.linkOfRow49 own : PLink).nd.own_len ∧
        st.now = (LinkEffect.linkOfRow49 own : PLink).now)
      ⟨hrel0.inv, hrel0.extra, hm0, rfl, rfl, rfl⟩
      (fun st place row hlt hget ⟨hi, hx, hm, hown_st, hlen_st, hnow_st⟩ =>
        ⟨fun _ => ⟨hi, hx, hm, hown_st, hlen_st, hnow_st⟩, fun s2 s1 hne0 hstep huns => by
          have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧ s2.medium = .Ethernet ∧
              s2.nd.own = st.nd.own ∧ s2.nd.own_len = st.nd.own_len ∧ s2.now = st.now := by
            rcases hstep with ⟨hwn, _, hs2⟩ | ⟨_, rfl⟩
            · obtain ⟨hi2, hnow2⟩ := Top.places_neighbour_timer_inv hi hs2
              obtain ⟨hx2, _, hown2, hlen2, _, _, _, hm2⟩ :=
                Top.places_neighbour_timer_extra_inv hx (by rw [hm]; intro hc; cases hc)
                  (fun at_ n hpl hgn => by
                    rw [Top.places_nd_place_eq_of_nodup hx hlt hget hne0 hpl, hget] at hgn
                    obtain rfl := Option.some.inj hgn; exact ⟨hwn, rfl⟩) hs2
              exact ⟨hi2, hx2, hm2.trans hm, hown2, hlen2, hnow2⟩
            · exact ⟨hi, hx, hm, rfl, rfl, rfl⟩
          obtain ⟨hi3, hnow3⟩ := Top.places_unsendable6_inv h2.1 huns
          obtain ⟨hx3, _, hown3, hlen3, _, _, _, hm3, _⟩ := Top.places_unsendable6_extra_inv h2.2.1 huns
          exact ⟨hi3, hx3, hm3.trans h2.2.2.1, hown3.trans (h2.2.2.2.1.trans hown_st),
            hlen3.trans (h2.2.2.2.2.1.trans hlen_st), hnow3.trans (h2.2.2.2.2.2.trans hnow_st)⟩⟩) hl1
  have h2_eq := places_timers_loop2_eq_self hi1 hl2
  dsimp only; rw [h2_eq, hown1, hlen1, hnow1, hnow0]; exact hfresh0

end RouterProofs.Contained.Link
