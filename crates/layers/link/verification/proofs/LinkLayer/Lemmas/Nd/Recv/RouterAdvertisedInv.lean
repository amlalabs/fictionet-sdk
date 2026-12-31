import LinkLayer.Effect.Discovery.ClampMs
import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Lemmas.Nd.Recv.Advertised
import LinkLayer.Lemmas.Nd.Recv.RouterAdvertisedLifetime

/-! # The state invariant after a Router Advertisement

`router_advertised_mk_inv`: once the deadlines and the next due time match,
the link after a Router Advertisement holds the state invariant (a step of
`router_advertised_spec`).
-/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open LinkLayerNdCore
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

variable {lm : _root_.Link.Calls.LinkMemory}

theorem router_advertised_mk_inv
    (c : Link.Calls.Config)
    (s : lm.State)
    (q : Link.Calls.State)
    (inv : StateInv c s q)
    (env : ndwire.Envelope)
    (rd : ndwire.Read)
    (hop : U8)
    (lifetime : U16)
    (retrans_timer : U32)
    (s1 : lm.State)
    (q1 : Link.Calls.State)
    (hs1_eq : s1 = { s with
              nd := { s.nd with
                cache := s1.nd.cache
                routers := s1.nd.routers
                dests := s1.nd.dests
                generation := s1.nd.generation
                ns_unheld := s1.nd.ns_unheld
                router_told := s1.nd.router_told }
              owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len,
              owed_up := s1.owed_up, owed_up_len := s1.owed_up_len, due := s1.due })
    (hs1_now : s1.now = s.now) :
    let hop_new : U8 := if hop != 0#u8 then hop else s1.nd.cur_hop_limit
    ∀ (base_new reach_new : U64),
    ∀ (seed_new : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20),
    (0 < reach_new.val) →
    (base_new.val ≤ U32.max) →
    (ReachableTimeOk base_new.val reach_new.val) →
    (LinkEffect.Nd.StreamOk seed_new) →
    let retrans_most : U64 := core.convert.num.FromU64U32.from core.num.U32.MAX
    let retrans_new : U64 :=
      if retrans_timer != 0#u32 then LinkEffect.clampMs retrans_timer retrans_most else s1.nd.retrans_ms
    (0 < retrans_new.val ∧ retrans_new.val ≤ U32.max) →
    let mtu_new : U32 :=
      if rd.mtu != 0#u32 then rd.mtu else s1.nd.link_mtu
    (1280 ≤ mtu_new.val ∧ mtu_new.val ≤ s.device_mtu.val) →
    let vars' : _root_.Link.Nd.Host.Variables :=
      ⟨mtu_new.val, hop_new.val, base_new.val, reach_new.val, retrans_new.val⟩
    let nd_vars : lm.NdState :=
      { s1.nd with
        base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := retrans_new,
        cur_hop_limit := hop_new, link_mtu := mtu_new, random := seed_new }
    ∀ (s1_rl : lm.State),
    ∀ (fullOmit : Bool),
    (s1_rl = { s1 with
        nd := { s1.nd with
          routers := s1_rl.nd.routers
          dests := s1_rl.nd.dests
          generation := s1_rl.nd.generation
          router_told := s1_rl.nd.router_told }
        due := s1_rl.due
        owed_up := s1_rl.owed_up
        owed_up_len := s1_rl.owed_up_len }) →
    (StateInv c s1_rl
        (if fullOmit then q1
         else { q1 with nd := lifetimeTold c.maxOwedUp q1.nd env.source lifetime s1.now.val (selectedRouter s1_rl.nd) })) →
    ∀ (s3 : lm.State),
    (s3.owed_up_len.val ≤ s3.owed_up.val.length) →
    (tablePlaces s3 = tablePlaces s1_rl) →
    (s3 = { withAdvertisedValues s1_rl nd_vars with
        nd := { (withAdvertisedValues s1_rl nd_vars).nd with router_told := s3.nd.router_told }
        owed_up := s3.owed_up
        owed_up_len := s3.owed_up_len }) →
    let q1_rl : _root_.Link.Calls.State :=
      if fullOmit then q1 else
        { q1 with nd := lifetimeTold c.maxOwedUp q1.nd env.source lifetime s1.now.val (selectedRouter s1_rl.nd) }
    (q1.nd.routers = q.nd.routers ∧ q1.nd.dest = q.nd.dest ∧ q1.nd.vars = q.nd.vars ∧
        q1.nd.ras = q.nd.ras ∧ q1.nd.retransChangedAt = q.nd.retransChangedAt ∧ q1.nd.routerTold = q.nd.routerTold ∧
        q1.nd.routerPlaces = q.nd.routerPlaces ∧ q1.nd.routerNext = q.nd.routerNext) →
    let dl_ra := _root_.Link.Nd.Host.routerUpdate s.now.val lifetime.val (q.nd.routers (ip6Of env.source))
    let routers_ra : _root_.Link.Nd.Ip6 → Option Nat :=
      if fullOmit then q.nd.routers else fun x => if x = ip6Of env.source then dl_ra else q.nd.routers x
    let places_ra : List (Option _root_.Link.Nd.Ip6) :=
      if fullOmit then q.nd.routerPlaces
      else if dl_ra.isNone then _root_.Link.Calls.unlistRouter q.nd.routerPlaces (ip6Of env.source)
      else if (q.nd.routers (ip6Of env.source)).isNone then
        _root_.Link.Calls.listRouter q.nd.routerPlaces (ip6Of env.source)
      else q.nd.routerPlaces
    let dest_ra : _root_.Link.Nd.Host.DestinationCache :=
      if fullOmit then q.nd.dest
      else if (q.nd.routers (ip6Of env.source)).isSome && dl_ra = none then
        q.nd.dest.dropRouter (ip6Of env.source)
      else q.nd.dest
    let ras_ra : List Nat := if lifetime.val = 0 then q.nd.ras else q.nd.ras ++ [s.now.val]
    let rca_ra : Nat :=
      if vars'.retransTimer ≠ q.nd.vars.retransTimer then
        s.now.val
      else q.nd.retransChangedAt
    let routerTold := routerOf s3.nd.router_told
    let owedUp_ra : List _root_.Link.Calls.Up :=
      (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val s3.owed_up.val.length).map readOwedUp
    ∀ (o_rl : List Link.Calls.Up),
    ∀ (r_rl : Option Ip6),
    (q1_rl =
          { q1 with nd := { q1.nd with routers := routers_ra, routerPlaces := places_ra, dest := dest_ra, owedUp := o_rl, routerTold := r_rl } }) →
    ∀ (m1_ra : Bool),
    (q1_rl.nd.missedDeadline = true → m1_ra = true) →
    let q_final : _root_.Link.Calls.State :=
      { q1_rl with nd := { q1_rl.nd with
        vars := vars', ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m1_ra } }
    let s4 : lm.State := LinkEffect.raSolicited lifetime s.now s3
    (RouterRefreshFields s4 s1_rl s3 s4 base_new reach_new retrans_new hop_new mtu_new seed_new) →
    (s4.nd.own = s1_rl.nd.own) →
    (s4.nd.cache = s1_rl.nd.cache) →
    (s4.ipv4_broadcasts = s1_rl.ipv4_broadcasts) →
    (s4.broadcasts_len = s1_rl.broadcasts_len) →
    ((s4.nd.solicit_at = s1_rl.nd.solicit_at ∧ (lifetime ≠ 0#u16 → s1_rl.nd.solicitations = 0#u8)) ∨
      (s4.nd.solicit_at = core.num.U64.MAX ∧ s1_rl.nd.solicitations ≠ 0#u8)) →
    (s4.nd.last_rs = if lifetime ≠ 0#u16 ∧ s1_rl.nd.solicitations = 0#u8 then .At s.now
      else s1_rl.nd.last_rs) →
    ∀ (sf : lm.State),
            sf = { s4 with nd := { s4.nd with own := sf.nd.own, cache := sf.nd.cache }, due := sf.due } →
            (sf.nd.cache.val.length = s4.nd.cache.val.length) →
            (∀ j < 4, ∀ o, s4.nd.own.val[j]? = some o →
              ∃ o', sf.nd.own.val[j]? = some o' ∧
                o' = { o with deadline := o'.deadline } ∧
                (j < s4.nd.own_len.val ∧ o.state = .Tentative →
                  o'.deadline.val = dadDeadlineVal o retrans_new) ∧
                (¬ (j < s4.nd.own_len.val ∧ o.state = .Tentative) → o' = o)) →
            (∀ j < s4.nd.cache.val.length, ∀ n, s4.nd.cache.val[j]? = some n →
              ∃ n', sf.nd.cache.val[j]? = some n' ∧
                n' = { n with deadline := n'.deadline } ∧
                (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline sf.nd n') ∧
                (n.address = 0#u128 ∨ n.failed = true → n' = n)) →
            dueBound sf →
            NdCooldownInv sf.nd.cache.val sf.now.val q_final.nd →
            failures4 owedUp_ra = failures4 q1_rl.nd.owedUp →
            StateInv c sf q_final := by
  intro hop_new base_new reach_new seed_new hreach_pos hbase_le hreach_rok hseed_ok retrans_most retrans_new hretrans_bounds' mtu_new hmtu_bounds' vars' nd_vars s1_rl fullOmit hs1_rl_eq inv1_rl s3 hs3_up_le hs3_places hs3_eq q1_rl hq1_rd dl_ra routers_ra places_ra dest_ra ras_ra rca_ra routerTold owedUp_ra o_rl r_rl hq1_rl_eq m1_ra hm_rl_mono q_final s4 hs4_f hs4_own hs4_cache hbc4 hbcl4 hs4_sol hs4_last sf hsf_eq size hown_ref hcache_ref hdue_sf hcool told
  have hsf_f : RouterRefreshFields sf s1_rl s3 s4 base_new reach_new retrans_new hop_new mtu_new seed_new := by
    rw [hsf_eq]
    exact {
      keeps := by frame_same using hs4_f.keeps
      owed_up := hs4_f.owed_up
      owed_up_len := hs4_f.owed_up_len
      router_told := hs4_f.router_told
      nd_base_reachable_ms := hs4_f.nd_base_reachable_ms
      nd_reachable_ms := hs4_f.nd_reachable_ms
      nd_retrans_ms := hs4_f.nd_retrans_ms
      nd_cur_hop_limit := hs4_f.nd_cur_hop_limit
      nd_link_mtu := hs4_f.nd_link_mtu
      nd_solicit_at := rfl
      nd_last_rs := rfl
      nd_random := hs4_f.nd_random }
  have hras_le : ∀ a ∈ q_final.nd.ras, a ≤ s.now.val := by
    intro a ha
    simp only [q_final, ras_ra] at ha
    split at ha
    · exact inv.rs_len.2.2 a ha
    · rcases List.mem_append.mp ha with h1 | h2
      · exact inv.rs_len.2.2 a h1
      · simp only [List.mem_singleton] at h2; omega
  have hras_unlisted : lifetime = 0#u16 → q_final.nd.ras = q1_rl.nd.ras := by
    intro hl
    have h1 : q1_rl.nd.ras = q1.nd.ras := by rw [hq1_rl_eq]
    rw [h1, hq1_rd.2.2.2.1]
    simp only [q_final, ras_ra, hl, show (0#u16).val = 0 from rfl, ↓reduceIte]
  have hown_get : ∀ j < 4, ∀ o', sf.nd.own.val[j]? = some o' →
      ∃ o, s1_rl.nd.own.val[j]? = some o ∧ o' = { o with deadline := o'.deadline } ∧
        (j < s1_rl.nd.own_len.val ∧ o.state = .Tentative →
          o'.deadline.val = dadDeadlineVal o retrans_new) ∧
        (¬ (j < s1_rl.nd.own_len.val ∧ o.state = .Tentative) → o' = o) := by
    intro j hj o' ho'
    have hlen4 : s4.nd.own.val.length = 4 := s4.nd.own.property
    let o := s4.nd.own.val[j]'(by omega)
    have ho : s4.nd.own.val[j]? = some o := List.getElem?_eq_getElem (by omega)
    obtain ⟨o'', ho'', heq1, h1, h2⟩ := hown_ref j hj o ho
    rw [ho'] at ho''; cases ho''
    rw [hs4_own] at ho
    rw [hs4_f.keeps.nd_own_len] at h1 h2
    exact ⟨o, ho, heq1, h1, h2⟩
  have hcache_get : ∀ j < sf.nd.cache.val.length, ∀ n', sf.nd.cache.val[j]? = some n' →
      ∃ n, s1_rl.nd.cache.val[j]? = some n ∧ n' = { n with deadline := n'.deadline } ∧
        (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline sf.nd n') ∧
        (n.address = 0#u128 ∨ n.failed = true → n' = n) := by
    intro j hj n' hn'
    rw [size] at hj
    let n := s4.nd.cache.val[j]
    have hn : s4.nd.cache.val[j]? = some n := List.getElem?_eq_getElem hj
    obtain ⟨n'', hn'', heq1, h1, h2⟩ := hcache_ref j hj n hn
    rw [hn'] at hn''; cases hn''
    rw [hs4_cache] at hn
    exact ⟨n, hn, heq1, h1, h2⟩
  have sizes : sf.nd.cache.val.length = s1_rl.nd.cache.val.length := size.trans (by rw [hs4_cache])
  have hown_len_eq : sf.nd.own_len = s1_rl.nd.own_len := hsf_f.keeps.nd_own_len
  have hown_addr_map : (sf.nd.own.val.take sf.nd.own_len.val).map nd.Own.address =
      (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).map nd.Own.address := by
    apply List.ext_getElem
    · simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_take]
      have hi4 : i < 4 := by
        have := inv1_rl.own_len_le
        simp only [List.length_map, List.length_take, sf.nd.own.property, hown_len_eq] at h1; omega
      have ho' := List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
      obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'
      have ho_g := List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)
      rw [ho] at ho_g; cases ho_g
      rw [heq]
  have hown_fm : (sf.nd.own.val.take sf.nd.own_len.val).filterMap ((fun o =>
        match o.state with
        | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
        | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
        | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
      (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).filterMap ((fun o =>
        match o.state with
        | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
        | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
        | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) := by
    have hlen_t : (sf.nd.own.val.take sf.nd.own_len.val).length =
        (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by
      simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
    have hgen : ∀ (l1 l2 : List nd.Own), l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
          (l1[i]'h1).address = (l2[i]'h2).address ∧
          (l1[i]'h1).anycast = (l2[i]'h2).anycast ∧
          (l1[i]'h1).state = (l2[i]'h2).state ∧
          (l1[i]'h1).dad = (l2[i]'h2).dad) →
        l1.filterMap ((fun o =>
          match o.state with
          | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
          | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
          | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
        l2.filterMap ((fun o =>
          match o.state with
          | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
          | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
          | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) := by
      intro l1
      induction l1 with
      | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
      | cons a1 t1 ih =>
        intro l2 hl hall
        cases l2 with
        | nil => simp at hl
        | cons a2 t2 =>
          have h0 := hall 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0
          have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
            have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
            simpa only [List.getElem_cons_succ] using h)
          simp only [List.filterMap_cons, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, htl]
    apply hgen _ _ hlen_t
    intro i h1 h2
    have hi4 : i < 4 := by
      have := inv1_rl.own_len_le
      simp only [List.length_take, sf.nd.own.property, hown_len_eq] at h1; omega
    have ho' := List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
    obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'
    have ho_g := List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)
    rw [ho] at ho_g; cases ho_g
    simp only [List.getElem_take]; rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hcache_equiv : ∀ (f1 : nd.Neighbour6 → Bool), (∀ n d, f1 { n with deadline := d } = f1 n) →
      sf.nd.cache.val.countP f1 = s1_rl.nd.cache.val.countP f1 := by
    intro f1 hinv_d
    have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length), f1 (l1[i]'h1) = f1 (l2[i]'h2)) →
        l1.countP f1 = l2.countP f1 := by
      intro l1
      induction l1 with
      | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
      | cons a1 t1 ih =>
        intro l2 hl hall
        cases l2 with
        | nil => simp at hl
        | cons a2 t2 =>
          have h0 := hall 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0
          have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
            have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
            simpa only [List.getElem_cons_succ] using h)
          simp only [List.countP_cons, h0, htl]
    apply hgen _ _ sizes
    intro i h1 h2
    have hn' := List.getElem?_eq_getElem h1
    obtain ⟨n, hn, heq, -, -⟩ := hcache_get i h1 _ hn'
    have hn_g := List.getElem?_eq_getElem h2
    rw [hn] at hn_g; cases hn_g
    rw [heq, hinv_d]
  have hcache_find : ∀ a : _root_.Link.Nd.Ip6,
      (sf.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) =
      (s1_rl.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
    intro a
    have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
          (l1[i]'h1).address = (l2[i]'h2).address ∧ (l1[i]'h1).entry = (l2[i]'h2).entry ∧
            (l1[i]'h1).failed = (l2[i]'h2).failed) →
        (l1.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) =
        (l2.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
      intro l1
      induction l1 with
      | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
      | cons a1 t1 ih =>
        intro l2 hl hall
        cases l2 with
        | nil => simp at hl
        | cons a2 t2 =>
          have h0 := hall 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0
          simp only [List.find?_cons, h0.1]
          split
          · simp only [Option.bind_some, h0.2.1, h0.2.2]
          · exact ih t2 (by simpa using hl) (fun i h1 h2 => by
              have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
              simpa only [List.getElem_cons_succ] using h)
    apply hgen _ _ sizes
    intro i h1 h2
    have hn' := List.getElem?_eq_getElem h1
    obtain ⟨n, hn, heq, -, -⟩ := hcache_get i h1 _ hn'
    have hn_g := List.getElem?_eq_getElem h2
    rw [hn] at hn_g; cases hn_g
    rw [heq]; exact ⟨rfl, rfl, rfl⟩
  have hcache_owedNs :
      (sf.nd.cache.val.filterMap fun n =>
        if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) =
      (s1_rl.nd.cache.val.filterMap fun n =>
        if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
    have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
          (l1[i]'h1).address = (l2[i]'h2).address ∧ (l1[i]'h1).want_ns = (l2[i]'h2).want_ns) →
        (l1.filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) =
        (l2.filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
      intro l1
      induction l1 with
      | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
      | cons a1 t1 ih =>
        intro l2 hl hall
        cases l2 with
        | nil => simp at hl
        | cons a2 t2 =>
          have h0 := hall 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0
          have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
            have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
            simpa only [List.getElem_cons_succ] using h)
          simp only [List.filterMap_cons, h0.1, h0.2, htl]
    apply hgen _ _ sizes
    intro i h1 h2
    have hn' := List.getElem?_eq_getElem h1
    obtain ⟨n, hn, heq, -, -⟩ := hcache_get i h1 _ hn'
    have hn_g := List.getElem?_eq_getElem h2
    rw [hn] at hn_g; cases hn_g
    rw [heq]; exact ⟨rfl, rfl⟩
  have ups : sf.owed_up.val.length = s1_rl.owed_up.val.length := by
    rw [hsf_f.owed_up]; exact (tablePlaces_eq.mp hs3_places).2.2
  have hnow_eq : sf.now = s.now := hsf_f.keeps.now.trans (by rw [hs1_rl_eq]; exact hs1_now)
  refine
    (LinkStateFrame.inv_frame inv1_rl [.medium, .ipv4Broadcasts, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .due, .ndOwn, .ndOwnLen, .ndCache, .ndRouters, .ndBaseReachableMs, .ndReachableMs, .ndRetransMs, .ndCurHopLimit, .ndLinkMtu, .ndSolicitations, .ndSolicitAt, .ndRandom, .ndGeneration, .ndDests, .ndEnabled, .ndEnabledAt, .ndRsDelay, .ndLastRs, .ndNsUnheld, .ndDestNext, .ndRouterTold] [.ndCache, .ndOwn, .ndRouters, .ndVars, .ndRas, .ndEnabled, .ndOwedUp, .ndRetransChangedAt, .ndMissedDeadline, .ndRouterTold]
      (by frame_same using hsf_f.keeps)
      (by frame_same [hq1_rl_eq, hq1_rd.2.2.2.1])
      (by
        state_frame_rest
        case random =>
          rw [hsf_f.nd_random]; exact hseed_ok
        case medium =>
          exact hsf_f.keeps.medium.trans inv1_rl.medium
        case stationBroadcasts =>
          rw [hsf_eq]; show ArpBroadcastsAgree s4 c.station; unfold ArpBroadcastsAgree readArpBroadcasts; rw [hbc4, hbcl4]
          exact inv1_rl.station_broadcasts
        case owedStartLt =>
          rw [hsf_f.keeps.owed_start]; exact inv1_rl.owed_start_lt
        case owedLenLe =>
          rw [hsf_f.keeps.owed_len]; exact inv1_rl.owed_len_le
        case deferredNowFresh =>
          exact deferredNowFresh_of_sublist inv1_rl.deferred_now_fresh hsf_f.keeps.now
            hsf_f.keeps.last_deferral hsf_f.keeps.prior_deferral
            (fun o ho => by rwa [hsf_f.keeps.owed, hsf_f.keeps.owed_start, hsf_f.keeps.owed_len] at ho)
        case owedArpRel =>
          rw [hsf_f.keeps.address, hsf_f.keeps.owed, hsf_f.keeps.owed_start, hsf_f.keeps.owed_len]
          exact inv1_rl.owed_arp_rel
        case owedNdRel =>
          obtain ⟨dr, lv, hperm, hdrop, hlive_nd⟩ := inv1_rl.owed_nd_rel
          refine ⟨dr, lv, hperm, ?_, ?_⟩
          · intro x hx
            rw [hsf_f.keeps.now]
            exact (hdrop x hx).imp_right (.imp_left hm_rl_mono)
          · rw [hsf_f.keeps.address, hsf_f.keeps.owed, hsf_f.keeps.owed_start, hsf_f.keeps.owed_len]
            exact hlive_nd.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h
        case noticePlaces =>
          exact inv1_rl.notice_places.same (tablePlaces_eq.mpr ⟨by rw [hsf_f.keeps.neighbours],
            size.trans (by rw [hs4_cache]), ups⟩) hsf_f.keeps.upward_notices
        case owedUpStartLt =>
          rw [hsf_f.keeps.owed_up_start, ups]; exact inv1_rl.owed_up_start_lt
        case nbTold =>
          rw [hsf_f.keeps.neighbours]
          exact inv1_rl.nb_told.of_failures4 told
        case owedUpLenLe =>
          rw [hsf_f.owed_up_len, hsf_f.owed_up]; exact hs3_up_le
        case routerTold =>
          exact (congrArg routerOf hsf_f.router_told).symm
        case owedUpEq =>
          have hst_eq : sf.owed_up_start = s3.owed_up_start := by
            rw [hsf_f.keeps.owed_up_start, hs3_eq]
            rfl
          rw [hsf_f.owed_up, hsf_f.owed_up_len, hst_eq]
        case ownLenLe =>
          rw [hown_len_eq]; exact inv1_rl.own_len_le
        case ownNonzero =>
          intro i hi o' ho'
          rw [hown_len_eq] at hi
          have hi4 : i < 4 := by have := inv1_rl.own_len_le; omega
          obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
          rw [heq]; exact inv1_rl.own_nonzero i hi o ho
        case ownNodup =>
          rw [hown_addr_map]; exact inv1_rl.own_nodup
        case ownEq =>
          exact inv1_rl.own_eq.trans hown_fm.symm
        case dupsMem =>
          intro a
          rw [inv1_rl.dups_mem a]
          have hlen_t : (sf.nd.own.val.take sf.nd.own_len.val).length =
              (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by
            simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
          constructor
          · rintro ⟨o, hom, hst, ha⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hom
            have hi4 : i < 4 := by
              have := inv1_rl.own_len_le
              simp only [List.length_take, s1_rl.nd.own.property] at hi; omega
            have ho_g : s1_rl.nd.own.val[i]? = some ((s1_rl.nd.own.val.take s1_rl.nd.own_len.val)[i]'hi) := by
              rw [List.getElem_take, List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)]
            have hi' : i < (sf.nd.own.val.take sf.nd.own_len.val).length := by omega
            let o' := (sf.nd.own.val.take sf.nd.own_len.val)[i]'hi'
            have ho'_g : sf.nd.own.val[i]? = some o' := by
              simp only [o', List.getElem_take]
              exact List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
            obtain ⟨o0, ho0, heq, -, -⟩ := hown_get i hi4 o' ho'_g
            rw [ho_g] at ho0; cases ho0
            exact ⟨o', List.getElem_mem hi', by rw [heq]; exact hst, by rw [heq]; exact ha⟩
          · rintro ⟨o', hom', hst', ha'⟩
            obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hom'
            have hi4 : i < 4 := by
              have := inv1_rl.own_len_le
              simp only [List.length_take, sf.nd.own.property, hown_len_eq] at hi'; omega
            have ho'_g : sf.nd.own.val[i]? = some ((sf.nd.own.val.take sf.nd.own_len.val)[i]'hi') := by
              rw [List.getElem_take, List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)]
            obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'_g
            have hi : i < (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by omega
            have ho_m : o ∈ s1_rl.nd.own.val.take s1_rl.nd.own_len.val := by
              have hteq : (s1_rl.nd.own.val.take s1_rl.nd.own_len.val)[i]'hi = o := by
                rw [List.getElem_take]
                exact Option.some.inj (by rw [← ho, List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)])
              rw [← hteq]; exact List.getElem_mem hi
            exact ⟨o, ho_m, by rw [heq] at hst'; exact hst', by rw [heq] at ha'; exact ha'⟩
        case ownDadInv =>
          exact (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
              hsf_f.keeps.now hsf_f.nd_retrans_ms rfl rfl rfl
              hown_get).1
        case ownRefusedInv =>
          exact (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
              hsf_f.keeps.now hsf_f.nd_retrans_ms rfl rfl rfl
              hown_get).2
        case ownNonceInv =>
          intro i hi o' ho' htent'
          rw [hown_len_eq] at hi
          have hi4 : i < 4 := by have := inv1_rl.own_len_le; omega
          obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
          rw [heq] at htent' ⊢
          exact inv1_rl.own_nonce_inv i hi o ho htent'
        case cacheNodup =>
          intro i j hi hj hij n1' n2' hn1' hn2' h1nz h2nz
          obtain ⟨n1, hn1, heq1, -, -⟩ := hcache_get i hi n1' hn1'
          obtain ⟨n2, hn2, heq2, -, -⟩ := hcache_get j hj n2' hn2'
          rw [heq1] at h1nz ⊢; rw [heq2] at h2nz ⊢
          exact inv1_rl.cache_nodup i j (sizes ▸ hi) (sizes ▸ hj) hij n1 n2 hn1 hn2 h1nz h2nz
        case cacheNonmcast =>
          intro n' hn' hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
          obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj _ (List.getElem?_eq_getElem hj)
          rw [heq] at hnz ⊢
          exact inv1_rl.cache_nonmcast n (List.mem_of_getElem? hn) hnz
        case cacheEq =>
          intro a; rw [hcache_find a]; exact inv1_rl.cache_eq a
        case cacheFields =>
          intro n' hn' hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
          obtain ⟨n, hn, heq, hdl, -⟩ := hcache_get j hj _ (List.getElem?_eq_getElem hj)
          have hnz0 : n.address ≠ 0#u128 := by rw [heq] at hnz; exact hnz
          have hcf := inv1_rl.cache_fields n (List.mem_of_getElem? hn) hnz0
          rw [hsf_f.keeps.now]
          refine { since_eq := ?_, since_owed := ?_, since_le := ?_, sent_eq := ?_, sent_le := ?_, unicast_resolved := ?_,
                   multicast_incomplete := ?_, want_ns_sent := ?_, not_loopback := ?_, spaced_le := ?_,
                   deadline_eq := fun hnf => hdl ⟨hnz0, by rw [heq] at hnf; exact hnf⟩ } <;> rw [heq]
          exacts [hcf.since_eq, hcf.since_owed, hcf.since_le, hcf.sent_eq, hcf.sent_le, hcf.unicast_resolved,
            hcf.multicast_incomplete, hcf.want_ns_sent, hcf.not_loopback, hcf.spaced_le]
        case cacheFailed =>
          intro n' hn' hnz hfl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
          obtain ⟨n, hn, heq, -, hsame⟩ := hcache_get j hj _ (List.getElem?_eq_getElem hj)
          have hfl0 : n.failed = true := by rw [heq] at hfl; exact hfl
          rw [hsame (Or.inr hfl0)] at hnz ⊢
          exact inv1_rl.cache_failed n (List.mem_of_getElem? hn) hnz hfl0
        case ndCooldown =>
          exact hcool
        case owedNsPerm =>
          rw [hcache_owedNs]; exact inv1_rl.owedNs_perm
        case nsTimesBound =>
          intro a t ht
          rcases inv1_rl.nsTimes_bound a t ht with ⟨n, hn, hnz, ha, l, hl, hle⟩ | h2
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            have hlt' : j < sf.nd.cache.val.length := hj.trans_eq sizes.symm
            obtain ⟨n0, hn0, heq, -, -⟩ := hcache_get j hlt' _ (List.getElem?_eq_getElem hlt')
            have hge := List.getElem?_eq_getElem hj
            rw [hn0] at hge; cases hge
            exact Or.inl ⟨sf.nd.cache.val[j]'hlt', List.getElem_mem hlt',
              by rw [heq]; exact hnz, by rw [heq]; exact ha, l, by rw [heq]; exact hl, hle⟩
          · rw [hsf_f.keeps.nd_ns_unheld]
            refine Or.inr ⟨fun n' hn' hnz' => ?_, h2.2⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
            obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj _ (List.getElem?_eq_getElem hj)
            rw [heq] at hnz' ⊢
            exact h2.1 n (List.mem_of_getElem? hn) hnz'
        case nsSourced =>
          rw [hsf_f.keeps.nd_ns_unheld]
          refine { inv1_rl.ns_sourced with rows := fun n' hn' hnz' l hl => ?_ }
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
          obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj _ (List.getElem?_eq_getElem hj)
          rw [heq] at hnz' hl ⊢
          exact inv1_rl.ns_sourced.rows n (List.mem_of_getElem? hn) hnz' l hl
        case nsUnheldLe =>
          rw [hsf_f.keeps.now,
            hsf_f.keeps.nd_ns_unheld]
          exact inv1_rl.ns_unheld_le
        case cacheSpacedLeSince =>
          intro n' hn' hnz l hl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
          obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj _ (List.getElem?_eq_getElem hj)
          rw [heq] at hnz hl ⊢
          exact inv1_rl.cache_spaced_le_since n (List.mem_of_getElem? hn) hnz l hl
        case cacheUnsendable =>
          intro n' hn' hnz hnl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
          obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj _ (List.getElem?_eq_getElem hj)
          have hcu := inv1_rl.cache_unsendable n (List.mem_of_getElem? hn)
            (by rw [heq] at hnz; exact hnz) (by rw [heq] at hnl; exact hnl)
          have hent : q_final.nd.entered =
              (if fullOmit = true then q1 else
                { q1 with nd := lifetimeTold c.maxOwedUp q1.nd env.source lifetime s1.now.val (selectedRouter s1_rl.nd) }).nd.entered := by
            cases fullOmit <;> rfl
          have hnst : q_final.nd.nsTimes =
              (if fullOmit = true then q1 else
                { q1 with nd := lifetimeTold c.maxOwedUp q1.nd env.source lifetime s1.now.val (selectedRouter s1_rl.nd) }).nd.nsTimes := by
            cases fullOmit <;> rfl
          rw [heq, hent, hnst]
          exact ⟨hcu.sent_pos_spaced, hcu.unsent_entered, hcu.idle_since_eq⟩
        case retransChangedAtLe =>
          rw [hnow_eq]
          simp only [q_final, rca_ra]
          split
          · exact le_refl _
          · exact inv.retransChangedAt_le
        case routersNodup =>
          rw [hsf_f.keeps.nd_routers]; exact inv1_rl.routers_nodup
        case routersEq =>
          rw [hsf_f.keeps.nd_routers]; exact inv1_rl.routers_eq
        case routerPlaces =>
          rw [hsf_f.keeps.nd_routers]; exact inv1_rl.router_places
        case routersFields =>
          rw [hsf_f.keeps.nd_routers, hsf_f.keeps.now]
          exact inv1_rl.routers_fields
        case destsNodup =>
          rw [hsf_f.keeps.nd_dests]; exact inv1_rl.dests_nodup
        case destsNonmcast =>
          rw [hsf_f.keeps.nd_dests]; exact inv1_rl.dests_nonmcast
        case destNextLt =>
          rw [hsf_f.keeps.nd_dest_next]; exact inv1_rl.dest_next_lt
        case destsEq =>
          rw [hsf_f.keeps.nd_dests]; exact inv1_rl.dests_eq
        case varsEq =>
          simp only [q_final, vars']
          rw [hsf_f.nd_base_reachable_ms,
            hsf_f.nd_reachable_ms,
            hsf_f.nd_retrans_ms,
            hsf_f.nd_cur_hop_limit,
            hsf_f.nd_link_mtu]
        case mtuBounds =>
          rw [hsf_f.nd_link_mtu, hsf_f.keeps.device_mtu, hs1_rl_eq, hs1_eq]; exact hmtu_bounds'
        case retransBounds =>
          rw [hsf_f.nd_retrans_ms]; exact hretrans_bounds'
        case reachableBounds =>
          rw [hsf_f.nd_base_reachable_ms,
            hsf_f.nd_reachable_ms]
          exact ⟨hreach_pos, hbase_le, hreach_rok⟩
        case enabledEq =>
          rw [hsf_f.keeps.nd_enabled,
            hsf_f.keeps.nd_enabled_at]
          exact inv1_rl.enabled_eq
        case enabledInv =>
          rw [hsf_f.keeps.now,
            hsf_f.keeps.nd_solicitations,
            hsf_f.keeps.nd_enabled,
            hsf_f.keeps.nd_enabled_at,
            hsf_f.keeps.nd_rs_delay]
          exact inv1_rl.enabled_inv
        case rsLen =>
          rw [hsf_f.keeps.nd_solicitations, hnow_eq]
          exact ⟨inv1_rl.rs_len.1, inv1_rl.rs_len.2.1, hras_le⟩
        case rsLast =>
          rw [hsf_f.keeps.now, hsf_f.keeps.nd_solicitations, hsf_f.nd_last_rs, hs4_last,
            hsf_f.keeps.nd_enabled_at, hsf_f.keeps.nd_rs_delay]
          refine ⟨fun h0 a ha late => ?_, fun hne => ?_⟩
          · by_cases hl : lifetime = 0#u16
            · rw [ite_eq_right (fun h => h.1 hl)]
              exact inv1_rl.rs_last.1 h0 a (hras_unlisted hl ▸ ha) late
            · rw [ite_eq_left ⟨hl, h0⟩]
              have same : s1_rl.now = s.now := hsf_f.keeps.now.symm.trans hnow_eq
              exact ⟨s.now, rfl, hras_le a ha, by rw [same]⟩
          · rw [ite_eq_right (fun h => hne h.2)]
            exact inv1_rl.rs_last.2 hne
        case rsSolicitAt =>
          intro hne
          rw [hsf_f.nd_solicit_at] at hne
          rcases hs4_sol with ⟨same, first⟩ | ⟨ended, -⟩
          · rw [same] at hne
            obtain ⟨on, times, after⟩ := inv1_rl.rs_solicit_at hne
            rw [hsf_f.keeps.nd_enabled, hsf_f.keeps.nd_enabled_at]
            by_cases hl : lifetime = 0#u16
            · rw [hras_unlisted hl]; exact ⟨on, times, after⟩
            · have none_sent : q_final.nd.rs = [] := List.eq_nil_of_length_eq_zero
                (inv1_rl.rs_len.1.trans (by rw [first hl]; rfl))
              rw [none_sent]
              exact ⟨on, ⟨by simp, by simp, .nil, by simp⟩, by simp⟩
          · exact absurd ended hne
        case rsAsked =>
          intro hen h0
          rw [hsf_f.keeps.nd_enabled] at hen
          rw [hsf_f.keeps.nd_solicitations] at h0
          rw [hsf_f.nd_solicit_at]
          rcases hs4_sol with ⟨same, -⟩ | ⟨-, some_sent⟩
          · rw [same]; exact inv1_rl.rs_asked hen h0
          · exact absurd h0 some_sent
        case dueBoundFld =>
          exact hdue_sf))

end LinkLayerNdRecv
