import RouterProofs.Top.GluePlacesBase

/-! # Router `Places` IPv6 ND query, victim, unheld, and ring-sweep totality

Proves totality of `nd::Nd::{set_dest,is_router,victim}`,
`Link::{owes_failure,has_resolution_credit}`,
`discovery::Link::{claim_of,remove_router,pass_router,forget6,give_up_place,drop_owed_na_to}`,
and `unheld::Unheld::note` on router `Places`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink PNd)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem places_dest_place_loop_ok (dst : U128) (dests : Slice nd.Dest6) :
    ∀ (k : Nat) (at_ : Usize), dests.length - at_.val = k → at_.val ≤ dests.length →
      ∃ idx, nd.dest_place_in_loop dests dst at_ = ok idx ∧ idx.val ≤ dests.length := by
  intro k; induction k with
  | zero =>
    intro at_ hk hle
    exact ⟨Slice.len dests, by rw [nd.dest_place_in_loop.eq_1, ite_eq_right (by scalar_tac)],
      by simp⟩
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < Slice.len dests := by scalar_tac
    obtain ⟨d, hd, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec dests at_ (by omega))
    by_cases heq : d.destination = dst
    · exact ⟨at_, by rw [nd.dest_place_in_loop.eq_1, ite_eq_left hlt, hd, Std.bind_ok, ite_eq_left heq], hle⟩
    · obtain ⟨nxt, hnxt, _⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨idx, hidx, hidxle⟩ := ih nxt (by scalar_tac) (by scalar_tac)
      exact ⟨idx, by rw [nd.dest_place_in_loop.eq_1, ite_eq_left hlt, hd, Std.bind_ok,
        ite_eq_right heq, hnxt, Std.bind_ok]; exact hidx, hidxle⟩

theorem places_set_dest_ok (n : PNd) (dst hop : U128) (hnext : n.dest_next.val < 8) :
    ∃ n', nd.Nd.set_dest Effect.Places.placesMem n dst hop = ok n' := by
  have h8 : n.dests.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, n.dests.property]
  have hcap : Slice.len n.dests.to_slice = 8#usize :=
    UScalar.eq_of_val_eq (by simp)
  have hdp : ∀ a, ∃ idx, nd.Nd.dest_place Effect.Places.placesMem n a = ok idx ∧ idx.val ≤ 8 := by
    intro a; unfold nd.Nd.dest_place
    change ∃ idx, (do
      let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref n.dests
      nd.dest_place_in_loop sl a 0#usize) = ok idx ∧ idx.val ≤ 8
    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    obtain ⟨idx, hidx, hle⟩ := places_dest_place_loop_ok a n.dests.to_slice 8 0#usize (by scalar_tac) (by scalar_tac)
    exact ⟨idx, hidx, by omega⟩
  unfold nd.Nd.set_dest
  change ∃ n', (do
    let s ← Array.Insts.CoreConvertAsRefSlice.as_ref n.dests
    let capacity := Slice.len s
    if dst = 0#u128 then ok n
    else if capacity = 0#usize then ok n
    else do
      let at_ ← nd.Nd.dest_place Effect.Places.placesMem n dst
      let at1 ← if at_ = capacity then nd.Nd.dest_place Effect.Places.placesMem n 0#u128 else ok at_
      let (i, at2) ← if at1 = capacity then do
          let i1 ← n.dest_next + 1#usize; let i2 ← i1 % capacity; ok (i2, n.dest_next)
        else ok (n.dest_next, at1)
      let (s1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut n.dests
      let s2 ← Slice.update s1 at2 ({ destination := dst, hop } : nd.Dest6)
      ok { n with dests := back s2, dest_next := i }) = ok n'
  simp only [LinkLayerState.array_as_ref_eq, hcap, Std.bind_ok]
  by_cases h0 : dst = 0#u128
  · exact ⟨n, by simp [h0]⟩
  · simp only [h0, ↓reduceIte, show (8#usize = 0#usize) = false by decide, Bool.false_eq_true]
    obtain ⟨at_, hat, hatle⟩ := hdp dst
    obtain ⟨at0, hat0, hat0le⟩ := hdp 0#u128
    simp only [hat, Std.bind_ok]
    obtain ⟨at1, hat1, hat1le⟩ : ∃ at1,
        (if at_ = 8#usize then nd.Nd.dest_place Effect.Places.placesMem n 0#u128 else ok at_) = ok at1 ∧
        at1.val ≤ 8 := by
      by_cases he : at_ = 8#usize
      · exact ⟨at0, by simp [he, hat0], hat0le⟩
      · exact ⟨at_, by simp [he], hatle⟩
    simp only [hat1, Std.bind_ok]
    obtain ⟨i, at2, hpair, hat2lt⟩ : ∃ i at2,
        (if at1 = 8#usize then do
          let i1 ← n.dest_next + 1#usize; let i2 ← i1 % 8#usize; ok (i2, n.dest_next)
         else ok (n.dest_next, at1)) = ok (i, at2) ∧ at2.val < 8 := by
      by_cases he : at1 = 8#usize
      · obtain ⟨i1, hi1, _⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := n.dest_next) (y := 1#usize) (by scalar_tac))
        obtain ⟨i2, hi2, _⟩ := LinkStationSend.ok_of_spec
          (Usize.rem_spec (x := i1) (y := 8#usize) (by decide))
        exact ⟨i2, n.dest_next, by simp [he, hi1, hi2, Std.bind_ok], hnext⟩
      · have hlt : at1.val < 8 := by
          have hne : at1.val ≠ 8 := fun h => he (UScalar.eq_of_val_eq h); omega
        exact ⟨n.dest_next, at1, by simp [he], hlt⟩
    obtain ⟨s2, hs2, _⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec n.dests.to_slice at2 ({ destination := dst, hop } : nd.Dest6) (by omega))
    exact ⟨{ n with dests := LinkLayerState.arrayMutBack n.dests s2, dest_next := i },
      by simp only [hpair, LinkLayerState.array_as_mut_eq, hs2, Std.bind_ok, Std.uncurry_apply_pair]⟩

private theorem places_owes_failure_loop_ok (start len : Usize)
    (hop : fictionet_core.addresses.Address) (owed : Slice OwedUp)
    (h32 : owed.length = 32) (hs : start.val < 32) (hlen : len.val ≤ 32) :
    ∀ (m : Nat) (k : Usize), len.val - k.val = m → k.val ≤ len.val →
      ∃ b, Link.owes_failure_loop start len hop owed k = ok b := by
  intro m; induction m with
  | zero =>
    intro k hm hk
    exact ⟨false, by rw [Link.owes_failure_loop.eq_1, ite_eq_right (by scalar_tac)]⟩
  | succ m ih =>
    intro k hm hk
    have hlt : k < len := by scalar_tac
    have h32u : Slice.len owed = 32#usize := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using h32)
    obtain ⟨pl, hpl, hplv⟩ := LinkLayerArp.ring_at_spec start k 32#usize hs (by scalar_tac) (by decide)
    have hplt : pl.val < owed.length := by rw [h32, hplv]; exact Nat.mod_lt _ (by decide)
    obtain ⟨ou, hou, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owed pl hplt)
    obtain ⟨k1, hk1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hcont : ∀ (same : Bool),
        ∃ b, (if same = true then ok true
          else do let k1 ← k + 1#usize; Link.owes_failure_loop start len hop owed k1) = ok b := by
      intro same
      cases same with
      | true => exact ⟨true, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
        exact ih k1 (by scalar_tac) (by scalar_tac)
    rw [Link.owes_failure_loop.eq_1, ite_eq_left hlt, h32u]
    dsimp only
    rw [hpl, Std.bind_ok, hou, Std.bind_ok]
    cases hop with
    | V4 a =>
      cases ou with
      | Address _ | Parameters _ | Unreachable _ | GivenUp _ =>
        simp only [Std.bind_ok]; exact hcont false
      | Unreachable4 failed =>
        simp only [lift, Std.bind_ok]; exact hcont (decide (failed = core.num.U32.from_be_bytes a))
    | V6 a =>
      cases ou with
      | Address _ | Parameters _ | Unreachable4 _ =>
        simp only [Std.bind_ok]; exact hcont false
      | Unreachable failed | GivenUp failed =>
        simp only [lift, Std.bind_ok]; exact hcont (decide (failed = core.num.U128.from_be_bytes a))

theorem places_owes_failure_ok (s : PLink) (hop : fictionet_core.addresses.Address)
    (hinv : PlacesLinkInv s) :
    ∃ b, Link.owes_failure Effect.Places.placesMem s hop = ok b := by
  have h32 : s.owed_up.to_slice.length = 32 := by
    simp [Slice.length, Array.val_to_slice, s.owed_up.property]
  unfold Link.owes_failure
  change ∃ b, (do
    let owed ← Array.Insts.CoreConvertAsRefSlice.as_ref s.owed_up
    Link.owes_failure_loop s.owed_up_start s.owed_up_len hop owed 0#usize) = ok b
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  exact places_owes_failure_loop_ok s.owed_up_start s.owed_up_len hop s.owed_up.to_slice h32
    hinv.owed_up_start_lt hinv.owed_up_len_le s.owed_up_len.val 0#usize (by scalar_tac) (by scalar_tac)

theorem places_has_resolution_credit_ok (s : PLink) (ipv6 : Bool) (hinv : PlacesLinkInv s) :
    ∃ b, Link.has_resolution_credit Effect.Places.placesMem s ipv6 = ok b := by
  have hloop0 : ∀ (nbs : Slice Neighbour) (h8 : nbs.length = 8) (m : Nat) (acc at_ : Usize),
      8 - at_.val = m → at_.val ≤ 8 → acc.val ≤ at_.val →
      ∃ r, Link.has_resolution_credit_loop0 nbs acc at_ = ok r ∧ r.val ≤ 8 := by
    intro nbs h8 m; induction m with
    | zero =>
      intro acc at_ hm hle hacc
      exact ⟨acc, by rw [Link.has_resolution_credit_loop0.eq_1, ite_eq_right (by have := Slice.len_val nbs; scalar_tac)],
        by omega⟩
    | succ m ih =>
      intro acc at_ hm hle hacc
      have hlt : at_ < Slice.len nbs := by have := Slice.len_val nbs; scalar_tac
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec nbs at_ (by omega))
      obtain ⟨bp, hbp⟩ : ∃ bp, pending n.kept = ok bp := by unfold pending; cases n.kept <;> exact ⟨_, rfl⟩
      obtain ⟨acc1, hacc1, hacc1v⟩ : ∃ acc1,
          (if bp then acc + 1#usize else ok acc) = ok acc1 ∧ acc1.val ≤ acc.val + 1 := by
        cases bp with
        | false => exact ⟨acc, rfl, by omega⟩
        | true =>
          obtain ⟨a1, ha1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize) (by scalar_tac))
          exact ⟨a1, by simp [ha1], by scalar_tac⟩
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [Link.has_resolution_credit_loop0.eq_1, ite_eq_left hlt, hn, Std.bind_ok, hbp, Std.bind_ok,
        hacc1, Std.bind_ok, hat1, Std.bind_ok]
      exact ih acc1 at1 (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have hloop1 : ∀ (cache : Slice nd.Neighbour6) (h8 : cache.length = 8) (m : Nat) (acc at_ : Usize),
      8 - at_.val = m → at_.val ≤ 8 → acc.val ≤ at_.val →
      ∃ r, Link.has_resolution_credit_loop1 cache acc at_ = ok r ∧ r.val ≤ 8 := by
    intro cache h8 m; induction m with
    | zero =>
      intro acc at_ hm hle hacc
      exact ⟨acc, by rw [Link.has_resolution_credit_loop1.eq_1, ite_eq_right (by have := Slice.len_val cache; scalar_tac)],
        by omega⟩
    | succ m ih =>
      intro acc at_ hm hle hacc
      have hlt : at_ < Slice.len cache := by have := Slice.len_val cache; scalar_tac
      obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cache at_ (by omega))
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hstep : ∀ (bi : Bool),
          ∃ r_1, (do
            let ipv6_pending1 ←
              if ((r.address != 0#u128) && (¬ r.failed)) && bi then acc + 1#usize else ok acc
            let at1 ← at_ + 1#usize
            Link.has_resolution_credit_loop1 cache ipv6_pending1 at1) = ok r_1 ∧ r_1.val ≤ 8 := by
        intro bi
        obtain ⟨acc1, hacc1, hacc1v⟩ : ∃ acc1,
            (if ((r.address != 0#u128) && (¬ r.failed)) && bi then acc + 1#usize else ok acc) = ok acc1 ∧
            acc1.val ≤ acc.val + 1 := by
          by_cases hc : ((r.address != 0#u128) && (¬ r.failed)) && bi
          · obtain ⟨a1, ha1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize) (by scalar_tac))
            exact ⟨a1, by rw [ite_eq_left hc, ha1], by scalar_tac⟩
          · exact ⟨acc, by rw [ite_eq_right hc], by omega⟩
        rw [hacc1, Std.bind_ok, hat1, Std.bind_ok]
        exact ih acc1 at1 (by scalar_tac) (by scalar_tac) (by scalar_tac)
      rw [Link.has_resolution_credit_loop1.eq_1, ite_eq_left hlt, hr, Std.bind_ok]
      cases r.entry.reach <;> (simp only [Std.bind_ok]; exact hstep _)
  unfold Link.has_resolution_credit
  have h8n : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  have h8c : s.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  obtain ⟨p4, hp4, hp4le⟩ := hloop0 s.neighbours.to_slice h8n 8 0#usize 0#usize rfl (by decide) (by decide)
  obtain ⟨p6, hp6, hp6le⟩ := hloop1 s.nd.cache.to_slice h8c 8 0#usize 0#usize rfl (by decide) (by decide)
  obtain ⟨p1, hp1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := p4) (y := p6) (by scalar_tac))
  set res : Usize := if (¬ ipv6) && (p6 = 0#usize) then 1#usize else 0#usize
  have hres : (if (¬ ipv6) && (p6 = 0#usize) then ok 1#usize else ok 0#usize) = ok res := by
    dsimp only [res]; split <;> rfl
  have hresle : res.val ≤ 1 := by dsimp only [res]; split <;> decide
  have hup := hinv.owed_up_len_le
  obtain ⟨i, hi, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := s.owed_up_len) (y := p1) (by scalar_tac))
  obtain ⟨i1, hi1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := res) (by scalar_tac))
  change ∃ (b : Bool), (do
    let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
    let ipv4_pending ← Link.has_resolution_credit_loop0 nbs 0#usize 0#usize
    let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
    let ipv6_pending ← Link.has_resolution_credit_loop1 cache 0#usize 0#usize
    let pending1 ← ipv4_pending + ipv6_pending
    let reserve ← if (¬ ipv6) && (ipv6_pending = 0#usize) then ok 1#usize else ok 0#usize
    let i ← s.owed_up_len + pending1
    let i1 ← i + reserve
    let i2 ← Link.up_capacity Effect.Places.placesMem s
    ok (decide (i1 < i2))) = ok b
  exact ⟨decide (i1 < 32#usize), by simp only [LinkLayerState.array_as_ref_eq, hp4, hp6, hp1, hres, hi, hi1,
    Effect.Interface.places_up_capacity_eq, Std.bind_ok]⟩

theorem places_nd_is_router_false (s : PLink) (addr : U128) (hinv : PlacesLinkInv s) :
    nd.Nd.is_router Effect.Places.placesMem s.nd addr = ok false := by
  have h2 : s.nd.routers.to_slice.length = 2 := by
    simp [Slice.length, Array.val_to_slice, s.nd.routers.property]
  have hloop : ∀ (k : Nat) (at_ : Usize), 2 - at_.val = k → at_.val ≤ 2 →
      nd.Nd.is_router_loop addr s.nd.routers.to_slice at_ = ok false := by
    intro k; induction k with
    | zero =>
      intro at_ hk hle
      rw [nd.Nd.is_router_loop.eq_1, ite_eq_right (by have := Slice.len_val s.nd.routers.to_slice; scalar_tac)]
    | succ k ih =>
      intro at_ hk hle
      have hlt : at_ < Slice.len s.nd.routers.to_slice := by have := Slice.len_val s.nd.routers.to_slice; scalar_tac
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.routers.to_slice at_ (by omega))
      have hr0 : r.address = 0#u128 := by
        have hget := hinv.routers_empty at_.val (by omega)
        have hidx : s.nd.routers.val[at_.val]? = some r := by
          rw [List.getElem?_eq_getElem (by rw [s.nd.routers.property]; scalar_tac)]
          simpa [Array.val_to_slice] using congrArg some hrv.symm
        rw [hidx] at hget; exact Option.some.inj hget
      have hcond : ((r.address = addr) && (addr != 0#u128)) = false := by
        rw [hr0]; by_cases h0 : addr = 0#u128
        · simp [h0]
        · simp [show addr.val ≠ 0 from fun h => h0 (UScalar.eq_of_val_eq h)]
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [nd.Nd.is_router_loop.eq_1, ite_eq_left hlt, hr, Std.bind_ok, hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, hat1, Std.bind_ok]
      exact ih at1 (by scalar_tac) (by scalar_tac)
  unfold nd.Nd.is_router
  change (do
    let routers ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers
    nd.Nd.is_router_loop addr routers 0#usize) = ok false
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  exact hloop 2 0#usize rfl (by decide)

theorem places_claim_of_ok (s : PLink) (addr : U128) (sol : nd.Solicit) (hinv : PlacesLinkInv s) :
    ∃ c, discovery.Link.claim_of Effect.Places.placesMem s addr sol = ok c := by
  unfold discovery.Link.claim_of
  rw [places_nd_is_router_false s addr hinv, Std.bind_ok]
  cases sol with
  | Nothing => exact ⟨.Peer, by simp [Std.bind_ok]⟩
  | Multicast | Unicast => exact ⟨.Send, by simp [Std.bind_ok]⟩

theorem places_nd_victim_ok (s : PLink) (claim : nd.Claim) (hinv : PlacesLinkInv s) :
    ∃ v, nd.Nd.victim Effect.Places.placesMem s.nd claim = ok v ∧ v.val ≤ 8 := by
  have h8 : s.nd.cache.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  have hfe : ∀ (m : Nat) (at_ : Usize), 8 - at_.val = m → at_.val ≤ 8 →
      ∃ idx, nd.Nd.first_empty_loop s.nd.cache.to_slice at_ = ok idx ∧ idx.val ≤ 8 := by
    intro m; induction m with
    | zero =>
      intro at_ hm hle
      exact ⟨Slice.len s.nd.cache.to_slice,
        by rw [nd.Nd.first_empty_loop.eq_1, ite_eq_right (by have := Slice.len_val s.nd.cache.to_slice; scalar_tac)],
        by rw [Slice.len_val, h8]⟩
    | succ m ih =>
      intro at_ hm hle
      have hlt : at_ < Slice.len s.nd.cache.to_slice := by have := Slice.len_val s.nd.cache.to_slice; scalar_tac
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.cache.to_slice at_ (by omega))
      by_cases h0 : n.address = 0#u128
      · exact ⟨at_, by rw [nd.Nd.first_empty_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok, ite_eq_left h0], hle⟩
      · obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        obtain ⟨idx, hidx, hidxle⟩ := ih at1 (by scalar_tac) (by scalar_tac)
        exact ⟨idx, by rw [nd.Nd.first_empty_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok,
          ite_eq_right h0, hat1, Std.bind_ok]; exact hidx, hidxle⟩
  have hvl : ∀ (m : Nat) (best : Usize) (br : U8) (ba : U64) (at_ : Usize),
      8 - at_.val = m → at_.val ≤ 8 → best.val ≤ 8 →
      ∃ v, nd.Nd.victim_loop Effect.Places.placesMem s.nd.own s.nd.own_len s.nd.cache s.nd.routers
        s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu
        s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation
        s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
        s.nd.last_rs s.nd.ns_unheld s.nd.dest_next claim 8#usize s.nd.cache.to_slice best br ba at_ =
        ok v ∧ v.val ≤ 8 := by
    intro m; induction m with
    | zero =>
      intro best br ba at_ hm hle hbest
      exact ⟨best, by rw [nd.Nd.victim_loop.eq_1, ite_eq_right (by scalar_tac)], hbest⟩
    | succ m ih =>
      intro best br ba at_ hm hle hbest
      have hlt : at_ < 8#usize := by scalar_tac
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.cache.to_slice at_ (by omega))
      obtain ⟨rk, hrk⟩ : ∃ rk, nd.place_rank n = ok rk := by
        unfold nd.place_rank
        cases n.failed with
        | true => exact ⟨0#u8, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases n.want_ns <;> (simp only [Std.bind_ok]; cases n.entry.reach <;> exact ⟨_, rfl⟩)
      have hisr : nd.Nd.is_router Effect.Places.placesMem s.nd n.address = ok false :=
        places_nd_is_router_false s n.address hinv
      obtain ⟨age, hage⟩ := LinkEffect.place_age_returns n
      obtain ⟨b1, hb1⟩ : ∃ b1, nd.may_take claim rk = ok b1 := by
        unfold nd.may_take; cases claim <;> exact ⟨_, rfl⟩
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [nd.Nd.victim_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok, hrk, Std.bind_ok]
      have hisr' : nd.Nd.is_router Effect.Places.placesMem _ n.address = ok false := hisr
      rw [hisr', Std.bind_ok, hage, Std.bind_ok, hb1, Std.bind_ok]
      split
      · simp only [Std.bind_ok, Std.uncurry_apply_pair, hat1]
        exact ih at_ rk age at1 (by scalar_tac) (by scalar_tac) hle
      · simp only [Std.bind_ok, Std.uncurry_apply_pair, hat1]
        exact ih best br ba at1 (by scalar_tac) (by scalar_tac) hbest
  unfold nd.Nd.victim nd.Nd.first_empty
  obtain ⟨emp, hemp, hemple⟩ := hfe 8 0#usize rfl (by decide)
  obtain ⟨v, hv, hvle⟩ := hvl 8 8#usize nd.PLACE_RANKS core.num.U64.MAX 0#usize rfl (by decide) (by decide)
  change ∃ v, (do
    let count ← nd.Nd.cache_len Effect.Places.placesMem s.nd
    let empty ← (do
      let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
      nd.Nd.first_empty_loop cache 0#usize)
    if empty < count then ok empty
    else do
      let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
      nd.Nd.victim_loop Effect.Places.placesMem s.nd.own s.nd.own_len s.nd.cache s.nd.routers
        s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu
        s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation
        s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
        s.nd.last_rs s.nd.ns_unheld s.nd.dest_next claim count cache count nd.PLACE_RANKS
        core.num.U64.MAX 0#usize) = ok v ∧ v.val ≤ 8
  simp only [Effect.Interface.places_cache_len_eq, LinkLayerState.array_as_ref_eq, hemp, Std.bind_ok]
  by_cases hlt : emp < 8#usize
  · exact ⟨emp, by simp [hlt], hemple⟩
  · exact ⟨v, by simp [hlt, hv], hvle⟩

theorem places_remove_router_ok (s : PLink) (addr : U128) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.remove_router Effect.Places.placesMem s addr = ok s' ∧
      PlacesLinkInv s' ∧
      s' = { s with nd := { s.nd with dests := s'.nd.dests, generation := s'.nd.generation } } := by
  have h2 : s.nd.routers.to_slice.length = 2 := by
    simp [Slice.length, Array.val_to_slice, s.nd.routers.property]
  by_cases h0 : addr = 0#u128
  · exact ⟨s, (LinkEffect.remove_router_effect Effect.Places.placesMem s addr s).mpr (.none h0), hinv, rfl⟩
  · have hloop : ∀ (k : Nat) (at_ : Usize), 2 - at_.val = k → at_.val ≤ 2 →
        discovery.Link.remove_router_loop addr s.nd.routers.to_slice 0#u64 at_ =
          ok (s.nd.routers.to_slice, 0#u64) := by
      intro k; induction k with
      | zero =>
        intro at_ hk hle
        rw [discovery.Link.remove_router_loop.eq_1,
          ite_eq_right (by have := Slice.len_val s.nd.routers.to_slice; scalar_tac)]
      | succ k ih =>
        intro at_ hk hle
        have hlt : at_ < Slice.len s.nd.routers.to_slice := by
          have := Slice.len_val s.nd.routers.to_slice; scalar_tac
        obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.nd.routers.to_slice at_ (by omega))
        have hr0 : r.address = 0#u128 := by
          have hget := hinv.routers_empty at_.val (by omega)
          have hidx : s.nd.routers.val[at_.val]? = some r := by
            rw [List.getElem?_eq_getElem (by rw [s.nd.routers.property]; scalar_tac)]
            simpa [Array.val_to_slice] using congrArg some hrv.symm
          rw [hidx] at hget; exact Option.some.inj hget
        have hne : r.address ≠ addr := by rw [hr0]; exact fun h => h0 h.symm
        obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [discovery.Link.remove_router_loop.eq_1, ite_eq_left hlt, hr, Std.bind_ok,
          ite_eq_right hne, hat1, Std.bind_ok]
        exact ih at1 (by scalar_tac) (by scalar_tac)
    have hdrop_loop : ∀ (k : Nat) (at_ : Usize) (ds : Slice nd.Dest6),
        ds.length = 8 → 8 - at_.val = k → at_.val ≤ 8 →
        ∃ ds', nd.Nd.drop_router_loop addr at_ ds = ok ds' ∧ ds'.length = 8 := by
      intro k; induction k with
      | zero =>
        intro at_ ds hds hk hle
        exact ⟨ds, by rw [nd.Nd.drop_router_loop.eq_1, ite_eq_right (by have := Slice.len_val ds; scalar_tac)], hds⟩
      | succ k ih =>
        intro at_ ds hds hk hle
        have hlt : at_ < Slice.len ds := by have := Slice.len_val ds; scalar_tac
        obtain ⟨d, hd, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec ds at_ (by omega))
        obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [nd.Nd.drop_router_loop.eq_1, ite_eq_left hlt, hd, Std.bind_ok]
        by_cases he : d.hop = addr
        · obtain ⟨ds1, hds1, hds1v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec ds at_ nd.NO_DEST6 (by omega))
          have hlen1 : ds1.length = 8 := by rw [hds1v, Slice.length]; simp [Slice.set, Slice.setAtNat]; exact hds
          obtain ⟨ds', hds', hlen'⟩ := ih at1 ds1 hlen1 (by scalar_tac) (by scalar_tac)
          exact ⟨ds', by simp only [he, ↓reduceIte, hds1, hat1, Std.bind_ok, hds'], hlen'⟩
        · obtain ⟨ds', hds', hlen'⟩ := ih at1 ds hds (by scalar_tac) (by scalar_tac)
          exact ⟨ds', by rw [ite_eq_right he, hat1, Std.bind_ok, hds'], hlen'⟩
    have h8d : s.nd.dests.to_slice.length = 8 := by
      simp [Slice.length, Array.val_to_slice, s.nd.dests.property]
    obtain ⟨ds', hds', _⟩ := hdrop_loop 8 0#usize s.nd.dests.to_slice h8d rfl (by decide)
    have hb : LinkLayerState.arrayMutBack s.nd.routers s.nd.routers.to_slice = s.nd.routers := by
      rw [Std.Array.eq_iff, LinkLayerState.arrayMutBack_val s.nd.routers s.nd.routers.to_slice
        (by simp [Array.val_to_slice]), Array.val_to_slice]
    let n1 : PNd := { s.nd with dests := LinkLayerState.arrayMutBack s.nd.dests ds' }
    have hdrop : nd.Nd.drop_router Effect.Places.placesMem
        { s.nd with routers := LinkLayerState.arrayMutBack s.nd.routers s.nd.routers.to_slice } addr = ok n1 := by
      rw [hb]; unfold nd.Nd.drop_router
      change (if addr = 0#u128 then ok s.nd else do
        let (dests, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.dests
        let dests1 ← nd.Nd.drop_router_loop addr 0#usize dests
        ok { s.nd with dests := back dests1 }) = ok n1
      rw [ite_eq_right h0]
      simp only [LinkLayerState.array_as_mut_eq, hds', Std.bind_ok, Std.uncurry_apply_pair]
      rfl
    let s1 : PLink := { s with nd := n1 }
    have h1inv : PlacesLinkInv s1 := placesLinkInv_copy hinv
    have hrc : LinkEffect.RoutersChanged Effect.Places.placesMem s1 0#u64 (LinkEffect.newGeneration s1 0#u64) :=
      .same (by rw [h1inv.router_told_zero]; exact places_default_router_zero _ (placesLinkInv_copy h1inv))
    exact ⟨LinkEffect.newGeneration s1 0#u64,
      (LinkEffect.remove_router_effect Effect.Places.placesMem s addr _).mpr
        (.removed h0 (LinkLayerState.array_as_mut_eq s.nd.routers) (hloop 2 0#usize rfl (by decide)) hdrop hrc),
      placesLinkInv_copy h1inv, rfl⟩

theorem places_pass_router_eq_self (s : PLink) (addr : U128) (hinv : PlacesLinkInv s) :
    discovery.Link.pass_router Effect.Places.placesMem s addr = ok s := by
  have h2 : s.nd.routers.to_slice.length = 2 := by
    simp [Slice.length, Array.val_to_slice, s.nd.routers.property]
  unfold discovery.Link.pass_router discovery.Link.router_place
  change (do
    let count ← nd.Nd.routers_len Effect.Places.placesMem s.nd
    let place ← (do
      let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers
      discovery.Link.router_place_loop addr sl 0#usize)
    if (addr = 0#u128) || (place >= count) then ok s
    else do
      let i ← place + 1#usize
      let i1 ← if i = count then ok 0#usize else ok i
      discovery.Link.routers_changed Effect.Places.placesMem
        { s with nd := { s.nd with router_next := i1 } } 1#u64) = ok s
  by_cases h0 : addr = 0#u128
  · have hlt0 : 0#usize < Slice.len s.nd.routers.to_slice := by
      have := Slice.len_val s.nd.routers.to_slice; scalar_tac
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.routers.to_slice 0#usize (by scalar_tac))
    have hr0 : r.address = 0#u128 := by
      have hget := hinv.routers_empty 0 (by decide)
      have hidx : s.nd.routers.val[0]? = some r := by
        rw [List.getElem?_eq_getElem (by rw [s.nd.routers.property]; decide)]
        simpa [Array.val_to_slice] using congrArg some hrv.symm
      rw [hidx] at hget; exact Option.some.inj hget
    have hloop0 : discovery.Link.router_place_loop addr s.nd.routers.to_slice 0#usize = ok 0#usize := by
      rw [discovery.Link.router_place_loop.eq_1, ite_eq_left hlt0, hr, Std.bind_ok,
        ite_eq_left (hr0.trans h0.symm)]
    simp only [Effect.Interface.places_routers_len_eq, LinkLayerState.array_as_ref_eq, hloop0, Std.bind_ok]
    simp [h0]
  · have hloop : ∀ (k : Nat) (at_ : Usize), 2 - at_.val = k → at_.val ≤ 2 →
        discovery.Link.router_place_loop addr s.nd.routers.to_slice at_ = ok 2#usize := by
      intro k; induction k with
      | zero =>
        intro at_ hk hle
        rw [discovery.Link.router_place_loop.eq_1,
          ite_eq_right (by have := Slice.len_val s.nd.routers.to_slice; scalar_tac)]
        exact congrArg ok (UScalar.eq_of_val_eq (by rw [Slice.len_val, h2]; rfl))
      | succ k ih =>
        intro at_ hk hle
        have hlt : at_ < Slice.len s.nd.routers.to_slice := by
          have := Slice.len_val s.nd.routers.to_slice; scalar_tac
        obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.nd.routers.to_slice at_ (by omega))
        have hr0 : r.address = 0#u128 := by
          have hget := hinv.routers_empty at_.val (by omega)
          have hidx : s.nd.routers.val[at_.val]? = some r := by
            rw [List.getElem?_eq_getElem (by rw [s.nd.routers.property]; scalar_tac)]
            simpa [Array.val_to_slice] using congrArg some hrv.symm
          rw [hidx] at hget; exact Option.some.inj hget
        have hne : r.address ≠ addr := by rw [hr0]; exact fun h => h0 h.symm
        obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [discovery.Link.router_place_loop.eq_1, ite_eq_left hlt, hr, Std.bind_ok,
          ite_eq_right hne, hat1, Std.bind_ok]
        exact ih at1 (by scalar_tac) (by scalar_tac)
    have hge : decide (2#usize ≥ 2#usize) = true := by decide
    simp only [Effect.Interface.places_routers_len_eq, LinkLayerState.array_as_ref_eq,
      hloop 2 0#usize rfl (by decide), Std.bind_ok, hge, Bool.or_true, ↓reduceIte]

private theorem places_unheld_place_ok (u : unheld.Unheld) (addr : U128) :
    ∃ idx, unheld.Unheld.place u addr = ok idx ∧ idx.val ≤ 8 := by
  have hloop : ∀ (k : Nat) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      ∃ idx, unheld.Unheld.place_loop u addr at_ = ok idx ∧ idx.val ≤ 8 := by
    intro k; induction k with
    | zero =>
      intro at_ hk hle
      exact ⟨unheld.PLACES, by rw [unheld.Unheld.place_loop.eq_1, ite_eq_right (by unfold unheld.PLACES; scalar_tac)],
        by unfold unheld.PLACES; decide⟩
    | succ k ih =>
      intro at_ hk hle
      have hlt : at_ < unheld.PLACES := by unfold unheld.PLACES; scalar_tac
      obtain ⟨l, hl, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec u.places at_ (by scalar_tac))
      by_cases he : l.address = addr
      · exact ⟨at_, by rw [unheld.Unheld.place_loop.eq_1, ite_eq_left hlt, hl, Std.bind_ok, ite_eq_left he], hle⟩
      · obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        obtain ⟨idx, hidx, hidxle⟩ := ih at1 (by scalar_tac) (by scalar_tac)
        exact ⟨idx, by rw [unheld.Unheld.place_loop.eq_1, ite_eq_left hlt, hl, Std.bind_ok,
          ite_eq_right he, hat1, Std.bind_ok]; exact hidx, hidxle⟩
  unfold unheld.Unheld.place
  exact hloop 8 0#usize rfl (by decide)

theorem places_unheld_note_ok (u : unheld.Unheld) (addr : U128) (asked : When) :
    ∃ u', unheld.Unheld.note u addr asked = ok u' := by
  have hbef : ∀ a b : When, ∃ r, unheld.before a b = ok r := by
    intro a b; unfold unheld.before; cases a <;> cases b <;> exact ⟨_, rfl⟩
  have hlat : ∀ a b : When, ∃ r, when_latest a b = ok r := by
    intro a b; unfold when_latest
    cases a with
    | Never => exact ⟨b, rfl⟩
    | At x =>
      cases b with
      | Never => exact ⟨.At x, rfl⟩
      | At y =>
        by_cases hxy : x ≥ y
        · exact ⟨.At x, by simp [hxy]⟩
        · exact ⟨.At y, by simp [hxy]⟩
  have holdest : ∀ (k : Nat) (old at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 → old.val < 8 →
      ∃ idx, unheld.Unheld.oldest_loop u old at_ = ok idx ∧ idx.val < 8 := by
    intro k; induction k with
    | zero =>
      intro old at_ hk hle hold
      exact ⟨old, by rw [unheld.Unheld.oldest_loop.eq_1, ite_eq_right (by unfold unheld.PLACES; scalar_tac)], hold⟩
    | succ k ih =>
      intro old at_ hk hle hold
      have hlt : at_ < unheld.PLACES := by unfold unheld.PLACES; scalar_tac
      obtain ⟨l, hl, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec u.places at_ (by scalar_tac))
      obtain ⟨l1, hl1, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec u.places old (by scalar_tac))
      obtain ⟨b, hb⟩ := hbef l.asked l1.asked
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [unheld.Unheld.oldest_loop.eq_1, ite_eq_left hlt, hl, Std.bind_ok, hl1, Std.bind_ok, hb, Std.bind_ok]
      cases b with
      | true => simp only [↓reduceIte, hat1, Std.bind_ok]; exact ih at_ at1 (by scalar_tac) (by scalar_tac) (by omega)
      | false => simp only [Bool.false_eq_true, ↓reduceIte, hat1, Std.bind_ok]; exact ih old at1 (by scalar_tac) (by scalar_tac) hold
  unfold unheld.Unheld.note
  obtain ⟨at_, hat, _⟩ := places_unheld_place_ok u addr
  rw [hat, Std.bind_ok]
  by_cases hlt : at_ < unheld.PLACES
  · have hlt8 : at_.val < 8 := by unfold unheld.PLACES at hlt; scalar_tac
    obtain ⟨l, hl, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec u.places at_ (by scalar_tac))
    obtain ⟨w, hw⟩ := hlat l.asked asked
    obtain ⟨a, ha, _⟩ := LinkStationSend.ok_of_spec (Array.update_spec u.places at_ ({ address := addr, asked := w } : unheld.Lost) (by scalar_tac))
    exact ⟨{ u with places := a }, by simp only [hlt, ↓reduceIte, hl, hw, ha, Std.bind_ok]⟩
  · simp only [hlt]
    unfold unheld.Unheld.oldest
    obtain ⟨at1, hat1, hat1lt⟩ := holdest 7 0#usize 1#usize rfl (by decide) (by decide)
    obtain ⟨l, hl, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec u.places at1 (by scalar_tac))
    obtain ⟨b, hb⟩ := hbef asked l.asked
    simp only [hat1, hl, hb, Std.bind_ok]
    cases b with
    | true =>
      obtain ⟨w, hw⟩ := hlat u.others asked
      exact ⟨{ u with others := w }, by simp only [↓reduceIte, hw, Std.bind_ok]⟩
    | false =>
      obtain ⟨w, hw⟩ := hlat u.others l.asked
      obtain ⟨a, ha, _⟩ := LinkStationSend.ok_of_spec (Array.update_spec u.places at1 ({ address := addr, asked } : unheld.Lost) (by scalar_tac))
      exact ⟨{ u with places := a, others := w }, by simp only [Bool.false_eq_true, ↓reduceIte, hw, ha, Std.bind_ok]⟩

theorem places_forget6_ok (s : PLink) (at_ : Usize) (hlt : at_.val < 8) :
    ∃ s', discovery.Link.forget6 Effect.Places.placesMem s at_ = ok s' := by
  have h8 : s.nd.cache.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  obtain ⟨ev, hev, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.cache.to_slice at_ (by omega))
  obtain ⟨un, hun⟩ := places_unheld_note_ok s.nd.ns_unheld ev.address ev.ns_spaced_from
  have hnote : discovery.Link.note_ns_evicted Effect.Places.placesMem s ev =
      ok { s with nd := { s.nd with ns_unheld := un } } := by
    unfold discovery.Link.note_ns_evicted; rw [hun, Std.bind_ok]
  obtain ⟨s2, hs2, _⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice at_ nd.NO_NEIGHBOUR6 (by omega))
  unfold discovery.Link.forget6
  change ∃ s', (do
    let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
    let evicted ← Slice.index_usize sl at_
    let self1 ← discovery.Link.note_ns_evicted Effect.Places.placesMem s evicted
    let (sl1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut self1.nd.cache
    let sl2 ← Slice.update sl1 at_ nd.NO_NEIGHBOUR6
    ok { self1 with nd := { self1.nd with cache := back sl2 } }) = ok s'
  exact ⟨{ s with nd := { s.nd with ns_unheld := un, cache := LinkLayerState.arrayMutBack s.nd.cache s2 } },
    by simp only [LinkLayerState.array_as_ref_eq, hev, hnote, LinkLayerState.array_as_mut_eq,
      hs2, Std.bind_ok, Std.uncurry_apply_pair]⟩

theorem places_give_up_place_ok (s : PLink) (ev : nd.Neighbour6) (hinv : PlacesLinkInv s) :
    ∃ b s', discovery.Link.give_up_place Effect.Places.placesMem s ev = ok (b, s') := by
  unfold discovery.Link.give_up_place
  cases ev.entry.reach with
  | Reachable | Stale | Delay | Probe => exact ⟨true, s, by simp [Std.bind_ok]⟩
  | Incomplete =>
    cases ev.failed with
    | true => exact ⟨true, s, by simp [Std.bind_ok]⟩
    | false =>
      simp only [Effect.Interface.places_up_capacity_eq, Std.bind_ok]
      by_cases hroom : s.owed_up_len.val < 32
      · have hfits : s.owed_up_start.val + s.owed_up_len.val ≤ Usize.max := by
          have := hinv.owed_up_start_lt; have := hinv.owed_up_len_le; scalar_tac
        let pval := if 32 ≤ s.owed_up_start.val + s.owed_up_len.val
          then s.owed_up_start.val + s.owed_up_len.val - 32
          else s.owed_up_start.val + s.owed_up_len.val
        have hp32 : pval < 32 := by dsimp only [pval]; have := hinv.owed_up_start_lt; split <;> omega
        let place : Usize := UScalar.ofNatCore pval (by scalar_tac)
        have h32 : s.owed_up.to_slice.length = 32 := by
          simp [Slice.length, Array.val_to_slice, s.owed_up.property]
        obtain ⟨ring', hwrite, _⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.owed_up.to_slice place (OwedUp.GivenUp ev.address) (by rw [h32]; exact hp32))
        let len : Usize := UScalar.ofNatCore (s.owed_up_len.val + 1) (by scalar_tac)
        exact ⟨true, { s with owed_up := LinkLayerState.arrayMutBack s.owed_up ring', owed_up_len := len },
          (LinkEffect.queue_up_effect Effect.Places.placesMem s _ 32#usize true _).mpr
            (.queued hroom (Effect.Interface.places_up_capacity_eq s) hfits rfl
              (LinkLayerState.array_as_mut_eq s.owed_up) hwrite rfl)⟩
      · exact ⟨false, s, (LinkEffect.queue_up_effect Effect.Places.placesMem s _ 32#usize false s).mpr
          (.full (Nat.le_of_not_lt hroom))⟩

theorem places_drop_owed_na_to_ok (s : PLink) (dst : U128) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.drop_owed_na_to Effect.Places.placesMem s dst = ok s' := by
  obtain ⟨s', hsweep, _, _⟩ := places_sweep_owed_ok
    (gone := fun _ item => ok (LinkEffect.sentTo dst item)) (fun _ _ => ⟨_, rfl⟩)
    16 s 0#usize hinv.owed_start_lt hinv.owed_len_le (by scalar_tac) (by have := hinv.owed_len_le; omega)
  have h8len : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.owed.property])
  exact ⟨s', (LinkEffect.drop_owed_na_to_effect Effect.Places.placesMem s dst s').mpr
    ⟨s.owed.to_slice, LinkLayerState.array_as_ref_eq s.owed, by rw [h8len]; exact hsweep⟩⟩

end RouterProofs.Top
