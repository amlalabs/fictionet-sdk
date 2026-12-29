import RouterProofs.Effect.Interface.PlacesUsedSettle
import LinkLayer.Effect.DropOwedArp
import LinkLayer.Effect.Discovery.DropOwedNa
import LinkLayer.Lemmas.Arp.Ring

/-! # Router `RouterLink` owed-ring and IPv4 address totality helpers

Discharges totality and `Effect.Interface.PlacesLinkInv` preservation for
`Link::pop_owed`, `SweepOwed`, `Link::drop_owed_arp`, `discovery::Link::drop_owed_na`,
and `Link::address4` on `RouterLink` arenas. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Owed-ring pop and sweep totality on `RouterLink` -/

/-- `Link::pop_owed` succeeds on `RouterLink` whenever `owed_start < 8`,
`owed_len ≤ 8`, and `offset < owed_len`, preserving `owed_start < 8` and
decrementing `owed_len` by 1. -/
theorem places_pop_owed_ok (s : PLink) (offset : Usize)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) (hoff : offset.val < s.owed_len.val) :
    ∃ item s', Link.pop_owed Effect.Places.placesMem s offset = ok (item, s') ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val + 1 = s.owed_len.val ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } := by
  have h8 : s.owed.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, s.owed.property]
  have h8len : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
  obtain ⟨place, hplace, hplacev⟩ :=
    LinkLayerState.ring_at_spec s.owed_start offset 8#usize hs (by scalar_tac)
  have hp8 : place.val < s.owed.to_slice.length := by
    rw [h8, hplacev]; exact Nat.mod_lt _ (by decide)
  obtain ⟨item, hitem, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.owed.to_slice place hp8)
  obtain ⟨len, _, hlenv⟩ := Library.sub_ok s.owed_len 1#usize (by scalar_tac)
  have hcount : len.val + 1 = s.owed_len.val := by scalar_tac
  by_cases h0 : offset = 0#usize
  · obtain ⟨start, hstart, hstartv⟩ :=
      LinkLayerState.after_spec s.owed_start 8#usize hs (by scalar_tac)
    have hrun : Link.pop_owed Effect.Places.placesMem s offset =
        ok (item, { s with owed_start := start, owed_len := len }) :=
      (LinkEffect.pop_owed_effect Effect.Places.placesMem s offset item _).mpr
        (.first h0 (LinkLayerState.array_as_ref_eq s.owed)
          (by rw [h8len]; exact hplace) hitem (by rw [h8len]; exact hstart) hcount)
    exact ⟨item, _, hrun, by rw [hstartv]; exact Nat.mod_lt _ (by decide), hcount, rfl⟩
  · obtain ⟨moved, hpost⟩ := LinkLayerArp.shift_owed_loop_spec s.owed_start s.owed_len hs hlen
      (s.owed_len.val - 1 - offset.val) s.owed.to_slice offset
      (by simp) hoff rfl
    have hshift : shift_owed s.owed.to_slice s.owed_start s.owed_len offset = ok moved := by
      unfold shift_owed; rw [h8len]; exact hpost.run
    have hrun : Link.pop_owed Effect.Places.placesMem s offset =
        ok (item, { s with owed := LinkLayerState.arrayMutBack s.owed moved, owed_len := len }) :=
      (LinkEffect.pop_owed_effect Effect.Places.placesMem s offset item _).mpr
        (.later h0 (LinkLayerState.array_as_ref_eq s.owed)
          (by rw [h8len]; exact hplace) hitem (LinkLayerState.array_as_mut_eq s.owed)
          hshift hcount)
    exact ⟨item, _, hrun, hs, hcount, rfl⟩

/-- Generic totality of `LinkEffect.SweepOwed` on `RouterLink` for any total predicate. -/
theorem places_sweep_owed_ok {gone : PLink → Owed → Result Bool}
    (htotal : ∀ s item, ∃ b, gone s item = ok b) :
    ∀ (n : Nat) (s : PLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 → k.val ≤ s.owed_len.val →
      s.owed_len.val + (8 - k.val) ≤ n →
      ∃ s', LinkEffect.SweepOwed Effect.Places.placesMem gone 8#usize s k s' ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val := by
  intro n
  induction n with
  | zero =>
    intro s k hs hlen hk hn
    have hnot : ¬ k < s.owed_len := by scalar_tac
    exact ⟨s, .past hnot, hs, le_refl _⟩
  | succ n ih =>
    intro s k hs hlen hk hn
    by_cases hlt : k < s.owed_len
    · have hlt' : k.val < s.owed_len.val := hlt
      have h8 : s.owed.to_slice.length = 8 := by
        simp [Slice.length, Array.val_to_slice, s.owed.property]
      obtain ⟨place, hplace, hplacev⟩ :=
        LinkLayerState.ring_at_spec s.owed_start k 8#usize hs (by scalar_tac)
      have hp8 : place.val < s.owed.to_slice.length := by
        rw [h8, hplacev]; exact Nat.mod_lt _ (by decide)
      obtain ⟨item, hitem, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice place hp8)
      have hat : LinkEffect.OwedAt Effect.Places.placesMem 8#usize s k item :=
        ⟨hlt, place, s.owed.to_slice, hplace, LinkLayerState.array_as_ref_eq s.owed, hitem⟩
      obtain ⟨b, hb⟩ := htotal s item
      cases b with
      | true =>
        obtain ⟨taken, popped, hpop, hps, hplen, _⟩ := places_pop_owed_ok s k hs hlen hlt'
        obtain ⟨s', hsweep, hs's, hs'len⟩ :=
          ih popped k hps (by omega) (by omega) (by omega)
        exact ⟨s', .drop hat hb hpop hsweep, hs's, by omega⟩
      | false =>
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        obtain ⟨s', hsweep, hs's, hs'len⟩ :=
          ih s k1 hs hlen (by scalar_tac) (by scalar_tac)
        exact ⟨s', .keep hat hb hk1 hsweep, hs's, hs'len⟩
    · exact ⟨s, .past hlt, hs, le_refl _⟩

/-- `Link::queue_up` always returns on `RouterLink` and changes only the ring of owed notices. -/
theorem places_queue_up_ok (s : PLink) (item : OwedUp) (limit : Usize) (hinv : Effect.Interface.PlacesLinkInv s)
    (small : limit.val ≤ 32) :
    ∃ b s', Link.queue_up Effect.Places.placesMem s item limit = ok (b, s') ∧
      Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len = s.owed_len ∧ s'.now = s.now := by
  by_cases room : s.owed_up_len.val < limit.val
  · obtain ⟨place, next, placeVal⟩ := LinkLayerState.ring_at_spec s.owed_up_start s.owed_up_len 32#usize
      hinv.owed_up_start_lt (Nat.lt_of_lt_of_le room small)
    obtain ⟨ring, write, _⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s.owed_up.to_slice place item (by
      rw [Slice.length, Array.val_to_slice, s.owed_up.property, placeVal]; exact Nat.mod_lt _ (by decide)))
    obtain ⟨len, _, count⟩ := Library.usize_add_ok s.owed_up_len 1#usize (by scalar_tac)
    exact ⟨true, _, (LinkEffect.queue_up_effect Effect.Places.placesMem s item limit true _).mpr
        (.queued room (Effect.Interface.places_up_capacity_eq s) next (LinkLayerState.array_as_mut_eq s.owed_up) write count),
      { hinv with owed_up_len_le := by dsimp only; scalar_tac }, rfl, rfl⟩
  · exact ⟨false, s, (LinkEffect.queue_up_effect Effect.Places.placesMem s item limit false s).mpr
      (.full (Nat.le_of_not_lt room)), hinv, rfl, rfl⟩

theorem places_drop_owed_arp_ok_inv (s : PLink) (address : U32)
    (hinv : Effect.Interface.PlacesLinkInv s) :
    ∃ s', Link.drop_owed_arp Effect.Places.placesMem s address = ok s' ∧
      Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  obtain ⟨s', hsweep, hs's, hs'len⟩ := places_sweep_owed_ok
    (gone := fun _ item => ok (LinkEffect.claims address item))
    (fun _ _ => ⟨_, rfl⟩) 16 s 0#usize hinv.owed_start_lt hinv.owed_len_le (by scalar_tac)
    (by have := hinv.owed_len_le; omega)
  have h8len : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
  have hrun : Link.drop_owed_arp Effect.Places.placesMem s address = ok s' :=
    (LinkEffect.drop_owed_arp_effect Effect.Places.placesMem s address s').mpr
      ⟨s.owed.to_slice, LinkLayerState.array_as_ref_eq s.owed, by rw [h8len]; exact hsweep⟩
  have hfr := LinkEffect.sweep_frame hsweep
  refine ⟨s', hrun, ?_, hs'len⟩
  rw [hfr]
  exact { hinv with owed_start_lt := hs's, owed_len_le := Nat.le_trans hs'len hinv.owed_len_le }

theorem places_drop_owed_na_ok_inv (s : PLink) (address : U128)
    (hinv : Effect.Interface.PlacesLinkInv s) :
    ∃ s', discovery.Link.drop_owed_na Effect.Places.placesMem s address = ok s' ∧
      Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  obtain ⟨s', hsweep, hs's, hs'len⟩ := places_sweep_owed_ok
    (gone := fun _ item => ok (LinkEffect.advertises address item))
    (fun _ _ => ⟨_, rfl⟩) 16 s 0#usize hinv.owed_start_lt hinv.owed_len_le (by scalar_tac)
    (by have := hinv.owed_len_le; omega)
  have h8len : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
  have hrun : discovery.Link.drop_owed_na Effect.Places.placesMem s address = ok s' :=
    (LinkEffect.drop_owed_na_effect Effect.Places.placesMem s address s').mpr
      ⟨s.owed.to_slice, LinkLayerState.array_as_ref_eq s.owed, by rw [h8len]; exact hsweep⟩
  have hfr := LinkEffect.sweep_frame hsweep
  refine ⟨s', hrun, ?_, hs'len⟩
  rw [hfr]
  exact { hinv with owed_start_lt := hs's, owed_len_le := Nat.le_trans hs'len hinv.owed_len_le }

/-! ## 2. `Link::address4` totality and invariant preservation on `RouterLink` -/

private theorem close_up_loop_ok (limit : Usize) :
    ∀ (k : Nat) (places : Slice U32) (at_ : Usize),
      limit.val ≤ places.length → at_.val < limit.val → limit.val - 1 - at_.val = k →
      ∃ out, close_up_loop places at_ limit = ok out ∧ out.length = places.length := by
  intro k
  induction k with
  | zero =>
    intro places at_ hlim hat hk
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have hnot : ¬ nxt < limit := by scalar_tac
    refine ⟨places, ?_, rfl⟩
    rw [close_up_loop.eq_1, hnxt, Std.bind_ok, ite_eq_right hnot]
  | succ k ih =>
    intro places at_ hlim hat hk
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have hlt : nxt < limit := by scalar_tac
    obtain ⟨v, hv, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec places nxt (by scalar_tac))
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec places at_ v (by omega))
    have hpl1len : pl1.length = places.length := by
      rw [hpl1v]; simp [Slice.length, Slice.set_val_eq, List.length_set]
    obtain ⟨out, hout, houtlen⟩ := ih pl1 nxt (by omega) (by scalar_tac) (by scalar_tac)
    refine ⟨out, ?_, houtlen.trans hpl1len⟩
    rw [close_up_loop.eq_1, hnxt, Std.bind_ok, ite_eq_left hlt, hv, Std.bind_ok, hpl1, Std.bind_ok]
    exact hout

private theorem place4_loop_ok (limit : Usize) (address : U32) (places : Slice U32)
    (hlim : limit.val ≤ places.length) :
    ∀ (k : Nat) (at_ : Usize), limit.val - at_.val = k → at_.val ≤ limit.val →
      ∃ idx, Link.place4_loop limit address places at_ = ok idx ∧ idx.val ≤ limit.val := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hnot : ¬ at_ < limit := by scalar_tac
    refine ⟨limit, ?_, le_refl _⟩
    rw [Link.place4_loop.eq_1, ite_eq_right hnot]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < limit := by scalar_tac
    obtain ⟨v, hv, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec places at_ (by omega))
    by_cases heq : v = address
    · refine ⟨at_, ?_, hle⟩
      rw [Link.place4_loop.eq_1, ite_eq_left hlt, hv, Std.bind_ok, ite_eq_left heq]
    · obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨idx, hidx, hidxle⟩ := ih nxt (by scalar_tac) (by scalar_tac)
      refine ⟨idx, ?_, hidxle⟩
      rw [Link.place4_loop.eq_1, ite_eq_left hlt, hv, Std.bind_ok, ite_eq_right heq,
        hnxt, Std.bind_ok]
      exact hidx

theorem places_address4_ok_inv (s : PLink) (req : fictionet_interface_packets.Address4Request)
    (hinv : Effect.Interface.PlacesLinkInv s) :
    ∃ s', Link.address4 Effect.Places.placesMem s req = ok s' ∧
      Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  have h4 : ∀ (a : Std.Array U32 4#usize), a.to_slice.length = 4 := fun a => by
    simp [Slice.length, Array.val_to_slice, a.property]
  cases req with
  | Install address =>
    unfold Link.address4 Link.place4
    have hlim : s.addresses_len.val ≤ s.addresses.to_slice.length := by
      rw [h4]; exact hinv.addresses_len_le
    obtain ⟨held, hheld, hheldle⟩ :=
      place4_loop_ok s.addresses_len address s.addresses.to_slice hlim s.addresses_len.val 0#usize
        (by scalar_tac) (by scalar_tac)
    change ∃ s', (do
      let held ← (do
        let addresses ← Array.Insts.CoreConvertAsRefSlice.as_ref s.addresses
        Link.place4_loop s.addresses_len address addresses 0#usize)
      let (places, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.addresses
      if held < s.addresses_len then do
        let places1 ← close_up places held s.addresses_len
        let i ← s.addresses_len - 1#usize
        let places2 ← Slice.update places1 i address
        ok { s with addresses := as_mut_back places2 }
      else if s.addresses_len < Slice.len places then do
        let places1 ← Slice.update places s.addresses_len address
        let i1 ← s.addresses_len + 1#usize
        Link.rearm_arp Effect.Places.placesMem
          { s with addresses := as_mut_back places1, addresses_len := i1 }
      else ok { s with addresses := as_mut_back places }) = ok s' ∧ _
    simp only [LinkLayerState.array_as_ref_eq, LinkLayerState.array_as_mut_eq, hheld,
      Std.bind_ok, Std.uncurry_apply_pair]
    by_cases hlt : held < s.addresses_len
    · simp only [hlt, ↓reduceIte]
      have hlt' : held.val < s.addresses_len.val := hlt
      obtain ⟨pl1, hpl1, hpl1len⟩ := close_up_loop_ok s.addresses_len
        (s.addresses_len.val - 1 - held.val) s.addresses.to_slice held hlim hlt' rfl
      obtain ⟨i, hi, hiv⟩ := Library.sub_ok s.addresses_len 1#usize (by scalar_tac)
      obtain ⟨pl2, hpl2, _⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec pl1 i address (by scalar_tac))
      refine ⟨{ s with addresses := LinkLayerState.arrayMutBack s.addresses pl2 }, ?_,
        { hinv with addresses_len_le := hinv.addresses_len_le }, le_refl _⟩
      simp only [close_up, hpl1, hi, hpl2, Std.bind_ok]
    · simp only [hlt, ↓reduceIte]
      by_cases hroom : s.addresses_len < Slice.len s.addresses.to_slice
      · simp only [hroom, ↓reduceIte]
        have hroom' : s.addresses_len.val < s.addresses.to_slice.length := by
          have := Slice.len_val s.addresses.to_slice
          simp only [Slice.length]
          scalar_tac
        obtain ⟨pl1, hpl1, _⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.addresses.to_slice s.addresses_len address hroom')
        obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := s.addresses_len) (y := 1#usize) (by rw [h4] at hroom'; scalar_tac))
        obtain ⟨due, hdue⟩ := Effect.Interface.places_rearm_arp_ok
          { s with addresses := LinkLayerState.arrayMutBack s.addresses pl1, addresses_len := i1 }
        refine ⟨{ s with
                  addresses := LinkLayerState.arrayMutBack s.addresses pl1,
                  addresses_len := i1, arp_due := due }, ?_,
          { hinv with addresses_len_le := (show i1.val ≤ 4 by rw [h4] at hroom'; scalar_tac) },
          le_refl _⟩
        simp only [hpl1, hi1, hdue, Std.bind_ok]
      · simp only [hroom, ↓reduceIte]
        exact ⟨_, rfl, { hinv with addresses_len_le := hinv.addresses_len_le }, le_refl _⟩
  | Withdraw address =>
    unfold Link.address4 Link.withdraw4 Link.place4
    obtain ⟨s1, hs1, hs1inv, hs1owed⟩ := places_drop_owed_arp_ok_inv s address hinv
    have hlim : s1.addresses_len.val ≤ s1.addresses.to_slice.length := by
      rw [h4]; exact hs1inv.addresses_len_le
    obtain ⟨at_, hat, hatle⟩ :=
      place4_loop_ok s1.addresses_len address s1.addresses.to_slice hlim s1.addresses_len.val 0#usize
        (by scalar_tac) (by scalar_tac)
    simp only [hs1, Std.bind_ok]
    change ∃ s', (do
      let at_ ← (do
        let addresses ← Array.Insts.CoreConvertAsRefSlice.as_ref s1.addresses
        Link.place4_loop s1.addresses_len address addresses 0#usize)
      if at_ = s1.addresses_len then ok s1
      else do
        let (places, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s1.addresses
        let places1 ← close_up places at_ s1.addresses_len
        let i ← s1.addresses_len - 1#usize
        let places2 ← Slice.update places1 i 0#u32
        Link.rearm_arp Effect.Places.placesMem
          { s1 with addresses := as_mut_back places2, addresses_len := i }) = ok s' ∧ _
    simp only [LinkLayerState.array_as_ref_eq, hat, Std.bind_ok]
    by_cases heq : at_ = s1.addresses_len
    · simp only [heq, ↓reduceIte]
      exact ⟨s1, rfl, hs1inv, hs1owed⟩
    · simp only [heq, ↓reduceIte, LinkLayerState.array_as_mut_eq, Std.bind_ok,
        Std.uncurry_apply_pair]
      have hlt' : at_.val < s1.addresses_len.val := by
        have hne : at_.val ≠ s1.addresses_len.val := fun h => heq (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨pl1, hpl1, hpl1len⟩ := close_up_loop_ok s1.addresses_len
        (s1.addresses_len.val - 1 - at_.val) s1.addresses.to_slice at_ hlim hlt' rfl
      obtain ⟨i, hi, hiv⟩ := Library.sub_ok s1.addresses_len 1#usize (by scalar_tac)
      obtain ⟨pl2, hpl2, _⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec pl1 i 0#u32 (by scalar_tac))
      obtain ⟨due, hdue⟩ := Effect.Interface.places_rearm_arp_ok
        { s1 with addresses := LinkLayerState.arrayMutBack s1.addresses pl2, addresses_len := i }
      refine ⟨{ s1 with
                addresses := LinkLayerState.arrayMutBack s1.addresses pl2,
                addresses_len := i, arp_due := due }, ?_,
        { hs1inv with addresses_len_le := (show i.val ≤ 4 by have := hs1inv.addresses_len_le; scalar_tac) },
        hs1owed⟩
      simp only [close_up, hpl1, hi, hpl2, hdue, Std.bind_ok]

end RouterProofs.Top
