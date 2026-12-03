import DhcpEngineServerPlacesUnmark
import DhcpEngineServerTableD

/-! # Holding an offer, and the first free address, on a well-formed places arena

`Server::hold` (`engines/dhcp/src/server/receive.rs`) unmarks the offers the
new one replaces (`Server::unmark_replaced`) and marks the new offer's
address `Held`; `Server::first_free` (`engines/dhcp/src/server/upkeep.rs`)
reads the head of the pool's fresh list, else of its reused list
(`places::take`). On a lawful, well-formed places arena (`PlacesLawful`,
`PlacesOk`) each returns, and the marks keep the arena well formed
(`mark_held_ok`, `unmark_replaced_ok`, `first_free_ok`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpServerPlacesHeld
open DhcpServerView DhcpServerPlacesLinks DhcpServerPlacesUnmark
open server.places

variable {M B O D Pl J : Type}

theorem bump_held_spec (pl : Slice Place) (i : Usize) (hi : i.val < pl.length)
    (h : Linked pl.val) :
    bump pl i .Held ⦃ pl' => pl'.length = pl.length ∧ Linked pl'.val ⦄ := by
  have hp := linked_get h i.val hi
  unfold bump
  step*
  all_goals
    subst_vars
    exact ⟨Slice.set_length _ _ _, linked_set h _ _ hp⟩

theorem places_mark_held_spec (pl : Slice Place) (pools : Slice server.config.Pool)
    (heads : Usize) (a : U32) (h : Linked pl.val) (hsum : poolSum pools.val ≤ heads.val)
    (hlen : heads.val + 2 * pools.val.length ≤ pl.length) :
    server.places.mark pl pools heads a .Held
      ⦃ pl' => pl'.length = pl.length ∧ Linked pl'.val ⦄ := by
  have hmax : pl.length ≤ Usize.max := pl.property
  unfold server.places.mark
  step*
  obtain ⟨hr, hp⟩ := o_post found (by assumption)
  have b := bump_held_spec pl found.row (by omega) h
  step*
  have := settle_spec places1 heads found (by omega) (by omega) places1_post1
  step*

/-- Marking an address `Held` returns on a well-formed places arena, changes only the
places, and keeps them well formed. -/
theorem mark_held_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (s : server.Server M B O D Pl J) (a : U32) (hok : PlacesOk inst s) :
    ∃ p, server.upkeep.Server.mark inst s a .Held =
        ok { s with arenas := { s.arenas with places := p } } ∧
      PlacesOk inst { s with arenas := { s.arenas with places := p } } := by
  obtain ⟨sl, back, hr, hmu, hback⟩ := hpl s.arenas.places
  have hv : placesOf inst s = sl.val := by simp [placesOf, viewOf, hr]
  have hmax : sl.length ≤ Usize.max := sl.property
  obtain ⟨pl', hpl', hlen', hlink'⟩ := Library.ok_of_spec
    (places_mark_held_spec sl s.config.pools s.heads a
    (hv ▸ hok.links) hok.sum (by have := hok.len; rw [hv] at this; exact this))
  unfold server.upkeep.Server.mark
  rw [hmu, bind_pair, hpl', bind_ok]
  have hv' : viewOf inst.coreconvertAsRefSelf_PlacesSlicePlaceInst (back pl') = pl'.val := by
    simp [viewOf, hback pl' hlen']
  refine ⟨back pl', rfl, ⟨hok.sum, ?_, ?_⟩⟩
  · show _ ≤ (placesOf inst _).length
    simp only [placesOf, hv']
    have := hok.len; rw [hv] at this
    simp only [Slice.length] at hlen'
    omega
  · show Linked (placesOf inst _)
    simp only [placesOf, hv']
    exact hlink'

theorem replaced_total (o : server.Offer) (pool : Usize) (key : server.Key) (a : U32)
    (ho : o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∃ b, server.table.replaced o pool key a = ok b := by
  unfold server.table.replaced
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  exact ⟨_, DhcpServerTableD.same_key_spec o.key key ho hk⟩

theorem unmark_replaced_loop_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (hof : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
      inst.coreconvertAsMutSelf_OffersSliceOfferInst) (offer : server.Offer)
    (hk : offer.key.length.val ≤ 255) :
    ∀ n (s : server.Server M B O D Pl J) (i10 : Usize), s.offers_len.val - i10.val = n →
      s.offers_len.val ≤
        (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).length →
      (∀ o ∈ (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).take
        s.offers_len.val, o.key.length.val ≤ 255) →
      PlacesOk inst s →
      ∃ p, server.upkeep.Server.unmark_replaced_loop inst s.now_ms
        s.bindings_len s.offers_len s.declined_len
        s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes
        s.config.subnets s.config.recognized s.config.host
        s.config.default_lease s.config.maximum_lease
        s.config.lease_requests s.config.offer_hold_ms
        s.config.decline_probation_s s.config.unicast
        s.config.boot_server s.config.server_name s.config.boot_file
        s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas offer i10
        = ok (s.now_ms, s.bindings_len, s.offers_len, s.declined_len,
        s.declined_outside_max, s.heads, s.config.pools, s.config.values,
        s.config.explicit, s.config.clients, s.config.classes,
        s.config.subnets, s.config.recognized, s.config.host,
        s.config.default_lease, s.config.maximum_lease,
        s.config.lease_requests, s.config.offer_hold_ms,
        s.config.decline_probation_s, s.config.unicast,
        s.config.boot_server, s.config.server_name, s.config.boot_file,
        s.config.client_id_bytes_max, s.config.vendor_items,
        s.config.hardware_clients_max, { s.arenas with places := p }) ∧
      PlacesOk inst { s with arenas := { s.arenas with places := p } } := by
  intro n
  induction n with
  | zero =>
    intro s i10 hn hlen hrows hok
    rw [server.upkeep.Server.unmark_replaced_loop]
    have hlt : ¬ (i10 < s.offers_len) := fun h' => by
      have : i10.val < s.offers_len.val := h'
      omega
    simp only [hlt, ↓reduceIte]
    exact ⟨s.arenas.places, rfl, hok⟩
  | succ n ih =>
    intro s i10 hn hlen hrows hok
    rw [server.upkeep.Server.unmark_replaced_loop]
    have hlt : i10 < s.offers_len := by
      show i10.val < s.offers_len.val
      omega
    obtain ⟨sl, back, hr, -, -⟩ := hof s.arenas.offers
    have hv : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = sl.val := by
      simp [viewOf, hr]
    rw [hv] at hlen hrows
    have hidx : Slice.index_usize sl i10 = ok sl.val[i10.val] :=
      iu_eq _ _ (by simp only [Slice.length]; omega)
    have hmem : sl.val[i10.val] ∈ sl.val.take s.offers_len.val :=
      List.mem_iff_getElem.2 ⟨i10.val, by simp; omega, by simp⟩
    obtain ⟨b, hb⟩ := replaced_total sl.val[i10.val] offer.pool offer.key offer.address
      (hrows _ hmem) hk
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i10) (y := 1#usize) (by scalar_tac))
    have hn' : s.offers_len.val - i2.val = n := by simp at hi2v; omega
    simp only [hlt, ↓reduceIte, hr, bind_ok, hidx, hb]
    split
    · obtain ⟨p1, hm, hok1⟩ := mark_ok inst hpl s sl.val[i10.val].address _ (Or.inl rfl) hok
      simp only [hm, bind_ok, hi2]
      obtain ⟨p, hp, hokp⟩ := ih { s with arenas := { s.arenas with places := p1 } } i2 hn'
        (by rw [hv]; exact hlen) (by rw [hv]; exact hrows) hok1
      exact ⟨p, hp, hokp⟩
    · simp only [bind_ok, hi2]
      exact ih s i2 hn' (by rw [hv]; exact hlen) (by rw [hv]; exact hrows) hok

/-- Unmarking the offers a new offer replaces returns on a well-formed places arena,
changes only the places, and keeps them well formed. -/
theorem unmark_replaced_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (hof : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
      inst.coreconvertAsMutSelf_OffersSliceOfferInst)
    (s : server.Server M B O D Pl J) (offer : server.Offer) (hk : offer.key.length.val ≤ 255)
    (hlen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).length)
    (hrows : ∀ o ∈ (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).take
      s.offers_len.val, o.key.length.val ≤ 255)
    (hok : PlacesOk inst s) :
    ∃ p, server.upkeep.Server.unmark_replaced inst s offer =
        ok { s with arenas := { s.arenas with places := p } } ∧
      PlacesOk inst { s with arenas := { s.arenas with places := p } } := by
  obtain ⟨p, hp, hokp⟩ :=
    unmark_replaced_loop_ok inst hpl hof offer hk _ s 0#usize rfl hlen hrows hok
  refine ⟨p, ?_, hokp⟩
  unfold server.upkeep.Server.unmark_replaced
  simp only [hp, bind_ok]
  rfl

theorem first_of_ok (pl : Slice Place) (head : Usize) (hh : head.val < pl.length)
    (h : Linked pl.val) : ∃ o, first_of pl head = ok o := by
  unfold first_of
  rw [iu_eq pl head hh, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · have hn := (linked_get h head.val hh).2
    rw [iu_eq pl _ hn, bind_ok]
    exact ⟨_, rfl⟩

/-- `places::take` returns for every pool of a well-formed places arena. -/
theorem take_ok (pl : Slice Place) (pools : Slice server.config.Pool) (heads pool : Usize)
    (hp : pool.val < pools.val.length) (h : Linked pl.val)
    (hlen : heads.val + 2 * pools.val.length ≤ pl.length) :
    ∃ o, server.places.take pl heads pool = ok o := by
  have hmax : pl.length ≤ Usize.max := pl.property
  unfold server.places.take
  obtain ⟨head, hhead, hheadv⟩ := Library.ok_of_spec
    (fresh_head_spec heads pool (by omega))
  rw [hhead, bind_ok]
  obtain ⟨o, ho⟩ := first_of_ok pl head (by omega) h
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := head) (y := 1#usize) (by scalar_tac))
    simp only [hi, bind_ok]
    exact first_of_ok pl i (by simp at hiv; omega) h
  | some _ => exact ⟨_, rfl⟩

/-- `Server::first_free` returns for every pool of a well-formed places arena. -/
theorem first_free_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (s : server.Server M B O D Pl J) (hok : PlacesOk inst s) (pool : Usize)
    (hp : pool.val < s.config.pools.val.length) :
    ∃ o, server.upkeep.Server.first_free inst s pool = ok o := by
  obtain ⟨sl, back, hr, -, -⟩ := hpl s.arenas.places
  have hv : placesOf inst s = sl.val := by simp [placesOf, viewOf, hr]
  unfold server.upkeep.Server.first_free
  rw [hr, bind_ok]
  exact take_ok sl s.config.pools s.heads pool hp (hv ▸ hok.links)
    (by have := hok.len; rw [hv] at this; exact this)

end DhcpServerPlacesHeld
