import DhcpEngineServerPlacesLinks
import DhcpEngineServerView

/-! # The clock's unmarks return on a well-formed places arena

`Server::unmark_expired`, `Server::unmark_ended_offers` and
`Server::unmark_probation_over` (`engines/dhcp/src/server/upkeep.rs`), which
`Server::tick` runs as the clock moves on, return from every state whose
places arena is lawful (`PlacesLawful`) and well formed (`PlacesOk`), keep it
well formed, and write nothing but the places (`unmark_expired_ok`,
`unmark_ended_offers_ok`, `unmark_probation_over_ok`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpServerPlacesUnmark
open DhcpServerView DhcpServerPlacesLinks

variable {M B O D Pl J : Type}

/-- The places a server reads. -/
def placesOf (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) :
    List server.places.Place :=
  viewOf inst.coreconvertAsRefSelf_PlacesSlicePlaceInst s.arenas.places

/-- The places arena holds a row for every pool address before the heads, two list heads
per pool after them, and every row's links point at rows of the arena. -/
structure PlacesOk (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) :
    Prop where
  sum : poolSum s.config.pools.val ≤ s.heads.val
  len : s.heads.val + 2 * s.config.pools.val.length ≤ (placesOf inst s).length
  links : Linked (placesOf inst s)

theorem PlacesOk.congr {inst : server.Memory M B O D Pl J} {s s' : server.Server M B O D Pl J}
    (h : PlacesOk inst s) (hc : s'.config = s.config) (hh : s'.heads = s.heads)
    (hp : s'.arenas.places = s.arenas.places) : PlacesOk inst s' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [placesOf, hc, hh, hp] at * <;> assumption

/-- The places arena's `as_ref` and `as_mut` agree. -/
abbrev PlacesLawful (inst : server.Memory M B O D Pl J) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
    inst.coreconvertAsMutSelf_PlacesSlicePlaceInst

theorem bind_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

theorem mark_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (s : server.Server M B O D Pl J) (a : U32) (m : server.places.Mark) (hm : Unmark m)
    (hok : PlacesOk inst s) :
    ∃ p, server.upkeep.Server.mark inst s a m =
        ok { s with arenas := { s.arenas with places := p } } ∧
      PlacesOk inst { s with arenas := { s.arenas with places := p } } := by
  obtain ⟨sl, back, hr, hmu, hback⟩ := hpl s.arenas.places
  have hv : placesOf inst s = sl.val := by simp [placesOf, viewOf, hr]
  have hmax : sl.length ≤ Usize.max := sl.property
  obtain ⟨pl', hpl', hlen', hlink'⟩ := Library.ok_of_spec
    (places_mark_spec sl s.config.pools s.heads a m hm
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

theorem active_ok (b : server.Binding) (t : U64) : ∃ x, server.table.active b t = ok x := by
  unfold server.table.active
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- `probation_over` returns on a row not marked after `now`. -/
theorem probation_over_total (d : server.Declined) (now : U64) (probation : Option U64)
    (h : d.at_s.val ≤ now.val) :
    ∃ b, server.table.probation_over d now probation = ok b := by
  unfold server.table.probation_over
  cases probation with
  | none => exact ⟨_, rfl⟩
  | some p =>
    obtain ⟨z, hz, -⟩ := Library.ok_of_spec (U64.sub_spec (x := now) (y := d.at_s) (by scalar_tac))
    simp only [hz, bind_ok]
    exact ⟨_, rfl⟩

theorem unmark_ended_offers_loop_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (hof : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
      inst.coreconvertAsMutSelf_OffersSliceOfferInst) (now_ms : U64) :
    ∀ n (s : server.Server M B O D Pl J) (i10 : Usize), s.offers_len.val - i10.val = n →
      s.offers_len.val ≤
        (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).length →
      PlacesOk inst s →
      ∃ p, server.upkeep.Server.unmark_ended_offers_loop inst s.now_ms
        s.bindings_len s.offers_len s.declined_len
        s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes
        s.config.subnets s.config.recognized s.config.host
        s.config.default_lease s.config.maximum_lease
        s.config.lease_requests s.config.offer_hold_ms
        s.config.decline_probation_s s.config.unicast
        s.config.boot_server s.config.server_name s.config.boot_file
        s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas now_ms i10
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
    intro s i10 hn hlen hok
    rw [server.upkeep.Server.unmark_ended_offers_loop]
    have hlt : ¬ (i10 < s.offers_len) := fun h' => by
      have : i10.val < s.offers_len.val := h'
      omega
    simp only [hlt, ↓reduceIte]
    exact ⟨s.arenas.places, rfl, hok⟩
  | succ n ih =>
    intro s i10 hn hlen hok
    rw [server.upkeep.Server.unmark_ended_offers_loop]
    have hlt : i10 < s.offers_len := by
      show i10.val < s.offers_len.val
      omega
    obtain ⟨sl, back, hr, -, -⟩ := hof s.arenas.offers
    have hv : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = sl.val := by
      simp [viewOf, hr]
    rw [hv] at hlen
    have hidx : Slice.index_usize sl i10 = ok sl.val[i10.val] :=
      iu_eq _ _ (by simp only [Slice.length]; omega)
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i10) (y := 1#usize) (by scalar_tac))
    have hn' : s.offers_len.val - i2.val = n := by simp at hi2v; omega
    simp only [hlt, ↓reduceIte, hr, bind_ok, hidx]
    split
    · obtain ⟨p1, hm, hok1⟩ := mark_ok inst hpl s sl.val[i10.val].address _ (Or.inl rfl) hok
      simp only [hm, bind_ok, hi2]
      obtain ⟨p, hp, hokp⟩ := ih { s with arenas := { s.arenas with places := p1 } } i2 hn'
        (by rw [hv]; exact hlen) hok1
      exact ⟨p, hp, hokp⟩
    · simp only [bind_ok, hi2]
      exact ih s i2 hn' (by rw [hv]; exact hlen) hok

theorem unmark_expired_loop_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (hbi : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      inst.coreconvertAsMutSelf_BindingsSliceBindingInst) (before_s now_s : U64) :
    ∀ n (s : server.Server M B O D Pl J) (i10 : Usize), s.bindings_len.val - i10.val = n →
      s.bindings_len.val ≤
        (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings).length →
      PlacesOk inst s →
      ∃ p, server.upkeep.Server.unmark_expired_loop inst s.now_ms
        s.bindings_len s.offers_len s.declined_len
        s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes
        s.config.subnets s.config.recognized s.config.host
        s.config.default_lease s.config.maximum_lease
        s.config.lease_requests s.config.offer_hold_ms
        s.config.decline_probation_s s.config.unicast
        s.config.boot_server s.config.server_name s.config.boot_file
        s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas before_s now_s i10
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
    intro s i10 hn hlen hok
    rw [server.upkeep.Server.unmark_expired_loop]
    have hlt : ¬ (i10 < s.bindings_len) := fun h' => by
      have : i10.val < s.bindings_len.val := h'
      omega
    simp only [hlt, ↓reduceIte]
    exact ⟨s.arenas.places, rfl, hok⟩
  | succ n ih =>
    intro s i10 hn hlen hok
    rw [server.upkeep.Server.unmark_expired_loop]
    have hlt : i10 < s.bindings_len := by
      show i10.val < s.bindings_len.val
      omega
    obtain ⟨sl, back, hr, -, -⟩ := hbi s.arenas.bindings
    have hv : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings =
        sl.val := by
      simp [viewOf, hr]
    rw [hv] at hlen
    have hidx : Slice.index_usize sl i10 = ok sl.val[i10.val] :=
      iu_eq _ _ (by simp only [Slice.length]; omega)
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i10) (y := 1#usize) (by scalar_tac))
    have hn' : s.bindings_len.val - i2.val = n := by simp at hi2v; omega
    simp only [hlt, ↓reduceIte, hr, bind_ok, hidx]
    obtain ⟨b1, hb1⟩ := active_ok sl.val[i10.val] before_s
    obtain ⟨b2, hb2⟩ := active_ok sl.val[i10.val] now_s
    simp only [hb1, hb2, bind_ok]
    split
    · obtain ⟨p1, hm, hok1⟩ := mark_ok inst hpl s sl.val[i10.val].address _
        (Or.inr (Or.inl rfl)) hok
      simp only [hm, bind_ok, hi2]
      obtain ⟨p, hp, hokp⟩ := ih { s with arenas := { s.arenas with places := p1 } } i2 hn'
        (by rw [hv]; exact hlen) hok1
      exact ⟨p, hp, hokp⟩
    · simp only [bind_ok, hi2]
      exact ih s i2 hn' (by rw [hv]; exact hlen) hok

theorem unmark_probation_over_loop_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (hde : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst) (now_s : U64) (probation : Option U64) :
    ∀ n (s : server.Server M B O D Pl J) (i10 : Usize), s.declined_len.val - i10.val = n →
      s.declined_len.val ≤
        (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).length →
      PlacesOk inst s →
      (∀ d ∈ (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).take
        s.declined_len.val, d.at_s.val ≤ now_s.val) →
      ∃ p, server.upkeep.Server.unmark_probation_over_loop inst s.now_ms
        s.bindings_len s.offers_len s.declined_len
        s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes
        s.config.subnets s.config.recognized s.config.host
        s.config.default_lease s.config.maximum_lease
        s.config.lease_requests s.config.offer_hold_ms
        s.config.decline_probation_s s.config.unicast
        s.config.boot_server s.config.server_name s.config.boot_file
        s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas now_s probation i10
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
    intro s i10 hn hlen hok hat
    rw [server.upkeep.Server.unmark_probation_over_loop]
    have hlt : ¬ (i10 < s.declined_len) := fun h' => by
      have : i10.val < s.declined_len.val := h'
      omega
    simp only [hlt, ↓reduceIte]
    exact ⟨s.arenas.places, rfl, hok⟩
  | succ n ih =>
    intro s i10 hn hlen hok hat
    rw [server.upkeep.Server.unmark_probation_over_loop]
    have hlt : i10 < s.declined_len := by
      show i10.val < s.declined_len.val
      omega
    obtain ⟨sl, back, hr, -, -⟩ := hde s.arenas.declined
    have hv : viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined =
        sl.val := by
      simp [viewOf, hr]
    rw [hv] at hlen
    have hidx : Slice.index_usize sl i10 = ok sl.val[i10.val] :=
      iu_eq _ _ (by simp only [Slice.length]; omega)
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i10) (y := 1#usize) (by scalar_tac))
    have hn' : s.declined_len.val - i2.val = n := by simp at hi2v; omega
    simp only [hlt, ↓reduceIte, hr, bind_ok, hidx]
    rw [hv] at hat
    obtain ⟨b, hb⟩ := probation_over_total sl.val[i10.val] now_s probation
      (hat _ (List.mem_iff_getElem.2 ⟨i10.val, by simp; omega, by simp⟩))
    simp only [hb, bind_ok]
    split
    · obtain ⟨p1, hm, hok1⟩ := mark_ok inst hpl s sl.val[i10.val].address _
        (Or.inr (Or.inr rfl)) hok
      simp only [hm, bind_ok, hi2]
      obtain ⟨p, hp, hokp⟩ := ih { s with arenas := { s.arenas with places := p1 } } i2 hn'
        (by rw [hv]; exact hlen) hok1 (by rw [hv]; exact hat)
      exact ⟨p, hp, hokp⟩
    · simp only [bind_ok, hi2]
      exact ih s i2 hn' (by rw [hv]; exact hlen) hok (by rw [hv]; exact hat)

theorem unmark_expired_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (hbi : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      inst.coreconvertAsMutSelf_BindingsSliceBindingInst)
    (s : server.Server M B O D Pl J) (before_s now_s : U64)
    (hlen : s.bindings_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings).length)
    (hok : PlacesOk inst s) :
    ∃ p, server.upkeep.Server.unmark_expired inst s before_s now_s =
        ok { s with arenas := { s.arenas with places := p } } ∧
      PlacesOk inst { s with arenas := { s.arenas with places := p } } := by
  obtain ⟨p, hp, hokp⟩ := unmark_expired_loop_ok inst hpl hbi before_s now_s _ s 0#usize rfl
    hlen hok
  refine ⟨p, ?_, hokp⟩
  unfold server.upkeep.Server.unmark_expired
  simp only [hp, bind_ok]
  rfl

theorem unmark_ended_offers_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (hof : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
      inst.coreconvertAsMutSelf_OffersSliceOfferInst)
    (s : server.Server M B O D Pl J) (now_ms : U64)
    (hlen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).length)
    (hok : PlacesOk inst s) :
    ∃ p, server.upkeep.Server.unmark_ended_offers inst s now_ms =
        ok { s with arenas := { s.arenas with places := p } } ∧
      PlacesOk inst { s with arenas := { s.arenas with places := p } } := by
  obtain ⟨p, hp, hokp⟩ := unmark_ended_offers_loop_ok inst hpl hof now_ms _ s 0#usize rfl hlen hok
  refine ⟨p, ?_, hokp⟩
  unfold server.upkeep.Server.unmark_ended_offers
  simp only [hp, bind_ok]
  rfl

theorem unmark_probation_over_ok (inst : server.Memory M B O D Pl J) (hpl : PlacesLawful inst)
    (hde : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst)
    (s : server.Server M B O D Pl J) (now_s : U64) (probation : Option U64)
    (hlen : s.declined_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).length)
    (hok : PlacesOk inst s)
    (hat : ∀ d ∈ (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).take
      s.declined_len.val, d.at_s.val ≤ now_s.val) :
    ∃ p, server.upkeep.Server.unmark_probation_over inst s now_s probation =
        ok { s with arenas := { s.arenas with places := p } } ∧
      PlacesOk inst { s with arenas := { s.arenas with places := p } } := by
  obtain ⟨p, hp, hokp⟩ :=
    unmark_probation_over_loop_ok inst hpl hde now_s probation _ s 0#usize rfl hlen hok hat
  refine ⟨p, ?_, hokp⟩
  unfold server.upkeep.Server.unmark_probation_over
  simp only [hp, bind_ok]
  rfl

end DhcpServerPlacesUnmark
