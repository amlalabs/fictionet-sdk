import DhcpEngineServerInv

/-! # Marking places changes only the places arena

`Server::mark` (`engines/dhcp/src/server/upkeep.rs`) and
`Server::unmark_replaced`, which marks the addresses of the offers a new
offer replaces, write only `arenas.places`: every other field of the server
is as it was. `Inv`, `offersOf` and `dbOf` read none of the places, so they
carry over (`inv_places`, `offersOf_places`, `dbOf_places`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv

namespace DhcpServerPlacesFrame

variable {M B O D Pl J : Type}

/-- `s'` is `s` with only its places arena changed. -/
def PlacesOnly (s s' : server.Server M B O D Pl J) : Prop :=
  ∃ p, s' = { s with arenas := { s.arenas with places := p } }

private theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {t : β}
    (h : (x >>= f) = ok t) : ∃ a, x = ok a ∧ f a = ok t := by
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp [vis_not_ok] at h
  | div => simp at h

theorem PlacesOnly.trans {s s1 s2 : server.Server M B O D Pl J}
    (h1 : PlacesOnly s s1) (h2 : PlacesOnly s1 s2) : PlacesOnly s s2 := by
  obtain ⟨p1, rfl⟩ := h1
  obtain ⟨p2, rfl⟩ := h2
  exact ⟨p2, rfl⟩

theorem mark_frame (inst : server.Memory M B O D Pl J) (s s' : server.Server M B O D Pl J)
    (a : U32) (m : server.places.Mark) (h : server.upkeep.Server.mark inst s a m = ok s') :
    PlacesOnly s s' := by
  unfold server.upkeep.Server.mark at h
  obtain ⟨⟨x, back⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨y, -, h⟩ := bind_eq_ok h
  simp only [ok.injEq] at h
  exact ⟨_, h.symm⟩

theorem unmark_replaced_loop_frame (inst : server.Memory M B O D Pl J) (offer : server.Offer) :
    ∀ n (s : server.Server M B O D Pl J) (i10 : Usize), s.offers_len.val - i10.val = n →
      ∀ r, server.upkeep.Server.unmark_replaced_loop inst s.now_ms
        s.bindings_len s.offers_len s.declined_len
        s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes
        s.config.subnets s.config.recognized s.config.host
        s.config.default_lease s.config.maximum_lease
        s.config.lease_requests s.config.offer_hold_ms
        s.config.decline_probation_s s.config.unicast
        s.config.boot_server s.config.server_name s.config.boot_file
        s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas offer i10 = ok r →
      ∃ p, r = (s.now_ms, s.bindings_len, s.offers_len, s.declined_len,
        s.declined_outside_max, s.heads, s.config.pools, s.config.values,
        s.config.explicit, s.config.clients, s.config.classes,
        s.config.subnets, s.config.recognized, s.config.host,
        s.config.default_lease, s.config.maximum_lease,
        s.config.lease_requests, s.config.offer_hold_ms,
        s.config.decline_probation_s, s.config.unicast,
        s.config.boot_server, s.config.server_name, s.config.boot_file,
        s.config.client_id_bytes_max, s.config.vendor_items,
        s.config.hardware_clients_max, { s.arenas with places := p }) := by
  intro n
  induction n with
  | zero =>
    intro s i10 hn r h
    rw [server.upkeep.Server.unmark_replaced_loop] at h
    have hlt : ¬ (i10 < s.offers_len) := fun h' => by
      have : i10.val < s.offers_len.val := h'
      omega
    simp only [hlt, ↓reduceIte, ok.injEq] at h
    exact ⟨s.arenas.places, h.symm⟩
  | succ n ih =>
    intro s i10 hn r h
    rw [server.upkeep.Server.unmark_replaced_loop] at h
    have hlt : i10 < s.offers_len := by
      show i10.val < s.offers_len.val
      omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨o1, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    -- the step either marks one offer's address or leaves everything
    have hstep : ∃ s1 : server.Server M B O D Pl J, PlacesOnly s s1 ∧
        t = (s1.now_ms, s1.bindings_len, s1.offers_len, s1.declined_len,
          s1.declined_outside_max, s1.heads, s1.config.pools, s1.config.values,
          s1.config.explicit, s1.config.clients, s1.config.classes,
          s1.config.subnets, s1.config.recognized, s1.config.host,
          s1.config.default_lease, s1.config.maximum_lease,
          s1.config.lease_requests, s1.config.offer_hold_ms,
          s1.config.decline_probation_s, s1.config.unicast,
          s1.config.boot_server, s1.config.server_name, s1.config.boot_file,
          s1.config.client_id_bytes_max, s1.config.vendor_items,
          s1.config.hardware_clients_max, s1.arenas) := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at ht
        exact ⟨s, ⟨s.arenas.places, rfl⟩, ht.symm⟩
      | true =>
        simp only [↓reduceIte] at ht
        obtain ⟨self, hself, ht⟩ := bind_eq_ok ht
        simp only [ok.injEq] at ht
        refine ⟨self, ?_, ht.symm⟩
        have := mark_frame inst _ self _ _ hself
        exact this
    obtain ⟨s1, ⟨p1, rfl⟩, rfl⟩ := hstep
    dsimp only at h
    obtain ⟨i21, hi21, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i10) (y := 1#usize) (by scalar_tac))
    rw [hi2, ok.injEq] at hi21
    subst hi21
    have hn' : s.offers_len.val - i2.val = n := by simp at hi2v; omega
    obtain ⟨p, rfl⟩ := ih { s with arenas := { s.arenas with places := p1 } } i2 hn' r h
    exact ⟨p, rfl⟩

theorem unmark_replaced_frame (inst : server.Memory M B O D Pl J) (s s' : server.Server M B O D Pl J)
    (offer : server.Offer) (h : server.upkeep.Server.unmark_replaced inst s offer = ok s') :
    PlacesOnly s s' := by
  unfold server.upkeep.Server.unmark_replaced at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨p, rfl⟩ := unmark_replaced_loop_frame inst offer _ s 0#usize rfl r hr
  refine ⟨p, ?_⟩
  have h' : (ok { s with arenas := { s.arenas with places := p } } :
      Result (server.Server M B O D Pl J)) = ok s' := h
  rw [ok.injEq] at h'
  exact h'.symm

theorem inv_places {inst : server.Memory M B O D Pl J} {config : server.config.Config}
    {s s' : server.Server M B O D Pl J} (h : PlacesOnly s s') (inv : Inv inst config s) :
    Inv inst config s' := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨inv.cfg, inv.sound, inv.now, inv.blen, inv.olen, inv.dlen, inv.rows, inv.offers, inv.keys,
    inv.offerAddrs, inv.declAddrs, inv.declTimes, inv.joined, inv.outsideMax, inv.outsideRows⟩

theorem offersOf_places {inst : server.Memory M B O D Pl J} {s s' : server.Server M B O D Pl J}
    (h : PlacesOnly s s') : offersOf inst s' = offersOf inst s := by
  obtain ⟨p, rfl⟩ := h
  rfl

theorem dbOf_places {inst : server.Memory M B O D Pl J} {s s' : server.Server M B O D Pl J}
    (h : PlacesOnly s s') : dbOf inst s' = dbOf inst s := by
  obtain ⟨p, rfl⟩ := h
  rfl

theorem now_places {s s' : server.Server M B O D Pl J} (h : PlacesOnly s s') :
    s'.now_ms = s.now_ms ∧ s'.offers_len = s.offers_len ∧ s'.config = s.config ∧
      s'.arenas.offers = s.arenas.offers := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

end DhcpServerPlacesFrame
