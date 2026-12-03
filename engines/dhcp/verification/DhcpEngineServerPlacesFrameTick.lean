import DhcpEngineServerPlacesFrame

/-! # The clock's unmarks change only the places arena

`Server::unmark_expired`, `Server::unmark_ended_offers` and
`Server::unmark_probation_over` (`engines/dhcp/src/server/upkeep.rs`), which
`Server::tick` runs as the clock moves on, mark places and write nothing
else: each run that returns leaves every field but `arenas.places` as it was
(`PlacesOnly`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerPlacesFrame

namespace DhcpServerPlacesFrameTick

variable {M B O D Pl J : Type}

private theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {t : β}
    (h : (x >>= f) = ok t) : ∃ a, x = ok a ∧ f a = ok t := by
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp [vis_not_ok] at h
  | div => simp at h

theorem unmark_expired_loop_frame (inst : server.Memory M B O D Pl J) (before_s now_s : U64) :
    ∀ n (s : server.Server M B O D Pl J) (i10 : Usize), s.bindings_len.val - i10.val = n →
      ∀ r, server.upkeep.Server.unmark_expired_loop inst s.now_ms
        s.bindings_len s.offers_len s.declined_len
        s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes
        s.config.subnets s.config.recognized s.config.host
        s.config.default_lease s.config.maximum_lease
        s.config.lease_requests s.config.offer_hold_ms
        s.config.decline_probation_s s.config.unicast
        s.config.boot_server s.config.server_name s.config.boot_file
        s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas before_s now_s i10 = ok r →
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
    rw [server.upkeep.Server.unmark_expired_loop] at h
    have hlt : ¬ (i10 < s.bindings_len) := fun h' => by
      have : i10.val < s.bindings_len.val := h'
      omega
    simp only [hlt, ↓reduceIte, ok.injEq] at h
    exact ⟨s.arenas.places, h.symm⟩
  | succ n ih =>
    intro s i10 hn r h
    rw [server.upkeep.Server.unmark_expired_loop] at h
    have hlt : i10 < s.bindings_len := by
      show i10.val < s.bindings_len.val
      omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨b1, -, h⟩ := bind_eq_ok h
    obtain ⟨b2, -, h⟩ := bind_eq_ok h
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    -- the step either marks one binding's address or leaves everything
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
      split at ht
      · obtain ⟨self, hself, ht⟩ := bind_eq_ok ht
        simp only [ok.injEq] at ht
        exact ⟨self, mark_frame inst _ self _ _ hself, ht.symm⟩
      · simp only [ok.injEq] at ht
        exact ⟨s, ⟨s.arenas.places, rfl⟩, ht.symm⟩
    obtain ⟨s1, ⟨p1, rfl⟩, rfl⟩ := hstep
    dsimp only at h
    obtain ⟨i21, hi21, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i10) (y := 1#usize) (by scalar_tac))
    rw [hi2, ok.injEq] at hi21
    subst hi21
    have hn' : s.bindings_len.val - i2.val = n := by simp at hi2v; omega
    obtain ⟨p, rfl⟩ := ih { s with arenas := { s.arenas with places := p1 } } i2 hn' r h
    exact ⟨p, rfl⟩

theorem unmark_expired_frame (inst : server.Memory M B O D Pl J)
    (s s' : server.Server M B O D Pl J) (before_s now_s : U64)
    (h : server.upkeep.Server.unmark_expired inst s before_s now_s = ok s') :
    PlacesOnly s s' := by
  unfold server.upkeep.Server.unmark_expired at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨p, rfl⟩ := unmark_expired_loop_frame inst before_s now_s _ s 0#usize rfl r hr
  refine ⟨p, ?_⟩
  have h' : (ok { s with arenas := { s.arenas with places := p } } :
      Result (server.Server M B O D Pl J)) = ok s' := h
  rw [ok.injEq] at h'
  exact h'.symm

theorem unmark_ended_offers_loop_frame (inst : server.Memory M B O D Pl J) (now_ms : U64) :
    ∀ n (s : server.Server M B O D Pl J) (i10 : Usize), s.offers_len.val - i10.val = n →
      ∀ r, server.upkeep.Server.unmark_ended_offers_loop inst s.now_ms
        s.bindings_len s.offers_len s.declined_len
        s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes
        s.config.subnets s.config.recognized s.config.host
        s.config.default_lease s.config.maximum_lease
        s.config.lease_requests s.config.offer_hold_ms
        s.config.decline_probation_s s.config.unicast
        s.config.boot_server s.config.server_name s.config.boot_file
        s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas now_ms i10 = ok r →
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
    rw [server.upkeep.Server.unmark_ended_offers_loop] at h
    have hlt : ¬ (i10 < s.offers_len) := fun h' => by
      have : i10.val < s.offers_len.val := h'
      omega
    simp only [hlt, ↓reduceIte, ok.injEq] at h
    exact ⟨s.arenas.places, h.symm⟩
  | succ n ih =>
    intro s i10 hn r h
    rw [server.upkeep.Server.unmark_ended_offers_loop] at h
    have hlt : i10 < s.offers_len := by
      show i10.val < s.offers_len.val
      omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨o1, -, h⟩ := bind_eq_ok h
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
      split at ht
      · obtain ⟨self, hself, ht⟩ := bind_eq_ok ht
        simp only [ok.injEq] at ht
        exact ⟨self, mark_frame inst _ self _ _ hself, ht.symm⟩
      · simp only [ok.injEq] at ht
        exact ⟨s, ⟨s.arenas.places, rfl⟩, ht.symm⟩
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

theorem unmark_ended_offers_frame (inst : server.Memory M B O D Pl J)
    (s s' : server.Server M B O D Pl J) (now_ms : U64)
    (h : server.upkeep.Server.unmark_ended_offers inst s now_ms = ok s') :
    PlacesOnly s s' := by
  unfold server.upkeep.Server.unmark_ended_offers at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨p, rfl⟩ := unmark_ended_offers_loop_frame inst now_ms _ s 0#usize rfl r hr
  refine ⟨p, ?_⟩
  have h' : (ok { s with arenas := { s.arenas with places := p } } :
      Result (server.Server M B O D Pl J)) = ok s' := h
  rw [ok.injEq] at h'
  exact h'.symm

theorem unmark_probation_over_loop_frame (inst : server.Memory M B O D Pl J) (now_s : U64)
    (probation : Option U64) :
    ∀ n (s : server.Server M B O D Pl J) (i10 : Usize), s.declined_len.val - i10.val = n →
      ∀ r, server.upkeep.Server.unmark_probation_over_loop inst s.now_ms
        s.bindings_len s.offers_len s.declined_len
        s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes
        s.config.subnets s.config.recognized s.config.host
        s.config.default_lease s.config.maximum_lease
        s.config.lease_requests s.config.offer_hold_ms
        s.config.decline_probation_s s.config.unicast
        s.config.boot_server s.config.server_name s.config.boot_file
        s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas now_s probation i10 = ok r →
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
    rw [server.upkeep.Server.unmark_probation_over_loop] at h
    have hlt : ¬ (i10 < s.declined_len) := fun h' => by
      have : i10.val < s.declined_len.val := h'
      omega
    simp only [hlt, ↓reduceIte, ok.injEq] at h
    exact ⟨s.arenas.places, h.symm⟩
  | succ n ih =>
    intro s i10 hn r h
    rw [server.upkeep.Server.unmark_probation_over_loop] at h
    have hlt : i10 < s.declined_len := by
      show i10.val < s.declined_len.val
      omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨d2, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    -- the step either marks one declined address or leaves everything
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
        exact ⟨self, mark_frame inst _ self _ _ hself, ht.symm⟩
    obtain ⟨s1, ⟨p1, rfl⟩, rfl⟩ := hstep
    dsimp only at h
    obtain ⟨i21, hi21, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i10) (y := 1#usize) (by scalar_tac))
    rw [hi2, ok.injEq] at hi21
    subst hi21
    have hn' : s.declined_len.val - i2.val = n := by simp at hi2v; omega
    obtain ⟨p, rfl⟩ := ih { s with arenas := { s.arenas with places := p1 } } i2 hn' r h
    exact ⟨p, rfl⟩

theorem unmark_probation_over_frame (inst : server.Memory M B O D Pl J)
    (s s' : server.Server M B O D Pl J) (now_s : U64) (probation : Option U64)
    (h : server.upkeep.Server.unmark_probation_over inst s now_s probation = ok s') :
    PlacesOnly s s' := by
  unfold server.upkeep.Server.unmark_probation_over at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨p, rfl⟩ := unmark_probation_over_loop_frame inst now_s probation _ s 0#usize rfl r hr
  refine ⟨p, ?_⟩
  have h' : (ok { s with arenas := { s.arenas with places := p } } :
      Result (server.Server M B O D Pl J)) = ok s' := h
  rw [ok.injEq] at h'
  exact h'.symm

end DhcpServerPlacesFrameTick
