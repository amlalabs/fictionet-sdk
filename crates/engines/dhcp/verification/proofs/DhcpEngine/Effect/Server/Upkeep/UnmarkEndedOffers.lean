import DhcpEngine.Record.Address
import Library
import DhcpEngine.Effect.Server.Upkeep.Mark
import CoreProofs.Lemmas.Loop.For

/-! # `upkeep::Server::unmark_ended_offers`, the one place proofs read it

`unmark_ended_offers s now_ms`: walks `0..s.offers_len` and calls
`mark o.address .Unheld` for every offer whose hold ended (`now_ms ≥ o.held_until_ms`).

Form: fold loop (`Loop.LoopFold` via `Loop.loopFold_iff`).
State: `s : Server` (only `s.arenas.places` changes; `s.offers_len` is preserved). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J : Type}

/-- One offer-row step of `unmark_ended_offers`. -/
inductive UnmarkEndedOffersStep (inst : server.Memory M B O D Pl J) (now_ms : U64) :
    Usize → server.Server M B O D Pl J → server.Server M B O D Pl J → Prop
  | ended {i : Usize} {rows : Slice server.Offer} {o : server.Offer}
      {s s' : server.Server M B O D Pl J}
      (view : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.arenas.offers = ok rows)
      (read : Slice.index_usize rows i = ok o)
      (is_ended : now_ms ≥ o.held_until_ms)
      (marked : server.upkeep.Server.mark inst s (num o.address) .Unheld = ok s') :
      UnmarkEndedOffersStep inst now_ms i s s'
  | held {i : Usize} {rows : Slice server.Offer} {o : server.Offer}
      {s : server.Server M B O D Pl J}
      (view : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.arenas.offers = ok rows)
      (read : Slice.index_usize rows i = ok o)
      (still_held : ¬ now_ms ≥ o.held_until_ms) :
      UnmarkEndedOffersStep inst now_ms i s s

private theorem UnmarkEndedOffersStep.offers_len_eq {inst : server.Memory M B O D Pl J}
    {now_ms : U64} {i : Usize} {s s' : server.Server M B O D Pl J}
    (h : UnmarkEndedOffersStep inst now_ms i s s') : s'.offers_len = s.offers_len := by
  match h with
  | .ended (marked := hm) .. =>
    match (mark_effect inst s _ .Unheld s').1 hm with
    | .marked .. => rfl
  | .held .. => rfl

private def unmarkEndedRun (inst : server.Memory M B O D Pl J) (n : Usize) (now_ms : U64)
    (s : server.Server M B O D Pl J) (i : Usize) : Result (server.Server M B O D Pl J) :=
  if s.offers_len = n then do
    let (i11, i12, i13, i14, i15, i16, s9, s10, s11, s12, s13, s14, c1, hc1,
      d2, d3, lr1, i17, o2, u1, i18, s15, s16, i19, vi1, i20, a1) ←
      server.upkeep.Server.unmark_ended_offers_loop inst s.now_ms s.bindings_len s.offers_len
        s.declined_len s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes s.config.subnets s.config.recognized
        s.config.host s.config.default_lease s.config.maximum_lease s.config.lease_requests
        s.config.offer_hold_ms s.config.decline_probation_s s.config.unicast s.config.boot_server
        s.config.server_name s.config.boot_file s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas now_ms i
    ok ({
      now_ms := i11, bindings_len := i12, offers_len := i13, declined_len := i14,
      declined_outside_max := i15, heads := i16,
      config := {
        pools := s9, values := s10, explicit := s11, clients := s12, classes := s13,
        subnets := s14, recognized := c1, host := hc1, default_lease := d2, maximum_lease := d3,
        lease_requests := lr1, offer_hold_ms := i17, decline_probation_s := o2, unicast := u1,
        boot_server := i18, server_name := s15, boot_file := s16, client_id_bytes_max := i19,
        vendor_items := vi1, hardware_clients_max := i20 },
      arenas := a1 })
  else ok s

private def unmarkEndedGuarded (inst : server.Memory M B O D Pl J) (n : Usize) (now_ms : U64)
    (i : Usize) (s s' : server.Server M B O D Pl J) : Prop :=
  (s.offers_len = n ∧ UnmarkEndedOffersStep inst now_ms i s s') ∨ (s.offers_len ≠ n ∧ s' = s)

private theorem unmark_ended_guarded_iff (inst : server.Memory M B O D Pl J)
    (n : Usize) (now_ms : U64) :
    ∀ i s r,
      unmarkEndedRun inst n now_ms s i = ok r ↔
        Loop.LoopFold n (unmarkEndedGuarded inst n now_ms) i s r := by
  apply Loop.loopFold_iff (fun s i => unmarkEndedRun inst n now_ms s i)
    n (unmarkEndedGuarded inst n now_ms)
  · intro s i r hge
    unfold unmarkEndedRun
    split
    · rename_i hlen
      rw [server.upkeep.Server.unmark_ended_offers_loop]
      have hnot : ¬ (i < s.offers_len) := fun h => hge (hlen ▸ (UScalar.lt_equiv _ _).1 h)
      simp only [hnot, ↓reduceIte, bind_ok]
      cases s; rename_i cfg _; cases cfg
      exact ⟨fun h => (Library.ok_inj h).symm, fun h => by subst h; rfl⟩
    · simp only [ok.injEq, eq_comm]
  · intro s i i1 r hlt hi1
    unfold unmarkEndedRun
    split
    · rename_i hlen
      have hlt' : i < s.offers_len := (UScalar.lt_equiv _ _).2 (hlen ▸ hlt)
      rw [server.upkeep.Server.unmark_ended_offers_loop]
      simp only [hlt', ↓reduceIte, DhcpAddress.to_bits_eq, bind_ok]
      constructor
      · intro h
        obtain ⟨res, hloop, hpack⟩ := Library.bind_eq_ok.1 h
        obtain ⟨rows, hrows, hloop⟩ := Library.bind_eq_ok.1 hloop
        obtain ⟨o, ho, hloop⟩ := Library.bind_eq_ok.1 hloop
        by_cases hend : now_ms ≥ o.held_until_ms
        · simp only [hend, ↓reduceIte] at hloop
          obtain ⟨tup, htup, hloop⟩ := Library.bind_eq_ok.1 hloop
          obtain ⟨s', hm', htup⟩ := Library.bind_eq_ok.1 htup
          cases Library.ok_inj htup
          have hst : UnmarkEndedOffersStep inst now_ms i s s' := .ended hrows ho hend hm'
          have hlen' : s'.offers_len = n := hst.offers_len_eq.trans hlen
          simp only [hi1, bind_ok] at hloop
          have hloop' : server.upkeep.Server.unmark_ended_offers_loop inst s'.now_ms s'.bindings_len
              s'.offers_len s'.declined_len s'.declined_outside_max s'.heads s'.config.pools
              s'.config.values s'.config.explicit s'.config.clients s'.config.classes
              s'.config.subnets s'.config.recognized s'.config.host s'.config.default_lease
              s'.config.maximum_lease s'.config.lease_requests s'.config.offer_hold_ms
              s'.config.decline_probation_s s'.config.unicast s'.config.boot_server
              s'.config.server_name s'.config.boot_file s'.config.client_id_bytes_max
              s'.config.vendor_items s'.config.hardware_clients_max s'.arenas now_ms i1 = ok res :=
            hloop
          refine ⟨s', Or.inl ⟨hlen, hst⟩, ?_⟩
          split
          · rw [hloop', bind_ok]; exact hpack
          · rename_i hne; exact absurd hlen' hne
        · simp only [hend, ↓reduceIte, bind_ok, hi1] at hloop
          have hloop' : server.upkeep.Server.unmark_ended_offers_loop inst s.now_ms s.bindings_len
              s.offers_len s.declined_len s.declined_outside_max s.heads s.config.pools
              s.config.values s.config.explicit s.config.clients s.config.classes
              s.config.subnets s.config.recognized s.config.host s.config.default_lease
              s.config.maximum_lease s.config.lease_requests s.config.offer_hold_ms
              s.config.decline_probation_s s.config.unicast s.config.boot_server
              s.config.server_name s.config.boot_file s.config.client_id_bytes_max
              s.config.vendor_items s.config.hardware_clients_max s.arenas now_ms i1 = ok res :=
            hloop
          refine ⟨s, Or.inl ⟨hlen, .held hrows ho hend⟩, ?_⟩
          split
          · rw [hloop', bind_ok]; exact hpack
          · rename_i hne; exact absurd hlen hne
      · rintro ⟨s', hguard, hrest⟩
        rcases hguard with ⟨-, hst⟩ | ⟨hne, -⟩
        · have hlen' : s'.offers_len = n := hst.offers_len_eq.trans hlen
          split at hrest
          · obtain ⟨res, hloop, hpack⟩ := Library.bind_eq_ok.1 hrest
            match hst with
            | .ended (view := hrows) (read := ho) (is_ended := hend) (marked := hm') .. =>
              rw [hrows, bind_ok, ho, bind_ok]
              simp only [hend, ↓reduceIte, hm', bind_ok, hi1]
              have hrun : (do
                  let (i11, i12, i13, i14, i15, i16, s9, s10, s11, s12, s13, s14, c1, hc1,
                    d2, d3, lr1, i17, o2, u1, i18, s15, s16, i19, vi1, i20, a1) ←
                    server.upkeep.Server.unmark_ended_offers_loop inst s'.now_ms s'.bindings_len
                      s'.offers_len s'.declined_len s'.declined_outside_max s'.heads s'.config.pools
                      s'.config.values s'.config.explicit s'.config.clients s'.config.classes
                      s'.config.subnets s'.config.recognized s'.config.host s'.config.default_lease
                      s'.config.maximum_lease s'.config.lease_requests s'.config.offer_hold_ms
                      s'.config.decline_probation_s s'.config.unicast s'.config.boot_server
                      s'.config.server_name s'.config.boot_file s'.config.client_id_bytes_max
                      s'.config.vendor_items s'.config.hardware_clients_max s'.arenas now_ms i1
                  ok ({
                    now_ms := i11, bindings_len := i12, offers_len := i13, declined_len := i14,
                    declined_outside_max := i15, heads := i16,
                    config := {
                      pools := s9, values := s10, explicit := s11, clients := s12, classes := s13,
                      subnets := s14, recognized := c1, host := hc1, default_lease := d2,
                      maximum_lease := d3, lease_requests := lr1, offer_hold_ms := i17,
                      decline_probation_s := o2, unicast := u1, boot_server := i18,
                      server_name := s15, boot_file := s16, client_id_bytes_max := i19,
                      vendor_items := vi1, hardware_clients_max := i20 },
                    arenas := a1 } : server.Server M B O D Pl J)) = ok r := by
                rw [hloop, bind_ok]; exact hpack
              exact hrun
            | .held (view := hrows) (read := ho) (still_held := hend) .. =>
              rw [hrows, bind_ok, ho, bind_ok]
              simp only [hend, ↓reduceIte, bind_ok, hi1]
              have hrun : (do
                  let (i11, i12, i13, i14, i15, i16, s9, s10, s11, s12, s13, s14, c1, hc1,
                    d2, d3, lr1, i17, o2, u1, i18, s15, s16, i19, vi1, i20, a1) ←
                    server.upkeep.Server.unmark_ended_offers_loop inst s.now_ms s.bindings_len
                      s.offers_len s.declined_len s.declined_outside_max s.heads s.config.pools
                      s.config.values s.config.explicit s.config.clients s.config.classes
                      s.config.subnets s.config.recognized s.config.host s.config.default_lease
                      s.config.maximum_lease s.config.lease_requests s.config.offer_hold_ms
                      s.config.decline_probation_s s.config.unicast s.config.boot_server
                      s.config.server_name s.config.boot_file s.config.client_id_bytes_max
                      s.config.vendor_items s.config.hardware_clients_max s.arenas now_ms i1
                  ok ({
                    now_ms := i11, bindings_len := i12, offers_len := i13, declined_len := i14,
                    declined_outside_max := i15, heads := i16,
                    config := {
                      pools := s9, values := s10, explicit := s11, clients := s12, classes := s13,
                      subnets := s14, recognized := c1, host := hc1, default_lease := d2,
                      maximum_lease := d3, lease_requests := lr1, offer_hold_ms := i17,
                      decline_probation_s := o2, unicast := u1, boot_server := i18,
                      server_name := s15, boot_file := s16, client_id_bytes_max := i19,
                      vendor_items := vi1, hardware_clients_max := i20 },
                    arenas := a1 } : server.Server M B O D Pl J)) = ok r := by
                rw [hloop, bind_ok]; exact hpack
              exact hrun
          · rename_i hne; exact absurd hlen' hne
        · exact absurd hlen hne
    · rename_i hlen
      simp only [ok.injEq]
      constructor
      · intro hr
        refine ⟨s, Or.inr ⟨hlen, rfl⟩, ?_⟩
        split
        · rename_i heq; exact absurd heq hlen
        · exact congrArg ok hr
      · rintro ⟨s', hguard, hrest⟩
        rcases hguard with ⟨heq, -⟩ | ⟨-, rfl⟩
        · exact absurd heq hlen
        · split at hrest
          · rename_i heq; exact absurd heq hlen
          · exact Library.ok_inj hrest

/-- The effect lemma of `upkeep::Server::unmark_ended_offers`. -/
theorem unmark_ended_offers_effect (inst : server.Memory M B O D Pl J)
    (s : server.Server M B O D Pl J) (now_ms : U64) (r : server.Server M B O D Pl J) :
    server.upkeep.Server.unmark_ended_offers inst s now_ms = ok r ↔
      Loop.LoopFold s.offers_len (UnmarkEndedOffersStep inst now_ms) 0#usize s r := by
  have heq : server.upkeep.Server.unmark_ended_offers inst s now_ms =
      unmarkEndedRun inst s.offers_len now_ms s 0#usize := by
    unfold server.upkeep.Server.unmark_ended_offers unmarkEndedRun
    simp only [↓reduceIte]
  rw [heq, unmark_ended_guarded_iff]
  exact Loop.LoopFold.congr_of_inv (fun t => t.offers_len = s.offers_len)
    (fun _ _ _ _ hlen st => by
      rcases st with ⟨-, hst⟩ | ⟨hne, -⟩
      · exact hst.offers_len_eq.trans hlen
      · exact absurd hlen hne)
    (fun _ _ _ _ hlen => ⟨fun st => st.elim And.right (fun h => absurd hlen h.1),
      fun hst => Or.inl ⟨hlen, hst⟩⟩)
    rfl

end DhcpServerUpkeep
