import DhcpEngine.Record.Address
import Library
import DhcpEngine.Effect.Server.Upkeep.Mark
import CoreProofs.Lemmas.Loop.For

/-! # `upkeep::Server::unmark_probation_over`, the one place proofs read it

`unmark_probation_over s now_s probation`: walks `0..s.declined_len` and calls
`mark d.address .Undeclined` for every declined row whose probation has ended.

Form: fold loop (`Loop.LoopFold` via `Loop.loopFold_iff`).
State: `s : Server` (only `s.arenas.places` changes; `s.declined_len` is preserved). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J : Type}

/-- One declined-row step of `unmark_probation_over`. -/
inductive UnmarkProbationOverStep (inst : server.Memory M B O D Pl J) (now_s : U64)
    (probation : Option U64) :
    Usize → server.Server M B O D Pl J → server.Server M B O D Pl J → Prop
  | ended {i : Usize} {rows : Slice server.Declined} {d : server.Declined}
      {s s' : server.Server M B O D Pl J}
      (view : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref s.arenas.declined = ok rows)
      (read : Slice.index_usize rows i = ok d)
      (is_over : server.table.probation_over d now_s probation = ok true)
      (marked : server.upkeep.Server.mark inst s (num d.address) .Undeclined = ok s') :
      UnmarkProbationOverStep inst now_s probation i s s'
  | held {i : Usize} {rows : Slice server.Declined} {d : server.Declined}
      {s : server.Server M B O D Pl J}
      (view : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref s.arenas.declined = ok rows)
      (read : Slice.index_usize rows i = ok d)
      (not_over : server.table.probation_over d now_s probation = ok false) :
      UnmarkProbationOverStep inst now_s probation i s s

private theorem UnmarkProbationOverStep.declined_len_eq {inst : server.Memory M B O D Pl J}
    {now_s : U64} {probation : Option U64} {i : Usize} {s s' : server.Server M B O D Pl J}
    (h : UnmarkProbationOverStep inst now_s probation i s s') :
    s'.declined_len = s.declined_len := by
  match h with
  | .ended (marked := hm) .. =>
    match (mark_effect inst s _ .Undeclined s').1 hm with
    | .marked .. => rfl
  | .held .. => rfl

private def unmarkProbRun (inst : server.Memory M B O D Pl J) (n : Usize) (now_s : U64)
    (probation : Option U64) (s : server.Server M B O D Pl J) (i : Usize) :
    Result (server.Server M B O D Pl J) :=
  if s.declined_len = n then do
    let (i11, i12, i13, i14, i15, i16, s9, s10, s11, s12, s13, s14, c1, hc1,
      d3, d4, lr1, i17, o1, u1, i18, s15, s16, i19, vi1, i20, a1) ←
      server.upkeep.Server.unmark_probation_over_loop inst s.now_ms s.bindings_len s.offers_len
        s.declined_len s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes s.config.subnets s.config.recognized
        s.config.host s.config.default_lease s.config.maximum_lease s.config.lease_requests
        s.config.offer_hold_ms s.config.decline_probation_s s.config.unicast s.config.boot_server
        s.config.server_name s.config.boot_file s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas now_s probation i
    ok ({
      now_ms := i11, bindings_len := i12, offers_len := i13, declined_len := i14,
      declined_outside_max := i15, heads := i16,
      config := {
        pools := s9, values := s10, explicit := s11, clients := s12, classes := s13,
        subnets := s14, recognized := c1, host := hc1, default_lease := d3, maximum_lease := d4,
        lease_requests := lr1, offer_hold_ms := i17, decline_probation_s := o1, unicast := u1,
        boot_server := i18, server_name := s15, boot_file := s16, client_id_bytes_max := i19,
        vendor_items := vi1, hardware_clients_max := i20 },
      arenas := a1 })
  else ok s

private def unmarkProbGuarded (inst : server.Memory M B O D Pl J) (n : Usize) (now_s : U64)
    (probation : Option U64) (i : Usize) (s s' : server.Server M B O D Pl J) : Prop :=
  (s.declined_len = n ∧ UnmarkProbationOverStep inst now_s probation i s s') ∨
    (s.declined_len ≠ n ∧ s' = s)

private theorem unmark_prob_guarded_iff (inst : server.Memory M B O D Pl J)
    (n : Usize) (now_s : U64) (probation : Option U64) :
    ∀ i s r,
      unmarkProbRun inst n now_s probation s i = ok r ↔
        Loop.LoopFold n (unmarkProbGuarded inst n now_s probation) i s r := by
  apply Loop.loopFold_iff (fun s i => unmarkProbRun inst n now_s probation s i)
    n (unmarkProbGuarded inst n now_s probation)
  · intro s i r hge
    unfold unmarkProbRun
    split
    · rename_i hlen
      rw [server.upkeep.Server.unmark_probation_over_loop]
      have hnot : ¬ (i < s.declined_len) := fun h => hge (hlen ▸ (UScalar.lt_equiv _ _).1 h)
      simp only [hnot, ↓reduceIte, bind_ok]
      cases s; rename_i cfg _; cases cfg
      exact ⟨fun h => (Library.ok_inj h).symm, fun h => by subst h; rfl⟩
    · simp only [ok.injEq, eq_comm]
  · intro s i i1 r hlt hi1
    unfold unmarkProbRun
    split
    · rename_i hlen
      have hlt' : i < s.declined_len := (UScalar.lt_equiv _ _).2 (hlen ▸ hlt)
      rw [server.upkeep.Server.unmark_probation_over_loop]
      simp only [hlt', ↓reduceIte, DhcpAddress.to_bits_eq, bind_ok]
      constructor
      · intro h
        obtain ⟨res, hloop, hpack⟩ := Library.bind_eq_ok.1 h
        obtain ⟨rows, hrows, hloop⟩ := Library.bind_eq_ok.1 hloop
        obtain ⟨d, hd, hloop⟩ := Library.bind_eq_ok.1 hloop
        obtain ⟨b, hb, hloop⟩ := Library.bind_eq_ok.1 hloop
        cases b with
        | true =>
          simp only [↓reduceIte] at hloop
          obtain ⟨tup, htup, hloop⟩ := Library.bind_eq_ok.1 hloop
          obtain ⟨s', hm', htup⟩ := Library.bind_eq_ok.1 htup
          cases Library.ok_inj htup
          have hst : UnmarkProbationOverStep inst now_s probation i s s' :=
            .ended hrows hd hb hm'
          have hlen' : s'.declined_len = n := hst.declined_len_eq.trans hlen
          simp only [hi1, bind_ok] at hloop
          have hloop' : server.upkeep.Server.unmark_probation_over_loop inst s'.now_ms s'.bindings_len
              s'.offers_len s'.declined_len s'.declined_outside_max s'.heads s'.config.pools
              s'.config.values s'.config.explicit s'.config.clients s'.config.classes
              s'.config.subnets s'.config.recognized s'.config.host s'.config.default_lease
              s'.config.maximum_lease s'.config.lease_requests s'.config.offer_hold_ms
              s'.config.decline_probation_s s'.config.unicast s'.config.boot_server
              s'.config.server_name s'.config.boot_file s'.config.client_id_bytes_max
              s'.config.vendor_items s'.config.hardware_clients_max s'.arenas now_s probation i1 =
              ok res := hloop
          refine ⟨s', Or.inl ⟨hlen, hst⟩, ?_⟩
          split
          · rw [hloop', bind_ok]; exact hpack
          · rename_i hne; exact absurd hlen' hne
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi1] at hloop
          have hloop' : server.upkeep.Server.unmark_probation_over_loop inst s.now_ms s.bindings_len
              s.offers_len s.declined_len s.declined_outside_max s.heads s.config.pools
              s.config.values s.config.explicit s.config.clients s.config.classes
              s.config.subnets s.config.recognized s.config.host s.config.default_lease
              s.config.maximum_lease s.config.lease_requests s.config.offer_hold_ms
              s.config.decline_probation_s s.config.unicast s.config.boot_server
              s.config.server_name s.config.boot_file s.config.client_id_bytes_max
              s.config.vendor_items s.config.hardware_clients_max s.arenas now_s probation i1 =
              ok res := hloop
          refine ⟨s, Or.inl ⟨hlen, .held hrows hd hb⟩, ?_⟩
          split
          · rw [hloop', bind_ok]; exact hpack
          · rename_i hne; exact absurd hlen hne
      · rintro ⟨s', hguard, hrest⟩
        rcases hguard with ⟨-, hst⟩ | ⟨hne, -⟩
        · have hlen' : s'.declined_len = n := hst.declined_len_eq.trans hlen
          split at hrest
          · obtain ⟨res, hloop, hpack⟩ := Library.bind_eq_ok.1 hrest
            match hst with
            | .ended (view := hrows) (read := hd) (is_over := hb) (marked := hm') .. =>
              rw [hrows, bind_ok, hd, bind_ok, hb, bind_ok]
              simp only [↓reduceIte, hm', bind_ok, hi1]
              have hrun : (do
                  let (i11, i12, i13, i14, i15, i16, s9, s10, s11, s12, s13, s14, c1, hc1,
                    d3, d4, lr1, i17, o1, u1, i18, s15, s16, i19, vi1, i20, a1) ←
                    server.upkeep.Server.unmark_probation_over_loop inst s'.now_ms s'.bindings_len
                      s'.offers_len s'.declined_len s'.declined_outside_max s'.heads s'.config.pools
                      s'.config.values s'.config.explicit s'.config.clients s'.config.classes
                      s'.config.subnets s'.config.recognized s'.config.host s'.config.default_lease
                      s'.config.maximum_lease s'.config.lease_requests s'.config.offer_hold_ms
                      s'.config.decline_probation_s s'.config.unicast s'.config.boot_server
                      s'.config.server_name s'.config.boot_file s'.config.client_id_bytes_max
                      s'.config.vendor_items s'.config.hardware_clients_max s'.arenas now_s
                      probation i1
                  ok ({
                    now_ms := i11, bindings_len := i12, offers_len := i13, declined_len := i14,
                    declined_outside_max := i15, heads := i16,
                    config := {
                      pools := s9, values := s10, explicit := s11, clients := s12, classes := s13,
                      subnets := s14, recognized := c1, host := hc1, default_lease := d3,
                      maximum_lease := d4, lease_requests := lr1, offer_hold_ms := i17,
                      decline_probation_s := o1, unicast := u1, boot_server := i18,
                      server_name := s15, boot_file := s16, client_id_bytes_max := i19,
                      vendor_items := vi1, hardware_clients_max := i20 },
                    arenas := a1 } : server.Server M B O D Pl J)) = ok r := by
                rw [hloop, bind_ok]; exact hpack
              exact hrun
            | .held (view := hrows) (read := hd) (not_over := hb) .. =>
              rw [hrows, bind_ok, hd, bind_ok, hb, bind_ok]
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi1]
              have hrun : (do
                  let (i11, i12, i13, i14, i15, i16, s9, s10, s11, s12, s13, s14, c1, hc1,
                    d3, d4, lr1, i17, o1, u1, i18, s15, s16, i19, vi1, i20, a1) ←
                    server.upkeep.Server.unmark_probation_over_loop inst s.now_ms s.bindings_len
                      s.offers_len s.declined_len s.declined_outside_max s.heads s.config.pools
                      s.config.values s.config.explicit s.config.clients s.config.classes
                      s.config.subnets s.config.recognized s.config.host s.config.default_lease
                      s.config.maximum_lease s.config.lease_requests s.config.offer_hold_ms
                      s.config.decline_probation_s s.config.unicast s.config.boot_server
                      s.config.server_name s.config.boot_file s.config.client_id_bytes_max
                      s.config.vendor_items s.config.hardware_clients_max s.arenas now_s
                      probation i1
                  ok ({
                    now_ms := i11, bindings_len := i12, offers_len := i13, declined_len := i14,
                    declined_outside_max := i15, heads := i16,
                    config := {
                      pools := s9, values := s10, explicit := s11, clients := s12, classes := s13,
                      subnets := s14, recognized := c1, host := hc1, default_lease := d3,
                      maximum_lease := d4, lease_requests := lr1, offer_hold_ms := i17,
                      decline_probation_s := o1, unicast := u1, boot_server := i18,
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

/-- The effect lemma of `upkeep::Server::unmark_probation_over`. -/
theorem unmark_probation_over_effect (inst : server.Memory M B O D Pl J)
    (s : server.Server M B O D Pl J) (now_s : U64) (probation : Option U64)
    (r : server.Server M B O D Pl J) :
    server.upkeep.Server.unmark_probation_over inst s now_s probation = ok r ↔
      Loop.LoopFold s.declined_len (UnmarkProbationOverStep inst now_s probation) 0#usize s r := by
  have heq : server.upkeep.Server.unmark_probation_over inst s now_s probation =
      unmarkProbRun inst s.declined_len now_s probation s 0#usize := by
    unfold server.upkeep.Server.unmark_probation_over unmarkProbRun
    simp only [↓reduceIte]
  rw [heq, unmark_prob_guarded_iff]
  exact Loop.LoopFold.congr_of_inv (fun t => t.declined_len = s.declined_len)
    (fun _ _ _ _ hlen st => by
      rcases st with ⟨-, hst⟩ | ⟨hne, -⟩
      · exact hst.declined_len_eq.trans hlen
      · exact absurd hlen hne)
    (fun _ _ _ _ hlen => ⟨fun st => st.elim And.right (fun h => absurd hlen h.1),
      fun hst => Or.inl ⟨hlen, hst⟩⟩)
    rfl

end DhcpServerUpkeep
