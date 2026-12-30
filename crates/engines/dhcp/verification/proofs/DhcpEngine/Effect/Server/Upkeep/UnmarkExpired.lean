import DhcpEngine.Record.Address
import Library
import DhcpEngine.Effect.Server.Upkeep.Mark
import CoreProofs.Lemmas.Loop.For

/-! # `upkeep::Server::unmark_expired`, the one place proofs read it

`unmark_expired s before_s now_s`: walks `0..s.bindings_len` and calls
`mark b.address .Unlive` for every binding active at `before_s` and not at `now_s`.

Form: fold loop (`Loop.LoopFold` via `Loop.loopFold_iff`).
State: `s : Server` (only `s.arenas.places` changes; `s.bindings_len` is preserved). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J : Type}

/-- One binding-row step of `unmark_expired`. -/
inductive UnmarkExpiredStep (inst : server.Memory M B O D Pl J) (before_s now_s : U64) :
    Usize → server.Server M B O D Pl J → server.Server M B O D Pl J → Prop
  | expired {i : Usize} {rows : Slice server.Binding} {b : server.Binding}
      {s s' : server.Server M B O D Pl J}
      (view : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok rows)
      (read : Slice.index_usize rows i = ok b)
      (was_active : server.table.active b before_s = ok true)
      (now_inactive : server.table.active b now_s = ok false)
      (marked : server.upkeep.Server.mark inst s (num b.address) .Unlive = ok s') :
      UnmarkExpiredStep inst before_s now_s i s s'
  | unchanged {i : Usize} {rows : Slice server.Binding} {b : server.Binding}
      {b1 b2 : Bool} {s : server.Server M B O D Pl J}
      (view : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok rows)
      (read : Slice.index_usize rows i = ok b)
      (before_act : server.table.active b before_s = ok b1)
      (now_act : server.table.active b now_s = ok b2)
      (not_expired : ¬ (b1 = true ∧ b2 = false)) :
      UnmarkExpiredStep inst before_s now_s i s s

private theorem UnmarkExpiredStep.bindings_len_eq {inst : server.Memory M B O D Pl J}
    {before_s now_s : U64} {i : Usize} {s s' : server.Server M B O D Pl J}
    (h : UnmarkExpiredStep inst before_s now_s i s s') : s'.bindings_len = s.bindings_len := by
  match h with
  | .expired (marked := hm) .. =>
    match (mark_effect inst s _ .Unlive s').1 hm with
    | .marked .. => rfl
  | .unchanged .. => rfl

private def unmarkExpiredRun (inst : server.Memory M B O D Pl J) (n : Usize) (before_s now_s : U64)
    (s : server.Server M B O D Pl J) (i : Usize) : Result (server.Server M B O D Pl J) :=
  if s.bindings_len = n then do
    let (i11, i12, i13, i14, i15, i16, s9, s10, s11, s12, s13, s14, c1, hc1,
      d2, d3, lr1, i17, o1, u1, i18, s15, s16, i19, vi1, i20, a1) ←
      server.upkeep.Server.unmark_expired_loop inst s.now_ms s.bindings_len s.offers_len
        s.declined_len s.declined_outside_max s.heads s.config.pools s.config.values
        s.config.explicit s.config.clients s.config.classes s.config.subnets s.config.recognized
        s.config.host s.config.default_lease s.config.maximum_lease s.config.lease_requests
        s.config.offer_hold_ms s.config.decline_probation_s s.config.unicast s.config.boot_server
        s.config.server_name s.config.boot_file s.config.client_id_bytes_max s.config.vendor_items
        s.config.hardware_clients_max s.arenas before_s now_s i
    ok ({
      now_ms := i11, bindings_len := i12, offers_len := i13, declined_len := i14,
      declined_outside_max := i15, heads := i16,
      config := {
        pools := s9, values := s10, explicit := s11, clients := s12, classes := s13,
        subnets := s14, recognized := c1, host := hc1, default_lease := d2, maximum_lease := d3,
        lease_requests := lr1, offer_hold_ms := i17, decline_probation_s := o1, unicast := u1,
        boot_server := i18, server_name := s15, boot_file := s16, client_id_bytes_max := i19,
        vendor_items := vi1, hardware_clients_max := i20 },
      arenas := a1 })
  else ok s

private def unmarkExpiredGuarded (inst : server.Memory M B O D Pl J) (n : Usize)
    (before_s now_s : U64) (i : Usize) (s s' : server.Server M B O D Pl J) : Prop :=
  (s.bindings_len = n ∧ UnmarkExpiredStep inst before_s now_s i s s') ∨
    (s.bindings_len ≠ n ∧ s' = s)

private theorem unmark_expired_guarded_iff (inst : server.Memory M B O D Pl J)
    (n : Usize) (before_s now_s : U64) :
    ∀ i s r,
      unmarkExpiredRun inst n before_s now_s s i = ok r ↔
        Loop.LoopFold n (unmarkExpiredGuarded inst n before_s now_s) i s r := by
  apply Loop.loopFold_iff (fun s i => unmarkExpiredRun inst n before_s now_s s i)
    n (unmarkExpiredGuarded inst n before_s now_s)
  · intro s i r hge
    unfold unmarkExpiredRun
    split
    · rename_i hlen
      rw [server.upkeep.Server.unmark_expired_loop]
      have hnot : ¬ (i < s.bindings_len) := fun h => hge (hlen ▸ (UScalar.lt_equiv _ _).1 h)
      simp only [hnot, ↓reduceIte, bind_ok]
      cases s; rename_i cfg _; cases cfg
      exact ⟨fun h => (Library.ok_inj h).symm, fun h => by subst h; rfl⟩
    · simp only [ok.injEq, eq_comm]
  · intro s i i1 r hlt hi1
    unfold unmarkExpiredRun
    split
    · rename_i hlen
      have hlt' : i < s.bindings_len := (UScalar.lt_equiv _ _).2 (hlen ▸ hlt)
      rw [server.upkeep.Server.unmark_expired_loop]
      simp only [hlt', ↓reduceIte, DhcpAddress.to_bits_eq, bind_ok]
      constructor
      · intro h
        obtain ⟨res, hloop, hpack⟩ := Library.bind_eq_ok.1 h
        obtain ⟨rows, hrows, hloop⟩ := Library.bind_eq_ok.1 hloop
        obtain ⟨b, hb, hloop⟩ := Library.bind_eq_ok.1 hloop
        obtain ⟨b1, hb1, hloop⟩ := Library.bind_eq_ok.1 hloop
        obtain ⟨b2, hb2, hloop⟩ := Library.bind_eq_ok.1 hloop
        cases b1 with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok, hi1] at hloop
          have hloop' : server.upkeep.Server.unmark_expired_loop inst s.now_ms s.bindings_len
              s.offers_len s.declined_len s.declined_outside_max s.heads s.config.pools
              s.config.values s.config.explicit s.config.clients s.config.classes
              s.config.subnets s.config.recognized s.config.host s.config.default_lease
              s.config.maximum_lease s.config.lease_requests s.config.offer_hold_ms
              s.config.decline_probation_s s.config.unicast s.config.boot_server
              s.config.server_name s.config.boot_file s.config.client_id_bytes_max
              s.config.vendor_items s.config.hardware_clients_max s.arenas before_s now_s i1 =
              ok res := hloop
          refine ⟨s, Or.inl ⟨hlen, .unchanged hrows hb hb1 hb2 (by simp)⟩, ?_⟩
          split
          · rw [hloop', bind_ok]; exact hpack
          · rename_i hne; exact absurd hlen hne
        | true =>
          cases b2 with
          | true =>
            have hcond : (true && decide (¬ True)) = false := rfl
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_ok, hi1] at hloop
            have hloop' : server.upkeep.Server.unmark_expired_loop inst s.now_ms s.bindings_len
                s.offers_len s.declined_len s.declined_outside_max s.heads s.config.pools
                s.config.values s.config.explicit s.config.clients s.config.classes
                s.config.subnets s.config.recognized s.config.host s.config.default_lease
                s.config.maximum_lease s.config.lease_requests s.config.offer_hold_ms
                s.config.decline_probation_s s.config.unicast s.config.boot_server
                s.config.server_name s.config.boot_file s.config.client_id_bytes_max
                s.config.vendor_items s.config.hardware_clients_max s.arenas before_s now_s i1 =
                ok res := hloop
            refine ⟨s, Or.inl ⟨hlen, .unchanged hrows hb hb1 hb2 (by simp)⟩, ?_⟩
            split
            · rw [hloop', bind_ok]; exact hpack
            · rename_i hne; exact absurd hlen hne
          | false =>
            have hcond : (true && decide (¬ (false = true))) = true := rfl
            simp only [hcond, ↓reduceIte] at hloop
            obtain ⟨tup, htup, hloop⟩ := Library.bind_eq_ok.1 hloop
            obtain ⟨s', hm', htup⟩ := Library.bind_eq_ok.1 htup
            cases Library.ok_inj htup
            have hst : UnmarkExpiredStep inst before_s now_s i s s' :=
              .expired hrows hb hb1 hb2 hm'
            have hlen' : s'.bindings_len = n := hst.bindings_len_eq.trans hlen
            simp only [hi1, bind_ok] at hloop
            have hloop' : server.upkeep.Server.unmark_expired_loop inst s'.now_ms s'.bindings_len
                s'.offers_len s'.declined_len s'.declined_outside_max s'.heads s'.config.pools
                s'.config.values s'.config.explicit s'.config.clients s'.config.classes
                s'.config.subnets s'.config.recognized s'.config.host s'.config.default_lease
                s'.config.maximum_lease s'.config.lease_requests s'.config.offer_hold_ms
                s'.config.decline_probation_s s'.config.unicast s'.config.boot_server
                s'.config.server_name s'.config.boot_file s'.config.client_id_bytes_max
                s'.config.vendor_items s'.config.hardware_clients_max s'.arenas before_s now_s i1 =
                ok res := hloop
            refine ⟨s', Or.inl ⟨hlen, hst⟩, ?_⟩
            split
            · rw [hloop', bind_ok]; exact hpack
            · rename_i hne; exact absurd hlen' hne
      · rintro ⟨s', hguard, hrest⟩
        rcases hguard with ⟨-, hst⟩ | ⟨hne, -⟩
        · have hlen' : s'.bindings_len = n := hst.bindings_len_eq.trans hlen
          split at hrest
          · obtain ⟨res, hloop, hpack⟩ := Library.bind_eq_ok.1 hrest
            match hst with
            | .expired (view := hrows) (read := hb) (was_active := hb1)
                (now_inactive := hb2) (marked := hm') .. =>
              rw [hrows, bind_ok, hb, bind_ok, hb1, bind_ok, hb2, bind_ok]
              have hcond : (true && decide (¬ (false = true))) = true := rfl
              simp only [hcond, ↓reduceIte, hm', bind_ok, hi1]
              have hrun : (do
                  let (i11, i12, i13, i14, i15, i16, s9, s10, s11, s12, s13, s14, c1, hc1,
                    d2, d3, lr1, i17, o1, u1, i18, s15, s16, i19, vi1, i20, a1) ←
                    server.upkeep.Server.unmark_expired_loop inst s'.now_ms s'.bindings_len
                      s'.offers_len s'.declined_len s'.declined_outside_max s'.heads s'.config.pools
                      s'.config.values s'.config.explicit s'.config.clients s'.config.classes
                      s'.config.subnets s'.config.recognized s'.config.host s'.config.default_lease
                      s'.config.maximum_lease s'.config.lease_requests s'.config.offer_hold_ms
                      s'.config.decline_probation_s s'.config.unicast s'.config.boot_server
                      s'.config.server_name s'.config.boot_file s'.config.client_id_bytes_max
                      s'.config.vendor_items s'.config.hardware_clients_max s'.arenas before_s
                      now_s i1
                  ok ({
                    now_ms := i11, bindings_len := i12, offers_len := i13, declined_len := i14,
                    declined_outside_max := i15, heads := i16,
                    config := {
                      pools := s9, values := s10, explicit := s11, clients := s12, classes := s13,
                      subnets := s14, recognized := c1, host := hc1, default_lease := d2,
                      maximum_lease := d3, lease_requests := lr1, offer_hold_ms := i17,
                      decline_probation_s := o1, unicast := u1, boot_server := i18,
                      server_name := s15, boot_file := s16, client_id_bytes_max := i19,
                      vendor_items := vi1, hardware_clients_max := i20 },
                    arenas := a1 } : server.Server M B O D Pl J)) = ok r := by
                rw [hloop, bind_ok]; exact hpack
              exact hrun
            | .unchanged (b1 := b1) (b2 := b2) (view := hrows) (read := hb) (before_act := hb1)
                (now_act := hb2) (not_expired := hne') .. =>
              rw [hrows, bind_ok, hb, bind_ok, hb1, bind_ok, hb2, bind_ok]
              have hcond : (b1 && decide (¬ (b2 = true))) = false := by
                cases b1 <;> cases b2 <;> simp_all
              rw [hcond]
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi1]
              have hrun : (do
                  let (i11, i12, i13, i14, i15, i16, s9, s10, s11, s12, s13, s14, c1, hc1,
                    d2, d3, lr1, i17, o1, u1, i18, s15, s16, i19, vi1, i20, a1) ←
                    server.upkeep.Server.unmark_expired_loop inst s.now_ms s.bindings_len
                      s.offers_len s.declined_len s.declined_outside_max s.heads s.config.pools
                      s.config.values s.config.explicit s.config.clients s.config.classes
                      s.config.subnets s.config.recognized s.config.host s.config.default_lease
                      s.config.maximum_lease s.config.lease_requests s.config.offer_hold_ms
                      s.config.decline_probation_s s.config.unicast s.config.boot_server
                      s.config.server_name s.config.boot_file s.config.client_id_bytes_max
                      s.config.vendor_items s.config.hardware_clients_max s.arenas before_s
                      now_s i1
                  ok ({
                    now_ms := i11, bindings_len := i12, offers_len := i13, declined_len := i14,
                    declined_outside_max := i15, heads := i16,
                    config := {
                      pools := s9, values := s10, explicit := s11, clients := s12, classes := s13,
                      subnets := s14, recognized := c1, host := hc1, default_lease := d2,
                      maximum_lease := d3, lease_requests := lr1, offer_hold_ms := i17,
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

/-- The effect lemma of `upkeep::Server::unmark_expired`. -/
theorem unmark_expired_effect (inst : server.Memory M B O D Pl J)
    (s : server.Server M B O D Pl J) (before_s now_s : U64) (r : server.Server M B O D Pl J) :
    server.upkeep.Server.unmark_expired inst s before_s now_s = ok r ↔
      Loop.LoopFold s.bindings_len (UnmarkExpiredStep inst before_s now_s) 0#usize s r := by
  have heq : server.upkeep.Server.unmark_expired inst s before_s now_s =
      unmarkExpiredRun inst s.bindings_len before_s now_s s 0#usize := by
    unfold server.upkeep.Server.unmark_expired unmarkExpiredRun
    simp only [↓reduceIte]
  rw [heq, unmark_expired_guarded_iff]
  exact Loop.LoopFold.congr_of_inv (fun t => t.bindings_len = s.bindings_len)
    (fun _ _ _ _ hlen st => by
      rcases st with ⟨-, hst⟩ | ⟨hne, -⟩
      · exact hst.bindings_len_eq.trans hlen
      · exact absurd hlen hne)
    (fun _ _ _ _ hlen => ⟨fun st => st.elim And.right (fun h => absurd hlen h.1),
      fun hst => Or.inl ⟨hlen, hst⟩⟩)
    rfl

end DhcpServerUpkeep
