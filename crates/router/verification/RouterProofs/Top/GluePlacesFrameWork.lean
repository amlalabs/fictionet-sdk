import RouterProofs.Top.GluePlacesArpWork

/-! # Discharge of `PlacesFrameWorkContract` on `RouterLink`

Proves `discovery::Link::discovery` and `Link::arrive` work bounds on router
`RouterLink`, discharging `Top.PlacesFrameWorkContract 2000 400 10000 150 24000 48`
and verifying all five leaf headroom inequalities. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 2. `discovery::Link::discovery` and `Link::arrive` work bounds -/

private theorem places_found_duplicate_work (self : PLink) (at_ : Usize) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.found_duplicate Effect.Places.placesMem self at_) 285 := by
  have hdue : Work.Interface.placesDueCost ≤ 270 := by
    unfold Work.Interface.placesDueCost; cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.found_duplicate
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
  apply Bounded.bind_lift; intro _ _
  refine Bounded.bind_storage_sub (fun p1 _ => ?_) (by omega); rcases p1 with ⟨_, _⟩; dsimp only
  apply Bounded.bind_lift; rintro ⟨_, _⟩ _; dsimp only
  refine Bounded.bind_storage_sub (fun p2 _ => ?_) (by omega); rcases p2 with ⟨_, _⟩; dsimp only
  apply Bounded.bind_lift; rintro ⟨_, _⟩ _; dsimp only
  apply Bounded.bind_lift; intro _ _
  refine Bounded.bind_sub (Work.Interface.places_owe_up_work _ _) (fun p3 _ _ => ?_) (by omega)
  rcases p3 with ⟨_, s1⟩; dsimp only
  refine (Bounded.bind (K₂ := 0) (Work.Interface.places_next_due_work s1) fun _ => Bounded.pure _).mono ?_; omega

private theorem places_solicited_work (self : PLink) (now : U64) (env : ndwire.Envelope)
    (target : U128) (read : ndwire.Read) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.solicited Effect.Places.placesMem
      self now env target read) 12400 := by
  have hdadC : fictionet_layer_link.Counted.nd.dad_on_ns.cost ≤ 4 := by cost_norm; omega
  have hnslC : fictionet_layer_link.Counted.nd.ns_learn.cost ≤ 4 := by cost_norm; omega
  have hnarC : fictionet_layer_link.Counted.nd.na_reply.cost ≤ 12 := by cost_norm; omega
  have hglC : fictionet_layer_link.Counted.nd.group_link.cost ≤ 4 := by cost_norm; omega
  have howeC : fictionet_layer_link.Counted.Link.owe.cost ≤ 4 := by cost_norm; omega
  have hreply : ∀ l dst slla,
      Bounded (fictionet_layer_link.Counted.discovery.Link.reply_link Effect.Places.placesMem l dst slla) 20 := by
    intro l dst slla
    unfold fictionet_layer_link.Counted.discovery.Link.reply_link
    refine Bounded.bind_tick_sub ?_ (by omega)
    bound_ite
    · refine (Bounded.bind (K₂ := 0) ((fictionet_layer_link.Counted.nd.group_link.bounded nd.ALL_NODES).mono hglC)
        fun _ => Bounded.pure _).mono ?_; omega
    · cases slla with
      | some _ => exact Bounded.pure_le _ _
      | none => refine (Work.Interface.nd_resolved_places_work l.nd dst).mono ?_; omega
  have howe_na : ∀ l out r s o tgt, out.header = .NeighborAdvertisement r s o tgt →
      Bounded (fictionet_layer_link.Counted.discovery.Link.owe_nd Effect.Places.placesMem l out) 2350 := by
    intro l out r s o tgt hh
    unfold fictionet_layer_link.Counted.discovery.Link.owe_nd
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_sub (places_ndwire_writable_na_work out l.address r s o tgt hh)
      (fun _ _ _ => ?_) (by omega)
    bound_ite
    · refine ((fictionet_layer_link.Counted.Link.owe.bounded Effect.Places.placesMem l _).mono howeC).mono ?_; omega
    · exact Bounded.pure_le _ _
  unfold fictionet_layer_link.Counted.discovery.Link.solicited
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Work.Interface.places_own_place_work self.nd target) (fun at_ _ _ => ?_) (by omega)
  bound_ite; · exact Bounded.pure_le _ _
  refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
  apply Bounded.bind_lift; intro own _
  refine Bounded.bind_sub (by cases own.state <;> exact Bounded.pure_le _ 0) (fun p _ _ => ?_) (by omega)
  rcases p with ⟨os, _⟩; dsimp only
  bound_ite
  · refine Bounded.bind_sub ((fictionet_layer_link.Counted.nd.dad_on_ns.bounded _ _ _ _).mono hdadC)
      (fun v _ _ => ?_) (by omega)
    refine Bounded.bind_sub (by cases v <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · refine (places_found_duplicate_work self at_).mono ?_; omega
    · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (by cases os <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · have hadmit : Bounded (fictionet_layer_link.Counted.discovery.Link.admit_solicited
          Effect.Places.placesMem self now) 8610 := by
        unfold fictionet_layer_link.Counted.discovery.Link.admit_solicited
        refine Bounded.bind_tick_sub ?_ (by omega)
        refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
        refine Bounded.bind_sub (K₁ := 8600) (Bounded.ite_same
          (fun _ => places_prune_owed_inv_work self now hinv)
          (fun _ => Bounded.pure_le _ _)) (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
        exact Bounded.pure_le _ _
      refine Bounded.bind_sub hadmit (fun p1 c1 h1 => ?_) (by omega)
      rcases p1 with ⟨b2, s1⟩; dsimp only
      have hs1inv : PlacesLinkInv s1 := by
        have hn := (fictionet_layer_link.Counted.discovery.Link.admit_solicited.erase
          Effect.Places.placesMem self now (b2, s1)).mpr ⟨c1, h1⟩
        unfold discovery.Link.admit_solicited at hn
        obtain ⟨_, _, hn⟩ := Library.bind_ok_inv hn; dsimp only at hn
        obtain ⟨s1', hs1', hn⟩ := Library.bind_ok_inv hn
        obtain ⟨_, _, hn⟩ := Library.bind_ok_inv hn
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hn
        split at hs1'
        · exact (places_prune_owed_inv hinv hs1').1
        · obtain rfl := Library.ok_inj hs1'; exact hinv
      bound_ite
      · refine Bounded.bind_sub (places_nd_entry_work s1.nd env.source) (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_sub ((fictionet_layer_link.Counted.nd.ns_learn.bounded _ _ _).mono hnslC) (fun after1 _ _ => ?_) (by omega)
        refine Bounded.bind_sub (places_apply6_work s1 now env.source after1 nd.NO_ACTIONS .No hs1inv)
          (fun s3 _ _ => ?_) (by omega)
        refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
        refine Bounded.bind_sub ((fictionet_layer_link.Counted.nd.na_reply.bounded _ _ _ _ _ _ _ _).mono hnarC)
          (fun reply _ _ => ?_) (by omega)
        refine Bounded.bind_sub (hreply s3 reply.destination read.slla) (fun o1 _ _ => ?_) (by omega)
        cases o1 with
        | none => exact Bounded.pure_le _ _
        | some _ =>
          dsimp only
          refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same (fun _ => Bounded.pure_le _ 0)
            (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
          bound_ite
          · refine (Bounded.bind (K₂ := 0) (howe_na s3 _ reply.router reply.solicited reply.overrides target rfl)
              fun p3 => by rcases p3 with ⟨_, _⟩; exact Bounded.pure _).mono ?_; omega
          · refine (Bounded.bind (K₂ := 0) (howe_na s3 _ reply.router reply.solicited reply.overrides target rfl)
              fun p3 => by rcases p3 with ⟨_, _⟩; exact Bounded.pure _).mono ?_; omega
      · exact Bounded.pure_le _ _
    · exact Bounded.pure_le _ _

private theorem places_advertised_work (self : PLink) (now : U64) (target : U128)
    (flags : Bool × Bool × Bool) (tlla : Option (Array U8 6#usize)) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.advertised Effect.Places.placesMem
      self now target flags tlla) 860 := by
  have hna : fictionet_layer_link.Counted.nd.na_update.cost ≤ 20 := by cost_norm; omega
  have hdo : Bounded (counted_do
      let (router, solicited, overrides) := flags
      let before ← fictionet_layer_link.Counted.nd.Nd.entry Effect.Places.placesMem self.nd target
      let (after1, actions) ← fictionet_layer_link.Counted.nd.na_update router solicited overrides tlla before
      let confirmed ← if solicited then _root_.Counted.C.pure discovery.Confirmed.Yes
        else _root_.Counted.C.pure discovery.Confirmed.No
      fictionet_layer_link.Counted.discovery.Link.apply6 Effect.Places.placesMem self now target after1 actions confirmed) 840 := by
    rcases flags with ⟨r, s, o⟩; dsimp only
    refine Bounded.bind_sub (places_nd_entry_work self.nd target) (fun before _ _ => ?_) (by omega)
    refine Bounded.bind_sub ((fictionet_layer_link.Counted.nd.na_update.bounded r s o tlla before).mono hna)
      (fun p _ _ => ?_) (by omega)
    rcases p with ⟨after1, actions⟩; dsimp only
    refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same (fun _ => Bounded.pure_le _ 0)
      (fun _ => Bounded.pure_le _ 0)) (fun conf _ _ => ?_) (by omega)
    refine (places_apply6_work self now target after1 actions conf hinv).mono ?_; omega
  unfold fictionet_layer_link.Counted.discovery.Link.advertised
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Work.Interface.places_own_place_work self.nd target) (fun at_ _ _ => ?_) (by omega)
  bound_ite
  · refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro o _
    refine Bounded.bind_sub (by cases o.state <;> exact Bounded.pure_le _ 0) (fun p _ _ => ?_) (by omega)
    rcases p with ⟨st, _⟩; dsimp only
    bound_ite
    · refine (places_found_duplicate_work self at_).mono ?_; omega
    · refine Bounded.bind_sub (by cases st <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
      bound_ite
      · exact Bounded.pure_le _ _
      · refine hdo.mono ?_; omega
  · refine hdo.mono ?_; omega

private theorem places_router_solicited_work (self : PLink) (now : U64) (src : U128)
    (slla : Option (Array U8 6#usize)) (inv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.router_solicited Effect.Places.placesMem
      self now src slla) 820 := by
  have learn : fictionet_layer_link.Counted.nd.ns_learn.cost ≤ 4 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.router_solicited
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (places_nd_entry_work self.nd src) (fun old _ _ => ?_) (by omega)
    refine Bounded.bind_sub ((fictionet_layer_link.Counted.nd.ns_learn.bounded src slla old).mono learn)
      (fun after _ _ => ?_) (by omega)
    cases after with
    | none => exact Bounded.pure_le _ _
    | some e => exact (places_apply6_work self now src (some { e with router := .No }) nd.NO_ACTIONS .No inv).mono (by omega)

private theorem places_router_advertised_work (self : PLink) (now : U64) (env : ndwire.Envelope)
    (read : ndwire.Read) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.router_advertised Effect.Places.placesMem
      self now env read) 2 := by
  unfold fictionet_layer_link.Counted.discovery.Link.router_advertised
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun b hb => ?_) (by omega)
  rw [Effect.Interface.places_is_router] at hb; obtain rfl := Library.ok_inj hb
  simp only [↓reduceIte]; exact Bounded.pure_le _ _

private theorem places_redirected_work (self : PLink) (now : U64) (target dst : U128)
    (tlla : Option (Array U8 6#usize)) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.redirected Effect.Places.placesMem
      self now target dst tlla) 2 := by
  unfold fictionet_layer_link.Counted.discovery.Link.redirected
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun b hb => ?_) (by omega)
  rw [Effect.Interface.places_is_router] at hb; obtain rfl := Library.ok_inj hb
  simp only [↓reduceIte]; exact Bounded.pure_le _ _

private theorem places_discovery_work (self : PLink) (now : U64) (from_ : Array U8 6#usize)
    (p : Slice U8) (b : Bool) (s' : PLink) (c : Nat) (hinv : PlacesLinkInv self)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.discovery Effect.Places.placesMem
      self now from_ p).run = ok ((b, s'), c)) :
    c ≤ (if b then 22000 else 12) + (if b then 34 else 2) * p.length := by
  have hdis : fictionet_layer_link.Counted.Link.ipv6_disabled.cost ≤ 4 := by cost_norm; omega
  have hmc : fictionet_layer_link.Counted.nd.is_multicast.cost ≤ 4 := by cost_norm; omega
  have hownC : fictionet_layer_link.Counted.nd.Nd.owned.cost ≤ 4 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.discovery at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨bd, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc2 : c2 ≤ 4 :=
    ((fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem self).mono hdis).run_le h2
  cases bd with
  | true =>
    simp only [↓reduceIte] at hrun
    obtain ⟨heq, hc3⟩ := _root_.Counted.run_pure_value_ok hrun
    obtain ⟨hb, _⟩ := Prod.mk.inj heq; subst b; simp only [↓reduceIte]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨o, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc4 := places_ndwire_envelope_work p o c4 h4
    cases o with
    | none =>
      have hc4 : c4 ≤ 6 + 2 * p.length := hc4
      obtain ⟨heq, hc5⟩ := _root_.Counted.run_pure_value_ok hrun
      obtain ⟨hb, _⟩ := Prod.mk.inj heq; subst b; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | some env =>
      have hc4 : c4 ≤ 40 + 2 * p.length := hc4
      have hc5 : c5 ≤ 21900 + 32 * p.length := by
        refine Bounded.run_le ?_ hrun
        refine Bounded.bind_sub (K₁ := 8300) (Bounded.ite_same
          (fun _ => places_timers_inv_work self now hinv)
          (fun _ => Bounded.pure_le _ _)) (fun s1 cs1 hs1 => ?_) (by omega)
        have hs1inv : PlacesLinkInv s1 := by
          split at hs1
          · exact (places_timers_inv hinv
              ((fictionet_layer_link.Counted.discovery.Link.timers.erase
                Effect.Places.placesMem self now s1).mpr ⟨cs1, hs1⟩)).1
          · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok hs1; exact hinv
        refine Bounded.bind_storage_sub (fun router role => ?_) (by omega)
        obtain rfl := Library.ok_inj (role.symm.trans Effect.Interface.places_is_router)
        simp only [↓reduceIte]
        refine Bounded.bind_sub (K₁ := 0) ?_ (fun pair _ _ => ?_) (by omega)
        · refine Bounded.bind_sub (K₁ := 0) ?_ (fun _ _ _ => Bounded.pure_le _ _) (by omega)
          bound_ite
          · apply Bounded.bind_lift; intro _ _; split <;> exact Bounded.pure_le _ _
          · exact Bounded.pure_le _ _
        rcases pair with ⟨envelope, _⟩
        dsimp only
        refine Bounded.bind_sub (places_nd_listens_work s1.nd envelope.destination) (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_sub ((fictionet_layer_link.Counted.nd.is_multicast.bounded envelope.source).mono hmc)
          (fun _ _ _ => ?_) (by omega)
        bound_ite
        · exact Bounded.pure_le _ _
        · refine Bounded.bind_sub (Bounded.pure _) (fun role _ _ => ?_) (by omega)
          refine Bounded.bind_sub ((fictionet_layer_link.Counted.nd.Nd.owned.bounded Effect.Places.placesMem s1.nd).mono hownC)
            (fun s _ _ => ?_) (by omega)
          refine Bounded.bind_storage_sub (fun sl1 _ => ?_) (by omega)
          refine Bounded.bind_storage_sub (fun sl2 _ => ?_) (by omega)
          refine Bounded.bind_storage_sub (fun sl3 _ => ?_) (by omega)
          refine Bounded.bind_sub (places_ndwire_read_work role p envelope s sl1 sl2 sl3 s1.device_mtu) (fun o1 _ _ => ?_) (by omega)
          cases o1 with
          | none => exact Bounded.pure_le _ _
          | some read =>
            refine Bounded.bind_sub (K₁ := 285) (Bounded.ite_same
              (fun _ => places_expire_anycast_owed_work s1 now hs1inv.owed_len_le)
              (fun _ => Bounded.pure_le _ _)) (fun s2 cs2 hs2 => ?_) (by omega)
            have hs2inv : PlacesLinkInv s2 := by
              split at hs2
              · exact (places_expire_anycast_owed_inv hs1inv
                  ((fictionet_layer_link.Counted.discovery.Link.expire_anycast_owed.erase
                    Effect.Places.placesMem s1 now s2).mpr ⟨cs2, hs2⟩)).1
              · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok hs2; exact hs1inv
            cases read.header with
            | RouterSolicitation =>
              refine (Bounded.bind (K₂ := 0) (places_router_solicited_work s2 now envelope.source read.slla hs2inv)
                fun _ => Bounded.pure _).mono ?_; omega
            | RouterAdvertisement _ _ _ _ _ _ =>
              refine (Bounded.bind (K₂ := 0) (places_router_advertised_work s2 now envelope read) fun _ => Bounded.pure _).mono ?_; omega
            | NeighborSolicitation target =>
              refine (Bounded.bind (K₂ := 0) (places_solicited_work s2 now envelope target read hs2inv) fun _ => Bounded.pure _).mono ?_; omega
            | NeighborAdvertisement r s o tgt =>
              refine (Bounded.bind (K₂ := 0) (places_advertised_work s2 now tgt (r, s, o) read.tlla hs2inv) fun _ => Bounded.pure _).mono ?_; omega
            | Redirect tgt dst =>
              refine (Bounded.bind (K₂ := 0) (places_redirected_work s2 now tgt dst read.tlla) fun _ => Bounded.pure _).mono ?_; omega
      have hbt : b = true := by
        obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
        obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
        obtain ⟨⟨_, _⟩, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
        obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
        obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
        split at hrun
        · exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok hrun).1).1
        · obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
          obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
          obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
          obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
          obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
          obtain ⟨o1, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
          cases o1 with
          | none => exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok hrun).1).1
          | some read =>
            obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
            cases hrh : read.header with
            | RouterSolicitation | RouterAdvertisement _ _ _ _ _ _ | NeighborSolicitation _ | NeighborAdvertisement _ _ _ _ | Redirect _ _ =>
              rw [hrh] at hrun
              obtain ⟨_, _, _, _, hrun, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
              exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok hrun).1).1
      subst b; simp only [↓reduceIte]; omega

private theorem places_client_work (self : PLink) (from_ : Array U8 6#usize) (kind : U16)
    (cast : fictionet_interface_packets.LinkCast) (data : Slice U8)
    (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device)
    (l' : PLink) (c : Nat) (hinv : PlacesLinkInv self) :
    (fictionet_layer_link.Counted.Link.client Effect.Places.placesMem self from_ kind cast data).run =
      ok ((a, l'), c) →
    c ≤ (match a with
      | .Up (.Packet (.Ipv4 _ _)) | .Up (.Packet (.Ipv6 _ _)) => 50
      | _ => 22500) + 36 * data.length := by
  intro hrun
  unfold fictionet_layer_link.Counted.Link.client at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨bs, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc2 : c2 ≤ 4 := Nat.le_trans
    ((fictionet_layer_link.Counted.Link.sent_here.bounded Effect.Places.placesMem self from_ kind cast).run_le h2)
    (by cost_norm; omega)
  cases bs with
  | true =>
    simp only [↓reduceIte] at hrun
    obtain ⟨heq, hc3⟩ := _root_.Counted.run_pure_value_ok hrun
    obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨o, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc4 : c4 ≤ 16 := Nat.le_trans
      ((fictionet_layer_link.Counted.input_of.bounded kind cast data).run_le h4) (by cost_norm; omega)
    cases o with
    | none =>
      dsimp only at hrun
      split at hrun
      · obtain ⟨s1, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hc6 := (places_arp_frame_work self data hinv).run_le h6
        obtain ⟨heq, hc7⟩ := _root_.Counted.run_pure_value_ok hrun
        obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
      · obtain ⟨heq, hc5⟩ := _root_.Counted.run_pure_value_ok hrun
        obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
    | some inp =>
      dsimp only at hrun
      split at hrun
      · obtain ⟨bd, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hc6 : c6 ≤ 4 := Nat.le_trans
          ((fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem self).run_le h6)
          (by cost_norm; omega)
        cases bd with
        | true =>
          simp only [↓reduceIte] at hrun
          obtain ⟨heq, hc7⟩ := _root_.Counted.run_pure_value_ok hrun
          obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨⟨b2, s1⟩, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
          dsimp only at hrun
          have hc8 := places_discovery_work self self.now from_ data b2 s1 c8 hinv h8
          cases b2 with
          | true =>
            simp only [↓reduceIte] at hrun
            obtain ⟨heq, hc9⟩ := _root_.Counted.run_pure_value_ok hrun
            obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a
            simp only [↓reduceIte] at hc8; dsimp only; omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨heq, hc9⟩ := _root_.Counted.run_pure_value_ok hrun
            obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a
            simp only [Bool.false_eq_true, ↓reduceIte] at hc8
            cases inp <;> dsimp only <;> omega
      · obtain ⟨heq, hc5⟩ := _root_.Counted.run_pure_value_ok hrun
        obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a
        cases inp <;> dsimp only <;> omega

/-- Tight `Link::arrive` step bound on `RouterLink`, separating packet arrivals
(`≤ 150 + 48 * bytes.length`) from non-packet arrivals (`≤ 24000 + 48 * bytes.length`). -/
theorem places_arrive_frame_work (l : PLink) (ms : U64) (bytes : Slice U8)
    (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device)
    (l' : PLink) (c : Nat) (hinv : PlacesLinkInv l) :
    (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Effect.Places.placesMem l ms { bytes }).run = ok ((a, l'), c) →
    c ≤ (match a with
      | .Up (.Packet (.Ipv4 _ _)) | .Up (.Packet (.Ipv6 _ _)) => 150
      | _ => 24000) + 48 * bytes.length := by
  intro hrun
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨now1, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc2 : c2 ≤ 4 := Nat.le_trans
    ((fictionet_core.Counted.layer.call_time.bounded ms).run_le h2) (by cost_norm; omega)
  cases hm : l.medium with
  | Ip =>
    simp only [hm, _root_.Counted.c_pure_bind_value, ↓reduceIte] at hrun
    split at hrun
    · obtain ⟨heq, hc3⟩ := _root_.Counted.run_pure_value_ok hrun
      obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
    · obtain ⟨b1, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc4 : c4 ≤ 4 := Nat.le_trans
        ((fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem _).run_le h4)
        (by cost_norm; omega)
      obtain ⟨a1, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc6 : c6 ≤ 20 := Nat.le_trans
        ((fictionet_layer_link.Counted.arrive_ip.bounded bytes b1).run_le h6) (by cost_norm; omega)
      obtain ⟨heq, hc7⟩ := _root_.Counted.run_pure_value_ok hrun
      obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a
      cases a1 with
      | Up ti =>
        cases ti with
        | Packet pkt => cases pkt <;> (dsimp only; omega)
        | Address _ | Unreachable _ | Parameters _ => dsimp only; omega
      | Done | Held | Refused _ => dsimp only; omega
  | Ethernet =>
    simp only [hm, _root_.Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨s1, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc4 : c4 ≤ 12 := Nat.le_trans
      ((fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem _ now1).run_le h4)
      (by cost_norm; omega)
    have hs1inv : PlacesLinkInv s1 :=
      Effect.Interface.places_advance_inv (placesLinkInv_copy hinv)
        ((fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem _ now1 s1).mpr ⟨c4, h4⟩)
    split at hrun
    · obtain ⟨heq, hc5⟩ := _root_.Counted.run_pure_value_ok hrun
      obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
    · obtain ⟨_, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc6 : c6 ≤ 4 := Nat.le_trans
        ((fictionet_layer_link.Counted.Link.unicast4_here.bounded Effect.Places.placesMem s1 bytes).run_le h6)
        (by cost_norm; omega)
      split at hrun
      · obtain ⟨_, cl1, c8, hl1, hrun, hel1⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hcl1 : cl1 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl1)
        obtain ⟨heq, hc8⟩ := _root_.Counted.run_pure_value_ok hrun
        obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
      · split at hrun
        · unfold fictionet_layer_link.Counted.Link.arrive_short at hrun
          obtain ⟨_, ct0, c8, ht0, hrun, het0⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hct0 : ct0 ≤ 1 := Bounded.tick.run_le ht0
          obtain ⟨bs, c9, c10, h9, hrun, he9⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hc9 : c9 ≤ 4 := Nat.le_trans
            ((fictionet_layer_link.Counted.complete_short.bounded bytes).run_le h9) (by cost_norm; omega)
          cases bs with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨heq, hc10⟩ := _root_.Counted.run_pure_value_ok hrun
            obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
          | true =>
            simp only [↓reduceIte] at hrun
            obtain ⟨_, cl1, c11, hl1, hrun, hel1⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl1 : cl1 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl1)
            obtain ⟨_, cl2, c12, hl2, hrun, hel2⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl2 : cl2 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl2)
            obtain ⟨_, cl3, c13, hl3, hrun, hel3⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl3 : cl3 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl3)
            obtain ⟨_, cl4, c14, hl4, hrun, hel4⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl4 : cl4 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl4)
            obtain ⟨_, cl5, c15, hl5, hrun, hel5⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl5 : cl5 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl5)
            obtain ⟨outer, cl6, c16, hl6, hrun, hel6⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl6 : cl6 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl6)
            have hshort_tail : ∀ (kind : U16) (start : Usize) (ctail : Nat),
                (counted_do
                  let i5 ← _root_.Counted.lift (Slice.index_usize bytes 0#usize)
                  let i6 ← _root_.Counted.lift (Slice.index_usize bytes 1#usize)
                  let i7 ← _root_.Counted.lift (Slice.index_usize bytes 2#usize)
                  let i8 ← _root_.Counted.lift (Slice.index_usize bytes 3#usize)
                  let i9 ← _root_.Counted.lift (Slice.index_usize bytes 4#usize)
                  let i10 ← _root_.Counted.lift (Slice.index_usize bytes 5#usize)
                  let i11 ← _root_.Counted.lift (Slice.index_usize bytes 6#usize)
                  let i12 ← _root_.Counted.lift (Slice.index_usize bytes 7#usize)
                  let i13 ← _root_.Counted.lift (Slice.index_usize bytes 8#usize)
                  let i14 ← _root_.Counted.lift (Slice.index_usize bytes 9#usize)
                  let i15 ← _root_.Counted.lift (Slice.index_usize bytes 10#usize)
                  let i16 ← _root_.Counted.lift (Slice.index_usize bytes 11#usize)
                  let cast ← fictionet_layer_link.Counted.cast_of
                    (Array.make 6#usize [ i5, i6, i7, i8, i9, i10 ])
                  let b1 ←
                    match cast with
                    | fictionet_interface_packets.LinkCast.Unicast => _root_.Counted.C.pure true
                    | fictionet_interface_packets.LinkCast.Multicast => _root_.Counted.C.pure false
                    | fictionet_interface_packets.LinkCast.Broadcast => _root_.Counted.C.pure false
                  let b2 ←
                    _root_.Counted.lift (core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                      (Array.make 6#usize [ i5, i6, i7, i8, i9, i10 ]) s1.address)
                  if b1 && b2
                  then _root_.Counted.C.pure (fictionet_core.layer.Arrival.Done, s1)
                  else
                    let s ←
                      _root_.Counted.lift (core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start })
                    fictionet_layer_link.Counted.Link.client Effect.Places.placesMem s1
                      (Array.make 6#usize [ i11, i12, i13, i14, i15, i16 ]) kind cast s).run =
                  ok ((a, l'), ctail) →
                ctail ≤ (match a with
                  | .Up (.Packet (.Ipv4 _ _)) | .Up (.Packet (.Ipv6 _ _)) => 60
                  | _ => 22600) + 36 * bytes.length := by
              intro kind start ctail hrun
              obtain ⟨_, x1, y1, hx1, hrun, hex1⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx1z : x1 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx1)
              obtain ⟨_, x2, y2, hx2, hrun, hex2⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx2z : x2 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx2)
              obtain ⟨_, x3, y3, hx3, hrun, hex3⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx3z : x3 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx3)
              obtain ⟨_, x4, y4, hx4, hrun, hex4⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx4z : x4 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx4)
              obtain ⟨_, x5, y5, hx5, hrun, hex5⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx5z : x5 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx5)
              obtain ⟨_, x6, y6, hx6, hrun, hex6⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx6z : x6 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx6)
              obtain ⟨_, x7, y7, hx7, hrun, hex7⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx7z : x7 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx7)
              obtain ⟨_, x8, y8, hx8, hrun, hex8⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx8z : x8 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx8)
              obtain ⟨_, x9, y9, hx9, hrun, hex9⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx9z : x9 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx9)
              obtain ⟨_, x10, y10, hx10, hrun, hex10⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx10z : x10 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx10)
              obtain ⟨_, x11, y11, hx11, hrun, hex11⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx11z : x11 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx11)
              obtain ⟨_, x12, y12, hx12, hrun, hex12⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hx12z : x12 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hx12)
              obtain ⟨cast, ccast, c17, hcast, hrun, hecast⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hccast : ccast ≤ 4 := Nat.le_trans
                ((fictionet_layer_link.Counted.cast_of.bounded _).run_le hcast) (by cost_norm; omega)
              obtain ⟨_, cb1, c18, hb1, hrun, heb1⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hcb1 : cb1 = 0 := by cases cast <;> exact (_root_.Counted.run_pure_value_ok hb1).2
              obtain ⟨_, cb2, c19, hb2, hrun, heb2⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hcb2 : cb2 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hb2)
              split at hrun
              · obtain ⟨heq, hc19⟩ := _root_.Counted.run_pure_value_ok hrun
                obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
              · obtain ⟨s, cs, c20, hs, hrun, hes⟩ := _root_.Counted.run_bind_inv_explicit hrun
                have hcs : cs = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hs)
                have hslen : s.length ≤ bytes.length :=
                  _root_.Counted.len_le_index_range_from (_root_.Counted.run_lift_ok hs)
                have hc20 := places_client_work s1 _ kind cast s a l' c20 hs1inv hrun
                have hmul := Nat.mul_le_mul_left 36 hslen
                cases a with
                | Up ti =>
                  cases ti with
                  | Packet pkt => cases pkt <;> (dsimp only at hc20 ⊢; omega)
                  | Address _ | Unreachable _ | Parameters _ => dsimp only at hc20 ⊢; omega
                | Done | Held | Refused _ => dsimp only at hc20 ⊢; omega
            split at hrun
            · obtain ⟨_, m1, n1, hm1, hrun, hem1⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hm1z : m1 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hm1)
              obtain ⟨_, m2, n2, hm2, hrun, hem2⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hm2z : m2 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hm2)
              obtain ⟨_, m3, n3, hm3, hrun, hem3⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hm3z : m3 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hm3)
              obtain ⟨_, m4, n4, hm4, hrun, hem4⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hm4z : m4 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hm4)
              obtain ⟨_, m5, n5, hm5, hrun, hem5⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hm5z : m5 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hm5)
              obtain ⟨ctrl, m6, n6, hm6, hrun, hem6⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hm6z : m6 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hm6)
              obtain ⟨_, cvlan, nvlan, hvlan, hrun, hevlan⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hcvlan : cvlan ≤ 4 := Nat.le_trans
                ((fictionet_layer_link.Counted.on_a_vlan.bounded ctrl).run_le hvlan)
                (by cost_norm; omega)
              split at hrun
              · obtain ⟨heq, hnvlan⟩ := _root_.Counted.run_pure_value_ok hrun
                obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
              · obtain ⟨_, k1, r1, hk1, hrun, hek1⟩ := _root_.Counted.run_bind_inv_explicit hrun
                have hk1z : k1 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hk1)
                obtain ⟨_, k2, r2, hk2, hrun, hek2⟩ := _root_.Counted.run_bind_inv_explicit hrun
                have hk2z : k2 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hk2)
                obtain ⟨_, k3, r3, hk3, hrun, hek3⟩ := _root_.Counted.run_bind_inv_explicit hrun
                have hk3z : k3 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hk3)
                obtain ⟨_, k4, r4, hk4, hrun, hek4⟩ := _root_.Counted.run_bind_inv_explicit hrun
                have hk4z : k4 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hk4)
                obtain ⟨_, k5, r5, hk5, hrun, hek5⟩ := _root_.Counted.run_bind_inv_explicit hrun
                have hk5z : k5 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hk5)
                obtain ⟨kind, k6, r6, hk6, hrun, hek6⟩ := _root_.Counted.run_bind_inv_explicit hrun
                have hk6z : k6 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hk6)
                have htail := hshort_tail kind 18#usize r6 hrun
                cases a with
                | Up ti =>
                  cases ti with
                  | Packet pkt => cases pkt <;> (dsimp only at htail ⊢; omega)
                  | Address _ | Unreachable _ | Parameters _ => dsimp only at htail ⊢; omega
                | Done | Held | Refused _ => dsimp only at htail ⊢; omega
            · have htail := hshort_tail outer HEADER c16 hrun
              cases a with
              | Up ti =>
                cases ti with
                | Packet pkt => cases pkt <;> (dsimp only at htail ⊢; omega)
                | Address _ | Unreachable _ | Parameters _ => dsimp only at htail ⊢; omega
              | Done | Held | Refused _ => dsimp only at htail ⊢; omega
        · obtain ⟨longest, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hc8 : c8 ≤ 4 := by
            split at h8
            · obtain ⟨_, cl1, ca1, hl1, h8, hea1⟩ := _root_.Counted.run_bind_inv_explicit h8
              have hcl1 : cl1 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl1)
              obtain ⟨_, cl2, ca2, hl2, h8, hea2⟩ := _root_.Counted.run_bind_inv_explicit h8
              have hcl2 : cl2 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl2)
              obtain ⟨i5, cl3, ca3, hl3, h8, hea3⟩ := _root_.Counted.run_bind_inv_explicit h8
              have hcl3 : cl3 = 0 := by
                split at hl3
                · exact Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hl3)
                · exact (_root_.Counted.run_pure_value_ok hl3).2
              have hca3 : ca3 ≤ 4 := Nat.le_trans
                ((fictionet_layer_link.Counted.Link.longest.bounded Effect.Places.placesMem s1 i5).run_le h8)
                (by cost_norm; omega)
              omega
            · exact (_root_.Counted.run_pure_value_ok h8).2 ▸ Nat.zero_le _
          obtain ⟨r, c10, c11, h10, hrun, he10⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hc10 : c10 ≤ 30 := Nat.le_trans
            ((fictionet_proto_link.Counted.ethernet.decode_up_to.bounded bytes longest).run_le h10)
            (by cost_norm; omega)
          cases r with
          | Err _ =>
            obtain ⟨heq, hc11⟩ := _root_.Counted.run_pure_value_ok hrun
            obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
          | Ok frame =>
            dsimp only at hrun
            obtain ⟨_, cbv, c11', hbv, hrun, hebv⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcbv : cbv ≤ 4 := by
              cases hft : frame.tag with
              | none =>
                rw [hft] at hbv
                exact (_root_.Counted.run_pure_value_ok hbv).2 ▸ Nat.zero_le _
              | some control =>
                rw [hft] at hbv
                obtain ⟨_, cv1, cv2, hv1, hv2, hev⟩ := _root_.Counted.run_bind_inv_explicit hbv
                have hcv1 : cv1 ≤ 4 := Nat.le_trans
                  ((fictionet_layer_link.Counted.on_a_vlan.bounded control).run_le hv1)
                  (by cost_norm; omega)
                have hcv2 : cv2 = 0 := by split at hv2 <;> exact (_root_.Counted.run_pure_value_ok hv2).2
                omega
            split at hrun
            · obtain ⟨heq, hc11'⟩ := _root_.Counted.run_pure_value_ok hrun
              obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
            · obtain ⟨cast, c12, c13, h12, hrun, he12⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hc12 : c12 ≤ 4 := Nat.le_trans
                ((fictionet_layer_link.Counted.cast_of.bounded frame.destination).run_le h12)
                (by cost_norm; omega)
              obtain ⟨_, cb1, c14, hb1, hrun, heb1⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hcb1 : cb1 = 0 := by cases cast <;> exact (_root_.Counted.run_pure_value_ok hb1).2
              obtain ⟨_, cb2, c15, hb2, hrun, heb2⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hcb2 : cb2 = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hb2)
              split at hrun
              · obtain ⟨heq, hc15⟩ := _root_.Counted.run_pure_value_ok hrun
                obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
              · cases hfp : frame.payload with
                | Llc _ =>
                  rw [hfp] at hrun
                  obtain ⟨heq, hc15⟩ := _root_.Counted.run_pure_value_ok hrun
                  obtain ⟨ha, _⟩ := Prod.mk.inj heq; subst a; dsimp only; omega
                | Typed kind span =>
                  rw [hfp] at hrun
                  dsimp only at hrun
                  obtain ⟨s, cs, c16, hs, hrun, hes⟩ := _root_.Counted.run_bind_inv_explicit hrun
                  have hcs : cs = 0 := Nat.eq_zero_of_le_zero ((Bounded.lift _).run_le hs)
                  have hslen : s.length ≤ bytes.length :=
                    _root_.Counted.len_le_index_range (_root_.Counted.run_lift_ok hs)
                  have hc16 := places_client_work s1 frame.source kind cast s a l' c16 hs1inv hrun
                  have hmul := Nat.mul_le_mul_left 36 hslen
                  cases a with
                  | Up ti =>
                    cases ti with
                    | Packet pkt => cases pkt <;> (dsimp only at hc16 ⊢; omega)
                    | Address _ | Unreachable _ | Parameters _ => dsimp only at hc16 ⊢; omega
                  | Done | Held | Refused _ => dsimp only at hc16 ⊢; omega

/-! ## 3. Discharge of `Top.PlacesFrameWorkContract` and headroom verification -/

/-- Discharges `Top.PlacesFrameWorkContract` for `RouterLink` at concrete bounds
`(K_wrap6, K_want4, K_want6, K_arrive_up, K_arrive_done, K_arrive_b) = (2000, 400, 10000, 150, 24000, 48)`. -/
theorem placesFrameWorkContract : PlacesFrameWorkContract 2000 400 10000 150 24000 48 :=
  { wrap_v6_work := places_wrap_v6_work
    want_v4_work := places_want_v4_work
    want_v6_work := places_want_v6_work
    arrive_work := places_arrive_frame_work }

theorem placesFrameWorkContract_wrap_want_le : 800 + 2000 + max 400 10000 ≤ 60000 := by decide
theorem placesFrameWorkContract_arrive_v4_le : 150 + 2 * 400 ≤ 1600 := by decide
theorem placesFrameWorkContract_arrive_v6_le : 150 + 2 * 2000 + 2 * max 400 10000 ≤ 53000 := by decide
theorem placesFrameWorkContract_arrive_done_le : 24000 ≤ 77000 := by decide
theorem placesFrameWorkContract_arrive_b_le : 48 ≤ 128 := by decide

end RouterProofs.Top
