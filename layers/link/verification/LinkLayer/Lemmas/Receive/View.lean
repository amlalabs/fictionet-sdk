import CodecMeaning.Checksum.Folding
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Receive.Envelope
import LinkLayer.Lemmas.StationSend

/-! # Link layer receive: Ethernet framing, `ndwire.envelope`, and `ndwire.read`

This file: `own_in_spec`, `cache_is_router_in_loop_spec`, `cache_is_router_in_spec`, `view_receiver_calls`, `gatherOne`, `gather_eq`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerReceive

local notation "wire " p => List.map _root_.Link.ofWire (Slice.val p)

theorem own_in_spec (own : Slice nd.Own) (address : U128) (state : nd.OwnState)
    (hnodup : (own.val.map (·.address)).Nodup) :
    nd.own_in own address state = ok (own.val.any fun o => o.address == address &&
      match o.state, state with
      | .Tentative, .Tentative => true
      | .Assigned, .Assigned => true
      | .Duplicate, .Duplicate => true
      | _, _ => false) := by
  unfold nd.own_in nd.own_place_in
  obtain ⟨idx, own_place_in_loop_post⟩ := own_place_in_loop_spec own address own.val.length 0#usize rfl (Nat.zero_le _)
  have hidx := own_place_in_loop_post.run
  have hle := own_place_in_loop_post.le
  have hpre := own_place_in_loop_post.before
  have hhit := own_place_in_loop_post.found
  rw [hidx, Std.bind_ok]
  by_cases he : idx = Slice.len own
  · simp only [he, ↓reduceIte]
    have hnone : (own.val.any fun o => o.address == address &&
        match o.state, state with
        | .Tentative, .Tentative => true
        | .Assigned, .Assigned => true
        | .Duplicate, .Duplicate => true
        | _, _ => false) = false := by
      apply List.any_eq_false.mpr
      intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hne := hpre j (Nat.zero_le _) (by rw [he]; scalar_tac)
      rw [LinkStationSend.getD_eq _ _ _ hj] at hne
      simp [hne]
    rw [hnone]
  · simp only [he, ↓reduceIte]
    have hlt : idx.val < own.val.length := by
      have : idx.val ≠ own.val.length := fun e => he (UScalar.eq_of_val_eq e)
      omega
    have hget : Slice.index_usize own idx = ok own.val[idx.val] := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, hlt]
    rw [hget, Std.bind_ok]
    have haddr : own.val[idx.val].address = address := by
      have := hhit hlt
      rwa [LinkStationSend.getD_eq _ _ _ hlt] at this
    have huniq : ∀ j (hj : j < own.val.length), own.val[j].address = address → j = idx.val := by
      intro j hj hja
      by_contra hne
      have hnd := List.nodup_iff_injective_getElem.mp hnodup
      have := @hnd ⟨j, by simpa using hj⟩ ⟨idx.val, by simpa using hlt⟩ (by simp [hja, haddr])
      exact hne (by simpa using this)
    have hmatch : ∀ (a b : nd.OwnState),
        (own.val.any fun o => o.address == address &&
          match o.state, b with
          | .Tentative, .Tentative => true
          | .Assigned, .Assigned => true
          | .Duplicate, .Duplicate => true
          | _, _ => false) =
        (match own.val[idx.val].state, b with
         | .Tentative, .Tentative => true
         | .Assigned, .Assigned => true
         | .Duplicate, .Duplicate => true
         | _, _ => false) := by
      intro _ b
      cases hval : (match own.val[idx.val].state, b with
         | .Tentative, .Tentative => true
         | .Assigned, .Assigned => true
         | .Duplicate, .Duplicate => true
         | _, _ => false)
      · apply List.any_eq_false.mpr
        intro o ho
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        by_cases hja : own.val[j].address = address
        · have hj' := huniq j hj hja
          subst hj'
          simp [hja, hval]
        · simp [hja]
      · apply List.any_eq_true.mpr
        exact ⟨own.val[idx.val], List.getElem_mem hlt, by simp [haddr, hval]⟩
    rw [hmatch own.val[idx.val].state state]
    cases own.val[idx.val].state <;> cases state <;> rfl

theorem cache_is_router_in_loop_spec (cache : Slice nd.Neighbour6) (address : U128)
    (k : Nat) (at' : Usize) (hk : cache.val.length - at'.val = k) (hle : at'.val ≤ cache.val.length) :
    nd.cache_is_router_in_loop cache address at' =
      ok ((cache.val.drop at'.val).any fun n =>
        (decide (n.address = address) && decide (¬ n.failed = true)) &&
          match n.entry.router with | .No => false | .Yes => true) := by
  induction k generalizing at' with
  | zero =>
    have heq : at'.val = cache.val.length := by omega
    rw [nd.cache_is_router_in_loop]
    have hlt : ¬ at' < Slice.len cache := by intro h; scalar_tac
    simp only [hlt, ↓reduceIte, heq, List.drop_length, List.any_nil]
  | succ k ih =>
    have hlt : at'.val < cache.val.length := by omega
    have hlt_u : at' < Slice.len cache := by scalar_tac
    rw [nd.cache_is_router_in_loop]
    simp only [hlt_u, ↓reduceIte]
    have hget : Slice.index_usize cache at' = ok cache.val[at'.val] := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hlt, getElem?_pos]; rfl
    rw [hget, Std.bind_ok]
    rw [List.drop_eq_getElem_cons hlt, List.any_cons]
    obtain ⟨next, add, nextVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have nextIndex : next.val = at'.val + 1 := by simpa using nextVal
    have tail := ih next (by omega) (by omega)
    rw [nextIndex] at tail
    cases hr : cache.val[at'.val].entry.router <;>
      by_cases hfailed : cache.val[at'.val].failed = true <;>
      by_cases heq : cache.val[at'.val].address = address <;>
      simp [hfailed, heq, add, Std.bind_ok, tail] <;>
      first
      | exact Or.inl ⟨heq, Bool.eq_false_iff.mpr hfailed⟩
      | intro ha hf
        first
        | exact (heq ha).elim
        | exact Bool.noConfusion (hfailed.symm.trans hf)

theorem cache_is_router_in_spec (cache : Slice nd.Neighbour6) (address : U128) :
    nd.cache_is_router_in cache address =
      ok (address != 0#u128 && cache.val.any fun n =>
        (decide (n.address = address) && decide (¬ n.failed = true)) &&
          match n.entry.router with | .No => false | .Yes => true) := by
  unfold nd.cache_is_router_in
  by_cases hz : address = 0#u128
  · simp [hz]
  · have hnz : (address != 0#u128) = true := by simp [hz]
    simp only [hz, ↓reduceIte, hnz, Bool.true_and]
    simpa using cache_is_router_in_loop_spec cache address cache.val.length 0#usize rfl (Nat.zero_le _)

/-- `ndwire.View` for a `StateInv` state satisfies `LinkNdHeader.ReceiverCalls` with `q.nd.rx c`. -/
theorem view_receiver_calls {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (ownSl : Slice nd.Own) (hownSl : ownSl.val = s.nd.own.val.take s.nd.own_len.val)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) :
    let v : ndwire.View :=
      { max_mtu := s.device_mtu, own := ownSl, dests := s.nd.dests.to_slice,
        cache := s.nd.cache.to_slice, routers := s.nd.routers.to_slice }
    LinkNdHeader.ReceiverCalls ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView v (q.nd.rx c s.now.val) ∧
    ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.configured_mtu v = ok (some s.device_mtu) ∧
    (q.nd.rx c s.now.val).configuredMtu = some s.device_mtu.val ∧
    (q.nd.rx c s.now.val).WellFormed := by
  have hip : ∀ x : U128, LinkWire.ip6 x.val = ip6Of x := fun x => by
    rw [← LinkRfc.ip6At_beBytes]; rfl
  let v : ndwire.View :=
    { max_mtu := s.device_mtu, own := ownSl, dests := s.nd.dests.to_slice,
      cache := s.nd.cache.to_slice, routers := s.nd.routers.to_slice }
  have hvalid_eq : ∀ a : U128,
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.valid v a =
        ok ((q.nd.rx c s.now.val).valid (LinkWire.ip6 a.val)) := by
    intro a
    unfold ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.valid
    rw [own_in_spec ownSl a .Assigned (by rw [hownSl]; exact inv.own_nodup), hownSl, hip]
    congr 1
    change _ = q.nd.assigned (ip6Of a)
    unfold _root_.Link.Calls.NdState.assigned
    rw [inv.own_eq]
    simp only [List.any_filterMap]
    refine List.any_congr rfl fun o => ?_
    cases o.state with
    | Tentative => simp
    | Assigned =>
      simp only []
      by_cases he : o.address = a
      · subst he; simp
      · have hne : ip6Of o.address ≠ ip6Of a := fun e => he (ip6Of_inj e)
        simp [he, hne]
    | Duplicate => simp
  have htent_eq : ∀ a : U128,
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.tentative v a =
        ok ((q.nd.rx c s.now.val).tentative (LinkWire.ip6 a.val)) := by
    intro a
    unfold ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.tentative
    rw [own_in_spec ownSl a .Tentative (by rw [hownSl]; exact inv.own_nodup), hownSl, hip]
    congr 1
    change _ = q.nd.tentative (ip6Of a)
    unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
    rw [inv.own_eq, Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq, Bool.and_eq_true, Option.isSome_iff_exists,
      List.findSome?_eq_some_iff]
    constructor
    · rintro ⟨o, ho, haddr, hst⟩
      have ho_t : o.state = .Tentative := by cases hs : o.state <;> simp [hs] at hst; rfl
      refine ⟨⟨o.dad.sent.val, 0⟩, ?_⟩
      -- Show `findSome?` finds `some ⟨o.dad.sent.val, 0⟩`
      have hmem : (⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩,
          none, none⟩ : _root_.Link.Nd.Host.OwnAddress) ∈
          (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none := by
        rw [List.mem_filterMap]; exact ⟨o, ho, by simp [ho_t]⟩
      obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hmem
      have hnone : ∀ x ∈ l1, (if x.address = ip6Of a then
          match x.status with | .tentative d => some d | .assigned _ => none
        else none) = none := by
        intro x hx
        by_cases hxa : x.address = ip6Of a
        · exfalso
          have hxmem : x ∈ l1 ++ (⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩,
              none, none⟩ : _root_.Link.Nd.Host.OwnAddress) :: l2 := by simp [hx]
          rw [← hsplit, List.mem_filterMap] at hxmem
          obtain ⟨ox, hox, hox_eq⟩ := hxmem
          have hox_addr : ox.address = a := by
            cases hoxs : ox.state <;> simp [hoxs] at hox_eq
            · rw [← hox_eq] at hxa; exact ip6Of_inj hxa
            · rw [← hox_eq] at hxa; exact ip6Of_inj hxa
          -- By `own_nodup`, `x` cannot appear before `o` in the mapped list!
          have hnodup_map : (((s.nd.own.val.take s.nd.own_len.val).filterMap (fun o =>
              match o.state with
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
              | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
              | .Duplicate => none : nd.Own → Option _root_.Link.Nd.Host.OwnAddress)).map (·.address)).Nodup := by
            have h1 := inv.own_nodup
            have hsub : ∀ (l : List nd.Own), (l.map nd.Own.address).Nodup →
                ((l.filterMap (fun o =>
                  match o.state with
                  | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
                  | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
                  | .Duplicate => none : nd.Own → Option _root_.Link.Nd.Host.OwnAddress)).map (·.address)).Nodup := by
              intro l hl
              induction l with
              | nil => simp
              | cons u us ihu =>
                simp only [List.map_cons, List.nodup_cons] at hl
                simp only [List.filterMap_cons]
                cases hu : u.state with
                | Duplicate => exact ihu hl.2
                | Tentative | Assigned =>
                  simp only [List.map_cons, List.nodup_cons]
                  refine ⟨?_, ihu hl.2⟩
                  intro hmem'
                  rw [List.mem_map] at hmem'
                  obtain ⟨y, hy, hyaddr⟩ := hmem'
                  rw [List.mem_filterMap] at hy
                  obtain ⟨oy, hoy, hoyeq⟩ := hy
                  have : oy.address = u.address := by
                    cases hoys : oy.state <;> simp [hoys] at hoyeq
                    · rw [← hoyeq] at hyaddr; exact ip6Of_inj hyaddr
                    · rw [← hoyeq] at hyaddr; exact ip6Of_inj hyaddr
                  exact hl.1 (List.mem_map.mpr ⟨oy, hoy, this⟩)
            exact hsub _ h1
          rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnodup_map
          exact hnodup_map.2.2 x.address (List.mem_map.mpr ⟨x, hx, rfl⟩)
            (ip6Of o.address) (by simp) (hxa.trans (congrArg ip6Of haddr.symm))
        · simp only [hxa, ↓reduceIte]
      exact ⟨l1, _, l2, hsplit, by simp [haddr], hnone⟩
    · rintro ⟨d, l1, x, l2, hsplit, hx_res, -⟩
      have hxmem : x ∈ (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
          match o.state with
          | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
          | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
          | .Duplicate => none := hsplit ▸ List.mem_append_right l1 List.mem_cons_self
      rw [List.mem_filterMap] at hxmem
      obtain ⟨o, ho, ho_eq⟩ := hxmem
      cases host : o.state <;> simp [host] at ho_eq
      · subst ho_eq
        simp only at hx_res
        split at hx_res
        · rename_i haddr
          exact ⟨o, ho, ip6Of_inj haddr, by simp [host]⟩
        · cases hx_res
      · subst ho_eq
        simp only at hx_res
        split at hx_res <;> cases hx_res
  refine ⟨?_, rfl, by simp [_root_.Link.Calls.NdState.rx, inv.device_mtu_eq, inv.configured_mtu_bound], ?_⟩
  · exact
      { role := rfl
        valid := hvalid_eq
        proxied := fun _ => rfl
        tentative := htent_eq
        firstHop := fun d => by
          dsimp only [v]
          unfold ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.first_hop
            nd.first_hop_router_in
          obtain ⟨hop, hhop, hval⟩ := first_hop_in_spec s.nd.dests.to_slice d
          rw [hhop, Std.bind_ok]
          have hdest_eq : hop.map (fun x => LinkWire.ip6 x.val) = q.nd.dest (ip6Of d) := by
            rw [hval, inv.dests_eq]
            simp only [Array.val_to_slice]
            by_cases hz : d = 0#u128
            · subst hz
              simp only [↓reduceIte, Option.map_none]
              symm
              rw [Option.map_eq_none_iff, List.find?_eq_none]
              intro x _
              by_cases hx : x.destination = 0#u128
              · simp [hx]
              · have hne : ip6Of x.destination ≠ ip6Of 0#u128 := fun e => hx (ip6Of_inj e)
                simp [hne]
            · simp only [hz, ↓reduceIte]
              have hpred : (fun x : nd.Dest6 => x.destination == d) =
                  (fun x : nd.Dest6 => x.destination != 0#u128 && decide (ip6Of x.destination = ip6Of d)) := by
                funext x
                by_cases hx : x.destination = d
                · subst hx; simp [hz]
                · have hne : ip6Of x.destination ≠ ip6Of d := fun e => hx (ip6Of_inj e)
                  simp [hx, hne]
              rw [hpred]
              cases s.nd.dests.val.find? (fun x => x.destination != 0#u128 && decide (ip6Of x.destination = ip6Of d)) with
              | none => rfl
              | some x => simp [hip]
          rw [hip]
          change ∃ res : Option U128, _ = ok res ∧ res.map (fun x => LinkWire.ip6 x.val) = q.nd.firstHopRouter s.now.val (ip6Of d)
          unfold _root_.Link.Calls.NdState.firstHopRouter
          rw [← hdest_eq]
          cases hop with
          | none => exact ⟨none, rfl, rfl⟩
          | some h =>
            simp only [Option.map_some]
            by_cases hself : h = d
            · subst hself
              exact ⟨none, by simp, by simp [hip]⟩
            · have hne_ip : LinkWire.ip6 h.val ≠ ip6Of d := by
                rw [hip]; exact fun e => hself (ip6Of_inj e)
              simp only [hself, ↓reduceIte, hne_ip, ne_eq, not_false_eq_true, true_and]
              rw [router_in_spec, cache_is_router_in_spec, Std.bind_ok, Std.bind_ok]
              have halive_eq : (q.nd.routers (LinkWire.ip6 h.val)).any (s.now.val < ·) =
                  (q.nd.routers (LinkWire.ip6 h.val)).isSome := by
                rw [hip, inv.routers_eq]
                cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = ip6Of h)) with
                | none => rfl
                | some r =>
                  have hmem := List.mem_of_find?_eq_some hf
                  have hpred := List.find?_some hf
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hpred
                  have hlt := hlive r hmem hpred.1
                  simp [hlt]
              have hrt_eq : (h != 0#u128 && s.nd.routers.to_slice.val.any fun r => r.address == h) =
                  (q.nd.routers (LinkWire.ip6 h.val)).isSome := by
                rw [hip, inv.routers_eq, Option.isSome_map, List.isSome_find?]
                simp only [Array.val_to_slice]
                by_cases hh0 : h = 0#u128
                · subst hh0
                  simp only [bne_self_eq_false, Bool.false_and]
                  symm; rw [List.any_eq_false]
                  intro r _
                  by_cases hr0 : r.address = 0#u128
                  · simp [hr0]
                  · have hne : ip6Of r.address ≠ ip6Of 0#u128 := fun e => hr0 (ip6Of_inj e)
                    simp [hne]
                · have hne0 : (h != 0#u128) = true := bne_iff_ne.mpr hh0
                  simp only [hne0, Bool.true_and]
                  refine List.any_congr rfl fun r => ?_
                  by_cases hr : r.address = h
                  · subst hr; simp [hh0]
                  · have hne : ip6Of r.address ≠ ip6Of h := fun e => hr (ip6Of_inj e)
                    simp [hr, hne]
              have hcr_eq : (h != 0#u128 && s.nd.cache.to_slice.val.any fun n =>
                  (decide (n.address = h) && decide (¬ n.failed = true)) &&
                    match n.entry.router with | .No => false | .Yes => true) =
                  (q.nd.cache (LinkWire.ip6 h.val)).any (·.isRouter) := by
                rw [hip, inv.cache_eq]
                simp only [Array.val_to_slice]
                by_cases hh0 : h = 0#u128
                · subst hh0
                  simp only [bne_self_eq_false, Bool.false_and]
                  have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 0#u128)) = none := by
                    rw [List.find?_eq_none]
                    intro n _
                    by_cases hn0 : n.address = 0#u128
                    · simp [hn0]
                    · have hne : ip6Of n.address ≠ ip6Of 0#u128 := fun e => hn0 (ip6Of_inj e)
                      simp [hne]
                  rw [hf]; rfl
                · have hne0 : (h != 0#u128) = true := bne_iff_ne.mpr hh0
                  simp only [hne0, Bool.true_and]
                  cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of h)) with
                  | none =>
                    simp only [Option.bind_none, Option.any_none]
                    rw [List.any_eq_false]
                    intro n hn
                    have hno := (List.find?_eq_none.mp hf) n hn
                    by_cases hnh : n.address = h
                    · subst hnh; simp [hh0] at hno
                    · simp [hnh]
                  | some n =>
                    have hmem := List.mem_of_find?_eq_some hf
                    have hpred := List.find?_some hf
                    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpred
                    have hnh : n.address = h := ip6Of_inj hpred.2
                    have honly : ∀ n' ∈ s.nd.cache.val, n'.address = h → n' = n := by
                      intro n' hn' hEq
                      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hmem
                      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hn'
                      have hlen : s.nd.cache.val.length = 8 := s.nd.cache.property
                      have hieq : i1 = i2 := by
                        by_contra hne
                        exact inv.cache_nodup i1 i2 (by omega) (by omega) hne
                          s.nd.cache.val[i1] s.nd.cache.val[i2]
                          (by simp) (by simp)
                          (by rw [hnh]; exact hh0) (by rw [hEq]; exact hh0)
                          (by rw [hnh, hEq])
                      subst hieq; rfl
                    have hno : n.failed = true ∨ n.entry.router = .No →
                        (s.nd.cache.val.any fun n =>
                          (decide (n.address = h) && decide (¬ n.failed = true)) &&
                    match n.entry.router with | .No => false | .Yes => true) = false := by
                      intro rejected
                      rw [List.any_eq_false]
                      intro n' hn'
                      by_cases hEq : n'.address = h
                      · rw [honly n' hn' hEq]
                        rcases rejected with failed | host
                        · simp [failed]
                        · simp [host]
                      · simp [hEq]
                    cases hfl : n.failed with
                    | true =>
                      simp only [Option.bind_some, hfl, ↓reduceIte, Option.any_none]
                      exact hno (Or.inl hfl)
                    | false =>
                      simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, Option.any_some, readEntry]
                      cases hr : n.entry.router with
                      | Yes =>
                        rw [List.any_eq_true]
                        exact ⟨n, hmem, by simp [hnh, hr, hfl]⟩
                      | No => simpa using hno (Or.inr hr)
              rw [halive_eq, hrt_eq, hcr_eq]
              cases ((q.nd.routers (LinkWire.ip6 h.val)).isSome || (q.nd.cache (LinkWire.ip6 h.val)).any (·.isRouter)) with
              | true => exact ⟨some h, by simp, by simp⟩
              | false => exact ⟨none, by simp, by simp⟩ }
  · -- `q.nd.rx.WellFormed`: valid/tentative are non-unspecified/non-loopback/non-multicast and disjoint
    have hown_len4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown_mem : ∀ a, (q.nd.assigned a = true ∨ q.nd.tentative a = true) →
        ∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ ip6Of o.address = a ∧
          (o.state = .Assigned ∨ o.state = .Tentative) := by
      intro a ha
      rcases ha with hv | ht
      · unfold _root_.Link.Calls.NdState.assigned at hv
        rw [inv.own_eq, List.any_filterMap, List.any_eq_true] at hv
        obtain ⟨o, ho, hm⟩ := hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
        have hi_lt : i < s.nd.own_len.val := by
          have : i < min s.nd.own_len.val s.nd.own.val.length := by simpa using hi
          omega
        have hi_arr : i < s.nd.own.val.length := by have := inv.own_len_le; omega
        have hget : s.nd.own.val[i]? = some s.nd.own.val[i] := List.getElem?_eq_getElem hi_arr
        rw [List.getElem_take] at hm
        cases hs : s.nd.own.val[i].state <;> simp [hs] at hm
        exact ⟨i, hi_lt, s.nd.own.val[i], hget, hm, Or.inl hs⟩
      · unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test at ht
        rw [inv.own_eq, Option.isSome_iff_exists] at ht
        obtain ⟨d, hd⟩ := ht
        rw [List.findSome?_eq_some_iff] at hd
        obtain ⟨l1, x, l2, hsplit, hx_eq, -⟩ := hd
        have hxmem : x ∈ (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none := hsplit ▸ List.mem_append_right l1 List.mem_cons_self
        rw [List.mem_filterMap] at hxmem
        obtain ⟨o, ho, ho_eq⟩ := hxmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
        have hi_lt : i < s.nd.own_len.val := by
          have : i < min s.nd.own_len.val s.nd.own.val.length := by simpa using hi
          omega
        have hi_arr : i < s.nd.own.val.length := by have := inv.own_len_le; omega
        have hget : s.nd.own.val[i]? = some s.nd.own.val[i] := List.getElem?_eq_getElem hi_arr
        rw [List.getElem_take] at ho_eq
        cases hs : s.nd.own.val[i].state <;> simp [hs] at ho_eq
        · subst ho_eq
          simp only at hx_eq
          split at hx_eq
          · rename_i haddr
            exact ⟨i, hi_lt, s.nd.own.val[i], hget, haddr, Or.inr hs⟩
          · cases hx_eq
        · subst ho_eq
          simp only at hx_eq
          split at hx_eq <;> cases hx_eq
    refine ⟨fun a ha => ?_, fun a ht => ?_⟩
    · simp only [_root_.Link.Calls.NdState.rx, Bool.or_false, Bool.or_eq_true] at ha
      obtain ⟨i, hi, o, ho, rfl, -⟩ := hown_mem a ha
      obtain ⟨h0, h1, hm⟩ := inv.own_nonzero i hi o ho
      rw [isUnspecified_ip6Of, isLoopback_ip6Of, isMulticast_ip6Of]
      have hm' : o.address.val / 1329227995784915872903807060280344576 ≠ 255 := by
        simpa [show (2 : Nat) ^ 120 = 1329227995784915872903807060280344576 by decide] using hm
      simp [h0, h1, hm']
    · simp only [_root_.Link.Calls.NdState.rx] at ht ⊢
      by_contra hv
      have hv' : q.nd.assigned a = true := by cases h : q.nd.assigned a <;> simp_all
      -- Both `assigned a` and `tentative a` hold -> two indices in `own` with same address & different state!
      unfold _root_.Link.Calls.NdState.assigned at hv'
      rw [inv.own_eq, List.any_filterMap, List.any_eq_true] at hv'
      obtain ⟨o1, ho1, hm1⟩ := hv'
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem ho1
      have hi1_arr : i1 < s.nd.own.val.length := by
        have : i1 < min s.nd.own_len.val s.nd.own.val.length := by simpa using hi1
        omega
      rw [List.getElem_take] at hm1
      cases hs1 : s.nd.own.val[i1].state <;> simp [hs1] at hm1
      unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test at ht
      rw [inv.own_eq, Option.isSome_iff_exists] at ht
      obtain ⟨d, hd⟩ := ht
      rw [List.findSome?_eq_some_iff] at hd
      obtain ⟨l1, x, l2, hsplit, hx_eq, -⟩ := hd
      have hxmem : x ∈ (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
          match o.state with
          | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
          | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
          | .Duplicate => none := hsplit ▸ List.mem_append_right l1 List.mem_cons_self
      rw [List.mem_filterMap] at hxmem
      obtain ⟨o2, ho2, ho2_eq⟩ := hxmem
      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem ho2
      have hi2_arr : i2 < s.nd.own.val.length := by
        have : i2 < min s.nd.own_len.val s.nd.own.val.length := by simpa using hi2
        omega
      rw [List.getElem_take] at ho2_eq
      cases hs2 : s.nd.own.val[i2].state <;> simp [hs2] at ho2_eq
      · subst ho2_eq
        simp only at hx_eq
        split at hx_eq
        · rename_i hm2
          have heq_addr : (s.nd.own.val.take s.nd.own_len.val)[i1].address =
              (s.nd.own.val.take s.nd.own_len.val)[i2].address := by
            simp only [List.getElem_take]
            exact ip6Of_inj (hm1.trans hm2.symm)
          have hnd := List.nodup_iff_injective_getElem.mp inv.own_nodup
          have hi_eq := @hnd ⟨i1, by simpa using hi1⟩ ⟨i2, by simpa using hi2⟩
            (by simpa [List.getElem_take] using heq_addr)
          have hi12 : i1 = i2 := by simpa using hi_eq
          subst hi12
          rw [hs1] at hs2; cases hs2
        · cases hx_eq
      · subst ho2_eq
        simp only at hx_eq
        split at hx_eq <;> cases hx_eq

/-! ## Connecting `ndwire.read_loop` to `LinkNdDrive.received` -/

/-- Pure fold of `ndwire.gather` over a list of `ndp.Event`s. -/
def gatherOne (got : ndwire.Gathered) (ev : fictionet_proto_link.ndp.Event) : ndwire.Gathered :=
  match ev with
  | .Header h => { got with header := some h }
  | .Option opt =>
    match opt with
    | .SourceLinkLayer link => if got.slla.isNone then { got with slla := some link } else got
    | .TargetLinkLayer link => if got.tlla.isNone then { got with tlla := some link } else got
    | .Mtu mtu => { got with mtu := mtu }
    | .Unknown kind data =>
      if kind = fictionet_proto_link.ndp.option.NONCE ∧ got.nonce_start = 0#usize then
        { got with nonce_start := data.start, nonce_end := data.end }
      else got
    | _ => got
  | .End => got

theorem gather_eq (got : ndwire.Gathered) (ev : fictionet_proto_link.ndp.Event) :
    ndwire.gather got ev = ok (gatherOne got ev) := by
  cases ev with
  | Header h => rfl
  | End => rfl
  | Option opt =>
    cases opt with
    | SourceLinkLayer link =>
      unfold ndwire.gather gatherOne core.option.Option.is_none
      cases got.slla <;> rfl
    | TargetLinkLayer link =>
      unfold ndwire.gather gatherOne core.option.Option.is_none
      cases got.tlla <;> rfl
    | PrefixInformation _ => rfl
    | RedirectedHeader _ => rfl
    | Mtu _ => rfl
    | Unknown kind data =>
      unfold ndwire.gather gatherOne
      dsimp only
      by_cases hk : kind = fictionet_proto_link.ndp.option.NONCE
      · by_cases hs : got.nonce_start = 0#usize
        · simp [hk, hs]
        · simp [hk, hs]
      · simp [hk]

/-- First Nonce option (type 14) span among delivered `ndp.NdOption`s. -/
def firstNonceSpan : List fictionet_proto_link.ndp.NdOption → Option fictionet_codec.parse.Span
  | [] => none
  | .Unknown kind data :: rest =>
    if kind = fictionet_proto_link.ndp.option.NONCE then some data else firstNonceSpan rest
  | _ :: rest => firstNonceSpan rest

theorem firstNonceSpan_mem {os : List fictionet_proto_link.ndp.NdOption}
    {sp : fictionet_codec.parse.Span} (h : firstNonceSpan os = some sp) :
    fictionet_proto_link.ndp.NdOption.Unknown fictionet_proto_link.ndp.option.NONCE sp ∈ os := by
  induction os with
  | nil => simp [firstNonceSpan] at h
  | cons o rest ih =>
    cases o with
    | Unknown kind data =>
      simp only [firstNonceSpan] at h
      split at h
      · rename_i hk; cases h; subst hk; simp
      · exact List.mem_cons_of_mem _ (ih h)
    | SourceLinkLayer _ | TargetLinkLayer _ | PrefixInformation _ | RedirectedHeader _ | Mtu _ =>
      exact List.mem_cons_of_mem _ (ih h)

theorem firstNonceSpan_meaning (icmp : List U8) (os : List fictionet_proto_link.ndp.NdOption) :
    (os.map (LinkNdOptionRead.meaning icmp)).find? (fun o => o.type == _root_.Link.Nd.optNonce) =
      (firstNonceSpan os).map fun sp =>
        .unrecognized _root_.Link.Nd.optNonce (LinkNdOptionRead.spanBytes icmp sp) := by
  have hnonce : fictionet_proto_link.ndp.option.NONCE.val = _root_.Link.Nd.optNonce := by
    simp [fictionet_proto_link.ndp.option.NONCE, _root_.Link.Nd.optNonce]
  induction os with
  | nil => rfl
  | cons o rest ih =>
    cases o with
    | SourceLinkLayer _ =>
      simp only [List.map_cons, List.find?_cons, LinkNdOptionRead.meaning, _root_.Link.Nd.Option'.type,
        _root_.Link.Nd.optSourceLinkAddr, _root_.Link.Nd.optNonce, firstNonceSpan]
      exact ih
    | TargetLinkLayer _ =>
      simp only [List.map_cons, List.find?_cons, LinkNdOptionRead.meaning, _root_.Link.Nd.Option'.type,
        _root_.Link.Nd.optTargetLinkAddr, _root_.Link.Nd.optNonce, firstNonceSpan]
      exact ih
    | PrefixInformation _ =>
      simp only [List.map_cons, List.find?_cons, LinkNdOptionRead.meaning, _root_.Link.Nd.Option'.type,
        _root_.Link.Nd.optPrefixInfo, _root_.Link.Nd.optNonce, firstNonceSpan]
      exact ih
    | RedirectedHeader _ =>
      simp only [List.map_cons, List.find?_cons, LinkNdOptionRead.meaning, _root_.Link.Nd.Option'.type,
        _root_.Link.Nd.optRedirectedHeader, _root_.Link.Nd.optNonce, firstNonceSpan]
      exact ih
    | Mtu _ =>
      simp only [List.map_cons, List.find?_cons, LinkNdOptionRead.meaning, _root_.Link.Nd.Option'.type,
        _root_.Link.Nd.optMtu, _root_.Link.Nd.optNonce, firstNonceSpan]
      exact ih
    | Unknown kind data =>
      simp only [List.map_cons, List.find?_cons, LinkNdOptionRead.meaning, _root_.Link.Nd.Option'.type,
        firstNonceSpan]
      by_cases hk : kind = fictionet_proto_link.ndp.option.NONCE
      · subst hk
        simp [hnonce]
      · have hne : kind.val ≠ _root_.Link.Nd.optNonce := by
          intro heq; apply hk; exact UScalar.eq_of_val_eq (heq.trans hnonce.symm)
        have hbeq : (kind.val == _root_.Link.Nd.optNonce) = false := beq_false_of_ne hne
        simp only [hk, ↓reduceIte, hbeq]
        exact ih

theorem nonce_at_zero (message : Slice U8) (e : Usize) :
    ndwire.nonce_at message 0#usize e = ok 0#u64 := by
  unfold ndwire.nonce_at
  simp

theorem nonce_at_spec (message : Slice U8) (start e : Usize)
    (hpos : 0 < start.val) (hle : start.val ≤ e.val) (hend : e.val ≤ message.val.length) :
    ∃ n : U64, ndwire.nonce_at message start e = ok n ∧
      (if n = 0#u64 then none else some n.val) =
        let body := LinkNdOptionRead.spanBytes message.val ⟨start, e⟩
        if body.length = 6 then
          let v :=
            _root_.Link.byteAt body 0 * 2 ^ 40 + _root_.Link.byteAt body 1 * 2 ^ 32 +
            _root_.Link.byteAt body 2 * 2 ^ 24 + _root_.Link.byteAt body 3 * 2 ^ 16 +
            _root_.Link.byteAt body 4 * 2 ^ 8 + _root_.Link.byteAt body 5
          if v = 0 then none else some v
        else none := by
  have hbody_len : (LinkNdOptionRead.spanBytes message.val ⟨start, e⟩).length = e.val - start.val := by
    simp [LinkNdOptionRead.spanBytes]; omega
  have hcond : (((start = 0#usize) || (e < start)) || (e > Slice.len message)) = false := by
    have h1 : ¬ (start = 0#usize) := fun h => by rw [h] at hpos; simp at hpos
    have h2 : ¬ (e < start) := by intro h; scalar_tac
    have h3 : ¬ (e > Slice.len message) := by intro h; scalar_tac
    simp [h1, h2, h3]
  obtain ⟨diff, hdiff, hdiff_v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := e) (y := start) (by omega))
  by_cases h6 : e.val - start.val = 6
  · have hbyte : ∀ j (hj : j < 6),
        _root_.Link.byteAt (LinkNdOptionRead.spanBytes message.val ⟨start, e⟩) j =
          (message.val[start.val + j]'(by omega)).val := by
      intro j hj
      unfold _root_.Link.byteAt LinkNdOptionRead.spanBytes
      have hlen : (((message.val.drop start.val).take (e.val - start.val)).map _root_.Link.ofWire).length = 6 := by
        simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hj)]
      simp only [Option.getD_some, List.getElem_map, List.getElem_take, List.getElem_drop]
      simp [_root_.Link.ofWire]
    have hne6 : (diff != 6#usize) = false := by
      have : diff = 6#usize := UScalar.eq_of_val_eq (by rw [hdiff_v.1, h6]; rfl)
      simp [this]
    have sp : ndwire.nonce_at message start e ⦃ v => v.val =
        (message.val[start.val]'(by omega)).val * 2 ^ 40 +
        (message.val[start.val + 1]'(by omega)).val * 2 ^ 32 +
        (message.val[start.val + 2]'(by omega)).val * 2 ^ 24 +
        (message.val[start.val + 3]'(by omega)).val * 2 ^ 16 +
        (message.val[start.val + 4]'(by omega)).val * 2 ^ 8 +
        (message.val[start.val + 5]'(by omega)).val ⦄ := by
      unfold ndwire.nonce_at
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hdiff, Std.bind_ok, hne6]
      have hlt : start.val + 5 < message.length := by simp [Slice.length]; omega
      step*
      rw [CodecMeaning.u64_from_be_bytes]
      simp only [Wire.beNat, Array.make_val, List.foldl_cons, List.foldl_nil, i2_post, i4_post, i6_post, i8_post,
        i10_post, i12_post, i3_post, i5_post, i7_post, i9_post, i11_post]
      scalar_tac
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec sp
    refine ⟨n, hn, ?_⟩
    simp only [hbody_len, h6, ↓reduceIte, hbyte 0 (by omega), hbyte 1 (by omega),
      hbyte 2 (by omega), hbyte 3 (by omega), hbyte 4 (by omega), hbyte 5 (by omega), Nat.add_zero]
    rw [← hnv]
    by_cases hz : n = 0#u64
    · subst hz; simp
    · have hnz : n.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      simp [hz, hnz]
  · have hne6 : (diff != 6#usize) = true := by
      have : diff ≠ 6#usize := fun h => h6 (by rw [← hdiff_v.1, h]; rfl)
      simp [this]
    refine ⟨0#u64, ?_, ?_⟩
    · unfold ndwire.nonce_at
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hdiff, Std.bind_ok, hne6, ↓reduceIte]
    · simp [hbody_len, h6]

/-- Folding `gatherOne` over `Header H :: os.map Option` extracts `H`, `slla`, `tlla`, `mtu`,
and the first Nonce option span. -/
theorem gatherOne_fold_options (os : List fictionet_proto_link.ndp.NdOption) (icmp : List U8)
    (bound : Nat)
    (hmtus : ∀ o ∈ os, ∀ m, o = .Mtu m → 1280 ≤ m.val ∧ m.val ≤ bound)
    (hsp : ∀ o ∈ os, LinkNdOptionRead.UnknownSpansOk icmp o) :
    ∀ (got : ndwire.Gathered),
      let res := (os.map .Option).foldl gatherOne got
      res.header = got.header ∧
      res.slla.map macOf = (got.slla.map macOf <|>
        _root_.Link.Calls.slla (os.map (LinkNdOptionRead.meaning icmp))) ∧
      res.tlla.map macOf = (got.tlla.map macOf <|>
        _root_.Link.Calls.tlla (os.map (LinkNdOptionRead.meaning icmp))) ∧
      (if res.mtu = 0#u32 then none else some res.mtu.val) =
        (_root_.Link.Calls.mtus (os.map (LinkNdOptionRead.meaning icmp))).foldl
          (fun m x => if 1280 ≤ x ∧ x ≤ bound then some x else m)
          (if got.mtu = 0#u32 then none else some got.mtu.val) ∧
      (match if got.nonce_start = 0#usize then firstNonceSpan os else some ⟨got.nonce_start, got.nonce_end⟩ with
       | none => res.nonce_start = 0#usize ∧ res.nonce_end = got.nonce_end
       | some sp => res.nonce_start = sp.start ∧ res.nonce_end = sp.end) := by
  induction os with
  | nil =>
    intro got
    refine ⟨rfl, ?_, ?_, rfl, ?_⟩
    · simp [_root_.Link.Calls.slla]
    · simp [_root_.Link.Calls.tlla]
    · by_cases hs : got.nonce_start = 0#usize
      · simp [hs, firstNonceSpan]
      · simp [hs]
  | cons o os ih =>
    intro got
    simp only [List.map_cons, List.foldl_cons]
    have hsp_tail : ∀ o' ∈ os, LinkNdOptionRead.UnknownSpansOk icmp o' :=
      fun o' ho' => hsp o' (List.mem_cons_of_mem o ho')
    obtain ⟨hh, hs, ht, hm, hn⟩ := ih (fun t ht => hmtus t (List.mem_cons_of_mem o ht)) hsp_tail (gatherOne got (.Option o))
    have hgh : (gatherOne got (.Option o)).header = got.header := by
      cases o <;> simp only [gatherOne] <;> split <;> rfl
    have hh' : ((os.map .Option).foldl gatherOne (gatherOne got (.Option o))).header = got.header :=
      hh.trans hgh
    have hmac_eth : ∀ link : Std.Array U8 6#usize,
        _root_.Link.Nd.ethLinkAddr (link.val.map _root_.Link.ofWire) = some (macOf link) := by
      intro link
      unfold _root_.Link.Nd.ethLinkAddr
      have hl : (link.val.map _root_.Link.ofWire).length = 6 := by simp [link.property]
      simp only [hl, ↓reduceIte]
      congr 1
      apply Vector.ext; intro i hi
      have hlt : i < link.val.length := by rw [link.property]; exact hi
      simp only [macOf, _root_.Link.Eth.macAt, Vector.getElem_ofFn, Nat.zero_add,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
      rfl
    cases o with
    | SourceLinkLayer link =>
      have hgn : (gatherOne got (.Option (.SourceLinkLayer link))).nonce_start = got.nonce_start ∧
          (gatherOne got (.Option (.SourceLinkLayer link))).nonce_end = got.nonce_end := by
        unfold gatherOne; dsimp only; split <;> exact ⟨rfl, rfl⟩
      refine ⟨hh', ?_, ?_, ?_, ?_⟩
      · rw [hs]
        cases hgs : got.slla <;>
          simp [gatherOne, hgs, _root_.Link.Calls.slla, LinkNdOptionRead.meaning, hmac_eth,
            Option.orElse]
      · rw [ht]
        cases hgs : got.slla <;>
          simp [gatherOne, hgs, _root_.Link.Calls.tlla, LinkNdOptionRead.meaning]
      · rw [hm]
        cases hgs : got.slla <;>
          simp [gatherOne, hgs, _root_.Link.Calls.mtus, LinkNdOptionRead.meaning]
      · simpa [firstNonceSpan, hgn.1, hgn.2] using hn
    | TargetLinkLayer link =>
      have hgn : (gatherOne got (.Option (.TargetLinkLayer link))).nonce_start = got.nonce_start ∧
          (gatherOne got (.Option (.TargetLinkLayer link))).nonce_end = got.nonce_end := by
        unfold gatherOne; dsimp only; split <;> exact ⟨rfl, rfl⟩
      refine ⟨hh', ?_, ?_, ?_, ?_⟩
      · rw [hs]
        cases hgt : got.tlla <;>
          simp [gatherOne, hgt, _root_.Link.Calls.slla, LinkNdOptionRead.meaning]
      · rw [ht]
        cases hgt : got.tlla <;>
          simp [gatherOne, hgt, _root_.Link.Calls.tlla, LinkNdOptionRead.meaning, hmac_eth,
            Option.orElse]
      · rw [hm]
        cases hgt : got.tlla <;>
          simp [gatherOne, hgt, _root_.Link.Calls.mtus, LinkNdOptionRead.meaning]
      · simpa [firstNonceSpan, hgn.1, hgn.2] using hn
    | PrefixInformation _ =>
      have hgn : gatherOne got (.Option (.PrefixInformation ‹_›)) = got := rfl
      refine ⟨hh', ?_, ?_, ?_, ?_⟩
      · simpa [gatherOne, _root_.Link.Calls.slla, LinkNdOptionRead.meaning] using hs
      · simpa [gatherOne, _root_.Link.Calls.tlla, LinkNdOptionRead.meaning] using ht
      · exact hm
      · rw [hgn] at hn ⊢; simpa [firstNonceSpan] using hn
    | RedirectedHeader _ =>
      have hgn : gatherOne got (.Option (.RedirectedHeader ‹_›)) = got := rfl
      refine ⟨hh', ?_, ?_, ?_, ?_⟩
      · simpa [gatherOne, _root_.Link.Calls.slla, LinkNdOptionRead.meaning] using hs
      · simpa [gatherOne, _root_.Link.Calls.tlla, LinkNdOptionRead.meaning] using ht
      · exact hm
      · rw [hgn] at hn ⊢; simpa [firstNonceSpan] using hn
    | Mtu m =>
      have hok : 1280 ≤ m.val ∧ m.val ≤ bound := hmtus (.Mtu m) List.mem_cons_self m rfl
      refine ⟨hh', ?_, ?_, ?_, ?_⟩
      · rw [hs]; simp [gatherOne, _root_.Link.Calls.slla, LinkNdOptionRead.meaning]
      · rw [ht]; simp [gatherOne, _root_.Link.Calls.tlla, LinkNdOptionRead.meaning]
      · rw [hm]
        unfold _root_.Link.Calls.mtus
        simp only [List.filterMap_cons, LinkNdOptionRead.meaning, List.foldl_cons, gatherOne, hok, and_self, ↓reduceIte]
        have hnz : m ≠ 0#u32 := fun e => by rw [e] at hok; exact absurd hok.1 (by decide)
        simp [hnz]
      · by_cases empty : got.nonce_start = 0#usize
        · cases span : firstNonceSpan os <;> simpa [gatherOne, firstNonceSpan, empty, span] using hn
        · simpa [gatherOne, firstNonceSpan, empty] using hn
    | Unknown kind data =>
      have hgs_eq : (gatherOne got (.Option (.Unknown kind data))).slla = got.slla := by
        unfold gatherOne; dsimp only; split <;> rfl
      have hgt_eq : (gatherOne got (.Option (.Unknown kind data))).tlla = got.tlla := by
        unfold gatherOne; dsimp only; split <;> rfl
      have hgm_eq : (gatherOne got (.Option (.Unknown kind data))).mtu = got.mtu := by
        unfold gatherOne; dsimp only; split <;> rfl
      refine ⟨hh', ?_, ?_, ?_, ?_⟩
      · rw [hs, hgs_eq]; simp [_root_.Link.Calls.slla, LinkNdOptionRead.meaning]
      · rw [ht, hgt_eq]; simp [_root_.Link.Calls.tlla, LinkNdOptionRead.meaning]
      · rw [hm, hgm_eq]; simp [_root_.Link.Calls.mtus, LinkNdOptionRead.meaning]
      · by_cases hzero : got.nonce_start = 0#usize
        · by_cases hk : kind = fictionet_proto_link.ndp.option.NONCE
          · have hpos := (hsp (.Unknown kind data) List.mem_cons_self kind data rfl).1
            have hdata_nz : data.start ≠ 0#usize := fun h => by rw [h] at hpos; simp at hpos
            have hg : gatherOne got (.Option (.Unknown kind data)) =
                { got with nonce_start := data.start, nonce_end := data.end } := by
              simp [gatherOne, hk, hzero]
            rw [hg] at hn ⊢
            simp only [hdata_nz, ↓reduceIte] at hn
            simp only [hzero, ↓reduceIte, firstNonceSpan, hk]
            exact hn
          · have hg : gatherOne got (.Option (.Unknown kind data)) = got := by
              simp [gatherOne, hk]
            rw [hg] at hn ⊢
            simp only [hzero, ↓reduceIte, firstNonceSpan, hk] at hn ⊢
            exact hn
        · have hg : gatherOne got (.Option (.Unknown kind data)) = got := by
            simp [gatherOne, hzero]
          rw [hg] at hn ⊢
          simp only [hzero, ↓reduceIte] at hn ⊢
          exact hn

/-- Helper: `bind` on `Result` returning `ok`. -/
theorem bind_eq_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa [Std.bind] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

/-- Updating the native directed broadcast arena establishes agreement with the
active prefix accepted by the configured capacity and arena size. -/
theorem set_ipv4_broadcasts_agrees (s next : ArrayLink) (cfg : _root_.Link.Station.Config)
    (broadcasts : Slice U32)
    (run : fictionet_layer_link.Link.set_ipv4_broadcasts Mem s broadcasts = ok next) :
    ArpBroadcastsAgree next
      { cfg with ipv4Broadcasts := (broadcasts.val.take (min s.broadcasts_capacity.val 4)).map bytes4 } := by
  obtain ⟨places, places1, href, hlen, hblen, htake, _, _, _⟩ :=
    LinkEffect.set_ipv4_broadcasts_prefix_and_tail Mem s next broadcasts run
      (fun a s s' back hmut hlen => by
        simp only [array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hmut
        obtain ⟨rfl, rfl⟩ := hmut
        have hs' : s'.val.length = 4 := by
          rw [hlen]; simp [Array.val_to_slice, a.property]
        change ok (arrayMutBack a s').to_slice = ok s'
        congr 1
        apply Slice.ext
        simp [Array.val_to_slice, hs'])
  have hplacesLen : places.val.length = 4 := by
    obtain ⟨w, hw⟩ := LinkEffect.set_ipv4_broadcasts_to_run Mem s broadcasts next run
    have hmut := hw.bcastMut
    simp only [array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hmut
    have h4 : w.places.val.length = 4 := by
      rw [← hmut.1]; simp [Array.val_to_slice, s.ipv4_broadcasts.property]
    have hp : places1.val.length = 4 := by
      have : next.ipv4_broadcasts.to_slice = places1 := Result.ok_injective href
      rw [← this]; simp [Array.val_to_slice, next.ipv4_broadcasts.property]
    omega
  have hp1Eq : next.ipv4_broadcasts.to_slice = places1 := Result.ok_injective href
  rw [← hp1Eq, Array.val_to_slice] at htake
  rw [hplacesLen] at hblen
  apply arpBroadcastsAgree_of_read
  unfold readArpBroadcasts
  rw [htake, hblen]
  dsimp only
  congr 1
  by_cases hle : broadcasts.val.length ≤ min s.broadcasts_capacity.val 4
  · rw [Nat.min_eq_left hle, List.take_of_length_le hle, List.take_length]
  · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simp only [ok.injEq] at h; exact h

theorem ok_prod_inj {α β : Type} {a1 a2 : α} {b1 b2 : β}
    (h : (ok (a1, b1) : Result (α × β)) = ok (a2, b2)) : a1 = a2 ∧ b1 = b2 := by
  simp only [ok.injEq, Prod.mk.injEq] at h; exact h

private theorem let_pair_eq {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

private theorem let_triple_eq {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → δ) :
    (let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

end LinkLayerReceive
