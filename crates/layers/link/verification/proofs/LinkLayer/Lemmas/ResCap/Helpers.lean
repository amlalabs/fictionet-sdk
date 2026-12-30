import LinkLayer.Effect.Discovery.DadTimer
import LinkLayer.Effect.Discovery.FinishApply6
import LinkLayer.Effect.Discovery.ResolveOwedNa
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Discovery.DropOwedNaTo
import LinkLayer.Effect.Discovery.PassRouter
import LinkLayer.Effect.Discovery.RemoveRouter
import LinkLayer.Effect.Discovery.RoutersChanged
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.KeptPlaces
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Discovery.GiveUpPlace
import Library
import LinkLayer.Effect.Constants
import LinkLayer.Effect.OweUp
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Nd.SetDest

/-! # Pure `ResolutionCapacity` Preservation Across Native `Link` Operations

Proves that every native `Link` transition that is not already covered by
`LinkLayerWakeProgress` (`pull_preserves_resolution_capacity`,
`call_preserves_resolution_capacity`, `prepare_preserves_resolution_capacity`)
preserves `LinkLayerState.ResolutionCapacity`:

1. `resolve4_preserves_resolution_capacity` (`Link.resolve4`, IPv4 `want`)
2. `resolve6_preserves_resolution_capacity` (`discovery.Link.resolve6`, IPv6 `want`)
3. `wrap_preserves_resolution_capacity` (`Link.wrap`, IPv4 & IPv6 `wrap`)
4. `emit_preserves_resolution_capacity` (`Link.emit`, all frame emission paths)
5. `unsent_preserves_resolution_capacity` (`Link.unsent`, refusal paths)
6. `arrive_preserves_resolution_capacity` (`Link.arrive`, Ethernet ARP & IPv6 ND)

This file: `CacheNodup`, `ResCapInv`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerResCap

variable {lm : _root_.Link.Calls.LinkMemory}

/-- No duplicate nonzero addresses in the IPv6 Neighbor Cache (`inv.cache_nodup`). -/
def CacheNodup (s : lm.State) : Prop :=
  ∀ i j, i < s.nd.cache.val.length → j < s.nd.cache.val.length → i ≠ j → ∀ a b,
    s.nd.cache.val[i]? = some a → s.nd.cache.val[j]? = some b →
    a.address ≠ 0#u128 → b.address ≠ 0#u128 → a.address ≠ b.address

/-- An address has one entry. -/
theorem one_row {a : lm.State} {row other : nd.Neighbour6} (distinct : CacheNodup a) (member : row ∈ a.nd.cache.val)
    (there : other ∈ a.nd.cache.val) (some_ : row.address ≠ 0#u128) (same : row.address = other.address) : row = other := by
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨j, inside', rfl⟩ := List.getElem_of_mem there
  by_cases is : i = j
  · subst is; rfl
  · exact absurd same (distinct i j (by simpa using inside) (by simpa using inside') is _ _
      (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem inside') some_ (same ▸ some_))

/-- Combined pure invariant preserved by all native `Link` transitions. -/
def ResCapInv (s : lm.State) : Prop :=
  ResolutionCapacity s ∧ CacheNodup s ∧ EnoughPlaces s

theorem resCapInv_owed_up_len_le {s : lm.State} (h : ResCapInv s) :
    s.owed_up_len.val ≤ s.owed_up.val.length := by
  have hc := h.1
  unfold ResolutionCapacity at hc
  omega

theorem resCapInv_frame {s after : lm.State} (h : ResCapInv s)
    (arp : after.neighbours = s.neighbours)
    (cache : after.nd.cache = s.nd.cache)
    (len : after.owed_up_len.val ≤ s.owed_up_len.val)
    (upward : after.upward_notices = s.upward_notices := by rfl)
    (ups : after.owed_up.val.length = s.owed_up.val.length := by rfl) :
    ResCapInv after :=
  ⟨h.1.frame arp cache len ups, by unfold CacheNodup; rw [cache]; exact h.2.1,
    h.2.2.same (tablePlaces_eq.mpr ⟨by rw [arp], by rw [cache], ups⟩) upward⟩

/-- A row of the Neighbor Cache written keeps the number of places. -/
theorem _root_.LinkLayerState.EnoughPlaces.replace_nd {s after : lm.State} (room : EnoughPlaces s) {i : Nat}
    {row : nd.Neighbour6} (arp : after.neighbours = s.neighbours) (cache : after.nd.cache.val = s.nd.cache.val.set i row)
    (ups : after.owed_up.val.length = s.owed_up.val.length) (notices : after.upward_notices = s.upward_notices) :
    EnoughPlaces after :=
  room.same (tablePlaces_eq.mpr ⟨by rw [arp], by rw [cache, List.length_set], ups⟩) notices

theorem result_bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y :=
  Library.bind_ok_inv h

private theorem slice_set_val {α : Type} (sl : Slice α) (i : Usize) (v : α) :
    (sl.set i v).val = sl.val.set i.val v := by
  simp [Slice.set, Slice.setAtNat]

theorem cacheNodup_set_zero {s after : lm.State} {idx : Nat}
    (hnd : CacheNodup s) (hcache : after.nd.cache.val = s.nd.cache.val.set idx nd.NO_NEIGHBOUR6) :
    CacheNodup after := by
  intro i j hi hj hne a b ha hb haz hbz
  rw [hcache, List.length_set] at hi hj
  rw [hcache] at ha hb
  by_cases hi' : i = idx
  · subst hi'
    rw [List.getElem?_set_self hi, Option.some.injEq] at ha
    subst ha; exact absurd (by simp [LinkEffect.no_neighbour6_eq]) haz
  · by_cases hj' : j = idx
    · subst hj'
      rw [List.getElem?_set_self hj, Option.some.injEq] at hb
      subst hb; exact absurd (by simp [LinkEffect.no_neighbour6_eq]) hbz
    · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      rw [List.getElem?_set_ne (Ne.symm hj')] at hb
      exact hnd i j hi hj hne a b ha hb haz hbz

theorem cacheNodup_set_same_addr {s after : lm.State} {idx : Nat} {row rep : nd.Neighbour6}
    (hnd : CacheNodup s) (hread : s.nd.cache.val[idx]? = some row)
    (hcache : after.nd.cache.val = s.nd.cache.val.set idx rep)
    (haddr : rep.address = row.address) :
    CacheNodup after := by
  intro i j hi hj hne a b ha hb haz hbz
  rw [hcache, List.length_set] at hi hj
  rw [hcache] at ha hb
  by_cases hi' : i = idx
  · subst hi'
    rw [List.getElem?_set_self hi, Option.some.injEq] at ha
    subst ha
    have hj' : j ≠ i := Ne.symm hne
    rw [List.getElem?_set_ne (Ne.symm hj')] at hb
    rw [haddr] at haz ⊢
    exact hnd i j hi hj hne row b hread hb haz hbz
  · by_cases hj' : j = idx
    · subst hj'
      rw [List.getElem?_set_self hj, Option.some.injEq] at hb
      subst hb
      rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      rw [haddr] at hbz ⊢
      exact hnd i j hi hj hne a row ha hread haz hbz
    · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      rw [List.getElem?_set_ne (Ne.symm hj')] at hb
      exact hnd i j hi hj hne a b ha hb haz hbz

theorem cacheNodup_set_fresh {s after : lm.State} {idx : Nat} {rep : nd.Neighbour6}
    (hnd : CacheNodup s) (hcache : after.nd.cache.val = s.nd.cache.val.set idx rep)
    (hfresh : ∀ k < s.nd.cache.val.length, k ≠ idx → ∀ nb, s.nd.cache.val[k]? = some nb → nb.address ≠ rep.address) :
    CacheNodup after := by
  intro i j hi hj hne a b ha hb haz hbz
  rw [hcache, List.length_set] at hi hj
  rw [hcache] at ha hb
  by_cases hi' : i = idx
  · subst hi'
    rw [List.getElem?_set_self hi, Option.some.injEq] at ha
    subst ha
    rw [List.getElem?_set_ne hne] at hb
    exact Ne.symm (hfresh j hj (Ne.symm hne) b hb)
  · by_cases hj' : j = idx
    · subst hj'
      rw [List.getElem?_set_self hj, Option.some.injEq] at hb
      subst hb
      rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      exact hfresh i hi hi' a ha
    · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      rw [List.getElem?_set_ne (Ne.symm hj')] at hb
      exact hnd i j hi hj hne a b ha hb haz hbz

theorem countP_set_le_add_one {α : Type} (p : α → Bool) (l : List α) (idx : Nat)
    (x : α) (hlt : idx < l.length) :
    (l.set idx x).countP p ≤ l.countP p + 1 := by
  have hread : l[idx]? = some (l[idx]'hlt) := List.getElem?_eq_getElem hlt
  have hparts : l = l.take idx ++ (l[idx]'hlt) :: l.drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx l, List.drop_eq_getElem_cons hlt]
  have htake : (l.take idx).length = idx := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  have hupd : l.set idx x = l.take idx ++ x :: l.drop (idx + 1) := by
    conv_lhs => rw [hparts, List.set_append, htake, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.set_cons_zero]
  rw [hupd]
  conv_rhs => rw [hparts]
  simp only [List.countP_append, List.countP_cons]
  cases p x <;> cases p (l[idx]'hlt) <;> simp <;> omega

/-! ## Section 1: Small Frame-Preserving Helpers -/

theorem owe_up_preserves_resCapInv {s s' : lm.State} {item : OwedUp} {b : Bool}
    (h : Link.owe_up lm.mem s item = ok (b, s')) (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_len = s.owed_len ∧
    (s'.owed_up_len = s.owed_up_len ∨ s'.owed_up_len.val ≤ s'.upward_notices.val) := by
  have places := owe_up_places h
  cases (LinkEffect.owe_up_effect lm.mem _ _ _ _).mp h with
  | full => exact ⟨hr, rfl, rfl, rfl, Or.inl rfl⟩
  | @queued _ _ len _ _ _ room _ _ _ _ count =>
    have few : len.val ≤ s.upward_notices.val := by omega
    have enough := hr.2.2.same places
    exact ⟨⟨resolution_capacity_of_ordinary_length _ enough few, hr.2.1, enough⟩, rfl, rfl, rfl, Or.inr few⟩

theorem pop_owed_fields {s s' : lm.State} {item : Owed} {k : Usize}
    (h : Link.pop_owed lm.mem s k = ok (item, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.owed_len.val + 1 = s.owed_len.val ∧ s'.upward_notices = s.upward_notices := by
  have keep := LinkEffect.pop_owed_keeps_parts lm.mem h
  exact ⟨keep.neighbours, keep.nd, keep.owed_up_len, LinkEffect.pop_owed_len lm.mem h, keep.upward_notices⟩

theorem owe_fields {s s' : lm.State} {item : Owed} {b : Bool}
    (h : Link.owe lm.mem s item = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.upward_notices = s.upward_notices ∧ s'.owed_up = s.owed_up := by
  unfold Link.owe at h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split_ifs at h
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem owe_nd_fields {s s' : lm.State} {out : ndwire.NdOut} {b : Bool}
    (h : discovery.Link.owe_nd lm.mem s out = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.upward_notices = s.upward_notices ∧ s'.owed_up = s.owed_up := by
  unfold discovery.Link.owe_nd at h
  obtain ⟨bw, -, h⟩ := result_bind_eq_ok h
  cases bw with
  | true => simp only [↓reduceIte] at h; exact owe_fields h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem schedule_fields {s s' : lm.State} {t : U64}
    (h : Link.schedule lm.mem s t = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.owed_len = s.owed_len ∧ s'.upward_notices = s.upward_notices ∧ s'.owed_up = s.owed_up := by
  rw [schedule_spec, ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem note_ns_evicted_fields {s s' : lm.State} {row : nd.Neighbour6}
    (h : discovery.Link.note_ns_evicted lm.mem s row = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_up_len = s.owed_up_len ∧ s'.owed_len = s.owed_len := by
  rw [note_ns_evicted_spec, ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- What `forget6` leaves: the place it was told is empty. -/
theorem forget6_fields {s s' : lm.State} {place : Usize} (h : discovery.Link.forget6 lm.mem s place = ok s') :
    ∃ row, s.nd.cache.val[place.val]? = some row ∧ s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 ∧
      LinkRecord.Keeps [.ndCache, .ndNsUnheld] s s' := by
  have inside : place.val < s.nd.cache.val.length := by
    unfold discovery.Link.forget6 at h
    rw [mem_cache_ref, Std.bind_ok] at h
    obtain ⟨row, index, -⟩ := result_bind_eq_ok h
    exact (cache_index_bounds s.nd.cache place row index).1
  obtain ⟨cache, set, run⟩ := forget6_spec s place (List.getElem?_eq_getElem inside)
  obtain rfl := Library.ok_inj (run.symm.trans h)
  exact ⟨_, List.getElem?_eq_getElem inside, set, by frame_same⟩

theorem ask_at_fields {s s' : lm.State} {t : U64}
    (h : Link.ask_at lm.mem s t = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  unfold Link.ask_at at h
  split_ifs at h
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    split_ifs at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)
  · rw [Std.bind_ok] at h
    split_ifs at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)

theorem drop_router_cache {n n' : lm.NdState} {addr : U128}
    (h : nd.Nd.drop_router lm.mem n addr = ok n') : n'.cache = n.cache := by
  rw [LinkEffect.drop_router_frame lm.mem h]

theorem set_dest_cache {n n' : lm.NdState} {dst hop : U128}
    (h : nd.Nd.set_dest lm.mem n dst hop = ok n') : n'.cache = n.cache := by
  rw [LinkEffect.set_dest_frame lm.mem h]

private theorem owe_parameters_resCapInv_frame {s s' : lm.State}
    (h : discovery.Link.owe_parameters lm.mem s = ok s') (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_len = s.owed_len ∧
    (s'.owed_up_len = s.owed_up_len ∨ s'.owed_up_len.val ≤ s'.upward_notices.val) := by
  cases (LinkEffect.owe_parameters_effect lm.mem s s').mp h with
  | full => exact ⟨resCapInv_frame hr rfl rfl (le_refl _), rfl, rfl, rfl, .inl rfl⟩
  | told _ queued =>
    obtain ⟨cap, neighbours, ndEq, owedLen, capacity⟩ :=
      owe_up_preserves_resCapInv ((LinkEffect.owe_up_effect lm.mem _ _ _ _).mpr queued)
        (resCapInv_frame hr rfl rfl (le_refl _))
    exact ⟨resCapInv_frame cap rfl rfl (le_refl _), neighbours, congrArg (·.cache) ndEq, owedLen, capacity⟩

theorem owe_parameters_preserves_resCapInv {s s' : lm.State}
    (h : discovery.Link.owe_parameters lm.mem s = ok s') (hr : ResCapInv s) : ResCapInv s' :=
  (owe_parameters_resCapInv_frame h hr).1

private theorem routers_changed_resCapInv_frame {s s' : lm.State} {count : U64}
    (h : discovery.Link.routers_changed lm.mem s count = ok s') (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_len = s.owed_len ∧
    (s'.owed_up_len = s.owed_up_len ∨ s'.owed_up_len.val ≤ s'.upward_notices.val) := by
  cases (LinkEffect.routers_changed_effect lm.mem s count s').mp h with
  | same => exact ⟨resCapInv_frame hr rfl rfl (le_refl _), rfl, rfl, rfl, .inl rfl⟩
  | moved _ _ told =>
    exact owe_parameters_resCapInv_frame (s := LinkEffect.newGeneration s count)
      ((LinkEffect.owe_parameters_effect lm.mem _ _).mpr told) (resCapInv_frame hr rfl rfl (le_refl _))

theorem remove_router_preserves_resCapInv {s s' : lm.State} {addr : U128}
    (h : discovery.Link.remove_router lm.mem s addr = ok s') (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_len = s.owed_len ∧
    (s'.owed_up_len = s.owed_up_len ∨ s'.owed_up_len.val ≤ s'.upward_notices.val) := by
  cases (LinkEffect.remove_router_effect lm.mem s addr s').mp h with
  | none => exact ⟨hr, rfl, rfl, rfl, Or.inl rfl⟩
  | removed _ _ _ dropped changed =>
    have cache := drop_router_cache dropped
    obtain ⟨cap, neighbours, kept, owedLen, length⟩ :=
      routers_changed_resCapInv_frame ((LinkEffect.routers_changed_effect lm.mem _ _ _).mpr changed)
        (resCapInv_frame hr rfl cache (le_refl _))
    exact ⟨cap, neighbours, kept.trans cache, owedLen, length⟩

theorem routers_changed_preserves_resCapInv {s s' : lm.State} {count : U64}
    (h : discovery.Link.routers_changed lm.mem s count = ok s') (hr : ResCapInv s) : ResCapInv s' :=
  (routers_changed_resCapInv_frame h hr).1

theorem pass_router_preserves_resCapInv {s s' : lm.State} {router : U128}
    (h : discovery.Link.pass_router lm.mem s router = ok s') (hr : ResCapInv s) : ResCapInv s' := by
  cases (LinkEffect.pass_router_effect lm.mem s router s').mp h with
  | absent => exact hr
  | passed _ _ _ _ _ changed =>
    exact routers_changed_preserves_resCapInv ((LinkEffect.routers_changed_effect lm.mem _ _ _).mpr changed)
      (resCapInv_frame hr rfl rfl (le_refl _))

theorem router_lifetime_preserves_resCapInv {s s' : lm.State} {now : U64} {r : U128} {lt : U16}
    (h : discovery.Link.router_lifetime lm.mem s now r lt = ok s') (hr : ResCapInv s) :
    ResCapInv s' := by
  unfold discovery.Link.router_lifetime at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    split at h
    · obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := result_bind_eq_ok h
      have cache := drop_router_cache hn1
      exact routers_changed_preserves_resCapInv h (resCapInv_frame hr rfl cache (le_refl _))
    · rw [ok.injEq] at h; rw [← h]; exact hr
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact hr
      · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨n2, hn2, h⟩ := result_bind_eq_ok h
        have hn2_c : n2.cache = s.nd.cache := by
          split at hn2
          · exact drop_router_cache hn2
          · rw [ok.injEq] at hn2; rw [← hn2]
        obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
        obtain ⟨next, hrouter, h⟩ := result_bind_eq_ok h
        have hcap : ResCapInv next :=
          routers_changed_preserves_resCapInv hrouter (resCapInv_frame hr rfl hn2_c (le_refl _))
        have hs := schedule_fields h
        exact resCapInv_frame hcap hs.1 (congrArg (·.cache) hs.2.1)
          (by rw [hs.2.2.1]) hs.2.2.2.2.1 (by rw [hs.2.2.2.2.2])
    · obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨next, hrouter, h⟩ := result_bind_eq_ok h
      have hcap : ResCapInv next := by
        rw [ok.injEq] at hrouter; rw [← hrouter]
        exact resCapInv_frame hr rfl rfl (le_refl _)
      have hs := schedule_fields h
      exact resCapInv_frame hcap hs.1 (congrArg (·.cache) hs.2.1)
        (by rw [hs.2.2.1]) hs.2.2.2.2.1 (by rw [hs.2.2.2.2.2])

theorem expire_anycast_owed_fields {s s' : lm.State} {now : U64}
    (h : discovery.Link.expire_anycast_owed lm.mem s now = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.upward_notices = s.upward_notices ∧ s'.owed_up = s.owed_up := by
  have kept := LinkEffect.expire_anycast_owed_keeps_parts lm.mem h
  exact ⟨kept.neighbours, kept.nd, kept.owed_up_len, kept.upward_notices, kept.owed_up⟩

theorem give_up_place_fields {s s' : lm.State} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place lm.mem s ev = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_len = s.owed_len ∧
    s'.upward_notices = s.upward_notices ∧
    (b = false → s' = s) ∧
    (b = true → s'.owed_up_len.val =
      s.owed_up_len.val + match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0) ∧
    s'.owed_up.val.length = s.owed_up.val.length := by
  cases (LinkEffect.give_up_place_effect lm.mem s ev b s').mp h with
  | idle notResolving =>
    refine ⟨rfl, rfl, rfl, rfl, (fun hc => by cases hc), fun _ => ?_, rfl⟩
    have noNotice : (match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0) = 0 := by
      cases hrc : ev.entry.reach <;> cases hfl : ev.failed <;>
        first | exact (notResolving ⟨hrc, hfl⟩).elim | rfl
    simp [noNotice]
  | resolving hrc hfl capacity h =>
    rw [up_capacity_spec, ok.injEq] at capacity
    subst capacity
    have ups := (tablePlaces_eq.mp (queue_up_places h)).2.2
    cases (LinkEffect.queue_up_effect lm.mem _ _ _ _ _).mp h with
    | full => exact ⟨rfl, rfl, rfl, rfl, (fun _ => rfl), (fun hc => by cases hc), rfl⟩
    | queued _ _ _ _ _ count =>
      exact ⟨rfl, rfl, rfl, rfl, (fun hc => by cases hc), (fun _ => by simpa [hrc, hfl] using count), ups⟩

theorem no_source_place_fields {s s' : lm.State} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.no_source_place lm.mem s ev = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_len = s.owed_len ∧
    s'.upward_notices = s.upward_notices ∧
    (b = false → s' = s) ∧
    (b = true → s'.owed_up_len.val =
      s.owed_up_len.val + match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0) ∧
    s'.owed_up.val.length = s.owed_up.val.length := by
  cases (LinkEffect.no_source_place_effect lm.mem s ev b s').mp h with
  | idle notResolving =>
    refine ⟨rfl, rfl, rfl, rfl, (fun hc => by cases hc), fun _ => ?_, rfl⟩
    have noNotice : (match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0) = 0 := by
      cases hrc : ev.entry.reach <;> cases hfl : ev.failed <;>
        first | exact (notResolving ⟨hrc, hfl⟩).elim | rfl
    simp [noNotice]
  | resolving hrc hfl capacity h =>
    rw [up_capacity_spec, ok.injEq] at capacity
    subst capacity
    have ups := (tablePlaces_eq.mp (queue_up_places h)).2.2
    cases (LinkEffect.queue_up_effect lm.mem _ _ _ _ _).mp h with
    | full => exact ⟨rfl, rfl, rfl, rfl, (fun _ => rfl), (fun hc => by cases hc), rfl⟩
    | queued _ _ _ _ _ count =>
      exact ⟨rfl, rfl, rfl, rfl, (fun hc => by cases hc), (fun _ => by simpa [hrc, hfl] using count), ups⟩

theorem refresh_deadlines_resCapInv {s s' : lm.State}
    (h : discovery.Link.refresh_deadlines lm.mem s = ok s') (hr : ResCapInv s) :
    ResCapInv s' := by
  have hloop1 : ∀ (m : Nat) (arr arr' : lm.Neighbours6) (ret rch : U64) (k : Usize),
      k.val ≤ s.nd.cache.val.length → s.nd.cache.val.length - k.val = m →
      discovery.Link.refresh_deadlines_loop1 lm.mem arr ret rch s.nd.cache.to_slice.len k = ok arr' →
      arr'.val.map (fun r => (r.address, r.failed, r.entry.reach)) =
        arr.val.map (fun r => (r.address, r.failed, r.entry.reach)) := by
    intro m; induction m with
    | zero =>
      intro arr arr' ret rch k hk hm hl
      rw [discovery.Link.refresh_deadlines_loop1.eq_1, ite_eq_right (show ¬ (k < s.nd.cache.to_slice.len) by scalar_tac), ok.injEq] at hl
      rw [hl]
    | succ m ih =>
      intro arr arr' ret rch k hk hm hl
      have hlt : k < s.nd.cache.to_slice.len := by scalar_tac
      rw [discovery.Link.refresh_deadlines_loop1.eq_1, ite_eq_left hlt] at hl
      simp only [link_places, Std.bind_ok] at hl
      obtain ⟨n, -, hl⟩ := result_bind_eq_ok hl
      split_ifs at hl
      · obtain ⟨dl, -, hl⟩ := result_bind_eq_ok hl
        simp only [link_places, uncurry_apply_pair] at hl
        obtain ⟨⟨n1, back⟩, him, hl⟩ := result_bind_eq_ok hl
        obtain ⟨klt, hread, hback⟩ := cache_index_mut_bounds arr k n1 back him
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hrok, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        have hrec := ih (arr.back (back { n1 with deadline := dl })) arr' ret rch r (by omega) (by omega) hl
        rw [hrec, hback]
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_map]
        by_cases hik : i = k.val
        · subst hik
          rw [List.getElem_set_self]
          have heq : arr.val[k.val]'klt = n1 := by
            have := List.getElem?_eq_getElem klt
            rw [hread, Option.some.injEq] at this; exact this.symm
          rw [heq]
        · rw [List.getElem_set_ne (Ne.symm hik)]
      · obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hrok, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        exact ih arr arr' ret rch r (by omega) (by omega) hl
  unfold discovery.Link.refresh_deadlines at h
  obtain ⟨t, -, h⟩ := result_bind_eq_ok h
  rw [cache_len_eq, Std.bind_ok] at h
  obtain ⟨t1, ht1, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  have hmap := hloop1 s.nd.cache.val.length s.nd.cache t1 s.nd.retrans_ms s.nd.reachable_ms 0#usize (by simp) rfl ht1
  have hlen : t1.val.length = s.nd.cache.val.length := by simpa using congrArg List.length hmap
  have hkey : ∀ i (hi1 : i < t1.val.length) (hi2 : i < s.nd.cache.val.length),
      (t1.val[i]'hi1).address = (s.nd.cache.val[i]'hi2).address ∧
      (t1.val[i]'hi1).failed = (s.nd.cache.val[i]'hi2).failed ∧
      (t1.val[i]'hi1).entry.reach = (s.nd.cache.val[i]'hi2).entry.reach := by
    intro i hi1 hi2
    have h := congrArg (fun l => l[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact h
  have hnd_eq : pendingNdCount { s with nd := { s.nd with own := t, cache := t1 } } = pendingNdCount s := by
    unfold pendingNdCount
    change t1.val.countP isPendingNd = s.nd.cache.val.countP isPendingNd
    have hmap_p : t1.val.map isPendingNd = s.nd.cache.val.map isPendingNd := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp only [List.getElem_map]
      obtain ⟨ha, hf, hrch⟩ := hkey i (by simpa using hi1) (by simp at hi2; exact hi2)
      unfold isPendingNd; rw [ha, hf, hrch]
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hcnt : ∀ (l : List nd.Neighbour6), (l.filter isPendingNd).length = (l.map isPendingNd).count true := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => cases ha : isPendingNd a <;> simp [ha, ih]
    rw [hcnt, hcnt, hmap_p]
  refine ⟨?_, ?_, hr.2.2.same (tablePlaces_eq.mpr ⟨rfl, hlen, rfl⟩)⟩
  · have hc := hr.1; unfold ResolutionCapacity at hc ⊢
    change s.owed_up_len.val + pendingArpCount s + pendingNdCount { s with nd := { s.nd with own := t, cache := t1 } } ≤ s.owed_up.val.length
    rw [hnd_eq]; exact hc
  · intro i j hi hj hne a b ha hb haz hbz
    change t1.val[i]? = some a at ha; change t1.val[j]? = some b at hb
    have hi1 : i < t1.val.length := hi
    have hj1 : j < t1.val.length := hj
    have hi2 : i < s.nd.cache.val.length := hlen ▸ hi1
    have hj2 : j < s.nd.cache.val.length := hlen ▸ hj1
    rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at ha
    rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hb
    subst ha; subst hb
    obtain ⟨hai, -, -⟩ := hkey i hi1 hi2
    obtain ⟨haj, -, -⟩ := hkey j hj1 hj2
    rw [hai] at haz ⊢; rw [haj] at hbz ⊢
    exact hr.2.1 i j hi2 hj2 hne _ _ (List.getElem?_eq_getElem hi2) (List.getElem?_eq_getElem hj2) haz hbz

theorem dad_timer_preserves_resCapInv {s s' : lm.State} {now : U64} {idx : Usize}
    (h : discovery.Link.dad_timer lm.mem s now idx = ok s') (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.nd.own_len = s.nd.own_len := by
  obtain ⟨own, -, ran⟩ := LinkEffect.dad_timer_run h
  cases ran with
  | waits => exact ⟨hr, rfl⟩
  | ends _ owe =>
    have after := owe_up_preserves_resCapInv owe (resCapInv_frame hr rfl rfl (le_refl _))
    exact ⟨after.1, by rw [after.2.2.1]; rfl⟩

theorem found_duplicate_preserves_resCapInv {s s' : lm.State} {idx : Usize}
    (h : discovery.Link.found_duplicate lm.mem s idx = ok s') (hr : ResCapInv s) :
    ResCapInv s' := by
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, s1⟩, howe, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  exact resCapInv_frame (owe_up_preserves_resCapInv howe (resCapInv_frame hr rfl rfl (le_refl _))).1 rfl rfl (le_refl _)

/-! ## Section 2: `finish_apply6`, `fail_resolution6`, and `apply6` -/

/-- What `finish_apply6` does with the row `p`: it writes it to place `at'`, schedules it and settles what waited. -/
structure FinishApply6CacheUpdatePost (s s' : lm.State) (at' : Usize) (p : nd.Neighbour6) : Prop where
  keeps : LinkRecord.Keeps [.ndCache, .owed, .owedStart, .owedLen, .due] s s'
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  at_lt : at'.val < s'.nd.cache.val.length
  cache_set : s'.nd.cache.val = s.nd.cache.val.set at'.val p

theorem finish_apply6_cache_update {s s' : lm.State} {now : U64} {at' : Usize} {p : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 lm.mem s now at' p = ok s') :
    FinishApply6CacheUpdatePost s s' at' p := by
  obtain ⟨rows, _, written, borrow, update, rest, shorter⟩ := LinkEffect.finish_apply6_writes lm.mem h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ((mem_cache_mut _).symm.trans borrow))
  obtain ⟨inside, value⟩ := cache_update_bounds s.nd.cache at' p written update
  have wrote : s'.nd.cache.val = s.nd.cache.val.set at'.val p := by rw [rest.nd_cache]; exact value
  exact ⟨(LinkEffect.finish_apply6_keeps_parts lm.mem h).mono, shorter, by rw [wrote, List.length_set]; exact inside, wrote⟩

/-- The one place of an address in the cache. -/
theorem place_eq_of_nodup {s : lm.State} {j : Nat} {nb : nd.Neighbour6} {addr : U128}
    (hnd : CacheNodup s) (hj : j < s.nd.cache.val.length) (hread : s.nd.cache.val[j]? = some nb)
    (haddr : nb.address = addr) (hnz : addr ≠ 0#u128) :
    nd.Nd.place lm.mem s.nd addr = ok (Usize.ofNatCore j (by scalar_tac)) := by
  subst haddr
  exact place_of_row s.nd hnd (by simpa using hj) (by simpa using hread) hnz

/-- The row `nb` with its lookup failed until `deadline`. -/
def failedRow (nb : nd.Neighbour6) (deadline : U64) : nd.Neighbour6 :=
  { nb with deadline, failed := true }

/-- What `fail_resolution6` does: its notice is queued, the Neighbor Advertisements owed to the address are dropped, the
row of the address is marked if it has one, and a default router at the address is passed over; nothing when the notice
has no room. -/
theorem fail_resolution6_run {s s' : lm.State} {now : U64} {address : U128}
    (run : discovery.Link.fail_resolution6 lm.mem s now address = ok s') :
    s' = s ∨ ∃ (at_ : Usize) (s1 s2 mid : lm.State), nd.Nd.place lm.mem s.nd address = ok at_ ∧
      Link.queue_up lm.mem s (.Unreachable address) s.owed_up.to_slice.len = ok (true, s1) ∧
      discovery.Link.drop_owed_na_to lm.mem s1 address = ok s2 ∧ LinkRecord.Keeps [.ndCache, .due] s2 mid ∧
      (¬ at_ < mid.nd.cache.to_slice.len ∧ mid.nd.cache = s.nd.cache ∨ ∃ row deadline, s.nd.cache.val[at_.val]? = some row ∧
        mid.nd.cache.val = s.nd.cache.val.set at_.val (failedRow row deadline)) ∧
      discovery.Link.pass_router lm.mem mid address = ok s' := by
  unfold discovery.Link.fail_resolution6 at run
  obtain ⟨at_, place, run⟩ := result_bind_eq_ok run
  simp only [up_capacity_spec, Std.bind_ok] at run
  obtain ⟨⟨told, s1⟩, queue, run⟩ := result_bind_eq_ok run
  cases told with
  | false =>
    obtain rfl := Library.ok_inj run
    cases (LinkEffect.queue_up_effect lm.mem _ _ _ _ _).mp queue
    exact .inl rfl
  | true =>
    simp only [uncurry_apply_pair, ↓reduceIte] at run
    obtain ⟨s2, drop, run⟩ := result_bind_eq_ok run
    have same : s2.nd = s.nd := (LinkEffect.drop_owed_na_to_keeps_parts lm.mem drop).nd.trans
      (LinkEffect.queue_up_keeps_parts lm.mem queue).nd
    rw [cache_len_eq, Std.bind_ok] at run
    obtain ⟨mid, mark, pass⟩ := result_bind_eq_ok run
    refine .inr ⟨at_, s1, s2, mid, place, queue, drop, ?_⟩
    split at mark
    · next inside =>
      obtain ⟨_, -, mark⟩ := result_bind_eq_ok mark
      obtain ⟨deadline, -, mark⟩ := result_bind_eq_ok mark
      simp only [link_places, Std.bind_ok, uncurry_apply_pair] at mark
      obtain ⟨⟨_, back⟩, index, schedule⟩ := result_bind_eq_ok mark
      obtain ⟨_, read, write⟩ := cache_index_mut_bounds s2.nd.cache at_ _ back index
      rw [same] at read
      have scheduled := LinkEffect.schedule_keeps_parts lm.mem schedule
      refine ⟨(LinkRecord.Keeps.trans (cs₁ := [.ndCache]) (by frame_same) scheduled).mono,
        .inr ⟨_, deadline, read, ?_⟩, pass⟩
      rw [scheduled.nd_cache, ← same]
      exact write _
    · next outside =>
      obtain rfl := Library.ok_inj mark
      exact ⟨.refl _ _, .inl ⟨outside, by rw [same]⟩, pass⟩

/-- The same, for the address of row `j`. -/
theorem fail_resolution6_steps {s s' : lm.State} {now : U64} {addr : U128} {j : Nat} {nb : nd.Neighbour6}
    (hnd : CacheNodup s) (hj : j < s.nd.cache.val.length) (hread : s.nd.cache.val[j]? = some nb) (haddr : nb.address = addr)
    (hnz : addr ≠ 0#u128) (h : discovery.Link.fail_resolution6 lm.mem s now addr = ok s') :
    s' = s ∨ ∃ s1 s2 mid deadline,
      Link.queue_up lm.mem s (.Unreachable addr) s.owed_up.to_slice.len = ok (true, s1) ∧
      discovery.Link.drop_owed_na_to lm.mem s1 addr = ok s2 ∧ LinkRecord.Keeps [.ndCache, .due] s2 mid ∧
      mid.nd.cache.val = s2.nd.cache.val.set j (failedRow nb deadline) ∧
      discovery.Link.pass_router lm.mem mid addr = ok s' := by
  refine (fail_resolution6_run h).imp_right fun ⟨at_, s1, s2, mid, place, queue, drop, keeps, marked, pass⟩ => ?_
  obtain rfl := Library.ok_inj (place.symm.trans (place_eq_of_nodup hnd hj hread haddr hnz))
  rcases marked with ⟨outside, kept⟩ | ⟨row, deadline, read, write⟩
  · exact absurd (by rw [kept]; scalar_tac) outside
  · obtain rfl := Option.some.inj (hread.symm.trans read)
    have same : s2.nd = s.nd := (LinkEffect.drop_owed_na_to_keeps_parts lm.mem drop).nd.trans
      (LinkEffect.queue_up_keeps_parts lm.mem queue).nd
    exact ⟨s1, s2, mid, deadline, queue, drop, keeps, by rw [same]; exact write, pass⟩

theorem fail_resolution6_preserves_resCapInv {s s' : lm.State} {now : U64} {addr : U128}
    {j : Nat} {nb : nd.Neighbour6}
    (hr : ResCapInv s) (hj : j < s.nd.cache.val.length) (hread : s.nd.cache.val[j]? = some nb)
    (hpend : isPendingNd nb = true) (haddr : nb.address = addr)
    (h : discovery.Link.fail_resolution6 lm.mem s now addr = ok s') :
    ResCapInv s' := by
  have hnz : addr ≠ 0#u128 := by
    unfold isPendingNd at hpend
    simp only [Bool.and_eq_true, bne_iff_ne] at hpend
    rw [← haddr]; exact hpend.1.1
  rcases fail_resolution6_steps hr.2.1 hj hread haddr hnz h with rfl | ⟨s1, s2, mid, _, hqu, hdrop, marked, row, hpass⟩
  · exact hr
  · have queued := LinkEffect.queue_up_keeps_parts lm.mem hqu
    have places := queue_up_places hqu
    have dropped := LinkEffect.drop_owed_na_to_keeps_parts lm.mem hdrop
    have cache : s2.nd.cache = s.nd.cache := by rw [dropped.nd, queued.nd]
    have longer : s1.owed_up_len.val = s.owed_up_len.val + 1 := by
      cases (LinkEffect.queue_up_effect lm.mem _ _ _ _ _).mp hqu with
      | queued _ _ _ _ _ count => exact count
    rw [cache] at row
    have ups : mid.owed_up.val.length = s.owed_up.val.length := by
      rw [marked.owed_up, dropped.owed_up]; exact (tablePlaces_eq.mp places).2.2
    have arp : mid.neighbours = s.neighbours := by rw [marked.neighbours, dropped.neighbours, queued.neighbours]
    refine pass_router_preserves_resCapInv hpass ⟨?_, cacheNodup_set_same_addr hr.2.1 hread row rfl,
      hr.2.2.same (tablePlaces_eq.mpr ⟨by rw [arp], by rw [row, List.length_set], ups⟩)
        (by rw [marked.upward_notices, dropped.upward_notices, queued.upward_notices])⟩
    refine hr.1.replace_nd hread arp row ?_ ups
    rw [marked.owed_up_len, dropped.owed_up_len, longer, hpend]
    simp [isPendingNd, failedRow]

end LinkLayerResCap
