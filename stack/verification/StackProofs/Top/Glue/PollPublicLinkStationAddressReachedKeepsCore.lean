import LinkLayer.Inv.State.Memory
import LinkLayer.Effect.Owe
import LinkLayer.Effect.AskAt
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.ArpFrame
import LinkLayer.Top.Deps.Now
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6

/-! # The station's address across the Link's small steps

Follows `LinkLayer/Effect/Discovery/ArpKeptCore.lean`, with the address, the device MTU and the
clock in place of the ARP table. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll.StationKeeps

/-- A step that keeps the station's address, the device MTU and the clock. -/
def StationSame (s s' : ArrayLink) : Prop :=
  s'.address = s.address ∧ s'.device_mtu = s.device_mtu ∧ s'.now = s.now

theorem StationSame.refl (s : ArrayLink) : StationSame s s := ⟨rfl, rfl, rfl⟩

theorem StationSame.trans {s1 s2 s3 : ArrayLink} (h1 : StationSame s1 s2) (h2 : StationSame s2 s3) :
    StationSame s1 s3 := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem owe_station_same {s s' : ArrayLink} {owed : Owed} {b : Bool}
    (h : Link.owe Mem s owed = ok (b, s')) :
    StationSame s s' := by
  have keep := owe_keeps_parts Mem h
  exact ⟨keep.address, keep.device_mtu, keep.now⟩

/-- `Link::ask_at` keeps the address and the clock. -/
theorem ask_at_station_same {s s' : ArrayLink} {at_ : U64}
    (h : Link.ask_at Mem s at_ = ok s') :
    StationSame s s' := by
  have keep := ask_at_keeps_parts Mem h
  exact ⟨keep.address, keep.device_mtu, keep.now⟩

theorem address4_station_same {s s' : ArrayLink}
    {req : fictionet_interface_packets.Address4Request}
    (h : Link.address4 Mem s req = ok s') :
    StationSame s s' := by
  have keep := address4_keeps_parts Mem h
  exact ⟨keep.address, keep.device_mtu, keep.now⟩

theorem pop_owed_station_same {s s' : ArrayLink} {offset : Usize} {item : Owed}
    (h : Link.pop_owed Mem s offset = ok (item, s')) :
    StationSame s s' := by
  have keep := pop_owed_keeps_parts Mem h
  exact ⟨keep.address, keep.device_mtu, keep.now⟩

theorem owe_nd_station_same {s s' : ArrayLink} {out : ndwire.NdOut} {b : Bool}
    (h : discovery.Link.owe_nd Mem s out = ok (b, s')) :
    StationSame s s' := by
  have keep := owe_nd_keeps_parts Mem h
  exact ⟨keep.address, keep.device_mtu, keep.now⟩

theorem queue_up_station_same {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) :
    StationSame s s' := by
  have keep := queue_up_keeps_parts Mem h
  exact ⟨keep.address, keep.device_mtu, keep.now⟩

/-- The station's address, the device MTU and the clock, the parts every step here keeps. -/
def stationTriple (s : ArrayLink) : Std.Array U8 6#usize × U32 × U64 :=
  (s.address, s.device_mtu, s.now)

def tuple22Station (r : LinkLayerNdCore.LinkStateFields) : Std.Array U8 6#usize × U32 × U64 :=
  let (_, _, mtu, address, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, now, _, _, _, _, _) := r
  (address, mtu, now)

def tuple43Station (r : LinkLayerTop.LinkTuple38) : Std.Array U8 6#usize × U32 × U64 :=
  let (_, _, mtu, address, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, now, _, _, _, _, _) := r
  (address, mtu, now)

theorem stationSame_of_triple {s s' : ArrayLink} (h : stationTriple s' = stationTriple s) :
    StationSame s s' := by
  have h1 := Prod.mk.inj h
  have h2 := Prod.mk.inj h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

theorem triple_of_stationSame {s s' : ArrayLink} (h : StationSame s s') :
    stationTriple s' = stationTriple s := by
  unfold stationTriple; rw [h.1, h.2.1, h.2.2]

theorem bind_triple_ok_elim {α β γ δ : Type} {m : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {y : δ}
    (h : (do let (a, b, c) ← m; f a b c) = ok y) :
    ∃ a b c, m = ok (a, b, c) ∧ f a b c = ok y := by
  obtain ⟨⟨a, b, c⟩, hm, hf⟩ := Library.bind_ok_inv h
  exact Exists.intro a (Exists.intro b (Exists.intro c ⟨hm, hf⟩))

theorem station_of_eq {s1 s2 s3 : ArrayLink}
    (h2 : StationSame s2 s3) (h1 : StationSame s1 s2 := by exact ⟨rfl, rfl, rfl⟩) :
    StationSame s1 s3 := h1.trans h2

theorem station_eq_of {s1 s2 s3 : ArrayLink}
    (h1 : StationSame s1 s2) (h2 : StationSame s2 s3 := by exact ⟨rfl, rfl, rfl⟩) :
    StationSame s1 s3 := h1.trans h2

/-! ## Small private ND helpers leaving ARP cache and hint untouched -/

theorem schedule_station_same {s s' : ArrayLink} {at_ : U64}
    (h : Link.schedule Mem s at_ = ok s') : StationSame s s' := by
  unfold Link.schedule at h
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)

theorem queue_up_station_same' {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) : StationSame s s' := by
  unfold Link.queue_up at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

theorem owe_up_station_same {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : StationSame s s' :=
  queue_up_station_same' h

theorem note_ns_evicted_station_same {s s' : ArrayLink} {row : nd.Neighbour6}
    (h : discovery.Link.note_ns_evicted Mem s row = ok s') : StationSame s s' := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem dad_refused_station_same {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_refused Mem s now at_ = ok s') : StationSame s s' := by
  unfold discovery.Link.dad_refused at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem owe_parameters_station_same {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') : StationSame s s' := by
  unfold discovery.Link.owe_parameters at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨accepted, _, owe, h⟩ := bind_pair_ok_elim h
  have kept := owe_up_station_same owe
  cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h <;>
    rw [← h] <;> exact kept

theorem routers_changed_station_same {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') : StationSame s s' := by
  unfold discovery.Link.routers_changed at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · have kept := owe_parameters_station_same h
    exact kept
  · rw [ok.injEq] at h
    rw [← h]
    exact ⟨rfl, rfl, rfl⟩

/-- `pass_router` keeps the ARP cache. -/
theorem pass_router_station_same {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.pass_router Mem s router = ok s') : StationSame s s' := by
  unfold discovery.Link.pass_router at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have kept := routers_changed_station_same h
    exact kept

theorem remove_router_station_same {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.remove_router Mem s router = ok s') : StationSame s s' := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have kept := routers_changed_station_same h
    exact kept

theorem drop_owed_na_station_same {s s' : ArrayLink} {address : U128}
    (h : discovery.Link.drop_owed_na Mem s address = ok s') : StationSame s s' := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_loop Mem st address size k = ok res →
      tuple22Station res = stationTriple st := by
    intro size
    delta discovery.Link.drop_owed_na_loop
    unfold discovery.Link.drop_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Station res = stationTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Station res = stationTriple st))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        exact (ih st1 k res hres).trans (triple_of_stationSame (pop_owed_station_same hpop))
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop (Slice.len sl) s 0#usize res hlp
  rw [← ok.injEq.mp h]
  exact stationSame_of_triple ht

theorem drop_owed_na_to_station_same {s s' : ArrayLink} {destination : U128}
    (h : discovery.Link.drop_owed_na_to Mem s destination = ok s') : StationSame s s' := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_to_loop Mem st destination size k = ok res →
      tuple22Station res = stationTriple st := by
    intro size
    delta discovery.Link.drop_owed_na_to_loop
    unfold discovery.Link.drop_owed_na_to_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Station res = stationTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Station res = stationTriple st))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        exact (ih st1 k res hres).trans (triple_of_stationSame (pop_owed_station_same hpop))
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop (Slice.len sl) s 0#usize res hlp
  rw [← ok.injEq.mp h]
  exact stationSame_of_triple ht

theorem fail_resolution6_station_same {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') : StationSame s s' := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨readNd, token, read, h⟩ := bind_pair_ok_elim h
  have sameNd : readNd = s.nd := by
    split at read
    · obtain ⟨_, -, read⟩ := bind_ok_elim read
      obtain ⟨_, -, read⟩ := bind_ok_elim read
      exact (Prod.mk.inj (Library.ok_inj read)).1.symm
    · exact (Prod.mk.inj (Library.ok_inj read)).1.symm
  subst readNd
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨b, s1, hqu, h⟩ := bind_pair_ok_elim h
  have h1 := queue_up_station_same' hqu
  cases b with
  | false => rw [ite_eq_right Bool.false_ne_true, ok.injEq] at h; rw [← h]; exact h1
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨s2, hdrop, h⟩ := bind_ok_elim h
    have h2 := h1.trans (drop_owed_na_to_station_same hdrop)
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s3, h3, hpass⟩ := bind_ok_elim h
    have h4 := pass_router_station_same hpass
    split at h3
    · obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      exact (h2.trans (station_of_eq (schedule_station_same h3))).trans h4
    · rw [ok.injEq] at h3; subst h3; exact h2.trans h4

theorem resolve_owed_na_station_same {s s' : ArrayLink} {now : U64}
    {destination : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now destination en = ok s') :
    StationSame s s' := by
  have hloop : ∀ (link : Std.Array U8 6#usize) (size : Usize) (st : ArrayLink) (k : Usize)
      (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.resolve_owed_na_loop Mem st now destination link size k = ok res →
      tuple22Station res = stationTriple st := by
    intro link size
    delta discovery.Link.resolve_owed_na_loop
    unfold discovery.Link.resolve_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Station res = stationTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Station res = stationTriple st))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨item, -, hres⟩ := bind_ok_elim hres
      cases item with
      | Arp _ =>
        dsimp only at hres
        obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
      | Nd out =>
        dsimp only at hres
        split at hres
        · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
          split at hres
          · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
            exact (ih st1 k res hres).trans (triple_of_stationSame (pop_owed_station_same hpop))
          · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
            obtain ⟨_, -, hres⟩ := bind_ok_elim hres
            obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
            have hr := ih _ k1 res hres
            exact hr
        · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
          exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨sl, -, h⟩ := bind_ok_elim h
    obtain ⟨res, hlp, h⟩ := bind_ok_elim h
    have ht := hloop en.link (Slice.len sl) s 0#usize res hlp
    rw [← ok.injEq.mp h]
    exact stationSame_of_triple ht

theorem finish_apply6_station_same {s s' : ArrayLink} {now : U64}
    {at_ : Usize} {place : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at_ place = ok s') :
    StationSame s s' := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h; dsimp only at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : StationSame s s1 := station_of_eq (schedule_station_same hs1)
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : StationSame s1 s2 := by
    split at hs2
    · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      exact schedule_station_same hs2
  exact (h1.trans h2).trans (resolve_owed_na_station_same h)

end StackGlue.Poll.StationKeeps
