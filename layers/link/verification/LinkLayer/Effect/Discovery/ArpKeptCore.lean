import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.ArpFrame
import LinkLayer.Top.Deps.Now
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6

/-! # The ARP table across Neighbor Discovery: ArpKeptCore

Small ND helpers that keep the ARP table: the owed and owed-up rings, `note_ns_evicted`, `dad_refused`, `remove_router`, the dropping of owed Neighbor Advertisements, `fail_resolution6`, `resolve_owed_na` and `finish_apply6`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerArp

set_option autoImplicit false


def arpTriple (s : ArrayLink) :
    Std.Array Neighbour 8#usize × Usize × NeighbourHint :=
  (s.neighbours, s.neighbours_used, s.neighbour_hint)

def tuple22Arp (r : LinkLayerNdCore.LinkStateFields) :
    Std.Array Neighbour 8#usize × Usize × NeighbourHint :=
  let (_, _, _, _, _, _, _, _, _, nb, used, hint, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) := r
  (nb, used, hint)

def tuple43Arp (r : LinkLayerTop.LinkTuple38) :
    Std.Array Neighbour 8#usize × Usize × NeighbourHint :=
  let (_, _, _, _, _, _, _, _, _, nb, used, hint, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) := r
  (nb, used, hint)

theorem arpUnchanged_of_triple {s s' : ArrayLink} (h : arpTriple s' = arpTriple s) :
    ArpCacheUnchanged s s' := by
  have h1 := Prod.mk.inj h
  have h2 := Prod.mk.inj h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

theorem triple_of_arpUnchanged {s s' : ArrayLink} (h : ArpCacheUnchanged s s') :
    arpTriple s' = arpTriple s := by
  unfold arpTriple; rw [h.1, h.2.1, h.2.2]

theorem bind_triple_ok_elim {α β γ δ : Type} {m : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {y : δ}
    (h : (do let (a, b, c) ← m; f a b c) = ok y) :
    ∃ a b c, m = ok (a, b, c) ∧ f a b c = ok y := by
  obtain ⟨⟨a, b, c⟩, hm, hf⟩ := Library.bind_ok_inv h
  exact Exists.intro a (Exists.intro b (Exists.intro c ⟨hm, hf⟩))

theorem arp_of_eq {s1 s2 s3 : ArrayLink}
    (h2 : ArpCacheUnchanged s2 s3) (h1 : ArpCacheUnchanged s1 s2 := by exact ⟨rfl, rfl, rfl⟩) :
    ArpCacheUnchanged s1 s3 := h1.trans h2

theorem arp_eq_of {s1 s2 s3 : ArrayLink}
    (h1 : ArpCacheUnchanged s1 s2) (h2 : ArpCacheUnchanged s2 s3 := by exact ⟨rfl, rfl, rfl⟩) :
    ArpCacheUnchanged s1 s3 := h1.trans h2

/-! ## Small private ND helpers leaving ARP cache and hint untouched -/

theorem schedule_arp_unchanged {s s' : ArrayLink} {at_ : U64}
    (h : Link.schedule Mem s at_ = ok s') : ArpCacheUnchanged s s' := by
  unfold Link.schedule at h
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)

theorem queue_up_arp_unchanged' {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) : ArpCacheUnchanged s s' := by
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

theorem owe_up_arp_unchanged {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : ArpCacheUnchanged s s' :=
  queue_up_arp_unchanged' h

theorem note_ns_evicted_arp_unchanged {s s' : ArrayLink} {w : When}
    (h : discovery.Link.note_ns_evicted Mem s w = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem dad_refused_arp_unchanged {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_refused Mem s now at_ = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.dad_refused at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem owe_parameters_arp_unchanged {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.owe_parameters at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨accepted, _, owe, h⟩ := bind_pair_ok_elim h
  have kept := owe_up_arp_unchanged owe
  cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h <;>
    rw [← h] <;> exact kept

theorem routers_changed_arp_unchanged {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.routers_changed at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · have kept := owe_parameters_arp_unchanged h
    exact kept
  · rw [ok.injEq] at h
    rw [← h]
    exact ⟨rfl, rfl, rfl⟩

/-- `pass_router` keeps the ARP cache. -/
theorem pass_router_arp_unchanged {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.pass_router Mem s router = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.pass_router at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have kept := routers_changed_arp_unchanged h
    exact kept

theorem remove_router_arp_unchanged {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.remove_router Mem s router = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have kept := routers_changed_arp_unchanged h
    exact kept

theorem drop_owed_na_arp_unchanged {s s' : ArrayLink} {address : U128}
    (h : discovery.Link.drop_owed_na Mem s address = ok s') : ArpCacheUnchanged s s' := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_loop Mem st address size k = ok res →
      tuple22Arp res = arpTriple st := by
    intro size
    delta discovery.Link.drop_owed_na_loop
    unfold discovery.Link.drop_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Arp res = arpTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Arp res = arpTriple st))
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
        exact (ih st1 k res hres).trans (triple_of_arpUnchanged (pop_owed_arp_unchanged hpop))
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop (Slice.len sl) s 0#usize res hlp
  rw [← ok.injEq.mp h]
  exact arpUnchanged_of_triple ht

theorem drop_owed_na_to_arp_unchanged {s s' : ArrayLink} {destination : U128}
    (h : discovery.Link.drop_owed_na_to Mem s destination = ok s') : ArpCacheUnchanged s s' := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_to_loop Mem st destination size k = ok res →
      tuple22Arp res = arpTriple st := by
    intro size
    delta discovery.Link.drop_owed_na_to_loop
    unfold discovery.Link.drop_owed_na_to_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Arp res = arpTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Arp res = arpTriple st))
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
        exact (ih st1 k res hres).trans (triple_of_arpUnchanged (pop_owed_arp_unchanged hpop))
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop (Slice.len sl) s 0#usize res hlp
  rw [← ok.injEq.mp h]
  exact arpUnchanged_of_triple ht

theorem fail_resolution6_arp_unchanged {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') : ArpCacheUnchanged s s' := by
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
  have h1 := queue_up_arp_unchanged' hqu
  cases b with
  | false => rw [ite_eq_right Bool.false_ne_true, ok.injEq] at h; rw [← h]; exact h1
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨s2, hdrop, h⟩ := bind_ok_elim h
    have h2 := h1.trans (drop_owed_na_to_arp_unchanged hdrop)
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s3, h3, hpass⟩ := bind_ok_elim h
    have h4 := pass_router_arp_unchanged hpass
    split at h3
    · obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, -, h3⟩ := bind_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      obtain ⟨_, _, -, h3⟩ := bind_pair_ok_elim h3
      exact (h2.trans (arp_of_eq (schedule_arp_unchanged h3))).trans h4
    · rw [ok.injEq] at h3; subst h3; exact h2.trans h4

theorem resolve_owed_na_arp_unchanged {s s' : ArrayLink} {now : U64}
    {destination : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now destination en = ok s') :
    ArpCacheUnchanged s s' := by
  have hloop : ∀ (link : Std.Array U8 6#usize) (size : Usize) (st : ArrayLink) (k : Usize)
      (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.resolve_owed_na_loop Mem st now destination link size k = ok res →
      tuple22Arp res = arpTriple st := by
    intro link size
    delta discovery.Link.resolve_owed_na_loop
    unfold discovery.Link.resolve_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple22Arp res = arpTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Arp res = arpTriple st))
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
            exact (ih st1 k res hres).trans (triple_of_arpUnchanged (pop_owed_arp_unchanged hpop))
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
    exact arpUnchanged_of_triple ht

theorem finish_apply6_arp_unchanged {s s' : ArrayLink} {now : U64}
    {at_ : Usize} {place : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at_ place = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h; dsimp only at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : ArpCacheUnchanged s s1 := arp_of_eq (schedule_arp_unchanged hs1)
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : ArpCacheUnchanged s1 s2 := by
    split at hs2
    · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      exact schedule_arp_unchanged hs2
  exact (h1.trans h2).trans (resolve_owed_na_arp_unchanged h)

end LinkLayerArp
