import LinkLayer.Lemmas.Arp.HintCoherence
import LinkLayer.Top.Deps.Now

/-! # Reachable-State Hint Coherence Across ND and Composite `Link` Entry Points

Complements `LinkLayer.Lemmas.Arp.HintCoherence` by proving unconditional
preservation of `LinkCoherent` across all remaining public `Link` mutators:
- All IPv6 neighbor discovery mutators (`apply6`, `confirm6`, `sending6`,
  `timers`, `resolve6`, `prune_owed`, `request`, `write_nd_ready`,
  `discovery`), each of which leaves `neighbours`, `neighbours_used`, and
  `neighbour_hint` untouched.
- All composite `Link`, `Layer`, and `Takes` entry points (`wrap_resolved`,
  `wrap`, `call`, `want`, `prepare`, `emit`, `unsent`, `pull`, `arrive`).

Together with `LinkLayer.Lemmas.Arp.HintCoherence`, this establishes
`LinkCoherent` on `Link::new` and preserves it across every public
state-mutating entry point of `Link`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerArp

private def arpTriple (s : ArrayLink) :
    Std.Array Neighbour 8#usize × Usize × NeighbourHint :=
  (s.neighbours, s.neighbours_used, s.neighbour_hint)

private def tuple22Arp (r : LinkLayerNdCore.LinkStateFields) :
    Std.Array Neighbour 8#usize × Usize × NeighbourHint :=
  let (_, _, _, _, _, _, _, _, nb, used, hint, _, _, _, _, _, _, _, _, _, _, _, _, _) := r
  (nb, used, hint)

private def tuple43Arp (r : LinkLayerTop.LinkTuple38) :
    Std.Array Neighbour 8#usize × Usize × NeighbourHint :=
  let (_, _, _, _, _, _, _, _, nb, used, hint, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) := r
  (nb, used, hint)

private theorem arpUnchanged_of_triple {s s' : ArrayLink} (h : arpTriple s' = arpTriple s) :
    ArpCacheUnchanged s s' := by
  have h1 := Prod.mk.inj h
  have h2 := Prod.mk.inj h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

private theorem triple_of_arpUnchanged {s s' : ArrayLink} (h : ArpCacheUnchanged s s') :
    arpTriple s' = arpTriple s := by
  unfold arpTriple; rw [h.1, h.2.1, h.2.2]

private theorem bind_triple_ok_elim {α β γ δ : Type} {m : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {y : δ}
    (h : (do let (a, b, c) ← m; f a b c) = ok y) :
    ∃ a b c, m = ok (a, b, c) ∧ f a b c = ok y := by
  obtain ⟨⟨a, b, c⟩, hm, hf⟩ := Library.bind_ok_inv h
  exact ⟨a, b, c, hm, hf⟩

private theorem arp_of_eq {s1 s2 s3 : ArrayLink}
    (h2 : ArpCacheUnchanged s2 s3) (h1 : ArpCacheUnchanged s1 s2 := by exact ⟨rfl, rfl, rfl⟩) :
    ArpCacheUnchanged s1 s3 := h1.trans h2

private theorem arp_eq_of {s1 s2 s3 : ArrayLink}
    (h1 : ArpCacheUnchanged s1 s2) (h2 : ArpCacheUnchanged s2 s3 := by exact ⟨rfl, rfl, rfl⟩) :
    ArpCacheUnchanged s1 s3 := h1.trans h2

private theorem coh_of_upd {s1 s2 s3 : ArrayLink}
    (coh : LinkCoherent s1) (step : LinkCoherent s2 → LinkCoherent s3)
    (heq : ArpCacheUnchanged s1 s2 := by exact ⟨rfl, rfl, rfl⟩) : LinkCoherent s3 :=
  step (coh.of_unchanged heq)

/-! ## Small private ND helpers leaving ARP cache and hint untouched -/

private theorem schedule_arp_unchanged {s s' : ArrayLink} {at_ : U64}
    (h : Link.schedule Mem s at_ = ok s') : ArpCacheUnchanged s s' := by
  unfold Link.schedule at h
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)

private theorem queue_up_arp_unchanged' {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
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

private theorem owe_up_arp_unchanged {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : ArpCacheUnchanged s s' :=
  queue_up_arp_unchanged' h

private theorem note_ns_evicted_arp_unchanged {s s' : ArrayLink} {w : When}
    (h : discovery.Link.note_ns_evicted Mem s w = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

private theorem dad_refused_arp_unchanged {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_refused Mem s now at_ = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.dad_refused at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

private theorem remove_router_arp_unchanged {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.remove_router Mem s router = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

private theorem drop_owed_na_arp_unchanged {s s' : ArrayLink} {address : U128}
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
  rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [← ok.injEq.mp h]
  exact arpUnchanged_of_triple ht

private theorem drop_owed_na_to_arp_unchanged {s s' : ArrayLink} {destination : U128}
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
  rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [← ok.injEq.mp h]
  exact arpUnchanged_of_triple ht

private theorem fail_resolution6_arp_unchanged {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.fail_resolution6 at h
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
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      exact h2.trans (arp_of_eq (schedule_arp_unchanged h))
    · rw [ok.injEq] at h; rw [← h]; exact h2

private theorem resolve_owed_na_arp_unchanged {s s' : ArrayLink} {now : U64}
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
    rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rw [← ok.injEq.mp h]
    exact arpUnchanged_of_triple ht

private theorem finish_apply6_arp_unchanged {s s' : ArrayLink} {now : U64}
    {at_ : Usize} {place : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at_ place = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨_, _, _, _, _, _⟩, -, h⟩ := bind_ok_elim h; dsimp only at h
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

/-! ## Public ND mutators (`discovery.Link.*`) -/

theorem apply6_arp_unchanged {s s' : ArrayLink} {now : U64} {address : U128}
    {after1 : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : discovery.Link.apply6 Mem s now address after1 actions confirmed = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.apply6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : ArpCacheUnchanged s s1 := by
    split at hs1
    · exact remove_router_arp_unchanged hs1
    · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · exact h1.trans (fail_resolution6_arp_unchanged h)
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    cases after1 with
    | none =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
        have h2 := h1.trans (note_ns_evicted_arp_unchanged hs2)
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        rw [ok.injEq] at h; rw [← h]; exact h2
      · rw [ok.injEq] at h; rw [← h]; exact h1
    | some en =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq] at h; rw [← h]; exact h1
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
          have h2 : ArpCacheUnchanged s1 s2 := by
            split at hs2
            · exact note_ns_evicted_arp_unchanged hs2
            · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, _, _, -, h⟩ := bind_triple_ok_elim h
          exact (h1.trans h2).trans (finish_apply6_arp_unchanged h)
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
        have h2 : ArpCacheUnchanged s1 s2 := by
          split at hs2
          · exact note_ns_evicted_arp_unchanged hs2
          · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, _, -, h⟩ := bind_triple_ok_elim h
        exact (h1.trans h2).trans (finish_apply6_arp_unchanged h)

theorem apply6_preserves_coherent {s s' : ArrayLink} {now : U64} {address : U128}
    {after1 : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (coh : LinkCoherent s)
    (h : discovery.Link.apply6 Mem s now address after1 actions confirmed = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (apply6_arp_unchanged h)

private theorem neighbour_timer_arp_unchanged {s s' : ArrayLink} {now : U64} {n : nd.Neighbour6}
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.neighbour_timer at h
  split at h
  · exact apply6_arp_unchanged h
  · cases hr : n.entry.reach <;> rw [hr] at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_arp_unchanged h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_arp_unchanged h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_arp_unchanged h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_arp_unchanged h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem confirm6_arp_unchanged {s s' : ArrayLink} {now : U64}
    {confirm : fictionet_interface_packets.Confirm}
    (h : discovery.Link.confirm6 Mem s now confirm = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.confirm6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  exact apply6_arp_unchanged h

theorem confirm6_preserves_coherent {s s' : ArrayLink} {now : U64}
    {confirm : fictionet_interface_packets.Confirm}
    (coh : LinkCoherent s) (h : discovery.Link.confirm6 Mem s now confirm = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (confirm6_arp_unchanged h)

theorem sending6_arp_unchanged {s s' : ArrayLink} {now : U64} {address destination : U128}
    (h : discovery.Link.sending6 Mem s now address destination = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : ArpCacheUnchanged s s1 := by
    split at hs1
    · obtain ⟨_, -, hs1⟩ := bind_ok_elim hs1
      rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
    · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact h1
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    have h2 : ArpCacheUnchanged s1 s2 := by
      split at hs2
      · exact neighbour_timer_arp_unchanged hs2
      · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      exact (h1.trans h2).trans (apply6_arp_unchanged h)
    · rw [ok.injEq] at h; rw [← h]; exact h1.trans h2

theorem sending6_preserves_coherent {s s' : ArrayLink} {now : U64} {address destination : U128}
    (coh : LinkCoherent s) (h : discovery.Link.sending6 Mem s now address destination = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (sending6_arp_unchanged h)

private theorem dad_timer_arp_unchanged {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_timer Mem s now at_ = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.dad_timer at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, s1, howe, h⟩ := bind_pair_ok_elim h
    rw [ok.injEq] at h; rw [← h]
    exact arp_of_eq (owe_up_arp_unchanged howe)
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem timers_arp_unchanged {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.timers Mem s now = ok s') : ArpCacheUnchanged s s' := by
  have hloop0 : ∀ (st : ArrayLink) (at_ : Usize) (res : LinkTuple38),
      discovery.Link.timers_loop0 Mem st now at_ = ok res → tuple43Arp res = arpTriple st := by
    delta discovery.Link.timers_loop0
    unfold discovery.Link.timers_loop0.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple38) =>
        ∀ st at_ res, f st at_ = ok res → tuple43Arp res = arpTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple38 => tuple43Arp res = arpTriple st))
      ?_
    intro f ih st at_ res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : ArpCacheUnchanged st st1 := by
        split at hst1
        · exact dad_timer_arp_unchanged hst1
        · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨at1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 at1 res hres).trans (triple_of_arpUnchanged h1)
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  have hloop1 : ∀ (st : ArrayLink) (place : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.timers_loop1 Mem st now place = ok res → tuple22Arp res = arpTriple st := by
    delta discovery.Link.timers_loop1
    unfold discovery.Link.timers_loop1.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st place res, f st place = ok res → tuple22Arp res = arpTriple st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple22Arp res = arpTriple st))
      ?_
    intro f ih st place res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : ArpCacheUnchanged st st1 := by
        split at hst1
        · obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
          obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
          split at hst1
          · obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
          · obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            split at hst1
            · exact neighbour_timer_arp_unchanged hst1
            · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
        · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨place1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 place1 res hres).trans (triple_of_arpUnchanged h1)
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.timers at h
  obtain ⟨r0, hr0, h⟩ := bind_ok_elim h
  have ht0 := hloop0 s 0#usize r0 hr0
  rcases r0 with ⟨_, _, _, _, _, _, _, _, nb0, used0, hint0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨r1, hr1, h⟩ := bind_ok_elim h
  have ht1 := hloop1 _ 0#usize r1 hr1
  rcases r1 with ⟨_, _, _, _, _, _, _, _, nb1, used1, hint1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact arpUnchanged_of_triple (ht1.trans ht0)

theorem timers_preserves_coherent {s s' : ArrayLink} {now : U64}
    (coh : LinkCoherent s) (h : discovery.Link.timers Mem s now = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (timers_arp_unchanged h)

private theorem resolve6_now_arp_unchanged {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6_now Mem s now address = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
          have h1 := note_ns_evicted_arp_unchanged hs1
          obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]; exact h1
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · rw [ok.injEq] at h; rw [← h]; exact h1
            · obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
              exact h1.trans (arp_of_eq (apply6_arp_unchanged h))
        · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
            · obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
              exact apply6_arp_unchanged h
        · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem resolve6_arp_unchanged {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6 Mem s now address = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : ArpCacheUnchanged s s1 := by
      split at hs1
      · exact timers_arp_unchanged hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
    exact h1.trans (resolve6_now_arp_unchanged h)

theorem resolve6_preserves_coherent {s s' : ArrayLink} {now : U64} {address : U128}
    (coh : LinkCoherent s) (h : discovery.Link.resolve6 Mem s now address = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (resolve6_arp_unchanged h)

private theorem expire_anycast_owed_arp_unchanged {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem s now = ok s') : ArpCacheUnchanged s s' := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.expire_anycast_owed_loop Mem st now size k = ok res →
      tuple22Arp res = arpTriple st := by
    intro size
    delta discovery.Link.expire_anycast_owed_loop
    unfold discovery.Link.expire_anycast_owed_loop.mutual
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
  unfold discovery.Link.expire_anycast_owed at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop (Slice.len sl) s 0#usize res hlp
  rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [← ok.injEq.mp h]
  exact arpUnchanged_of_triple ht

theorem prune_owed_arp_unchanged {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.prune_owed Mem s now = ok s') : ArpCacheUnchanged s s' := by
  have hloop0 : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.prune_owed_loop0 Mem st now size k = ok res →
      tuple22Arp res = arpTriple st := by
    intro size
    delta discovery.Link.prune_owed_loop0
    unfold discovery.Link.prune_owed_loop0.mutual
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
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : ArpCacheUnchanged st st1 := by
        split at hst1
        · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
          split at hst1
          · exact resolve6_now_arp_unchanged hst1
          · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 k1 res hres).trans (triple_of_arpUnchanged h1)
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.prune_owed at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : ArpCacheUnchanged s s1 := by
    split at hs1
    · exact timers_arp_unchanged hs1
    · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 := h1.trans (expire_anycast_owed_arp_unchanged hs2)
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have ht := hloop0 (Slice.len sl) s2 0#usize res hlp
  rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact h2.trans (arpUnchanged_of_triple ht)

theorem prune_owed_preserves_coherent {s s' : ArrayLink} {now : U64}
    (coh : LinkCoherent s) (h : discovery.Link.prune_owed Mem s now = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (prune_owed_arp_unchanged h)

private theorem withdraw_own_arp_unchanged {s s' : ArrayLink} {address : U128}
    (h : discovery.Link.withdraw_own Mem s address = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.withdraw_own at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

private theorem withdraw_arp_unchanged {s s' : ArrayLink} {address : U128}
    (h : discovery.Link.withdraw Mem s address = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.withdraw at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  exact (drop_owed_na_arp_unchanged hs1).trans (withdraw_own_arp_unchanged h)

private theorem new_own_arp_unchanged {s s' : ArrayLink} {now : U64} {address : U128}
    {anycast : Bool} {own : nd.Own}
    (h : discovery.Link.new_own Mem s now address anycast = ok (own, s')) :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.new_own at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact arp_of_eq (schedule_arp_unchanged hs1)
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

private theorem install_arp_unchanged {s s' : ArrayLink} {now : U64} {address : U128}
    {anycast : Bool}
    (h : discovery.Link.install Mem s now address anycast = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.install at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : ArpCacheUnchanged s s1 := by
      split at hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
      · exact drop_owed_na_arp_unchanged hs1
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    have h2 := h1.trans (withdraw_own_arp_unchanged hs2)
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact h2
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
      have h3 : ArpCacheUnchanged s2 s3 := by
        split at hs3
        · obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, _, -, hs3⟩ := bind_pair_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          exact arp_of_eq (schedule_arp_unchanged hs3)
        · rw [ok.injEq] at hs3; rw [← hs3]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
      have h4 := (h2.trans h3).trans (new_own_arp_unchanged hs4)
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, s5, hs5, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq] at h; rw [← h]
        exact h4.trans (arp_of_eq (owe_up_arp_unchanged hs5))
      · rw [ok.injEq] at h; rw [← h]; exact h4

theorem request_arp_unchanged {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.AddressRequest}
    (h : discovery.Link.request Mem s now req = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.request at h
  cases req with
  | Install addr anycast pref valid =>
    dsimp only at h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · exact install_arp_unchanged h
  | Withdraw addr =>
    dsimp only at h
    exact withdraw_arp_unchanged h

theorem request_preserves_coherent {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.AddressRequest}
    (coh : LinkCoherent s) (h : discovery.Link.request Mem s now req = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (request_arp_unchanged h)

private theorem emit_rs_arp_unchanged {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (h : discovery.Link.emit_rs Mem s now out = ok (s', out')) : ArpCacheUnchanged s s' := by
  unfold discovery.Link.emit_rs at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact ⟨rfl, rfl, rfl⟩

private theorem emit_ns_arp_unchanged {s s' : ArrayLink} {now : U64} {place : Usize}
    {out out' : Slice U8}
    (h : discovery.Link.emit_ns Mem s now place out = ok (s', out')) : ArpCacheUnchanged s s' := by
  unfold discovery.Link.emit_ns at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, _, -, h⟩ := bind_triple_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact ⟨rfl, rfl, rfl⟩

private theorem emit_dad_arp_unchanged {s s' : ArrayLink} {now : U64} {at_ : Usize}
    {out out' : Slice U8}
    (h : discovery.Link.emit_dad Mem s now at_ out = ok (s', out')) : ArpCacheUnchanged s s' := by
  unfold discovery.Link.emit_dad at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact ⟨rfl, rfl, rfl⟩

theorem write_nd_ready_arp_unchanged {s s' : ArrayLink} {now : U64} {out out' : Slice U8} {b : Bool}
    (h : discovery.Link.write_nd_ready Mem s now out = ok (b, s', out')) :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.write_nd_ready at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
    exact emit_dad_arp_unchanged hs1
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
      exact emit_ns_arp_unchanged hs1
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
        exact emit_rs_arp_unchanged hs1
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact ⟨rfl, rfl, rfl⟩

theorem write_nd_ready_preserves_coherent {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    {b : Bool} (coh : LinkCoherent s)
    (h : discovery.Link.write_nd_ready Mem s now out = ok (b, s', out')) :
    LinkCoherent s' :=
  coh.of_unchanged (write_nd_ready_arp_unchanged h)

private theorem router_lifetime_arp_unchanged {s s' : ArrayLink} {now : U64} {router : U128}
    {seconds : U16}
    (h : discovery.Link.router_lifetime Mem s now router seconds = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.router_lifetime at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        exact arp_of_eq (schedule_arp_unchanged h)
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact arp_of_eq (schedule_arp_unchanged h)

private theorem refresh_deadlines_arp_unchanged {s s' : ArrayLink}
    (h : discovery.Link.refresh_deadlines Mem s = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.refresh_deadlines at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

private theorem router_advertised_arp_unchanged {s s' : ArrayLink} {now : U64}
    {env : ndwire.Envelope} {rd : ndwire.Read}
    (h : discovery.Link.router_advertised Mem s now env rd = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.router_advertised at h
  cases hh : rd.header <;> rw [hh] at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 := apply6_arp_unchanged hs1
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, -, h⟩ := bind_ok_elim h
    dsimp only at h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    have h2 : ArpCacheUnchanged s1 s2 := by
      split at hs2
      · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
        obtain ⟨_, s3, hs3, hs2⟩ := bind_pair_ok_elim hs2
        rw [ok.injEq] at hs2; rw [← hs2]
        exact arp_of_eq (owe_up_arp_unchanged hs3)
      · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
    have h3 := (h1.trans h2).trans (router_lifetime_arp_unchanged hs3)
    obtain ⟨s4, hs4, h⟩ := bind_ok_elim h
    have h4 : ArpCacheUnchanged s3 s4 := by
      split at hs4 <;> (rw [ok.injEq] at hs4; rw [← hs4]; exact ⟨rfl, rfl, rfl⟩)
    split at h
    · obtain ⟨s5, hs5, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq] at h; rw [← h]
      exact (h3.trans h4).trans (arp_eq_of (refresh_deadlines_arp_unchanged hs5))
    · rw [ok.injEq] at h; rw [← h]; exact h3.trans h4
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

private theorem found_duplicate_arp_unchanged {s s' : ArrayLink} {at_ : Usize}
    (h : discovery.Link.found_duplicate Mem s at_ = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact arp_of_eq (owe_up_arp_unchanged hs1)

private theorem advertised_arp_unchanged {s s' : ArrayLink} {now : U64} {target : U128}
    {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (h : discovery.Link.advertised Mem s now target flags tlla = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.advertised at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · exact found_duplicate_arp_unchanged h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        exact apply6_arp_unchanged h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    exact apply6_arp_unchanged h

private theorem redirected_arp_unchanged {s s' : ArrayLink} {now : U64} {target destination : U128}
    {tlla : Option (Std.Array U8 6#usize)}
    (h : discovery.Link.redirected Mem s now target destination tlla = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.redirected at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact arp_eq_of (apply6_arp_unchanged hs1)

private theorem drop_oldest_unresolved_arp_unchanged {s s' : ArrayLink} {destination : U128}
    (h : discovery.Link.drop_oldest_unresolved Mem s destination = ok s') :
    ArpCacheUnchanged s s' := by
  have hloop : ∀ (m : Medium) (i : Usize) (a : Std.Array U8 6#usize) (t : Std.Array U32 4#usize)
      (i1 : Usize) (a1 : Std.Array U32 4#usize) (bc bl : Usize) (t1 : Std.Array Neighbour 8#usize)
      (i2 : Usize) (nh : NeighbourHint) (i3 i4 : U64) (n : ArrayNd) (t2 : Std.Array Owed 8#usize)
      (i5 i6 : Usize) (t3 : Std.Array OwedUp 32#usize) (i7 i8 i9 : Usize) (i10 i11 i12 : U64)
      (size k : Usize) (res : ArrayLink),
      discovery.Link.drop_oldest_unresolved_loop Mem m i a t i1 a1 bc bl t1 i2 nh i3 i4 n t2 i5 i6
        t3 i7 i8 i9 i10 i11 i12 destination size k = ok res →
      arpTriple res = (t1, i2, nh) := by
    intro m i a t i1 a1 bc bl t1 i2 nh i3 i4 n t2 i5 i6 t3 i7 i8 i9 i10 i11 i12 size
    delta discovery.Link.drop_oldest_unresolved_loop
    refine Lean.Order.fix_induct _
      (motive := fun (f : Usize → Result ArrayLink) =>
        ∀ k res, f k = ok res → arpTriple res = (t1, i2, nh))
      (Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : ArrayLink => arpTriple res = (t1, i2, nh)))
      ?_
    intro f ih k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        rw [ok.injEq] at hres; rw [← hres]
        exact triple_of_arpUnchanged (pop_owed_arp_unchanged hpop)
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_oldest_unresolved at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  exact arpUnchanged_of_triple (hloop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Slice.len sl) 0#usize s' h)

private theorem replace_pending_reply_arp_unchanged {s s' : ArrayLink} {source : U128}
    {learned : Option nd.Entry} {b : Bool}
    (h : discovery.Link.replace_pending_reply Mem s source learned = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.replace_pending_reply at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · cases learned with
    | none =>
      obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
      exact drop_oldest_unresolved_arp_unchanged hs1
    | some entry =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact drop_oldest_unresolved_arp_unchanged hs1
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
          · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact drop_oldest_unresolved_arp_unchanged hs1

private theorem reclaim_unready_owed_arp_unchanged {s s' : ArrayLink} {now : U64} {b : Bool}
    (h : discovery.Link.reclaim_unready_owed Mem s now = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.reclaim_unready_owed at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  dsimp only at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, s1, hpop, h⟩ := bind_pair_ok_elim h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact pop_owed_arp_unchanged hpop
      · obtain ⟨_, s1, hpop, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact pop_owed_arp_unchanged hpop

private theorem admit_solicited_arp_unchanged {s s' : ArrayLink} {now : U64} {source : U128}
    {slla : Option (Std.Array U8 6#usize)} {o : Option (Bool × Option nd.Entry)}
    (h : discovery.Link.admit_solicited Mem s now source slla = ok (o, s')) :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.admit_solicited at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  dsimp only at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : ArpCacheUnchanged s s1 := by
    split at hs1
    · exact prune_owed_arp_unchanged hs1
    · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, s2, hs2, h⟩ := bind_pair_ok_elim h
    have h2 := h1.trans (replace_pending_reply_arp_unchanged hs2)
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h2
    · obtain ⟨_, s3, hs3, h⟩ := bind_pair_ok_elim h
      have h3 := h2.trans (reclaim_unready_owed_arp_unchanged hs3)
      split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h3)
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1

private theorem solicited_arp_unchanged {s s' : ArrayLink} {now : U64} {env : ndwire.Envelope}
    {target : U128} {slla : Option (Std.Array U8 6#usize)}
    (h : discovery.Link.solicited Mem s now env target slla = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.solicited at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · exact arp_of_eq (found_duplicate_arp_unchanged h)
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨o, s1, hs1, h⟩ := bind_pair_ok_elim h
        have h1 := admit_solicited_arp_unchanged hs1
        cases o with
        | none => rw [ok.injEq] at h; rw [← h]; exact h1
        | some p =>
          obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
          have h2 := h1.trans (apply6_arp_unchanged hs2)
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨s3, _, _, hs3, h⟩ := bind_triple_ok_elim h
          have h3 : ArpCacheUnchanged s2 s3 := by
            split at hs3
            · obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
              rw [ok.injEq, Prod.mk.injEq] at hs3; rw [← hs3.1]; exact ⟨rfl, rfl, rfl⟩
            · obtain ⟨o1, -, hs3⟩ := bind_ok_elim hs3
              cases o1 with
              | none =>
                obtain ⟨s4, hs4, hs3⟩ := bind_ok_elim hs3
                have h4 : ArpCacheUnchanged s2 s4 := by
                  split at hs4
                  · rw [ok.injEq] at hs4; rw [← hs4]; exact ⟨rfl, rfl, rfl⟩
                  · exact drop_oldest_unresolved_arp_unchanged hs4
                obtain ⟨s5, hs5, hs3⟩ := bind_ok_elim hs3
                rw [ok.injEq, Prod.mk.injEq] at hs3; rw [← hs3.1]
                exact h4.trans (resolve6_arp_unchanged hs5)
              | some _ =>
                rw [ok.injEq, Prod.mk.injEq] at hs3; rw [← hs3.1]; exact ⟨rfl, rfl, rfl⟩
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
            rw [ok.injEq] at h; rw [← h]
            exact (h2.trans h3).trans (owe_nd_arp_unchanged hs4)
          · obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
            rw [ok.injEq] at h; rw [← h]
            exact (h2.trans h3).trans (owe_nd_arp_unchanged hs4)
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem discovery_arp_unchanged {s s' : ArrayLink} {now : U64} {from_ : Std.Array U8 6#usize}
    {p : Slice U8} {b : Bool}
    (h : discovery.Link.discovery Mem s now from_ p = ok (b, s')) : ArpCacheUnchanged s s' := by
  unfold discovery.Link.discovery at h
  obtain ⟨o, -, h⟩ := bind_ok_elim h
  cases o with
  | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  | some env =>
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : ArpCacheUnchanged s s1 := by
      split at hs1
      · exact timers_arp_unchanged hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨o1, -, h⟩ := bind_ok_elim h
      cases o1 with
      | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1
      | some rd =>
        obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
        have h2 : ArpCacheUnchanged s1 s2 := by
          split at hs2
          · exact expire_anycast_owed_arp_unchanged hs2
          · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
        cases hh : rd.header <;> rw [hh] at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1.trans h2
        · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact (h1.trans h2).trans (router_advertised_arp_unchanged hs3)
        · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact (h1.trans h2).trans (solicited_arp_unchanged hs3)
        · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact (h1.trans h2).trans (advertised_arp_unchanged hs3)
        · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact (h1.trans h2).trans (redirected_arp_unchanged hs3)

theorem discovery_preserves_coherent {s s' : ArrayLink} {now : U64} {from_ : Std.Array U8 6#usize}
    {p : Slice U8} {b : Bool} (coh : LinkCoherent s)
    (h : discovery.Link.discovery Mem s now from_ p = ok (b, s')) : LinkCoherent s' :=
  coh.of_unchanged (discovery_arp_unchanged h)

/-! ## Composite `Link`, `Layer`, and `Takes` public entry points -/

private theorem wrapping6_arp_unchanged {s s' : ArrayLink} {now : U64} {hop : U128}
    {out : Slice U8} (h : Link.wrapping6 Mem s now hop out = ok s') : ArpCacheUnchanged s s' := by
  unfold Link.wrapping6 at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  exact (advance_arp_unchanged hs1).trans (sending6_arp_unchanged h)

theorem wrap_resolved_arp_unchanged {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {to_ : Std.Array U8 6#usize}
    {out out' : Slice U8}
    (h : Link.wrap_resolved Mem s now req to_ out = ok (s', out')) : ArpCacheUnchanged s s' := by
  unfold Link.wrap_resolved at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
    have h1 : ArpCacheUnchanged s s1 := by
      cases hh : req.next_hop <;> rw [hh] at hs1
      · rw [ok.injEq, Prod.mk.injEq] at hs1; rw [← hs1.1]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, hs1⟩ := bind_ok_elim hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_ok_elim hs1
        rw [ok.injEq, Prod.mk.injEq] at hs1; rw [← hs1.1]
        exact arp_of_eq (wrapping6_arp_unchanged hs2)
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact h1

theorem wrap_resolved_preserves_coherent {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {to_ : Std.Array U8 6#usize}
    {out out' : Slice U8} (coh : LinkCoherent s)
    (h : Link.wrap_resolved Mem s now req to_ out = ok (s', out')) : LinkCoherent s' :=
  coh.of_unchanged (wrap_resolved_arp_unchanged h)

theorem wrap_preserves_coherent {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8} (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now req out =
      ok (s', out')) : LinkCoherent s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact coh.of_unchanged ⟨rfl, rfl, rfl⟩
  · obtain ⟨o, s1, hs1, h⟩ := bind_pair_ok_elim h
    have coh1 : LinkCoherent s1 :=
      coh_of_upd coh (fun c => destination_for_send_preserves_coherent c hs1)
    cases o with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact coh1
    | some _ => exact wrap_resolved_preserves_coherent coh1 h

theorem call_preserves_coherent {s s' : ArrayLink} {now : U64}
    {c : fictionet_interface_packets.LinkCall} {ans : fictionet_interface_packets.LinkAnswer}
    (coh : LinkCoherent s) (h : Link.call Mem s now c = ok (ans, s')) : LinkCoherent s' := by
  unfold Link.call at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := advance_preserves_coherent coh hs1
  cases c with
  | Address4 _ =>
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact address4_preserves_coherent coh1 hs2
  | Address _ =>
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact request_preserves_coherent coh1 hs2
  | Confirm _ =>
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact confirm6_preserves_coherent coh1 hs2
  | Report _ =>
    obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1)
  | Parameters =>
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1

theorem want_preserves_coherent {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now req = ok s') :
    LinkCoherent s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact coh.of_unchanged ⟨rfl, rfl, rfl⟩
  · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have coh1 := coh_of_upd coh (fun c => advance_preserves_coherent c hs1)
    cases hh : req.next_hop <;> rw [hh] at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact resolve4_preserves_coherent coh1 h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact resolve6_preserves_coherent coh1 h

theorem prepare_preserves_coherent {s s' : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
      ok (o, s')) : LinkCoherent s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := advance_preserves_coherent coh hs1
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have coh2 : LinkCoherent s2 := by
    split at hs2
    · exact timers_preserves_coherent coh1 hs2
    · rw [ok.injEq] at hs2; rw [← hs2]; exact coh1
  obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
  have coh3 : LinkCoherent s3 := by
    split at hs3
    · exact prune_owed_preserves_coherent coh2 hs3
    · rw [ok.injEq] at hs3; rw [← hs3]; exact coh2
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh3
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact coh3.of_unchanged ⟨rfl, rfl, rfl⟩
        · exact coh_of_upd coh3 (fun c => request_header_preserves_coherent c h)
    · split at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh3
      · exact request_header_preserves_coherent coh3 h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh3

theorem emit_preserves_coherent {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out =
      ok (s', out')) : LinkCoherent s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := advance_preserves_coherent coh hs1
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨b, s2, _, hs2, h⟩ := bind_triple_ok_elim h
    have coh2 := write_nd_ready_preserves_coherent coh1 hs2
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact coh2
    · exact write_request_preserves_coherent coh2 h
  · obtain ⟨owed, s2, hs2, h⟩ := bind_pair_ok_elim h
    have coh2 := pop_owed_preserves_coherent coh1 hs2
    cases owed with
    | Arp _ =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact coh2
    | Nd _ =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact coh2

private theorem drop_unsent_preserves_coherent {s s' : ArrayLink} {now : U64} {ready : Usize}
    (coh : LinkCoherent s) (h : Link.drop_unsent Mem s now ready = ok s') : LinkCoherent s' := by
  unfold Link.drop_unsent at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      dsimp only at h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq] at h; rw [← h]
        exact emit_preserves_coherent coh hs1
      · rw [ok.injEq] at h; rw [← h]; exact coh
    · obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
      have coh1 := request_header_preserves_coherent coh hs1
      dsimp only at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨s2, _, hs2, h⟩ := bind_pair_ok_elim h
          rw [ok.injEq] at h; rw [← h]
          exact emit_preserves_coherent coh1 hs2
        · rw [ok.injEq] at h; rw [← h]; exact coh1
      · rw [ok.injEq] at h; rw [← h]; exact coh1
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    dsimp only at h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
      rw [ok.injEq] at h; rw [← h]
      exact emit_preserves_coherent coh hs1
    · rw [ok.injEq] at h; rw [← h]; exact coh

theorem unsent_preserves_coherent {s s' : ArrayLink} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s now why =
      ok s') : LinkCoherent s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := advance_preserves_coherent coh hs1
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · exact coh1.of_unchanged (dad_refused_arp_unchanged h)
    · exact drop_unsent_preserves_coherent coh1 h
  · exact drop_unsent_preserves_coherent coh1 h

private theorem pull_owed_preserves_coherent {s s' : ArrayLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (coh : LinkCoherent s) (h : Link.pull_owed Mem s now = ok (p, s')) : LinkCoherent s' := by
  unfold Link.pull_owed at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := advance_preserves_coherent coh hs1
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have coh2 : LinkCoherent s2 := by
    split at hs2
    · exact timers_preserves_coherent coh1 hs2
    · rw [ok.injEq] at hs2; rw [← hs2]; exact coh1
  obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
  have coh3 : LinkCoherent s3 := by
    split at hs3
    · exact fail_due_arp_preserves_coherent coh2 hs3
    · rw [ok.injEq] at hs3; rw [← hs3]; exact coh2
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh3
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨item, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    cases item with
    | Address _ | Parameters _ =>
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh3.of_unchanged ⟨rfl, rfl, rfl⟩
    | Unreachable _ | Unreachable4 _ =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh3.of_unchanged ⟨rfl, rfl, rfl⟩

theorem pull_preserves_coherent {s s' : ArrayLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Mem s now = ok (p, s')) : LinkCoherent s' := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
  · exact pull_owed_preserves_coherent coh h

private theorem arp_frame_preserves_coherent {s s' : ArrayLink} {p : Slice U8}
    (coh : LinkCoherent s) (h : Link.arp_frame Mem s p = ok s') : LinkCoherent s' := by
  unfold Link.arp_frame at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 : LinkCoherent s1 := by
    split at hs1
    · obtain ⟨s2, hs2, hs1⟩ := bind_ok_elim hs1
      have coh2 : LinkCoherent s2 := by
        split at hs2
        · exact timers_preserves_coherent coh hs2
        · rw [ok.injEq] at hs2; rw [← hs2]; exact coh
      split at hs1
      · exact prune_owed_preserves_coherent coh2 hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact coh2
    · rw [ok.injEq] at hs1; rw [← hs1]; exact coh
  obtain ⟨_, s2, hs2, h⟩ := bind_pair_ok_elim h
  have coh2 := coh1.of_unchanged (reclaim_unready_owed_arp_unchanged hs2)
  split at h
  · exact arp_preserves_coherent coh2 h
  · rw [ok.injEq] at h; rw [← h]; exact coh2

private theorem client_preserves_coherent {s s' : ArrayLink} {from_ : Std.Array U8 6#usize}
    {kind : U16} {cast : fictionet_interface_packets.LinkCast} {data : Slice U8}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (coh : LinkCoherent s) (h : Link.client Mem s from_ kind cast data = ok (a, s')) :
    LinkCoherent s' := by
  unfold Link.client at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
  · obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o with
    | none =>
      dsimp only at h
      split at h
      · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact arp_frame_preserves_coherent coh hs1
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
    | some _ =>
      dsimp only at h
      split at h
      · obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
        have coh1 := discovery_preserves_coherent coh hs1
        split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1)
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh

theorem arrive_preserves_coherent {s s' : ArrayLink} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Mem s now below = ok (a, s')) : LinkCoherent s' := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  split at h
  · split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh.of_unchanged ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh.of_unchanged ⟨rfl, rfl, rfl⟩
  · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have coh1 := coh_of_upd coh (fun c => advance_preserves_coherent c hs1)
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1
    · obtain ⟨r, -, h⟩ := bind_ok_elim h
      cases r with
      | Err _ => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1
      | Ok frame =>
        dsimp only at h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1
          · cases hp : frame.payload <;> rw [hp] at h
            · obtain ⟨_, -, h⟩ := bind_ok_elim h
              exact client_preserves_coherent coh1 h
            · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1

end LinkLayerArp
