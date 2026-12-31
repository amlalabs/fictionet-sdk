import RouterProofs.Contained.Link.PlacesEthArriveBase
import LinkLayer.Effect.Arp
import LinkLayer.Effect.Merge
import LinkLayer.Effect.ForgetFailure
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Lemmas.Arp.Emit
import RouterProofs.Contained.Link.PlacesEthConflictNd

/-! # Ethernet ARP arrival containment on `Places`

Proves `PlacesLinkStateRel` preservation across `Link::forget_failure`,
`Link::learn`, `Link::arp`, and `Link::arp_frame` on router `Places` links. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `Link::forget_failure` preservation -/

private theorem unfailed_kept (a : U32) (n : Neighbour) : (LinkEffect.unfailed a n).kept = n.kept := by
  unfold LinkEffect.unfailed; split <;> rfl
private theorem unfailed_address (a : U32) (n : Neighbour) : (LinkEffect.unfailed a n).address = n.address := by
  unfold LinkEffect.unfailed; split <;> rfl
private theorem unfailed_link (a : U32) (n : Neighbour) : (LinkEffect.unfailed a n).link = n.link := by
  unfold LinkEffect.unfailed; split <;> rfl
private theorem unfailed_until (a : U32) (n : Neighbour) : (LinkEffect.unfailed a n).«until» = n.«until» := by
  unfold LinkEffect.unfailed; split <;> rfl
private theorem unfailed_asked (a : U32) (n : Neighbour) : (LinkEffect.unfailed a n).asked = n.asked := by
  unfold LinkEffect.unfailed; split <;> rfl
private theorem unfailed_sent (a : U32) (n : Neighbour) : (LinkEffect.unfailed a n).sent = n.sent := by
  unfold LinkEffect.unfailed; split <;> rfl
private theorem unfailed_want (a : U32) (n : Neighbour) : (LinkEffect.unfailed a n).want = n.want := by
  unfold LinkEffect.unfailed; split <;> rfl

private theorem places_forget_failure_eth_preserves {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {s s' : PLink} {address : U32}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : Link.forget_failure Effect.Places.placesMem s address = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now ∧
    (∀ j < 8, ∀ n n', s.neighbours.val[j]? = some n → s'.neighbours.val[j]? = some n' →
      n' = LinkEffect.unfailed address n) := by
  have hloop : ∀ (k : Nat) (sl sl' : Slice Neighbour) (at_ : Usize),
      sl.length - at_.val = k → at_.val ≤ sl.length →
      Link.forget_failure_loop address sl at_ = ok sl' →
      sl'.length = sl.length ∧ (∀ j < at_.val, sl'.val[j]? = sl.val[j]?) ∧
      (∀ j, at_.val ≤ j → j < sl.length → ∀ n, sl.val[j]? = some n →
        sl'.val[j]? = some (LinkEffect.unfailed address n)) := by
    intro k; induction k with
    | zero =>
      intro sl sl' at_ _ _ hr
      rw [Link.forget_failure_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; exact ⟨rfl, fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
    | succ k ih =>
      intro sl sl' at_ _ _ hr
      have hlt : at_ < Slice.len sl := by scalar_tac
      rw [Link.forget_failure_loop.eq_1, ite_eq_left hlt] at hr
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨n0, hn0, hn0v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at_ (by omega))
      obtain rfl := Library.ok_inj (hn.symm.trans hn0)
      have hnget : sl.val[at_.val]? = some n := by
        rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some hn0v.symm
      by_cases heq : n.failed.address = address
      · rw [ite_eq_left heq] at hr
        obtain ⟨⟨n1, put⟩, himut, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
        obtain ⟨⟨n1', put'⟩, him', hn1'v, hput'v⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec sl at_ (by omega))
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
        have hn1eq : n1 = n := by rw [hn1'v, ← hn0v]
        subst hn1eq
        have hputval : (put { n1 with failed := NO_NEIGHBOUR.failed }).val =
            sl.val.set at_.val { n1 with failed := NO_NEIGHBOUR.failed } := by rw [hput'v]; simp [Slice.set, Slice.setAtNat]
        have hplen : (put { n1 with failed := NO_NEIGHBOUR.failed }).length = sl.length := by simp [Slice.length, hputval]
        obtain ⟨hl, hpre, hpost⟩ := ih _ sl' at1 (by omega) (by omega) hr
        refine ⟨hl.trans hplen, fun j hj => by rw [hpre j (by omega), hputval, List.getElem?_set_ne (by omega)],
          fun j hj1 hj2 m hgm => ?_⟩
        by_cases hja : j = at_.val
        · subst hja; rw [hnget] at hgm; obtain rfl := Option.some.inj hgm
          rw [hpre at_.val (by omega), hputval, List.getElem?_set_self (by rw [← Slice.length]; omega)]
          simp [LinkEffect.unfailed, heq]
        · exact hpost j (by omega) (by omega) m (by rw [hputval, List.getElem?_set_ne (Ne.symm hja)]; exact hgm)
      · rw [ite_eq_right heq] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
        obtain ⟨hl, hpre, hpost⟩ := ih sl sl' at1 (by omega) (by omega) hr
        refine ⟨hl, fun j hj => hpre j (by omega), fun j hj1 hj2 m hgm => ?_⟩
        by_cases hja : j = at_.val
        · subst hja; rw [hnget] at hgm; obtain rfl := Option.some.inj hgm
          rw [hpre at_.val (by omega), hnget]; simp [LinkEffect.unfailed, heq]
        · exact hpost j (by omega) hj2 m hgm
  cases (LinkEffect.forget_failure_effect Effect.Places.placesMem s s' address).mp hrun with
  | @ran rows left back due hasMut hfl hnext =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok (rows, back) at hasMut
    rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
    have hlen8 : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
    obtain ⟨hl, _, hpost⟩ := hloop 8 s.neighbours.to_slice left 0#usize (by scalar_tac) (Nat.zero_le _) hfl
    have hbackv : (LinkLayerState.arrayMutBack s.neighbours left).val = left.val :=
      LinkLayerState.arrayMutBack_val s.neighbours left (by change left.val.length = 8; rw [← Slice.length, hl, hlen8])
    have hunf : ∀ j < 8, ∀ n n', s.neighbours.val[j]? = some n →
        (LinkLayerState.arrayMutBack s.neighbours left).val[j]? = some n' →
        n' = LinkEffect.unfailed address n := fun j hj n n' hg1 hg2 => by
      rw [hbackv] at hg2
      have h1 := hpost j (Nat.zero_le _) (by omega) n (by simpa [Array.val_to_slice] using hg1)
      rw [hg2] at h1; exact Option.some.inj h1
    have hmem_unf : ∀ n' ∈ (LinkLayerState.arrayMutBack s.neighbours left).val,
        ∃ n ∈ s.neighbours.val, n' = LinkEffect.unfailed address n := fun n' hn' => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
      have hj8 : j < 8 := by rw [(LinkLayerState.arrayMutBack s.neighbours left).property] at hj; exact hj
      have hj0 : j < s.neighbours.val.length := by rw [s.neighbours.property]; exact hj8
      exact ⟨s.neighbours.val[j]'hj0, List.getElem_mem hj0,
        hunf j hj8 _ _ (List.getElem?_eq_getElem hj0) (List.getElem?_eq_getElem hj)⟩
    have hdue_le : (if due < s.arp_due then due else s.arp_due).val ≤ due.val := by
      split
      · exact Nat.le_refl _
      · scalar_tac
    let sMid : PLink := { s with neighbours := LinkLayerState.arrayMutBack s.neighbours left }
    let sOut : PLink := { s with
      neighbours := LinkLayerState.arrayMutBack s.neighbours left,
      arp_due := if due < s.arp_due then due else s.arp_due }
    have hextra' : Top.ExtraSettleInv sOut :=
      { h.extra with
        arp_sent_le := fun j hj n' hget => by
          have hj0 : j < s.neighbours.val.length := by rw [s.neighbours.property]; exact hj
          rw [hunf j hj _ n' (List.getElem?_eq_getElem hj0) hget, unfailed_sent]
          exact h.extra.arp_sent_le j hj _ (List.getElem?_eq_getElem hj0)
        arp_sent_want := fun j hj n' hget hp hpos => by
          have hj0 : j < s.neighbours.val.length := by rw [s.neighbours.property]; exact hj
          have hne := hunf j hj _ n' (List.getElem?_eq_getElem hj0) hget
          rw [hne] at hp hpos ⊢
          rw [unfailed_want]
          exact h.extra.arp_sent_want j hj _ (List.getElem?_eq_getElem hj0)
            (by simpa [LinkEffect.isPending, unfailed_kept] using hp) (by simpa [unfailed_sent] using hpos)
        arp_due_le_pending := fun haddr j hj n' hget hp hw =>
          Nat.le_trans hdue_le (Nat.le_trans
            (Top.places_next_arp_le_pending (s := sMid) haddr hnext j hj n' hget hp hw) (Nat.le_max_right _ _)) }
    have hcoh := h.coh heth; have ha := h.asked_inv heth; have hl_inv := h.lookup_inv heth
    obtain ⟨hrel', hmed', hnow'⟩ := places_eth_rel_of_nb_upd (s' := sOut) h heth (Top.placesLinkInv_copy h.inv) hextra' rfl
      (fun hnz => by
        obtain ⟨n, hget, hres, hna, hnl, hnu⟩ := hcoh.hint_coherent hnz
        have hlt8 : s.neighbour_hint.at.val < 8 := h.extra.hint_at_lt
        have h1 := hpost s.neighbour_hint.at.val (Nat.zero_le _) (by omega) n (by rw [Array.val_to_slice]; exact hget)
        exact ⟨LinkEffect.unfailed address n, by dsimp only [sOut]; rw [hbackv]; exact h1,
          by rw [unfailed_kept]; exact hres, by rw [unfailed_address]; exact hna,
          by rw [unfailed_link]; exact hnl, by rw [unfailed_until]; exact hnu⟩)
      (fun n' hn' hres hlt => by
        obtain ⟨n, hn, rfl⟩ := hmem_unf n' hn'
        rw [unfailed_address, unfailed_link]
        exact hcoh.neighbours_reaches n hn (by simpa [unfailed_kept] using hres) (by simpa [unfailed_until] using hlt))
      (fun a t hmem h4 => (ha.v4_backed a t hmem h4).elim Or.inl fun ⟨n, hn, hne, hna, ta, hsp, htle⟩ => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        have hj8 : j < 8 := by rw [s.neighbours.property] at hj; exact hj
        have h1 := hpost j (Nat.zero_le _) (by omega) _ (by rw [Array.val_to_slice]; exact List.getElem?_eq_getElem hj)
        exact Or.inr ⟨LinkEffect.unfailed address (s.neighbours.val[j]'hj),
          by dsimp only [sOut]; rw [hbackv]; exact List.mem_of_getElem? h1,
          by rw [unfailed_kept]; exact hne, by rw [unfailed_address]; exact hna,
          ta, by rw [unfailed_asked]; exact hsp, htle⟩)
      (fun n' hn' t ht => by
        obtain ⟨n, hn, rfl⟩ := hmem_unf n' hn'
        exact ha.v4_asked_le_now n hn t (by simpa [unfailed_asked] using ht))
      (fun j hj1 hj2 n' hget => by
        have hj0 : j < s.neighbours.val.length := by rw [s.neighbours.property]; exact hj2
        rw [hunf j hj2 _ n' (List.getElem?_eq_getElem hj0) hget, unfailed_kept]
        exact hl_inv.v4_used_tail j hj1 hj2 _ (List.getElem?_eq_getElem hj0))
      (fun i j hi hj hne n1' n2' hg1 hg2 hne1 hne2 => by
        have hi0 : i < s.neighbours.val.length := by rw [s.neighbours.property]; exact hi
        have hj0 : j < s.neighbours.val.length := by rw [s.neighbours.property]; exact hj
        have h1 := hunf i hi _ n1' (List.getElem?_eq_getElem hi0) hg1
        have h2 := hunf j hj _ n2' (List.getElem?_eq_getElem hj0) hg2
        rw [h1, unfailed_kept] at hne1; rw [h2, unfailed_kept] at hne2
        rw [h1, h2, unfailed_address, unfailed_address]
        exact hl_inv.v4_nb_nodup i j hi hj hne _ _ (List.getElem?_eq_getElem hi0) (List.getElem?_eq_getElem hj0) hne1 hne2)
      (fun n' hn' hemp => by
        obtain ⟨n, hn, rfl⟩ := hmem_unf n' hn'
        rw [unfailed_asked]; exact hl_inv.v4_empty_asked n hn (by simpa [unfailed_kept] using hemp))
      (fun n' hn' => by
        obtain ⟨n, hn, rfl⟩ := hmem_unf n' hn'; dsimp only [LinkEffect.unfailed]; split
        · simp [LinkEffect.no_neighbour_eq]
        · exact hl_inv.v4_failed_le n hn)
      (fun n' hn' hp => by
        obtain ⟨n, hn, rfl⟩ := hmem_unf n' hn'
        rw [unfailed_address]
        exact hl_inv.v4_lookups n hn (by simpa [unfailed_kept] using hp))
    exact ⟨hrel', hmed', hnow', hunf⟩

/-! ## 4. `Link::learn` preservation -/

private theorem places_learn_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {address : U32} {link : Std.Array U8 6#usize}
    {ins : Insert} {ann : Announced} {merged : Bool}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hins : ins = .No ∨ ins = .Peer)
    (hreach : BroadcastFreeReaches p v (core.num.U32.to_be_bytes address).val link.val)
    (hrun : Link.merge Effect.Places.placesMem s address link s.now ins ann = ok (merged, s')) :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  obtain ⟨m0, s0, hrun0, hinv', _, _⟩ :=
    Top.places_merge_ok_inv_now s address link s.now ins ann h.inv h.extra.hint_at_lt
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hrun.symm.trans hrun0)
  have hcoh := h.coh heth; have ha := h.asked_inv heth; have hl_inv := h.lookup_inv heth
  cases (LinkEffect.merge_effect Effect.Places.placesMem s address link s.now ins ann merged s').mp hrun with
  | group _ | refused _ _ _ _ _ | locked _ _ _ _ _ _ _ => exact ⟨h, heth, rfl⟩
  | @merged _ at_ _ rows back _ n put s' _ _ hplace hheld _ _ _ hasMut himut hrem =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok (rows, back) at hasMut
    rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
    obtain ⟨hat_lt, n0, hget0, hres0, _⟩ := places_held_true_spec hheld
    let newRow : Neighbour := { n with link := link, «until» := LinkEffect.mergeUntil s.now s.keep_ms, updated := s.now }
    obtain ⟨_, hget, hback⟩ := places_slice_index_mut_set s.neighbours himut newRow
    rw [hget0] at hget; obtain rfl := Option.some.inj hget
    obtain ⟨_, hpf, _⟩ := places_arrive_place_of_spec h.inv.neighbours_used_le hcoh.hint_coherent hl_inv.v4_used_tail hplace
    obtain ⟨n1, hget1, _, hn1a⟩ := hpf hat_lt
    rw [hget0] at hget1; obtain rfl := Option.some.inj hget1
    let sMid : PLink := { s with neighbours := LinkLayerState.arrayMutBack s.neighbours (put newRow) }
    have hrem_fr : s' = { sMid with neighbour_hint := LinkEffect.hintOf at_ newRow } := by
      cases (LinkEffect.remember_neighbour_effect Effect.Places.placesMem sMid s' at_).mp hrem with
      | ok href hidx =>
        change Array.Insts.CoreConvertAsRefSlice.as_ref sMid.neighbours = ok _ at href
        rw [LinkLayerState.array_as_ref_eq] at href; obtain rfl := Library.ok_inj href
        obtain ⟨_, hgm⟩ := places_slice_get_eq sMid.neighbours hidx
        rw [show sMid.neighbours.val = s.neighbours.val.set at_.val newRow from hback,
          List.getElem?_set_self (by rw [s.neighbours.property]; exact hat_lt)] at hgm
        obtain rfl := Option.some.inj hgm; rfl
    have hnb' : s'.neighbours.val = s.neighbours.val.set at_.val newRow := by rw [hrem_fr]; exact hback
    have hexMid : Top.ExtraSettleInv sMid :=
      { h.extra with
        arp_sent_le := fun j hj r hg => by
          rw [show sMid.neighbours.val = s.neighbours.val.set at_.val newRow from hback] at hg
          by_cases hja : j = at_.val
          · subst hja; rw [List.getElem?_set_self (by rw [s.neighbours.property]; exact hat_lt)] at hg
            obtain rfl := Option.some.inj hg; exact h.extra.arp_sent_le at_.val hj n0 hget0
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact h.extra.arp_sent_le j hj r hg
        arp_sent_want := fun j hj r hg => by
          rw [show sMid.neighbours.val = s.neighbours.val.set at_.val newRow from hback] at hg
          by_cases hja : j = at_.val
          · subst hja; rw [List.getElem?_set_self (by rw [s.neighbours.property]; exact hat_lt)] at hg
            obtain rfl := Option.some.inj hg; exact h.extra.arp_sent_want at_.val hj n0 hget0
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact h.extra.arp_sent_want j hj r hg
        arp_due_le_pending := fun haddr j hj r hg hp hw => by
          rw [show sMid.neighbours.val = s.neighbours.val.set at_.val newRow from hback] at hg
          by_cases hja : j = at_.val
          · subst hja; rw [List.getElem?_set_self (by rw [s.neighbours.property]; exact hat_lt)] at hg
            obtain rfl := Option.some.inj hg; dsimp only [newRow] at hp; rw [hres0] at hp; simp [LinkEffect.isPending] at hp
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact h.extra.arp_due_le_pending haddr j hj r hg hp hw }
    exact places_eth_rel_of_nb_upd h heth hinv' (Top.places_remember_neighbour_extra_inv hexMid hrem)
      (by rw [hrem_fr])
      (fun _ => by
        rw [hrem_fr]
        exact ⟨newRow, by dsimp only [LinkEffect.hintOf]; rw [hback, List.getElem?_set_self (by rw [s.neighbours.property]; exact hat_lt)],
          hres0, rfl, rfl, rfl⟩)
      (fun r hr hres hlt => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact hcoh.neighbours_reaches r hm hres (by rw [hrem_fr] at hlt; exact hlt)
        · dsimp only [newRow]; rw [hn1a]; exact hreach)
      (fun a t hmem h4 => (ha.v4_backed a t hmem h4).elim Or.inl fun ⟨r, hr, hne, hra, ta, hsp, htle⟩ => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        by_cases hja : j = at_.val
        · have hreq : s.neighbours.val[j]'hj = n0 := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hja, hget0])
          rw [hreq] at hra hsp
          exact Or.inr ⟨newRow, by rw [hnb']; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s.neighbours.property]; exact hat_lt)),
            by dsimp only [newRow]; rw [hres0]; simp, hra, ta, hsp, htle⟩
        · exact Or.inr ⟨s.neighbours.val[j]'hj, by rw [hnb']; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hja), List.getElem?_eq_getElem hj]),
            hne, hra, ta, hsp, htle⟩)
      (fun r hr t ht => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact ha.v4_asked_le_now r hm t ht
        · exact ha.v4_asked_le_now n0 (List.mem_of_getElem? hget0) t ht)
      (fun j hj1 hj2 r hg => by
        rw [show s'.neighbours_used = s.neighbours_used by rw [hrem_fr]] at hj1; rw [hnb'] at hg
        by_cases hja : j = at_.val
        · subst hja; have hemp := hl_inv.v4_used_tail at_.val hj1 hj2 n0 hget0; rw [hres0] at hemp; cases hemp
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hl_inv.v4_used_tail j hj1 hj2 r hg)
      (fun i j hi hj hne r1 r2 hg1 hg2 hne1 hne2 => by
        have hof : ∀ k < 8, ∀ r, s'.neighbours.val[k]? = some r → r.kept ≠ .Empty →
            ∃ r0, s.neighbours.val[k]? = some r0 ∧ r0.kept ≠ .Empty ∧ r.address = r0.address := fun k _ r hgk hrne => by
          rw [hnb'] at hgk
          by_cases hka : k = at_.val
          · subst hka; rw [List.getElem?_set_self (by rw [s.neighbours.property]; exact hat_lt)] at hgk
            obtain rfl := Option.some.inj hgk; exact ⟨n0, hget0, by rw [hres0]; simp, rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm hka)] at hgk; exact ⟨r, hgk, hrne, rfl⟩
        obtain ⟨a1, ha1, hne1', heq1⟩ := hof i hi r1 hg1 hne1
        obtain ⟨a2, ha2, hne2', heq2⟩ := hof j hj r2 hg2 hne2
        rw [heq1, heq2]; exact hl_inv.v4_nb_nodup i j hi hj hne a1 a2 ha1 ha2 hne1' hne2')
      (fun r hr hemp => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact hl_inv.v4_empty_asked r hm hemp
        · dsimp only [newRow] at hemp; rw [hres0] at hemp; cases hemp)
      (fun r hr => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact hl_inv.v4_failed_le r hm
        · exact hl_inv.v4_failed_le n0 (List.mem_of_getElem? hget0))
      (fun r hr hp => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact hl_inv.v4_lookups r hm hp
        · dsimp only [newRow] at hp; rw [hres0] at hp; rcases hp with hc | hc <;> cases hc)
  | full _ _ _ _ _ hfg _ _ =>
    obtain ⟨hs1, hs1_eth, hs1_now, _⟩ := places_forget_failure_eth_preserves h heth hfg
    exact ⟨hs1, hs1_eth, hs1_now⟩
  | @added count at_ at1 used1 before rows back n put s₁ s' _ hlen hplace _ _ hfg hkept htaken hroom hnextU hasMut himut hrem =>
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    obtain ⟨hs1, hs1_eth, hs1_now, hunf⟩ := places_forget_failure_eth_preserves h heth hfg
    change Array.Insts.CoreConvertAsMutSlice.as_mut s₁.neighbours = ok (rows, back) at hasMut
    rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
    let newRow := LinkEffect.mergedRow n address link (LinkEffect.mergeUntil s.now s.keep_ms) s.now before.1 before.2
    obtain ⟨hat1_lt', hget1, hback⟩ := places_slice_index_mut_set s₁.neighbours himut newRow
    have hat1_lt : at1.val < 8 := by rw [s₁.neighbours.property] at hat1_lt'; exact hat1_lt'
    have hused1v : used1.val = at1.val + 1 := by rw [Library.add_val hnextU]; rfl
    let sMid : PLink :=
      { s₁ with
        neighbours := LinkLayerState.arrayMutBack s₁.neighbours (put newRow),
        neighbours_used := LinkEffect.grownUsed s₁.neighbours_used used1 }
    have hrem_fr : s' = { sMid with neighbour_hint := LinkEffect.hintOf at1 newRow } := by
      cases (LinkEffect.remember_neighbour_effect Effect.Places.placesMem sMid s' at1).mp hrem with
      | ok href hidx =>
        change Array.Insts.CoreConvertAsRefSlice.as_ref sMid.neighbours = ok _ at href
        rw [LinkLayerState.array_as_ref_eq] at href; obtain rfl := Library.ok_inj href
        obtain ⟨_, hgm⟩ := places_slice_get_eq sMid.neighbours hidx
        rw [show sMid.neighbours.val = s₁.neighbours.val.set at1.val newRow from hback,
          List.getElem?_set_self (by rw [s₁.neighbours.property]; exact hat1_lt)] at hgm
        obtain rfl := Option.some.inj hgm; rfl
    have hnb' : s'.neighbours.val = s₁.neighbours.val.set at1.val newRow := by rw [hrem_fr]; exact hback
    have hs1_coh := hs1.coh hs1_eth; have hs1_a := hs1.asked_inv hs1_eth; have hs1_l := hs1.lookup_inv hs1_eth
    obtain ⟨hple, hpf, hpmiss⟩ := places_arrive_place_of_spec h.inv.neighbours_used_le hcoh.hint_coherent hl_inv.v4_used_tail hplace
    have hslot_info :
        (∀ j < 8, j ≠ at1.val → ∀ r, s₁.neighbours.val[j]? = some r → r.kept ≠ .Empty → r.address ≠ address) ∧
        (n.kept = .Empty ∨ (before.1 = n.asked ∧ n.address = address) ∨
          (before.1 = .Never ∧ n.kept = .Resolved ∧ LinkEffect.spacedNow n.asked s.now = true)) := by
      cases htaken with
      | own hne8 =>
        have hat_lt : at_.val < 8 := by have : at_.val ≠ 8 := fun h8 => hne8 (UScalar.eq_of_val_eq h8); omega
        obtain ⟨n0, hg0, hne0, ha0⟩ := hpf hat_lt
        have hneq_n : n = LinkEffect.unfailed address n0 := hunf at_.val hat_lt n0 n hg0 hget1
        have hbef_eq : before.1 = n.asked := by
          cases hkept with
          | none hout => exact absurd (show at_ < 8#usize from hat_lt) hout
          | own _ href hidx =>
            change Array.Insts.CoreConvertAsRefSlice.as_ref s₁.neighbours = ok _ at href
            rw [LinkLayerState.array_as_ref_eq] at href; obtain rfl := Library.ok_inj href
            obtain ⟨_, hgb⟩ := places_slice_get_eq s₁.neighbours hidx
            rw [hget1] at hgb; obtain rfl := Option.some.inj hgb; rfl
        refine ⟨fun j hj hjne r hgr hrne hreq => hs1_l.v4_nb_nodup j at_.val hj hat_lt hjne r n hgr hget1 hrne
          (by rw [hneq_n, unfailed_kept]; exact hne0) (hreq.trans (by rw [hneq_n, unfailed_address]; exact ha0.symm)),
          Or.inr (Or.inl ⟨hbef_eq, by rw [hneq_n, unfailed_address]; exact ha0⟩)⟩
      | peer hat8 _ hpta =>
        have hbef_nev : before.1 = .Never := by
          cases hkept with
          | none _ => rfl
          | own hin _ _ => rw [hat8] at hin; exact absurd hin (by decide)
        have hno_addr : ∀ j < 8, ∀ r, s₁.neighbours.val[j]? = some r → r.kept ≠ .Empty → r.address ≠ address := by
          intro j hj r hgr hrne
          have hj0 : j < s.neighbours.val.length := by rw [s.neighbours.property]; exact hj
          have hr_eq := hunf j hj _ r (List.getElem?_eq_getElem hj0) hgr
          rw [hr_eq, unfailed_kept] at hrne; rw [hr_eq, unfailed_address]
          exact hpmiss (congrArg UScalar.val hat8) _ (List.getElem_mem hj0) hrne
        have hpfor : Link.place_for Effect.Places.placesMem s₁ s.now .Peer = ok at1 := by
          unfold Link.place_to_add at hpta
          by_cases hz : address = 0#u32
          · rw [ite_eq_left hz, Effect.Interface.places_neighbours_len_eq] at hpta
            exact absurd (Library.ok_inj hpta).symm hroom
          · rw [ite_eq_right hz] at hpta
            obtain ⟨bo, _, hpta⟩ := Library.bind_ok_inv hpta
            cases bo with
            | true => rw [ite_eq_left rfl, Effect.Interface.places_neighbours_len_eq] at hpta; exact absurd (Library.ok_inj hpta).symm hroom
            | false => rw [ite_eq_right Bool.false_ne_true] at hpta; exact hpta
        obtain ⟨n', hgn', hcase⟩ := places_place_for_spec hat1_lt hpfor
        rw [hget1] at hgn'; obtain rfl := Option.some.inj hgn'
        exact ⟨fun j hj _ => hno_addr j hj, hcase.elim Or.inl fun ⟨hres, hsp⟩ => Or.inr (Or.inr ⟨hbef_nev, hres, hsp⟩)⟩
      | taught _ hyes _ => rcases hins with h1 | h1 <;> rw [hyes] at h1 <;> cases h1
    have hbef_le : ∀ t, before.1 = .At t → t.val ≤ s₁.now.val := fun t ht => by
      cases hkept with
      | none _ => cases ht
      | own _ href hidx =>
        change Array.Insts.CoreConvertAsRefSlice.as_ref s₁.neighbours = ok _ at href
        rw [LinkLayerState.array_as_ref_eq] at href; obtain rfl := Library.ok_inj href
        obtain ⟨_, hgb⟩ := places_slice_get_eq s₁.neighbours hidx
        exact hs1_a.v4_asked_le_now _ (List.mem_of_getElem? hgb) t ht
    have hexMid : Top.ExtraSettleInv sMid :=
      { hs1.extra with
        arp_sent_le := fun j hj r hg => by
          rw [show sMid.neighbours.val = s₁.neighbours.val.set at1.val newRow from hback] at hg
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem?_set_self (by rw [s₁.neighbours.property]; exact hat1_lt)] at hg
            obtain rfl := Option.some.inj hg; dsimp only [newRow, LinkEffect.mergedRow]; decide
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hs1.extra.arp_sent_le j hj r hg
        arp_sent_want := fun j hj r hg hp hpos => by
          rw [show sMid.neighbours.val = s₁.neighbours.val.set at1.val newRow from hback] at hg
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem?_set_self (by rw [s₁.neighbours.property]; exact hat1_lt)] at hg
            obtain rfl := Option.some.inj hg; dsimp only [newRow, LinkEffect.mergedRow] at hp; simp [LinkEffect.isPending] at hp
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hs1.extra.arp_sent_want j hj r hg hp hpos
        arp_due_le_pending := fun haddr j hj r hg hp hw => by
          rw [show sMid.neighbours.val = s₁.neighbours.val.set at1.val newRow from hback] at hg
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem?_set_self (by rw [s₁.neighbours.property]; exact hat1_lt)] at hg
            obtain rfl := Option.some.inj hg; dsimp only [newRow, LinkEffect.mergedRow] at hp; simp [LinkEffect.isPending] at hp
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hs1.extra.arp_due_le_pending haddr j hj r hg hp hw }
    obtain ⟨hrel', hmed', hnow'⟩ := places_eth_rel_of_nb_upd hs1 hs1_eth hinv'
      (Top.places_remember_neighbour_extra_inv hexMid hrem) (by rw [hrem_fr])
      (fun _ => by
        rw [hrem_fr]
        exact ⟨newRow, by dsimp only [LinkEffect.hintOf]; rw [hback, List.getElem?_set_self (by rw [s₁.neighbours.property]; exact hat1_lt)],
          rfl, rfl, rfl, rfl⟩)
      (fun r hr hres hlt => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact hs1_coh.neighbours_reaches r hm hres (by rw [hrem_fr] at hlt; exact hlt)
        · exact hreach)
      (fun a t hmem h4 => (hs1_a.v4_backed a t hmem h4).elim Or.inl fun ⟨r, hr, hne, hra, ta, hsp, htle⟩ => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        by_cases hja : j = at1.val
        · have hreq : s₁.neighbours.val[j]'hj = n := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hja, hget1])
          rw [hreq] at hne hra hsp
          rcases hslot_info.2 with hemp | ⟨hbef_eq, hna⟩ | ⟨_, _, hsp_now⟩
          · exact absurd hemp hne
          · exact Or.inr ⟨newRow, by rw [hnb']; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s₁.neighbours.property]; exact hat1_lt)),
              by simp [newRow, LinkEffect.mergedRow], by dsimp only [newRow, LinkEffect.mergedRow]; rw [← hna]; exact hra,
              ta, by dsimp only [newRow, LinkEffect.mergedRow]; rw [hbef_eq, hsp], htle⟩
          · left; rw [hsp, LinkEffect.spacedNow_iff] at hsp_now
            have hmax : s₁.now.val < U64.max := hs1.extra.now_lt_max
            rw [hs1_now] at hmax ⊢; omega
        · exact Or.inr ⟨s₁.neighbours.val[j]'hj, by rw [hnb']; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hja), List.getElem?_eq_getElem hj]),
            hne, hra, ta, hsp, htle⟩)
      (fun r hr t ht => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact hs1_a.v4_asked_le_now r hm t ht
        · exact hbef_le t ht)
      (fun j hj1 hj2 r hg => by
        have hj_ge_u : s₁.neighbours_used.val ≤ j ∧ at1.val + 1 ≤ j := by
          rw [show s'.neighbours_used = LinkEffect.grownUsed s₁.neighbours_used used1 by rw [hrem_fr]] at hj1
          unfold LinkEffect.grownUsed at hj1
          split at hj1
          · have : s₁.neighbours_used.val < used1.val := ‹_›; omega
          · have : ¬ used1.val > s₁.neighbours_used.val := ‹_›; omega
        rw [hnb', List.getElem?_set_ne (by omega)] at hg; exact hs1_l.v4_used_tail j hj_ge_u.1 hj2 r hg)
      (fun i j hi hj hne r1 r2 hg1 hg2 hne1 hne2 => by
        rw [hnb'] at hg1 hg2
        by_cases hi1 : i = at1.val
        · subst hi1; rw [List.getElem?_set_self (by rw [s₁.neighbours.property]; exact hat1_lt)] at hg1
          obtain rfl := Option.some.inj hg1; rw [List.getElem?_set_ne hne] at hg2
          exact (hslot_info.1 j hj (Ne.symm hne) r2 hg2 hne2).symm
        · rw [List.getElem?_set_ne (Ne.symm hi1)] at hg1
          by_cases hj1 : j = at1.val
          · subst hj1; rw [List.getElem?_set_self (by rw [s₁.neighbours.property]; exact hat1_lt)] at hg2
            obtain rfl := Option.some.inj hg2; exact hslot_info.1 i hi hi1 r1 hg1 hne1
          · rw [List.getElem?_set_ne (Ne.symm hj1)] at hg2; exact hs1_l.v4_nb_nodup i j hi hj hne r1 r2 hg1 hg2 hne1 hne2)
      (fun r hr hemp => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact hs1_l.v4_empty_asked r hm hemp
        · simp [newRow, LinkEffect.mergedRow] at hemp)
      (fun r hr => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact hs1_l.v4_failed_le r hm
        · have hnf := hs1_l.v4_failed_le n (List.mem_of_getElem? hget1)
          refine ⟨hnf.1, fun t ht => ?_⟩
          dsimp only [newRow, LinkEffect.mergedRow] at ht
          rcases hslot_info.2 with hemp | ⟨hbef_eq, _⟩ | ⟨hbef_nev, _, _⟩
          · cases hkept with
            | none _ => cases ht
            | own hin _ _ =>
              cases htaken with
              | own _ =>
                obtain ⟨n0, hg0, hne0, _⟩ := hpf hin
                have hnu := hunf at_.val hin n0 n hg0 hget1
                rw [hnu, unfailed_kept] at hemp; exact absurd hemp hne0
              | peer hat8 _ _ => rw [hat8] at hin; exact absurd hin (by decide)
              | taught _ hyes _ => rcases hins with h0 | h0 <;> rw [hyes] at h0 <;> cases h0
          · exact hnf.2 t (hbef_eq ▸ ht)
          · rw [hbef_nev] at ht; cases ht)
      (fun r hr hp => by
        rw [hnb'] at hr
        rcases List.mem_or_eq_of_mem_set hr with hm | rfl
        · exact hs1_l.v4_lookups r hm hp
        · simp [newRow, LinkEffect.mergedRow] at hp)
    exact ⟨hrel', hmed', hnow'.trans hs1_now⟩

/-! ## 5. ARP decode wire bridge, `Link::arp`, and `Link::arp_frame` -/

private theorem arp_decode_bytes_eq {p : Slice U8} {d : fictionet_proto_link.arp.Decoded}
    {hw pro op : U16} {sha : Std.Array U8 6#usize} {spa tpa : U32}
    (hdec : fictionet_proto_link.arp.decode p = ok (.Ok d))
    (hhw : fictionet_pz.byteorder.U16.get d.header.hardware = ok hw)
    (hpro : fictionet_pz.byteorder.U16.get d.header.protocol = ok pro)
    (hacc : LinkEffect.arpHeaderRefused hw pro d = false)
    (hsha : six p d.sender_hardware.start = ok sha)
    (hspa : be32 p d.sender_protocol.start = ok spa)
    (htpa : be32 p d.target_protocol.start = ok tpa)
    (hop : fictionet_pz.byteorder.U16.get d.header.operation = ok op) :
    ∃ tha pad : Octets, tha.length = 6 ∧
      p.val = arp op.val sha.val (core.num.U32.to_be_bytes spa).val tha
        (core.num.U32.to_be_bytes tpa).val ++ pad := by
  have hgood : hw = 1#u16 ∧ pro = IPV4 ∧ d.header.hardware_len = 6#u8 ∧ d.header.protocol_len = 4#u8 := by
    unfold LinkEffect.arpHeaderRefused at hacc
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hacc
    exact ⟨hacc.1.1.1, hacc.1.1.2, hacc.1.2, hacc.2⟩
  obtain ⟨rfl, rfl, hhln, hpln⟩ := hgood
  obtain ⟨_, _, _, _, hsh_b, _, _, _, _, _⟩ := LinkLayerArp.arp_decode_spans p d hdec
  have hhln_v : d.header.hardware_len.val = 6 := by rw [hhln]; rfl
  have hpln_v : d.header.protocol_len.val = 4 := by rw [hpln]; rfl
  have h8 : ¬ p.val.length < 8 := fun hlt => by
    have hh0 := LinkArpDecode.header_spec p
    simp only [hlt, ↓reduceIte] at hh0
    simp [fictionet_proto_link.arp.decode, hh0, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hdec
  have hh := LinkArpDecode.header_spec p
  simp only [h8, ↓reduceIte] at hh
  unfold fictionet_proto_link.arp.decode at hdec
  simp only [hh, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift] at hdec
  obtain ⟨sp, hsp_a, hdec⟩ := Library.bind_ok_inv hdec
  obtain ⟨th, hth_a, hdec⟩ := Library.bind_ok_inv hdec
  obtain ⟨tp, htp_a, hdec⟩ := Library.bind_ok_inv hdec
  obtain ⟨fin, hfin_a, hdec⟩ := Library.bind_ok_inv hdec
  split at hdec
  · simp at hdec
  · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj hdec)
    have hfin_le : fin.val ≤ p.val.length := by have : ¬ Slice.len p < fin := ‹_›; scalar_tac
    have hsp_v : sp.val = 14 := by
      have := Library.add_val hsp_a
      have h8v : (8#usize).val = 8 := rfl
      have hc : (UScalar.cast .Usize (LinkArpHeader.headerValue p.val).hardware_len).val = 6 := by scalar_tac
      omega
    have hth_v : th.val = 18 := by
      have := Library.add_val hth_a
      have hc : (UScalar.cast .Usize (LinkArpHeader.headerValue p.val).protocol_len).val = 4 := by scalar_tac
      omega
    have htp_v : tp.val = 24 := by
      have := Library.add_val htp_a
      have hc : (UScalar.cast .Usize (LinkArpHeader.headerValue p.val).hardware_len).val = 6 := by scalar_tac
      omega
    have hfin_v : fin.val = 28 := by
      have := Library.add_val hfin_a
      have hc : (UScalar.cast .Usize (LinkArpHeader.headerValue p.val).protocol_len).val = 4 := by scalar_tac
      omega
    have hlen28 : 28 ≤ p.val.length := by omega
    obtain ⟨sha', hsha', hsha'v⟩ := LinkStationSend.ok_of_spec (LinkStationSend.six_spec p 8#usize (by simp [Slice.length]; omega))
    obtain rfl := Library.ok_inj (hsha.symm.trans hsha')
    obtain ⟨spa', hspa', hspa'v⟩ := LinkLayerArp.be32_spec p sp (by omega)
    obtain rfl := Library.ok_inj (hspa.symm.trans hspa')
    obtain ⟨tpa', htpa', htpa'v⟩ := LinkLayerArp.be32_spec p tp (by omega)
    obtain rfl := Library.ok_inj (htpa.symm.trans htpa')
    let tha : Octets := (p.val.drop 18).take 6
    let pad : Octets := p.val.drop 28
    have htha_len : tha.length = 6 := by simp [tha]; omega
    refine ⟨tha, pad, htha_len, ?_⟩
    have hu16_bytes : ∀ (b0 b1 : U8) (v : U16),
        fictionet_pz.byteorder.U16.get (Std.Array.make 2#usize [b0, b1]) = ok v →
        [b0, b1] = Wire.beBytes 2 v.val := fun b0 b1 v hv => by
      have hv_eq : core.num.U16.from_be_bytes (Std.Array.make 2#usize [b0, b1]) = v := Library.ok_inj hv
      have hv_val : v.val = b0.val * 256 + b1.val := by rw [← hv_eq, Pz.be16_val]
      have hb0 : b0.val < 256 := b0.hBounds; have hb1 : b1.val < 256 := b1.hBounds
      simp only [Wire.beBytes, hv_val, List.cons.injEq, and_true]
      constructor <;> (apply UScalar.eq_of_val_eq; simp only [Wire.byte_val]; omega)
    have hgb : ∀ (i : Nat) (hi : i < p.val.length), p.val[i]! = p.val[i]'hi := fun i hi => getElem!_pos p.val i hi
    have hbytes_01 : [p.val[0]'(by omega), p.val[1]'(by omega)] = Wire.beBytes 2 1 := by
      rw [← hgb 0 (by omega), ← hgb 1 (by omega)]; exact hu16_bytes p.val[0]! p.val[1]! 1#u16 hhw
    have hbytes_23 : [p.val[2]'(by omega), p.val[3]'(by omega)] = Wire.beBytes 2 0x0800 := by
      rw [← hgb 2 (by omega), ← hgb 3 (by omega)]
      simpa [LinkEffect.ipv4_eq] using hu16_bytes p.val[2]! p.val[3]! IPV4 hpro
    have hbytes_67 : [p.val[6]'(by omega), p.val[7]'(by omega)] = Wire.beBytes 2 op.val := by
      rw [← hgb 6 (by omega), ← hgb 7 (by omega)]; exact hu16_bytes p.val[6]! p.val[7]! op hop
    have h4 : p.val[4]'(by omega) = 6#u8 := by rw [← hgb 4 (by omega)]; exact hhln
    have h5 : p.val[5]'(by omega) = 4#u8 := by rw [← hgb 5 (by omega)]; exact hpln
    have hinj : Function.Injective _root_.Link.ofWire := fun _ _ h => UScalar.eq_of_val_eq (congrArg UInt8.toNat h)
    have hsha_eq : (p.val.drop 8).take 6 = sha.val := hsha'v.symm
    have hspa_eq : (p.val.drop 14).take 4 = (core.num.U32.to_be_bytes spa).val :=
      List.map_injective_iff.mpr hinj (by rw [← hsp_v, ← hspa'v, LinkLayerArp.to_be_bytes4_eq])
    have htpa_eq : (p.val.drop 24).take 4 = (core.num.U32.to_be_bytes tpa).val :=
      List.map_injective_iff.mpr hinj (by rw [← htp_v, ← htpa'v, LinkLayerArp.to_be_bytes4_eq])
    have htake_eq : ∀ {a b : Octets} {k : Nat}, k ≤ a.length → a.take k = b → a = b ++ a.drop k := fun _ heq => by
      rw [← heq, List.take_append_drop]
    have hpre28 : p.val.take 28 =
        arp op.val sha.val (core.num.U32.to_be_bytes spa).val tha (core.num.U32.to_be_bytes tpa).val := by
      unfold arp
      rw [← hbytes_01, ← hbytes_23, ← h4, ← h5, ← hbytes_67, ← hsha_eq, ← hspa_eq, ← htpa_eq]
      dsimp only [tha]
      have hseg : ∀ (a b c : Nat), a ≤ b → b ≤ c → (p.val.drop a).take (b - a) ++ (p.val.drop b).take (c - b) = (p.val.drop a).take (c - a) := by
        intro a b c hab hbc
        conv_rhs => rw [← List.take_append_drop (b - a) ((p.val.drop a).take (c - a))]
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
          show a + (b - a) = b by omega, show c - a - (b - a) = c - b by omega]
      have h08 : [p.val[0]'(by omega), p.val[1]'(by omega)] ++ [p.val[2]'(by omega), p.val[3]'(by omega)] ++
          [p.val[4]'(by omega), p.val[5]'(by omega)] ++ [p.val[6]'(by omega), p.val[7]'(by omega)] = p.val.take 8 := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 _; have hi8 : i < 8 := by simpa using hi1
        interval_cases i <;> simp
      simp only [List.append_assoc] at h08 ⊢
      rw [← List.append_assoc [p.val[0]'(by omega), p.val[1]'(by omega)],
          ← List.append_assoc (_ ++ _), ← List.append_assoc (_ ++ _ ++ _)]
      have h08' : [p.val[0]'(by omega), p.val[1]'(by omega)] ++ [p.val[2]'(by omega), p.val[3]'(by omega)] ++
          [p.val[4]'(by omega), p.val[5]'(by omega)] ++ [p.val[6]'(by omega), p.val[7]'(by omega)] = (p.val.drop 0).take (8 - 0) := by
        simpa using h08
      rw [h08']
      have h1 := hseg 18 24 28 (by decide) (by decide)
      have h2 := hseg 14 18 28 (by decide) (by decide)
      have h3 := hseg 8 14 28 (by decide) (by decide)
      have h4' := hseg 0 8 28 (by decide) (by decide)
      rw [h1, h2, h3, h4']; simp
    exact htake_eq hlen28 hpre28

/-- `Link::arp` preserves `PlacesLinkStateRel` while appending `(p, f)` to `v.owed`. -/
theorem places_arp_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {f : Octets} {data : Slice U8}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hheard : (p, f) ∈ v.heard) (hcar : EthCarries f 0x0806 data.val)
    (hrun : Link.arp Effect.Places.placesMem s s.now data = ok s') :
    PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)] } s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  have hclaims_of : ∀ {d hw pro sha spa tpa},
      LinkEffect.ArpHeader s data d hw pro sha →
      be32 data d.sender_protocol.start = ok spa → be32 data d.target_protocol.start = ok tpa →
      BroadcastFreeReaches p v (core.num.U32.to_be_bytes spa).val sha.val := by
    intro d hw pro sha spa tpa hhdr hspa htpa
    obtain ⟨tha, pad, _, hdata⟩ := arp_decode_bytes_eq hhdr.decode hhdr.readHardware hhdr.readProtocol
      hhdr.accepted hhdr.link hspa htpa (rfl : fictionet_pz.byteorder.U16.get d.header.operation = ok _)
    exact Or.inr (Or.inr (Or.inr ⟨f, hheard, Or.inl ⟨_, tha, (core.num.U32.to_be_bytes tpa).val, pad, hdata ▸ hcar⟩⟩))
  cases (LinkEffect.arp_effect Effect.Places.placesMem s s.now data s').mp hrun with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _
  | groupSender _ _ _ _ _ | groupTarget _ _ _ _ _ _ =>
    exact ⟨placesLinkStateRel_owed_append f h, heth, rfl⟩
  | elsewhere hhdr _ hspa htpa _ _ hmerge _ =>
    obtain ⟨hs1, hs1_eth, hs1_now⟩ := places_learn_eth_preserves h heth (Or.inl rfl) (hclaims_of hhdr hspa htpa) hmerge
    exact ⟨placesLinkStateRel_owed_append f hs1, hs1_eth, hs1_now⟩
  | @toUs d hw pro sha spa tpa merged s1 s2 s3 hhdr _ hspa htpa _ _ hmerge hours hadd hans =>
    have hreach := hclaims_of hhdr hspa htpa
    obtain ⟨hs1, hs1_eth, hs1_now⟩ := places_learn_eth_preserves h heth (Or.inl rfl) hreach hmerge
    have hs2_rel : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ s2.now = s.now := by
      cases hadd with
      | merged => exact ⟨hs1, hs1_eth, hs1_now⟩
      | added hlearn =>
        rw [← hs1_now] at hlearn
        obtain ⟨hs2, hs2_eth, hs2_now⟩ := places_learn_eth_preserves hs1 hs1_eth (Or.inr rfl) hreach hlearn
        exact ⟨hs2, hs2_eth, hs2_now.trans hs1_now⟩
    cases hans with
    | other _ _ => exact ⟨placesLinkStateRel_owed_append f hs2_rel.1, hs2_rel.2.1, hs2_rel.2.2⟩
    | request hop howe =>
      have hown_tpa : (core.num.U32.to_be_bytes tpa).val ∈ v.own p :=
        (hs1.own_inv hs1_eth).v4_own tpa (places_ours_true_mem hours)
      obtain ⟨tha, pad, htha_len, hdata⟩ := arp_decode_bytes_eq hhdr.decode hhdr.readHardware
        hhdr.readProtocol hhdr.accepted hhdr.link hspa htpa hop
      have hmatch : OwedItemMatches p v (LinkEffect.arpReply sha spa tpa) f :=
        ⟨rfl, hown_tpa, tha, pad, htha_len, by simpa [hdata] using hcar⟩
      obtain ⟨hs3, hs3_eth, hs3_now⟩ := places_owe_eth_preserves hs2_rel.1 hs2_rel.2.1 hmatch howe
      exact ⟨hs3, hs3_eth, hs3_now.trans hs2_rel.2.2⟩

/-- `Link::arp_frame` preserves `PlacesLinkStateRel` while appending `(p, f)` to `v.owed`. -/
theorem places_arp_frame_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {f : Octets} {data : Slice U8}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hheard : (p, f) ∈ v.heard) (hcar : EthCarries f 0x0806 data.val)
    (hrun : Link.arp_frame Effect.Places.placesMem s data = ok s') :
    PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)] } s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  unfold Link.arp_frame at hrun
  obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
  have h1 : PlacesLinkStateRel p set v s1 ∧ s1.medium = .Ethernet ∧ s1.now = s.now := by
    split at hs1
    · obtain ⟨s0, hs0, hpr⟩ := Library.bind_ok_inv hs1
      have h0 : PlacesLinkStateRel p set v s0 ∧ s0.medium = .Ethernet ∧ s0.now = s.now := by
        split at hs0
        · exact places_timers_eth_preserves h heth hs0 (h.asked_inv heth).now_le_ms
        · obtain rfl := Library.ok_inj hs0; exact ⟨h, heth, rfl⟩
      obtain ⟨h1, h1_eth, h1_now⟩ := places_prune_owed_eth_preserves h0.1 h0.2.1 hpr (h0.2.2 ▸ (h.asked_inv heth).now_le_ms)
      exact ⟨h1, h1_eth, h1_now.trans h0.2.2⟩
    · obtain rfl := Library.ok_inj hs1; exact ⟨h, heth, rfl⟩
  obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
  dsimp only at hrun
  split at hrun
  · obtain ⟨asked, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain rfl := Library.ok_inj hrun; exact ⟨placesLinkStateRel_owed_append f h1.1, h1.2.1, h1.2.2⟩
    · rw [← h1.2.2] at hrun
      obtain ⟨h2, h2_eth, h2_now⟩ := places_arp_eth_preserves h1.1 h1.2.1 hheard hcar hrun
      exact ⟨h2, h2_eth, h2_now.trans h1.2.2⟩
  · rw [← h1.2.2] at hrun
    obtain ⟨h2, h2_eth, h2_now⟩ := places_arp_eth_preserves h1.1 h1.2.1 hheard hcar hrun
    exact ⟨h2, h2_eth, h2_now.trans h1.2.2⟩



/-! ## 1. `discovery::Link::found_duplicate` preservation -/

theorem places_found_duplicate_eth_preserves {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {s s' : PLink} {at_ : Usize} (extra : List (Nat × Octets))
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hat : at_.val < s.nd.own_len.val)
    (htent : ∀ o, s.nd.own.val[at_.val]? = some o → o.state = .Tentative)
    (hextra_own : ∀ x ∈ extra, x.1 = p → x.2 ∈ v.own p)
    (hextra_other : ∀ j < s.nd.own_len.val, j ≠ at_.val → ∀ o, s.nd.own.val[j]? = some o →
      o.state ≠ .Duplicate → (p, (core.num.U128.to_be_bytes o.address).val) ∉ extra)
    (hfail_in : ∀ o, s.nd.own.val[at_.val]? = some o →
      (p, (core.num.U128.to_be_bytes o.address).val) ∈ v.failed ++ extra)
    (hrun : discovery.Link.found_duplicate Effect.Places.placesMem s at_ = ok s') :
    PlacesLinkStateRel p set { v with failed := v.failed ++ extra } s' ∧
      s'.medium = .Ethernet ∧ s'.now = s.now := by
  have hat8 : at_.val < 8 := by have := h.inv.own_len_le; omega
  unfold discovery.Link.found_duplicate at hrun
  obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨o0, ho0, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨_, ho0_get⟩ := places_slice_get_eq s.nd.own ho0
  obtain ⟨⟨_, back1⟩, hmut1, hrun⟩ := Library.bind_ok_inv hrun
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok _ at hmut1
  rw [LinkLayerState.array_as_mut_eq] at hmut1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut1
  simp only [Std.uncurry_apply_pair] at hrun
  obtain ⟨⟨o1, put1⟩, him1, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  obtain ⟨⟨_, back2⟩, hmut2, hrun⟩ := Library.bind_ok_inv hrun
  change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok _ at hmut2
  rw [LinkLayerState.array_as_mut_eq] at hmut2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut2
  simp only [Std.uncurry_apply_pair] at hrun
  obtain ⟨⟨o2, put2⟩, him2, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  simp only [lift, Std.bind_ok] at hrun
  obtain ⟨⟨b, s1⟩, howe, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  obtain ⟨due', hnext, hrun⟩ := Library.bind_ok_inv hrun
  obtain rfl := Library.ok_inj hrun
  obtain ⟨_, ho1_get, ht1_val⟩ := places_slice_index_mut_set s.nd.own him1 { o1 with state := .Duplicate }
  rw [ho0_get] at ho1_get; obtain rfl := Option.some.inj ho1_get
  let arr1 := LinkLayerState.arrayMutBack s.nd.own (put1 { o0 with state := .Duplicate })
  obtain ⟨_, ho2_get, ht2_val⟩ := places_slice_index_mut_set arr1 him2 { o2 with deadline := core.num.U64.MAX }
  rw [ht1_val, List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at ho2_get
  obtain rfl := Option.some.inj ho2_get
  have hown_set : (LinkLayerState.arrayMutBack arr1 (put2 { { o0 with state := .Duplicate } with deadline := core.num.U64.MAX })).val =
      s.nd.own.val.set at_.val { o0 with state := .Duplicate, deadline := core.num.U64.MAX } := by
    rw [ht2_val, ht1_val, List.set_set]
  have hkq := LinkEffect.queue_up_keeps_parts Effect.Places.placesMem ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe)
  have hinv_s1 : PlacesLinkInv s1 :=
    Effect.Interface.places_queue_up_inv (Top.placesLinkInv_copy h.inv)
      (by dsimp only; rw [h.inv.upward_notices_eq]; decide)
      ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe)
  have hinv' : PlacesLinkInv { s1 with due := due' } := Top.placesLinkInv_copy hinv_s1
  have hown_eq : s1.nd.own.val = s.nd.own.val.set at_.val { o0 with state := .Duplicate, deadline := core.num.U64.MAX } := by
    rw [hkq .ndOwn (by decide)]; exact hown_set
  have hownlen_eq : s1.nd.own_len = s.nd.own_len := hkq .ndOwnLen (by decide)
  have hcache_eq : s1.nd.cache = s.nd.cache := hkq .ndCache (by decide)
  have hnow_eq : s1.now = s.now := hkq .now (by decide)
  have hmed_eq : s1.medium = .Ethernet := Eq.trans (hkq .medium (by decide)) heth
  obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := Top.places_next_due_le_dad_and_ns (hownlen_eq ▸ h.inv.own_len_le) hnext
  have hextra' : Top.ExtraSettleInv { s1 with due := due' } :=
    { enabled_yes := by dsimp only; rw [hkq .ndEnabled (by decide)]; exact h.extra.enabled_yes
      solicit_at_max := by dsimp only; rw [hkq .ndSolicitAt (by decide)]; exact h.extra.solicit_at_max
      dad_transmits_eq := by dsimp only; rw [hkq .ndDadTransmits (by decide)]; exact h.extra.dad_transmits_eq
      arp_sent_le := by dsimp only; rw [hkq .neighbours (by decide)]; exact h.extra.arp_sent_le
      hint_at_lt := by dsimp only; rw [hkq .neighbourHint (by decide)]; exact h.extra.hint_at_lt
      cache_nodup := by dsimp only; rw [hcache_eq]; exact h.extra.cache_nodup
      own_dad_inv := fun j hj o hget hst => by
        dsimp only at hj hget ⊢
        rw [hownlen_eq] at hj; rw [hown_eq] at hget
        rw [hkq .ndDadTransmits (by decide), hkq .ndRetransMs (by decide)]
        by_cases hja : j = at_.val
        · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hget
          obtain rfl := Option.some.inj hget; cases hst
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact h.extra.own_dad_inv j hj o hget hst
      cache_deadline_inv := by
        dsimp only; rw [hcache_eq, hkq .ndRetransMs (by decide), hkq .ndReachableMs (by decide)]
        exact h.extra.cache_deadline_inv
      ip_cache_empty := fun hip => by dsimp only at hip; rw [hmed_eq] at hip; cases hip
      own_dad_zero_deadline := fun j hj o hget hst hz => by
        dsimp only at hj hget ⊢
        rw [hownlen_eq] at hj; rw [hown_eq] at hget; rw [hnow_eq]
        by_cases hja : j = at_.val
        · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hget
          obtain rfl := Option.some.inj hget; cases hst
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact h.extra.own_dad_zero_deadline j hj o hget hst hz
      due_le_dad := hdue_dad
      due_le_cache := hdue_cache
      due_le_ns := hdue_ns
      due_le_ns_tentative := hdue_ns_t
      arp_sent_want := by dsimp only; rw [hkq .neighbours (by decide)]; exact h.extra.arp_sent_want
      arp_due_le_pending := by
        dsimp only; rw [hkq .addressesLen (by decide), hkq .neighbours (by decide), hkq .arpDue (by decide), hnow_eq]
        exact h.extra.arp_due_le_pending
      now_lt_max := by dsimp only; rw [hnow_eq]; exact h.extra.now_lt_max
      reachable_pos := by dsimp only; rw [hkq .ndReachableMs (by decide)]; exact h.extra.reachable_pos }
  have hcoh := h.coh heth; have ho := h.own_inv heth; have hu := h.untested_inv heth
  have hw := h.wanted_inv heth; have ha := h.asked_inv heth; have hl := h.lookup_inv heth
  have hcoh' : PlacesCacheCoherent p { v with failed := v.failed ++ extra } { s1 with due := due' } :=
    ⟨by unfold HintCoherent; dsimp only; rw [hkq .neighbours (by decide), hkq .neighbourHint (by decide)]; exact hcoh.hint_coherent,
     by unfold NeighboursReaches; dsimp only; rw [hkq .neighbours (by decide), hnow_eq]; exact hcoh.neighbours_reaches,
     by dsimp only; rw [hkq .ipv4Broadcasts (by decide), hkq .broadcastsLen (by decide)]; exact hcoh.broadcasts_valid,
     by dsimp only; rw [hcache_eq]; exact hcoh.nd_failed_not_stale⟩
  have hrel_pre : PlacesLinkStateRel p set { v with failed := v.failed ++ extra } { s1 with due := due' } :=
    { at_port := h.at_port
      inv := hinv'
      extra := hextra'
      bare_quiet := fun hip => by rw [hmed_eq] at hip; cases hip
      bare_no_lookups := fun hip => by rw [hmed_eq] at hip; cases hip
      coh := fun _ => hcoh'
      medium_eq := by
        rcases h.medium_eq with ⟨hip, _⟩ | ⟨_, hdev, own0, hhw, haddr⟩
        · rw [heth] at hip; cases hip
        · exact Or.inr ⟨hmed_eq, hdev, own0, hhw, Eq.trans (hkq .address (by decide)) haddr⟩
      mtu_eq := by dsimp only; rw [hkq .deviceMtu (by decide)]; exact h.mtu_eq
      nd_mtu_eq := by dsimp only; rw [hkq .ndLinkMtu (by decide), hkq .deviceMtu (by decide)]; exact h.nd_mtu_eq
      v6_resolved_reaches := fun _ a mac hr =>
        h.v6_resolved_reaches heth a mac (by rw [places_nd_resolved_congr hcache_eq] at hr; exact hr)
      dest_reaches := fun _ hop mac hd => by
        cases hop with
        | V4 a => exact places_dest_v4_reaches_of_coherent hinv' hcoh' a mac hd
        | V6 a => exact places_dest_v6_reaches_of_resolved (fun a0 mac0 hr0 =>
            broadcastFreeReaches_to_reaches rfl
              (h.v6_resolved_reaches heth a0 mac0 (by rw [places_nd_resolved_congr hcache_eq] at hr0; exact hr0))) a mac hd
      own_inv := fun _ =>
        ⟨by dsimp only; rw [hkq .addresses (by decide), hkq .addressesLen (by decide)]; exact ho.v4_own,
         by dsimp only; rw [hkq .addresses (by decide), hkq .addressesLen (by decide)]; exact ho.v4_nodup,
         by dsimp only; rw [hkq .addresses (by decide), hkq .addressesLen (by decide)]; exact ho.v4_mem,
         fun j hj o hg hna => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; exact ho.v6_own at_.val hat o0 ho0_get hna
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact ho.v6_own j hj o hg hna,
         fun a ha_mem => by
           obtain ⟨j, hj, ox, hgx, hxa, hxna⟩ := ho.v6_mem a ha_mem
           dsimp only; rw [hownlen_eq]
           by_cases hja : j = at_.val
           · subst hja; rw [ho0_get] at hgx; obtain rfl := Option.some.inj hgx
             exact ⟨at_.val, hat, { o0 with state := .Duplicate, deadline := core.num.U64.MAX },
               by rw [hown_eq, List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)], hxa, hxna⟩
           · exact ⟨j, hj, ox, by rw [hown_eq, List.getElem?_set_ne (Ne.symm hja)]; exact hgx, hxa, hxna⟩,
         fun set' hat' c hc hl hlt hni h0 h1 hm => by
           obtain ⟨j, hj, ox, hgx, hxa, hxas⟩ := ho.v6_anycast_mem set' hat' c hc hl hlt hni h0 h1 hm
           have hja : j ≠ at_.val := fun heq => by
             subst heq; rw [ho0_get] at hgx; obtain rfl := Option.some.inj hgx
             have := htent o0 ho0_get; rw [hxas] at this; cases this
           exact ⟨j, by dsimp only; rw [hownlen_eq]; exact hj, ox,
             by dsimp only; rw [hown_eq, List.getElem?_set_ne (Ne.symm hja)]; exact hgx, hxa, hxas⟩,
         fun j hj o hg => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; exact ho.v6_answers at_.val hat o0 ho0_get
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact ho.v6_answers j hj o hg,
         fun j hj o hg => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; exact ho.v6_valid at_.val hat o0 ho0_get
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact ho.v6_valid j hj o hg,
         fun j hj o hg ht => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; cases ht
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact ho.tentative_non_anycast j hj o hg ht,
         fun j1 j2 hj1 hj2 hne o1' o2' hg1 hg2 => by
           dsimp only at hj1 hj2 hg1 hg2; rw [hownlen_eq] at hj1 hj2; rw [hown_eq] at hg1 hg2
           have haddr : ∀ j < s.nd.own_len.val, ∀ ox, (s.nd.own.val.set at_.val { o0 with state := .Duplicate, deadline := core.num.U64.MAX })[j]? = some ox →
               ∃ oy, s.nd.own.val[j]? = some oy ∧ ox.address = oy.address := fun j _ ox hgx => by
             by_cases hja : j = at_.val
             · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hgx
               obtain rfl := Option.some.inj hgx; exact ⟨o0, ho0_get, rfl⟩
             · rw [List.getElem?_set_ne (Ne.symm hja)] at hgx; exact ⟨ox, hgx, rfl⟩
           obtain ⟨y1, hy1, ha1⟩ := haddr j1 hj1 o1' hg1
           obtain ⟨y2, hy2, ha2⟩ := haddr j2 hj2 o2' hg2
           rw [ha1, ha2]; exact ho.own_nodup j1 j2 hj1 hj2 hne y1 y2 hy1 hy2,
         by dsimp only; rw [hkq .ndRetransMs (by decide)]; exact ho.retrans_ms_eq,
         by dsimp only; rw [hkq .unreachableMs (by decide)]; exact ho.unreachable_ms_eq,
         by dsimp only; rw [hkq .receiveLimit (by decide)]; exact ho.receive_limit_eq⟩
      untested_inv := fun _ =>
        ⟨fun j hj o hg ht h0 => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; cases ht
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.tentative_untested j hj o hg ht h0,
         fun j hj o hg ht hnz => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; cases ht
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.tentative_tested j hj o hg ht hnz,
         hu.tested_in_own,
         fun j hj o hg ht t optN hmem => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; cases ht
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.tested_nonce_eq j hj o hg ht t optN hmem,
         fun j hj o hg ht => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; cases ht
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.tentative_nonce_lt j hj o hg ht,
         fun j hj o hg hdup => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg
             exact ⟨ho.tentative_non_anycast at_.val hat o0 ho0_get (htent o0 ho0_get), hfail_in o0 ho0_get⟩
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg
             have hd := hu.duplicate_failed j hj o hg hdup
             exact ⟨hd.1, List.mem_append_left _ hd.2⟩,
         fun x hx hxp => (List.mem_append.mp hx).elim (fun h1 => hu.failed_in_own x h1 hxp) (fun h2 => hextra_own x h2 hxp),
         fun j hj o hg hnd hmem => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; exact hnd rfl
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg
             rcases List.mem_append.mp hmem with h1 | h2
             · exact hu.non_duplicate_not_failed j hj o hg hnd h1
             · exact hextra_other j hj hja o hg hnd h2,
         fun j hj o hg has hna => by
           dsimp only at hj hg; rw [hownlen_eq] at hj; rw [hown_eq] at hg
           by_cases hja : j = at_.val
           · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg
             obtain rfl := Option.some.inj hg; cases has
           · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hu.assigned_tested j hj o hg has hna⟩
      owed_inv := fun _ =>
        places_owed_inv_of_ring_eq (h.owed_inv heth) (hkq .owed (by decide)) (hkq .owedStart (by decide)) (hkq .owedLen (by decide))
      wanted_inv := fun _ =>
        ⟨by dsimp only; rw [hcache_eq]; exact hw.delay_wanted,
         by dsimp only; rw [hcache_eq]; exact hw.probe_wanted,
         by dsimp only; rw [hcache_eq]; exact hw.unicast_ns_probe,
         by dsimp only; rw [hcache_eq]; exact hw.cache_valid⟩
      asked_inv := fun _ =>
        ⟨ha.spacing,
         by dsimp only; rw [hnow_eq, hkq .neighbours (by decide)]; exact ha.v4_backed,
         by dsimp only; rw [hnow_eq, hcache_eq, hkq .ndNsUnheld (by decide)]; exact ha.v6_backed,
         by dsimp only; rw [hnow_eq, hkq .neighbours (by decide)]; exact ha.v4_asked_le_now,
         by dsimp only; rw [hnow_eq, hcache_eq, hkq .ndNsUnheld (by decide)]; exact ha.v6_asked_le_now,
         by dsimp only; rw [hnow_eq]; exact ha.now_le_ms⟩
      lookup_inv := fun _ =>
        ⟨by dsimp only; rw [hkq .neighbours (by decide), hkq .neighboursUsed (by decide)]; exact hl.v4_used_tail,
         by dsimp only; rw [hkq .neighbours (by decide)]; exact hl.v4_nb_nodup,
         by dsimp only; rw [hkq .neighbours (by decide)]; exact hl.v4_empty_asked,
         by dsimp only; rw [hkq .neighbours (by decide), hnow_eq]; exact hl.v4_failed_le,
         fun n hn hp => by
           dsimp only at hn; rw [hkq .neighbours (by decide)] at hn
           obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hl.v4_lookups n hn hp
           exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; dsimp only; rw [hkq .ipv4Broadcasts (by decide), hkq .broadcastsLen (by decide)]; exact h4, h5, rest⟩,
         by dsimp only; rw [hcache_eq, hkq .deviceMtu (by decide)]; exact hl.v6_lookups⟩ }
  exact ⟨hrel_pre, hmed_eq, hnow_eq⟩


end RouterProofs.Contained.Link
