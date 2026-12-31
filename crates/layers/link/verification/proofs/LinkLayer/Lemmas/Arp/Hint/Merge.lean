import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Effect.Arp
import LinkLayer.Lemmas.Arp.Hint.Request
import LinkLayer.Effect.Merge
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Lemmas.StationSend.DestinationSlot
import LinkLayer.Effect.Owe
import LinkLayer.Effect.AskAt
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.ResCap.Helpers

/-! # IPv4 neighbour-hint coherence across learning, resolving and sending

`Link::merge` (merge, lock, insert, eviction), `Link::arp`, `Link::owe`,
`Link::ask_at`, `Link::resolve4` and `Link::destination_for_send` keep
`LinkCoherent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

private theorem remember_neighbour_preserves_coherent {s s' : lm.State} {at_ : Usize}
    (hused_le : s.neighbours_used.val ≤ s.neighbours.val.length)
    (htail : ∀ j, s.neighbours_used.val ≤ j → j < s.neighbours.val.length →
      ∀ n, s.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.failed.until = 0#u64)
    (hat_lt : at_.val < s.neighbours_used.val)
    (hres : ∀ n, s.neighbours.val[at_.val]? = some n → n.kept = .Resolved)
    (h : Link.remember_neighbour lm.mem s at_ = ok s') :
    LinkCoherent s' := by
  cases (remember_neighbour_effect lm.mem s s' at_).mp h with
  | @ok rows n asRef read =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    have hget : s.neighbours.val[at_.val]? = some n :=
      (nb_index_bounds s.neighbours at_ n read).2
    refine ⟨by rw [table_len]; exact hused_le, ?_, ?_⟩
    · intro j hge hlt m hm
      rw [table_len] at hlt
      rw [slice_getElem_eq_array] at hm
      exact htail j hge hlt m hm
    · intro _
      exact And.intro hat_lt (Exists.intro n (And.intro (by simpa [nb_slice_val, hintOf] using hget)
        ⟨hres n hget, rfl, rfl, rfl⟩))

/-- `Link::merge` preserves `LinkCoherent` across merge, lock, insert, and eviction. -/
theorem merge_preserves_coherent {s s' : lm.State} {address : U32}
    {link : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool}
    (coh : LinkCoherent s)
    (h : Link.merge lm.mem s address link now insert announced = ok (merged, s')) :
    LinkCoherent s' := by
  have hused_le : s.neighbours_used.val ≤ s.neighbours.val.length := by have := coh.used_le; rwa [table_len] at this
  have htail : ∀ j, s.neighbours_used.val ≤ j → j < s.neighbours.val.length →
      ∀ n, s.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.failed.until = 0#u64 :=
    fun j hge hlt n hn => coh.tail_empty j hge (by rw [table_len]; exact hlt) n
      (by rw [slice_getElem_eq_array]; exact hn)
  cases (merge_effect lm.mem s address link now insert announced merged s').mp h with
  | group _ => exact coh
  | refused _ _ _ _ _ | locked _ _ _ _ _ _ _ => exact coh
  | full _ _ _ _ _ forget _ _ => exact (FailureForgotten.of_run forget).coherent coh
  | @merged _ at_ _ _ _ _ n put _ _ _ _ held _ _ _ asMut write rem =>
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨hlt8, hn_get, hback⟩ := nb_index_mut_bounds s.neighbours at_ n put write
    rw [held_eq_spec, hn_get, ok.injEq, decide_eq_true_eq] at held
    have hat_lt_u : at_.val < s.neighbours_used.val := by
      by_contra hge
      have hempty := (htail at_.val (by omega) hlt8 n hn_get).1
      rw [held.1] at hempty; cases hempty
    let n_upd : Neighbour := { n with link := link, «until» := mergeUntil now s.keep_ms, updated := now }
    refine remember_neighbour_preserves_coherent ?_ ?_ ?_ ?_ rem
    · dsimp only
      rw [hback n_upd, List.length_set]; exact hused_le
    · intro j hge hj8 m hm
      dsimp only at hge hj8 hm
      rw [hback n_upd, List.length_set] at hj8
      rw [hback n_upd, List.getElem?_set_ne (by omega)] at hm
      exact htail j hge hj8 m hm
    · exact hat_lt_u
    · intro m hm
      dsimp only at hm
      rw [hback n_upd, List.getElem?_set_self hlt8] at hm
      cases hm
      exact held.1
  | @added count at_ at1 used1 before rows back n put s₁ _ _ _ _ _ _ forget _ _ _ nextUsed asMut write rem =>
    have coh₁ := (FailureForgotten.of_run forget).coherent coh
    have hused_le : s₁.neighbours_used.val ≤ s₁.neighbours.val.length := by simpa using coh₁.used_le
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨hlt8, _, hrows_val⟩ := nb_index_mut_bounds s₁.neighbours at1 n put write
    obtain ⟨u1, hu1, hu1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at1) (y := 1#usize) (by scalar_tac))
    rw [hu1, ok.injEq] at nextUsed
    subst nextUsed
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hu1_eq : u1.val = at1.val + 1 := by omega
    have hgu_le : (grownUsed s₁.neighbours_used u1).val ≤ s₁.neighbours.val.length := by
      unfold grownUsed; split <;> omega
    have hgu_ge : s₁.neighbours_used.val ≤ (grownUsed s₁.neighbours_used u1).val := by
      unfold grownUsed; split
      · rename_i hgt; have : s₁.neighbours_used.val < u1.val := hgt; omega
      · exact le_refl _
    have hgu_gt : at1.val < (grownUsed s₁.neighbours_used u1).val := by
      unfold grownUsed; split
      · omega
      · rename_i hle; have : ¬ (s₁.neighbours_used.val < u1.val) := hle; omega
    let row := mergedRow n address link (mergeUntil now s.keep_ms) now before.1 before.2
    have hnb_val : (s₁.neighbours.back (put row)).val = s₁.neighbours.val.set at1.val row :=
      hrows_val row
    refine remember_neighbour_preserves_coherent ?_ ?_ ?_ ?_ rem
    · dsimp only
      rw [hnb_val, List.length_set]; exact hgu_le
    · intro j hge hj8 m hm
      dsimp only at hge hj8 hm
      rw [hnb_val, List.length_set] at hj8
      rw [hnb_val, List.getElem?_set_ne (by omega)] at hm
      exact coh₁.tail_empty j (by omega) (by simpa using hj8) m (by simpa [nb_slice_val] using hm)
    · exact hgu_gt
    · intro m hm
      dsimp only at hm
      rw [hnb_val, List.getElem?_set_self hlt8] at hm
      cases hm
      rfl

theorem owe_preserves_coherent {s s' : lm.State} {owed : Owed} {b : Bool}
    (coh : LinkCoherent s) (h : Link.owe lm.mem s owed = ok (b, s')) :
    LinkCoherent s' :=
  coh.of_unchanged (owe_step_kept h).unchanged

/-- `Link::arp` preserves `LinkCoherent`. -/
theorem arp_preserves_coherent {s s' : lm.State} {now : U64} {p : Slice U8}
    (coh : LinkCoherent s)
    (h : Link.arp lm.mem s now p = ok s') :
    LinkCoherent s' := by
  cases (arp_effect lm.mem s now p s').mp h with
  | undecoded _ => exact coh
  | refused _ _ _ _ => exact coh
  | unaddressed _ _ _ _ _ => exact coh
  | badSender _ _ => exact coh
  | groupSender _ _ _ _ _ => exact coh
  | groupTarget _ _ _ _ _ _ => exact coh
  | elsewhere _ _ _ _ _ _ merge _ => exact merge_preserves_coherent coh merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have coh1 : LinkCoherent s1 := merge_preserves_coherent coh merge
    have coh2 : LinkCoherent s2 := by
      cases add with
      | merged => exact coh1
      | added hadd => exact merge_preserves_coherent coh1 hadd
    cases answer with
    | other _ _ => exact coh2
    | request _ howe => exact owe_preserves_coherent coh2 howe

theorem ask_at_preserves_coherent {s s' : lm.State} {at_ : U64}
    (coh : LinkCoherent s) (h : Link.ask_at lm.mem s at_ = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (ask_at_step_kept h).unchanged

/-- `Link::resolve4` preserves `LinkCoherent` across fresh allocation, expiry
reuse, eviction, and pending retry. -/
theorem resolve4_preserves_coherent {s s' : lm.State} {now : U64} {address : U32}
    (coh : LinkCoherent s)
    (h : Link.resolve4 lm.mem s now address = ok s') :
    LinkCoherent s' := by
  have hdue : ∀ {s1}, Resolve4Due lm.mem s now s1 → LinkCoherent s1 := fun due =>
    due.preserves lm.mem coh (fun r => fail_due_arp_preserves_coherent coh r)
  cases (resolve4_effect lm.mem s now address s').mp h with
  | group _ => exact coh
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact hdue due
  | @full s1 _ _ _ _ next _ _ _ _ _ _ _ _ _ ask due =>
    have coh0 : LinkCoherent { s1 with arp_due := next } := (hdue due).of_unchanged ⟨rfl, rfl, rfl⟩
    exact ask_at_preserves_coherent coh0 ask
  | @taken s1 _ count at_ p _ _ _ _ _ _ tail due =>
    have coh1 := hdue due
    have hused_le : s1.neighbours_used.val ≤ s1.neighbours.val.length := by have := coh1.used_le; rwa [table_len] at this
    have htail : ∀ j, s1.neighbours_used.val ≤ j → j < s1.neighbours.val.length →
        ∀ n, s1.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.failed.until = 0#u64 :=
      fun j hge hlt n hn => coh1.tail_empty j hge (by rw [table_len]; exact hlt) n
        (by rw [slice_getElem_eq_array]; exact hn)
    cases tail with
    | noCredit _ _ _ _ => exact coh1
    | @write rows rowsMut before n back put used1 ready s2 _ _ _ _ nextUsed forget asMut write _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change lm.mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s1.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨hp_lt8, _, hback⟩ :=
        nb_index_mut_bounds s1.neighbours p n put write
      obtain ⟨u1, hu1, hu1_val⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      rw [hu1, ok.injEq] at nextUsed
      subst nextUsed
      have h1v : (1#usize : Usize).val = 1 := rfl
      have hu1_eq : u1.val = p.val + 1 := by omega
      have hgu_le : (grownUsed s1.neighbours_used u1).val ≤ s1.neighbours.val.length := by
        unfold grownUsed; split <;> omega
      have hgu_ge : s1.neighbours_used.val ≤ (grownUsed s1.neighbours_used u1).val := by
        unfold grownUsed; split
        · rename_i hgt; have : s1.neighbours_used.val < u1.val := hgt; omega
        · exact le_refl _
      have hgu_gt : p.val < (grownUsed s1.neighbours_used u1).val := by
        unfold grownUsed; split
        · omega
        · rename_i hle; have : ¬ (s1.neighbours_used.val < u1.val) := hle; omega
      apply ask_at_preserves_coherent _ ask
      dsimp only [forgottenHintLink]
      refine ⟨by
        rw [table_len]
        change _ ≤ (s1.neighbours.back (put _)).val.length
        rw [hback, List.length_set]; exact hgu_le, ?_, ?_⟩
      · intro j hge hj8 m hm
        dsimp only at hge
        rw [table_len] at hj8
        change j < (s1.neighbours.back (put _)).val.length at hj8
        rw [hback, List.length_set] at hj8
        rw [slice_getElem_eq_array] at hm
        change (s1.neighbours.back (put _)).val[j]? = some m at hm
        rw [hback, List.getElem?_set_ne (by omega)] at hm
        exact htail j (by omega) hj8 m hm
      · intro hnz
        change (forgottenHint s1.neighbour_hint p).until ≠ 0#u64 at hnz
        unfold forgottenHint at hnz
        by_cases hsame : s1.neighbour_hint.at = p
        · rw [ite_eq_left hsame] at hnz
          exact absurd rfl hnz
        · rw [ite_eq_right hsame] at hnz
          obtain ⟨hlt_u, m, hget, row⟩ := coh1.hint_valid hnz
          have hfg : forgottenHint s1.neighbour_hint p = s1.neighbour_hint := by
            unfold forgottenHint; rw [ite_eq_right hsame]
          have hne : p.val ≠ s1.neighbour_hint.at.val := fun heq =>
            hsame (UScalar.eq_of_val_eq heq.symm)
          dsimp only
          rw [hfg]
          refine ⟨by omega, m, ?_, row⟩
          rw [nb_slice_val, hback, List.getElem?_set_ne hne]
          simpa [nb_slice_val] using hget

/-- `Link::destination_for_send` preserves `LinkCoherent` for both IPv4 and IPv6
next hops, updating at most `neighbour_hint` to a live resolved slot. -/
theorem destination_for_send_preserves_coherent {s s' : lm.State}
    {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (coh : LinkCoherent s)
    (h : Link.destination_for_send lm.mem s hop = ok (o, s')) :
    LinkCoherent s' := by
  cases hop with
  | V4 a =>
    obtain ⟨o', s1, edfs, facts⟩ :=
      LinkStationSend.destination_for_send_v4_spec lm.mem s s.neighbours.to_slice
        (by simp [link_places]) s.ipv4_broadcasts.to_slice rfl coh.used_le coh.hint_ok a
    obtain ⟨_, hframe, hhint', _⟩ := facts
    rw [edfs, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hnb : s1.neighbours = s.neighbours := by rw [hframe]
    have hnu : s1.neighbours_used = s.neighbours_used := by rw [hframe]
    refine ⟨by rw [hnb, hnu]; exact coh.used_le, by rw [hnb, hnu]; exact coh.tail_empty, ?_⟩
    intro hnz
    obtain ⟨n, hget, row⟩ := hhint' hnz
    have hat_lt8 : s1.neighbour_hint.at.val < s.neighbours.to_slice.length := by
      have ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
      exact hlt
    have hat_lt_u : s1.neighbour_hint.at.val < s1.neighbours_used.val := by
      rw [hnu]
      by_contra hge
      have hempty := (coh.tail_empty s1.neighbour_hint.at.val (by omega) hat_lt8 n hget).1
      rw [row.1] at hempty; cases hempty
    exact ⟨hat_lt_u, n, by rw [hnb]; exact hget, row⟩
  | V6 a =>
    cases destination_for_send_to_run lm.mem h with
    | kept _ _ => exact coh
    | remembered slotted place _ => exact absurd (destination_slot_v6_slot lm.mem slotted) place

end LinkLayerArp
