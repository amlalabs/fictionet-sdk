import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Effect.Arp
import LinkLayer.Effect.Learn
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

`Link::learn` (merge, lock, insert, eviction), `Link::arp`, `Link::owe`,
`Link::ask_at`, `Link::resolve4` and `Link::destination_for_send` keep
`LinkCoherent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

private theorem remember_neighbour_preserves_coherent {s s' : ArrayLink} {at_ : Usize}
    (hused_le : s.neighbours_used.val ≤ 8)
    (htail : ∀ j, s.neighbours_used.val ≤ j → j < 8 →
      ∀ n, s.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.failed.until = 0#u64)
    (hat_lt : at_.val < s.neighbours_used.val)
    (hres : ∀ n, s.neighbours.val[at_.val]? = some n → n.kept = .Resolved)
    (h : Link.remember_neighbour Mem s at_ = ok s') :
    LinkCoherent s' := by
  cases (remember_neighbour_effect Mem s s' at_).mp h with
  | @ok rows n asRef read =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    have hget : s.neighbours.val[at_.val]? = some n :=
      (LinkLayerResCap.slice_index_ok_bounds s.neighbours at_ n read).2
    refine ⟨by rw [slice_len_8]; exact hused_le, ?_, ?_⟩
    · intro j hge hlt m hm
      rw [slice_len_8] at hlt
      rw [slice_getElem_eq_array] at hm
      exact htail j hge hlt m hm
    · intro _
      exact And.intro hat_lt (Exists.intro n (And.intro (by simpa [Array.val_to_slice, hintOf] using hget)
        ⟨hres n hget, rfl, rfl, rfl⟩))

/-- `Link::learn` preserves `LinkCoherent` across merge, lock, insert, and eviction. -/
theorem learn_preserves_coherent {s s' : ArrayLink} {address : U32}
    {link : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool}
    (coh : LinkCoherent s)
    (h : Link.learn Mem s address link now insert announced = ok (merged, s')) :
    LinkCoherent s' := by
  have hused_le : s.neighbours_used.val ≤ 8 := by have := coh.used_le; rwa [slice_len_8] at this
  have htail : ∀ j, s.neighbours_used.val ≤ j → j < 8 →
      ∀ n, s.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.failed.until = 0#u64 :=
    fun j hge hlt n hn => coh.tail_empty j hge (by rw [slice_len_8]; exact hlt) n
      (by rw [slice_getElem_eq_array]; exact hn)
  cases (learn_effect Mem s address link now insert announced merged s').mp h with
  | group _ => exact coh
  | refused _ _ _ _ _ => exact coh
  | full _ _ _ _ _ forget _ _ => exact (FailureForgotten.of_run forget).coherent coh
  | @locked count at_ rows back n put _ _ _ _ asMut write _ =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨hlt8, hn_get, hback⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours at_ n put write
    have hsame : arrayMutBack s.neighbours (put n) = s.neighbours := by
      apply Std.Array.ext
      rw [hback n]
      apply List.ext_getElem?
      intro j
      by_cases hj : at_.val = j
      · subst hj
        rw [List.getElem?_set_self hlt8, hn_get]
      · rw [List.getElem?_set_ne hj]
    exact coh.of_unchanged ⟨hsame, rfl, rfl⟩
  | @merged count at_ rows back n put _ _ _ _ held asMut write _ rem =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨hlt8, hn_get, hback⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours at_ n put write
    have hat8 : at_.val < 8 := by rwa [nb_len_8] at hlt8
    rw [held_eq_spec, hn_get, ok.injEq, decide_eq_true_eq] at held
    have hat_lt_u : at_.val < s.neighbours_used.val := by
      by_contra hge
      have hempty := (htail at_.val (by omega) hat8 n hn_get).1
      rw [held.1] at hempty; cases hempty
    let n_upd : Neighbour := { n with link := link, «until» := learnUntil now s.keep_ms, updated := now }
    refine remember_neighbour_preserves_coherent (s := _) (by exact hused_le) ?_ (by exact hat_lt_u) ?_ rem
    · intro j hge hj8 m hm
      dsimp only at hge hm
      rw [hback n_upd, List.getElem?_set_ne (by omega)] at hm
      exact htail j hge hj8 m hm
    · intro m hm
      dsimp only at hm
      rw [hback n_upd, List.getElem?_set_self hlt8] at hm
      cases hm
      exact held.1
  | @added count at_ at1 used1 before rows back n put s₁ _ _ _ _ _ _ forget _ _ _ nextUsed asMut write rem =>
    have coh₁ := (FailureForgotten.of_run forget).coherent coh
    have hused_le : s₁.neighbours_used.val ≤ 8 := by simpa using coh₁.used_le
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨hlt8, _, hrows_val⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s₁.neighbours at1 n put write
    have hat1_8 : at1.val < 8 := by rwa [nb_len_8] at hlt8
    obtain ⟨u1, hu1, hu1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at1) (y := 1#usize) (by scalar_tac))
    rw [hu1, ok.injEq] at nextUsed
    subst nextUsed
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hu1_eq : u1.val = at1.val + 1 := by omega
    have hgu_le : (grownUsed s₁.neighbours_used u1).val ≤ 8 := by
      unfold grownUsed; split <;> omega
    have hgu_ge : s₁.neighbours_used.val ≤ (grownUsed s₁.neighbours_used u1).val := by
      unfold grownUsed; split
      · rename_i hgt; have : s₁.neighbours_used.val < u1.val := hgt; omega
      · exact le_refl _
    have hgu_gt : at1.val < (grownUsed s₁.neighbours_used u1).val := by
      unfold grownUsed; split
      · omega
      · rename_i hle; have : ¬ (s₁.neighbours_used.val < u1.val) := hle; omega
    let row := learnedRow n address link (learnUntil now s.keep_ms) now before.1 before.2
    have hnb_val : (arrayMutBack s₁.neighbours (put row)).val = s₁.neighbours.val.set at1.val row :=
      hrows_val row
    refine remember_neighbour_preserves_coherent (s := _) (by exact hgu_le) ?_ (by exact hgu_gt) ?_ rem
    · intro j hge hj8 m hm
      dsimp only at hge hm
      rw [hnb_val, List.getElem?_set_ne (by omega)] at hm
      exact coh₁.tail_empty j (by omega) (by simpa using hj8) m (by simpa [Array.val_to_slice] using hm)
    · intro m hm
      dsimp only at hm
      rw [hnb_val, List.getElem?_set_self hlt8] at hm
      cases hm
      rfl

theorem owe_preserves_coherent {s s' : ArrayLink} {owed : Owed} {b : Bool}
    (coh : LinkCoherent s) (h : Link.owe Mem s owed = ok (b, s')) :
    LinkCoherent s' :=
  coh.of_unchanged (owe_step_kept h).unchanged

/-- `Link::arp` preserves `LinkCoherent`. -/
theorem arp_preserves_coherent {s s' : ArrayLink} {now : U64} {p : Slice U8}
    (coh : LinkCoherent s)
    (h : Link.arp Mem s now p = ok s') :
    LinkCoherent s' := by
  cases (arp_effect Mem s now p s').mp h with
  | undecoded _ => exact coh
  | refused _ _ _ _ => exact coh
  | unaddressed _ _ _ _ _ => exact coh
  | badSender _ _ => exact coh
  | groupSender _ _ _ _ _ => exact coh
  | groupTarget _ _ _ _ _ _ => exact coh
  | elsewhere _ _ _ _ _ _ merge _ => exact learn_preserves_coherent coh merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have coh1 : LinkCoherent s1 := learn_preserves_coherent coh merge
    have coh2 : LinkCoherent s2 := by
      cases add with
      | merged => exact coh1
      | added hadd => exact learn_preserves_coherent coh1 hadd
    cases answer with
    | other _ _ => exact coh2
    | request _ howe => exact owe_preserves_coherent coh2 howe

theorem ask_at_preserves_coherent {s s' : ArrayLink} {at_ : U64}
    (coh : LinkCoherent s) (h : Link.ask_at Mem s at_ = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (ask_at_step_kept h).unchanged

/-- `Link::resolve4` preserves `LinkCoherent` across fresh allocation, expiry
reuse, eviction, and pending retry. -/
theorem resolve4_preserves_coherent {s s' : ArrayLink} {now : U64} {address : U32}
    (coh : LinkCoherent s)
    (h : Link.resolve4 Mem s now address = ok s') :
    LinkCoherent s' := by
  have hused_le : s.neighbours_used.val ≤ 8 := by have := coh.used_le; rwa [slice_len_8] at this
  have htail : ∀ j, s.neighbours_used.val ≤ j → j < 8 →
      ∀ n, s.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.failed.until = 0#u64 :=
    fun j hge hlt n hn => coh.tail_empty j hge (by rw [slice_len_8]; exact hlt) n
      (by rw [slice_getElem_eq_array]; exact hn)
  cases (resolve4_effect Mem s now address s').mp h with
  | group _ => exact coh
  | failed _ _ => exact coh
  | unaddressed _ _ _ => exact coh
  | held _ _ _ _ _ _ _ => exact coh
  | @full _ _ _ next _ _ _ _ _ _ _ _ _ _ ask =>
    have coh0 : LinkCoherent { s with arp_due := next } := coh.of_unchanged ⟨rfl, rfl, rfl⟩
    exact ask_at_preserves_coherent coh0 ask
  | @taken count at_ p _ _ _ _ _ _ _ tail =>
    cases tail with
    | noCredit _ _ _ _ => exact coh
    | @write rows rowsMut before n back put used1 ready s1 _ _ _ _ nextUsed forget asMut write _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨hp_lt8, _, hback⟩ :=
        LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours p n put write
      have hp8 : p.val < 8 := by rwa [nb_len_8] at hp_lt8
      obtain ⟨u1, hu1, hu1_val⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      rw [hu1, ok.injEq] at nextUsed
      subst nextUsed
      have h1v : (1#usize : Usize).val = 1 := rfl
      have hu1_eq : u1.val = p.val + 1 := by omega
      have hgu_le : (grownUsed s.neighbours_used u1).val ≤ 8 := by
        unfold grownUsed; split <;> omega
      have hgu_ge : s.neighbours_used.val ≤ (grownUsed s.neighbours_used u1).val := by
        unfold grownUsed; split
        · rename_i hgt; have : s.neighbours_used.val < u1.val := hgt; omega
        · exact le_refl _
      have hgu_gt : p.val < (grownUsed s.neighbours_used u1).val := by
        unfold grownUsed; split
        · omega
        · rename_i hle; have : ¬ (s.neighbours_used.val < u1.val) := hle; omega
      apply ask_at_preserves_coherent _ ask
      dsimp only [forgottenHintLink]
      refine ⟨by rw [slice_len_8]; exact hgu_le, ?_, ?_⟩
      · intro j hge hj8 m hm
        dsimp only at hge
        rw [slice_len_8] at hj8
        rw [slice_getElem_eq_array] at hm
        change (arrayMutBack s.neighbours (put _)).val[j]? = some m at hm
        rw [hback, List.getElem?_set_ne (by omega)] at hm
        exact htail j (by omega) hj8 m hm
      · intro hnz
        change (forgottenHint s.neighbour_hint p).until ≠ 0#u64 at hnz
        unfold forgottenHint at hnz
        by_cases hsame : s.neighbour_hint.at = p
        · rw [ite_eq_left hsame] at hnz
          exact absurd rfl hnz
        · rw [ite_eq_right hsame] at hnz
          obtain ⟨hlt_u, m, hget, row⟩ := coh.hint_valid hnz
          have hfg : forgottenHint s.neighbour_hint p = s.neighbour_hint := by
            unfold forgottenHint; rw [ite_eq_right hsame]
          have hne : p.val ≠ s.neighbour_hint.at.val := fun heq =>
            hsame (UScalar.eq_of_val_eq heq.symm)
          dsimp only
          rw [hfg]
          refine ⟨by omega, m, ?_, row⟩
          rw [Array.val_to_slice, hback, List.getElem?_set_ne hne]
          simpa [Array.val_to_slice] using hget

/-- `Link::destination_for_send` preserves `LinkCoherent` for both IPv4 and IPv6
next hops, updating at most `neighbour_hint` to a live resolved slot. -/
theorem destination_for_send_preserves_coherent {s s' : ArrayLink}
    {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (coh : LinkCoherent s)
    (h : Link.destination_for_send Mem s hop = ok (o, s')) :
    LinkCoherent s' := by
  cases hop with
  | V4 a =>
    obtain ⟨o', s1, edfs, facts⟩ :=
      LinkStationSend.destination_for_send_v4_spec Mem s s.neighbours.to_slice
        (by simp [array_as_ref_eq]) s.ipv4_broadcasts.to_slice rfl coh.used_le coh.hint_ok a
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
    cases destination_for_send_to_run Mem h with
    | kept _ _ => exact coh
    | remembered slotted place _ => exact absurd (destination_slot_v6_slot Mem slotted) place

end LinkLayerArp
