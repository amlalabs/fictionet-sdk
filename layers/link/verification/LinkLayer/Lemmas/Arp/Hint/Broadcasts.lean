import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Effect.NeighboursMut
import LinkLayer.Effect.Constants
import LinkLayer.Lemmas.ResCap.Helpers

/-! # IPv4 neighbour-hint coherence across directed-broadcast reconfiguration

`Link::set_ipv4_broadcasts` (clearing rows, forgetting a matching hint,
trimming empty rows) and `Link::neighbours_mut` keep `LinkCoherent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

/-! ## Part 4: Preservation across neighbour-mutating public entry points -/

private theorem trim_neighbours_loop_preserves {s : ArrayLink} {i iFinal : Usize}
    (hloop : TrimNeighboursLoopRun s.neighbours.to_slice i iFinal)
    (hi_le : i.val ≤ 8)
    (htail : ∀ j, i.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.until = 0#u64)
    (hhint : s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < i.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) :
    iFinal.val ≤ 8 ∧
    (∀ j, iFinal.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.until = 0#u64) ∧
    (s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < iFinal.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) := by
  induction hloop with
  | zero => exact ⟨hi_le, htail, hhint⟩
  | stopNonEmpty _ _ _ _ => exact ⟨hi_le, htail, hhint⟩
  | stopCooldown _ _ _ _ _ => exact ⟨hi_le, htail, hhint⟩
  | @step i iPrev iFinal last nz sub read empty untilZero rest ih =>
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun hz => nz (UScalar.eq_of_val_eq hz)
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hv, ok.injEq] at sub
    subst sub
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hip_val : v.val = i.val - 1 := by omega
    have hread_get : s.neighbours.val[v.val]? = some last :=
      (LinkLayerResCap.slice_index_ok_bounds s.neighbours v last read).2
    refine ih (by omega) ?_ ?_
    · intro j hj_ge hj8 n hn
      by_cases hje : j = v.val
      · subst hje
        rw [hread_get] at hn
        cases hn
        exact ⟨empty, untilZero⟩
      · exact htail j (by omega) hj8 n hn
    · intro hnz
      obtain ⟨hlt, n, hget, row⟩ := hhint hnz
      have hne : s.neighbour_hint.at.val ≠ v.val := by
        intro heq
        rw [heq, hread_get] at hget
        cases hget
        have hres := row.1
        rw [empty] at hres
        cases hres
      exact ⟨by omega, n, hget, row⟩

private theorem set_ipv4_broadcasts_loop_preserves {cur final : ArrayLink} {at_ : Usize}
    (hloop : SetIpv4BroadcastsLoopRun Mem cur at_ final)
    (coh : LinkCoherent cur) :
    LinkCoherent final := by
  induction hloop with
  | done _ => exact coh
  | @clear cur mid final at_ atNext s sMut sUpd back entry hlt href hidx _ hforget hmut hupd _ rest ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut cur.neighbours = ok (sMut, back) at hmut
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hmut
    obtain ⟨rfl, rfl⟩ := hmut
    have hat_lt8 : at_.val < 8 := by
      have h1 : at_.val < cur.neighbours_used.val := hlt
      have h2 := coh.used_le
      rw [slice_len_8] at h2
      omega
    obtain ⟨sUpd', hupd', hupd_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec cur.neighbours.to_slice at_ NO_NEIGHBOUR
        (by rw [slice_len_8]; exact hat_lt8))
    rw [hupd', ok.injEq] at hupd
    subst hupd
    have hbuf : sUpd'.val = cur.neighbours.val.set at_.val NO_NEIGHBOUR := by
      rw [hupd_eq, slice_set_val, Array.val_to_slice]
    have hnb_val : (arrayMutBack cur.neighbours sUpd').val =
        cur.neighbours.val.set at_.val NO_NEIGHBOUR := by
      rw [arrayMutBack_val cur.neighbours sUpd' (by rw [hbuf, List.length_set, cur.neighbours.property]), hbuf]
    apply ih
    dsimp only [forgottenHintLink]
    refine ⟨?_, ?_, ?_⟩
    · rw [slice_len_8]
      have h2 := coh.used_le
      rw [slice_len_8] at h2
      exact h2
    · intro j hj_ge hj8 n hn
      dsimp only at hj_ge
      rw [slice_len_8] at hj8
      rw [slice_getElem_eq_array] at hn
      change (arrayMutBack cur.neighbours sUpd').val[j]? = some n at hn
      rw [hnb_val] at hn
      have h1 : at_.val < cur.neighbours_used.val := hlt
      have hne : at_.val ≠ j := by omega
      rw [List.getElem?_set_ne hne] at hn
      exact coh.tail_empty j hj_ge (by rw [slice_len_8]; exact hj8) n
        (by rw [slice_getElem_eq_array]; exact hn)
    · intro hnz
      change (forgottenHint cur.neighbour_hint at_).until ≠ 0#u64 at hnz
      unfold forgottenHint at hnz
      by_cases hsame : cur.neighbour_hint.at = at_
      · rw [ite_eq_left hsame] at hnz
        exact absurd rfl hnz
      · rw [ite_eq_right hsame] at hnz
        obtain ⟨hlt_u, n, hget, row⟩ := coh.hint_valid hnz
        have hne : at_.val ≠ cur.neighbour_hint.at.val := fun heq =>
          hsame (UScalar.eq_of_val_eq heq.symm)
        have hfg : forgottenHint cur.neighbour_hint at_ = cur.neighbour_hint := by
          unfold forgottenHint; rw [ite_eq_right hsame]
        dsimp only
        rw [hfg]
        refine ⟨hlt_u, n, ?_, row⟩
        rw [Array.val_to_slice, hnb_val, List.getElem?_set_ne hne]
        simpa [Array.val_to_slice] using hget
  | keep _ _ _ _ _ _ ih => exact ih coh

/-- Directed-broadcast reconfiguration (`Link::set_ipv4_broadcasts`) preserves
`LinkCoherent`, including clearing newly broadcast entries, forgetting a
matching hint, and trimming trailing empty entries. -/
theorem set_ipv4_broadcasts_preserves_coherent {s s' : ArrayLink}
    {broadcasts : Slice U32}
    (coh : LinkCoherent s)
    (h : Link.set_ipv4_broadcasts Mem s broadcasts = ok s') :
    LinkCoherent s' := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect Mem s broadcasts s').mp h
  have coh0 : LinkCoherent { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } :=
    coh.of_unchanged ⟨rfl, rfl, rfl⟩
  have coh1 : LinkCoherent w.afterLoop :=
    set_ipv4_broadcasts_loop_preserves run.loopRun coh0
  have htrim := (trim_neighbours_effect Mem w.afterLoop w.afterTrim).mp run.trimCall
  generalize htrimEq : w.afterTrim = afterTrim at htrim
  cases htrim with
  | @ok rows used' asRef hloop =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    have hused_le8 : w.afterLoop.neighbours_used.val ≤ 8 := by
      have := coh1.used_le; rwa [slice_len_8] at this
    have htail8 : ∀ j, w.afterLoop.neighbours_used.val ≤ j → j < 8 →
        ∀ n, w.afterLoop.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.until = 0#u64 :=
      fun j hge hlt n hn => coh1.tail_empty j hge (by rw [slice_len_8]; exact hlt) n
        (by rw [slice_getElem_eq_array]; exact hn)
    have hhint8 : w.afterLoop.neighbour_hint.until ≠ 0#u64 →
        w.afterLoop.neighbour_hint.at.val < w.afterLoop.neighbours_used.val ∧
        ∃ n, w.afterLoop.neighbours.val[w.afterLoop.neighbour_hint.at.val]? = some n ∧
          n.kept = .Resolved ∧ n.address = w.afterLoop.neighbour_hint.address ∧
          n.link = w.afterLoop.neighbour_hint.link ∧ n.until = w.afterLoop.neighbour_hint.until := by
      intro hnz
      obtain ⟨hlt, n, hget, row⟩ := coh1.hint_valid hnz
      exact ⟨hlt, n, by simpa [Array.val_to_slice] using hget, row⟩
    obtain ⟨hu', ht', hh'⟩ := trim_neighbours_loop_preserves hloop hused_le8 htail8 hhint8
    rw [run.outEq, htrimEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [slice_len_8]; exact hu'
    · intro j hge hlt n hn
      rw [slice_len_8] at hlt
      rw [slice_getElem_eq_array] at hn
      exact ht' j hge hlt n hn
    · intro hnz
      obtain ⟨hlt, n, hget, row⟩ := hh' hnz
      exact ⟨hlt, n, by simpa [Array.val_to_slice] using hget, row⟩

/-- Mutable slice access (`Link::neighbours_mut`) resets `neighbours_used` to
the full arena length and clears `neighbour_hint`, so `LinkCoherent` holds
regardless of any writes the caller makes to the returned slice. -/
theorem neighbours_mut_preserves_coherent {s : ArrayLink}
    {rows : Slice Neighbour} {back : Slice Neighbour → ArrayLink}
    (h : Link.neighbours_mut Mem s = ok (rows, back))
    (rows' : Slice Neighbour) (_hlen : rows'.length = 8) :
    LinkCoherent (back rows') := by
  obtain ⟨count, asBack, len, rest⟩ := neighbours_mut_effect Mem h
  obtain ⟨asMut, backEq⟩ := rest
  rw [neighbours_len_eq, ok.injEq] at len
  subst len
  rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
  obtain ⟨-, rfl⟩ := asMut
  rw [backEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [slice_len_8]; dsimp only; decide
  · intro j hj_ge hj8
    rw [slice_len_8] at hj8
    dsimp only at hj_ge
    have h8 : (8#usize : Usize).val = 8 := rfl
    omega
  · intro hnz
    exact absurd (show NeighbourHint.EMPTY.until = 0#u64 by simp [LinkEffect.empty_hint_eq]) hnz

end LinkLayerArp
