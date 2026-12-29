import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Effect.NeighboursMut
import LinkLayer.Effect.Constants
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.Broadcasts.Visit

/-! # IPv4 neighbour-hint coherence across directed-broadcast reconfiguration

`Link::set_ipv4_broadcasts` (clearing rows, forgetting a matching hint,
trimming empty rows) and `Link::neighbours_mut` keep `LinkCoherent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

/-! ## Part 4: Preservation across neighbour-mutating public entry points -/

private theorem trim_neighbours_loop_preserves {s : lm.State} {i iFinal : Usize}
    (hloop : TrimNeighboursLoopRun s.neighbours.to_slice i iFinal)
    (hi_le : i.val ≤ s.neighbours.val.length)
    (htail : ∀ j, i.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.failed.until = 0#u64)
    (hhint : s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < i.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) :
    iFinal.val ≤ s.neighbours.val.length ∧
    (∀ j, iFinal.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.failed.until = 0#u64) ∧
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
      (nb_index_bounds s.neighbours v last read).2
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

private theorem set_ipv4_broadcasts_loop_preserves {cur final : lm.State} {at_ : Usize}
    (hloop : SetIpv4BroadcastsLoopRun lm.mem cur at_ final)
    (coh : LinkCoherent cur) :
    LinkCoherent final := by
  classical
  have visits := LinkLayerBroadcasts.visits_of_run hloop
  clear hloop
  induction visits with
  | done _ => exact coh
  | @step cur final at_ next old rows inside there _ wrote _ ih =>
    have inside : at_.val < cur.neighbours_used.val := inside
    have below := (List.getElem?_eq_some_iff.mp there).1
    have size := (congrArg List.length wrote).trans List.length_set
    refine ih ⟨by simpa [size] using coh.used_le,
      fun j past high n here => ?_, fun live => ?_⟩
    · dsimp only at past here
      rw [nb_slice_val, wrote, List.getElem?_set_ne (by omega)] at here
      exact coh.tail_empty j past (by simpa [size] using high) n
        (by rw [slice_getElem_eq_array]; exact here)
    · dsimp only at live ⊢
      rw [nb_slice_val, wrote]
      by_cases broadcast : Link.broadcast_hop4 lm.mem cur old.address = ok true
      · rw [ite_eq_left broadcast] at live ⊢
        unfold forgottenHint at live ⊢
        by_cases named : cur.neighbour_hint.at = at_
        · rw [ite_eq_left named] at live
          exact absurd rfl live
        · rw [ite_eq_right named] at live ⊢
          obtain ⟨low, n, here, row⟩ := coh.hint_valid live
          rw [nb_slice_val] at here
          exact ⟨low, n, by rw [List.getElem?_set_ne fun eq => named (UScalar.eq_of_val_eq eq.symm)]; exact here, row⟩
      · rw [ite_eq_right broadcast] at live ⊢
        obtain ⟨low, n, here, row⟩ := coh.hint_valid live
        rw [nb_slice_val] at here
        by_cases named : at_.val = cur.neighbour_hint.at.val
        · obtain rfl := Option.some.inj (there.symm.trans (named ▸ here))
          refine ⟨low, _, by rw [← named, List.getElem?_set_self below], ?_⟩
          rcases LinkLayerBroadcasts.visited_cases cur old with ⟨_, is⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
          · rw [is]; exact row
          · exact absurd bad broadcast
          · exact absurd bad broadcast
        · exact ⟨low, n, by rw [List.getElem?_set_ne named]; exact here, row⟩

/-- Directed-broadcast reconfiguration (`Link::set_ipv4_broadcasts`) preserves
`LinkCoherent`, including clearing newly broadcast entries, forgetting a
matching hint, and trimming trailing empty entries. -/
theorem set_ipv4_broadcasts_preserves_coherent {s s' : lm.State}
    {broadcasts : Slice U32}
    (coh : LinkCoherent s)
    (h : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s') :
    LinkCoherent s' := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect lm.mem s broadcasts s').mp h
  have coh0 : LinkCoherent { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } :=
    coh.of_unchanged ⟨rfl, rfl, rfl⟩
  have coh1 : LinkCoherent w.afterLoop :=
    set_ipv4_broadcasts_loop_preserves run.loopRun coh0
  have htrim := (trim_neighbours_effect lm.mem w.afterLoop w.afterTrim).mp run.trimCall
  generalize htrimEq : w.afterTrim = afterTrim at htrim
  cases htrim with
  | @ok rows used' asRef hloop =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    have hused_le8 : w.afterLoop.neighbours_used.val ≤ w.afterLoop.neighbours.val.length := by
      have := coh1.used_le; rwa [table_len] at this
    have htail8 : ∀ j, w.afterLoop.neighbours_used.val ≤ j → j < w.afterLoop.neighbours.val.length →
        ∀ n, w.afterLoop.neighbours.val[j]? = some n → n.kept = .Empty ∧ n.failed.until = 0#u64 :=
      fun j hge hlt n hn => coh1.tail_empty j hge (by rw [table_len]; exact hlt) n
        (by rw [slice_getElem_eq_array]; exact hn)
    have hhint8 : w.afterLoop.neighbour_hint.until ≠ 0#u64 →
        w.afterLoop.neighbour_hint.at.val < w.afterLoop.neighbours_used.val ∧
        ∃ n, w.afterLoop.neighbours.val[w.afterLoop.neighbour_hint.at.val]? = some n ∧
          n.kept = .Resolved ∧ n.address = w.afterLoop.neighbour_hint.address ∧
          n.link = w.afterLoop.neighbour_hint.link ∧ n.until = w.afterLoop.neighbour_hint.until := by
      intro hnz
      obtain ⟨hlt, n, hget, row⟩ := coh1.hint_valid hnz
      exact ⟨hlt, n, by simpa [nb_slice_val] using hget, row⟩
    obtain ⟨hu', ht', hh'⟩ := trim_neighbours_loop_preserves hloop hused_le8 htail8 hhint8
    rw [run.outEq, htrimEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [table_len]; exact hu'
    · intro j hge hlt n hn
      rw [table_len] at hlt
      rw [slice_getElem_eq_array] at hn
      exact ht' j hge hlt n hn
    · intro hnz
      obtain ⟨hlt, n, hget, row⟩ := hh' hnz
      exact ⟨hlt, n, by simpa [nb_slice_val] using hget, row⟩

/-- Mutable slice access (`Link::neighbours_mut`) resets `neighbours_used` to
the full arena length and clears `neighbour_hint`, so `LinkCoherent` holds
regardless of any writes the caller makes to the returned slice. -/
theorem neighbours_mut_preserves_coherent {s : lm.State}
    {rows : Slice Neighbour} {back : Slice Neighbour → lm.State}
    (h : Link.neighbours_mut lm.mem s = ok (rows, back))
    (rows' : Slice Neighbour) (size : rows'.val.length = s.neighbours.val.length) :
    LinkCoherent (back rows') := by
  obtain ⟨count, asBack, len, rest⟩ := neighbours_mut_effect lm.mem h
  obtain ⟨asMut, backEq⟩ := rest
  rw [neighbours_len_eq, ok.injEq] at len
  subst len
  rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
  obtain ⟨-, rfl⟩ := asMut
  rw [backEq]
  have places := (congrArg List.length (s.neighbours.back_val rows' size)).trans size
  refine ⟨?_, ?_, ?_⟩
  · rw [table_len]; dsimp only; rw [places, nb_slice_len]
  · intro j hj_ge hj8
    rw [table_len] at hj8
    dsimp only at hj_ge hj8
    rw [nb_slice_len] at hj_ge
    omega
  · intro hnz
    exact absurd (show NeighbourHint.EMPTY.until = 0#u64 by simp [LinkEffect.empty_hint_eq]) hnz

end LinkLayerArp
