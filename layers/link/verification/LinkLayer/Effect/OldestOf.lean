import CoreProofs.Lemmas.Loop.For
import Library
import LinkLayer.Effect.SameOrigin
import LinkLayer.Effect.Spaced

/-! # `Link::oldest_of`, the one place proofs read it

`oldest_of` answers, among the places that hold a link address made by
`origin` and no ARP request went for within the last second, the one whose
link address was updated longest ago (the least `until`), the first of
equals; the number of places for none. Its loop carries the best place and
its `until` and answers the place (`Loop.loopFoldOut_iff`).

`oldest_of_effect` states it; this is the only file that unfolds it or
names its loop. `givesWay` is the test of one place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- Whether the row `n` may give its place to an address made by `origin` at
`now`: it holds a link address made by `origin`, and no ARP request went for
its address within the last second. -/
def givesWay (n : Neighbour) (origin : Origin) (now : U64) : Bool :=
  ((match n.kept with | .Resolved => true | _ => false) &&
    sameOrigin n.origin origin) && spacedNow n.asked now

/-- What a row that gives way holds: a link address made by `origin`, and no
ARP request for its address within the last second. -/
structure GivesWay (n : Neighbour) (origin : Origin) (now : U64) : Prop where
  resolved : n.kept = .Resolved
  made : n.origin = origin
  spaced : spacedNow n.asked now = true

theorem givesWay_true {n : Neighbour} {origin : Origin} {now : U64}
    (h : givesWay n origin now = true) : GivesWay n origin now := by
  unfold givesWay at h
  have parts : n.kept = .Resolved ∧ n.origin = origin ∧ spacedNow n.asked now = true := by
    cases kept : n.kept <;> cases made : n.origin <;> cases origin <;> simp_all [sameOrigin]
  obtain ⟨resolved, made, spaced⟩ := parts
  exact ⟨resolved, made, spaced⟩

/-- Whether the row `n` at `at_` replaces the best so far (`best`, with
`until` `bestUntil`; `count` for none). -/
def replacesBest (n : Neighbour) (origin : Origin) (now : U64) (count best : Usize)
    (bestUntil : U64) : Bool :=
  givesWay n origin now && (decide (best = count) || decide (n.until < bestUntil))

/-- What one place does to the best so far. -/
inductive OldestStep (rows : Slice Neighbour) (now : U64) (origin : Origin) (count : Usize) :
    Usize → Usize × U64 → Usize × U64 → Prop
  | take {at_ best : Usize} {bestUntil : U64} {n : Neighbour}
      (read : Slice.index_usize rows at_ = ok n)
      (replaces : replacesBest n origin now count best bestUntil = true) :
      OldestStep rows now origin count at_ (best, bestUntil) (at_, n.until)
  | keep {at_ best : Usize} {bestUntil : U64} {n : Neighbour}
      (read : Slice.index_usize rows at_ = ok n)
      (stays : replacesBest n origin now count best bestUntil = false) :
      OldestStep rows now origin count at_ (best, bestUntil) (best, bestUntil)

/-- The effect relation of `Link::oldest_of`: the places read, and the fold
of `OldestStep` over them from none. -/
inductive OldestOfRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (origin : Origin) : Usize → Prop
  | scan {rows : Slice Neighbour} {last : Usize × U64}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (fold : Loop.LoopFold (Slice.len rows) (OldestStep rows now origin (Slice.len rows)) 0#usize
        (Slice.len rows, core.num.U64.MAX) last) :
      OldestOfRun s now origin last.1

private abbrev oldestLoop (now : U64) (origin : Origin) (rows : Slice Neighbour) (count : Usize)
    (acc : Usize × U64) (at_ : Usize) : Result Usize :=
  Link.oldest_of_loop now origin rows count acc.1 acc.2 at_

private theorem oldest_loop_done (now : U64) (origin : Origin) (rows : Slice Neighbour)
    (count : Usize) (acc : Usize × U64) (at_ r : Usize) (past : ¬ at_.val < count.val) :
    oldestLoop now origin rows count acc at_ = ok r ↔ r = acc.1 := by
  have ge : ¬ at_ < count := past
  unfold oldestLoop
  rw [Link.oldest_of_loop.eq_1, ite_eq_right ge]
  exact ⟨fun h => (Result.ok_injective h).symm, fun h => by rw [h]⟩

private theorem oldest_loop_step (now : U64) (origin : Origin) (rows : Slice Neighbour)
    (count : Usize) (acc : Usize × U64) (at_ at1 r : Usize)
    (below : at_.val < count.val) (inc : at_ + 1#usize = ok at1) :
    oldestLoop now origin rows count acc at_ = ok r ↔
      ∃ acc', OldestStep rows now origin count at_ acc acc' ∧
        oldestLoop now origin rows count acc' at1 = ok r := by
  obtain ⟨best, bestUntil⟩ := acc
  have lt : at_ < count := below
  unfold oldestLoop
  rw [Link.oldest_of_loop.eq_1, ite_eq_left lt]
  constructor
  · intro h
    obtain ⟨n, read, h⟩ := Library.bind_ok_inv h
    cases kept : n.kept
    all_goals
      simp only [kept, Std.bind_ok, same_origin_eq, spaced_eq] at h
      split at h
      · rename_i c
        simp only [Std.bind_ok, uncurry_apply_pair, inc] at h
        exact ⟨_, .take read (by revert c; simp [replacesBest, givesWay, kept]), h⟩
      · rename_i c
        simp only [Std.bind_ok, uncurry_apply_pair, inc] at h
        exact ⟨_, .keep read (by revert c; simp [replacesBest, givesWay, kept]), h⟩
  · rintro ⟨acc', step, rest⟩
    cases step with
    | @take b bu n read replaces =>
      rw [read, Std.bind_ok]
      cases kept : n.kept
      all_goals
        simp only [Std.bind_ok, same_origin_eq, spaced_eq]
        split
        · simp only [Std.bind_ok, uncurry_apply_pair, inc]
          exact rest
        · rename_i c
          exfalso
          apply c
          revert replaces
          simp [replacesBest, givesWay, kept]
    | @keep b bu n read stays =>
      rw [read, Std.bind_ok]
      cases kept : n.kept
      all_goals
        simp only [Std.bind_ok, same_origin_eq, spaced_eq]
        split
        · rename_i c
          exfalso
          have back : replacesBest n origin now count best bestUntil = true := by
            revert c
            simp [replacesBest, givesWay, kept]
          rw [stays] at back
          exact Bool.false_ne_true back
        · simp only [Std.bind_ok, uncurry_apply_pair, inc]
          exact rest

theorem oldest_of_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (origin : Origin) (r : Usize) :
    Link.oldest_of mem s now origin = ok r ↔ OldestOfRun mem s now origin r := by
  have loop := fun rows => Loop.loopFoldOut_iff (oldestLoop now origin rows (Slice.len rows))
    (Slice.len rows) (OldestStep rows now origin (Slice.len rows)) Prod.fst
    (fun acc at_ r past => oldest_loop_done now origin rows (Slice.len rows) acc at_ r past)
    (fun acc at_ at1 r below inc =>
      oldest_loop_step now origin rows (Slice.len rows) acc at_ at1 r below inc)
  constructor
  · intro h
    unfold Link.oldest_of at h
    obtain ⟨rows, asRef, h⟩ := Library.bind_ok_inv h
    obtain ⟨last, fold, rfl⟩ := (loop rows 0#usize (Slice.len rows, core.num.U64.MAX) r).mp h
    exact .scan asRef fold
  · rintro (⟨asRef, fold⟩)
    unfold Link.oldest_of
    rw [asRef, Std.bind_ok]
    exact (loop _ 0#usize _ _).mpr ⟨_, fold, rfl⟩

/-- It reads the ARP table alone. -/
theorem oldest_of_same {s t : Link M A N O N6 R6 D6 Ow OU} (rows : t.neighbours = s.neighbours)
    (now : U64) (origin : Origin) : Link.oldest_of mem t now origin = Link.oldest_of mem s now origin := by
  unfold Link.oldest_of
  rw [rows]

end LinkEffect
