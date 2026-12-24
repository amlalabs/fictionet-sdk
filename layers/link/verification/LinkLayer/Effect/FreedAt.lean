import LinkLayer.Effect.Pending
import CoreProofs.Lemmas.Loop.For
import Library
import LinkLayer.Effect.WhenReadyAt
import LinkLayer.Effect.SpacedFrom

/-! # `Link::freed_at`, the one place proofs read it

`freed_at` answers the earliest time a place of the ARP cache frees, when
none is free now, for a lookup of this host's: the least, over the places,
of the time each frees. An unresolved place frees once its remaining
requests have gone, a second apart from when the next may go
(`Link::ready_at`), and the failed resolution's hold has ended; a failed
resolution's place once a second has passed since the last request for its
address and its hold has run out; a place with a link address once a second
has passed since the last request for its address (a lookup of this host's
may then take it, call 6).

`freed_at_effect` states a run as `FreedAtRun`, the fold of `FreedAtStep`
over the places (`Loop.LoopFold`). It is the only proof that unfolds
`Link.freed_at` or names its loop. `heldUntil` is the time a failed
resolution's place frees, and `lower` the fold's minimum. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The earlier of `free` and `earliest`, `earliest` on a tie. -/
def lower (free earliest : U64) : U64 := if free < earliest then free else earliest

/-- When a failed resolution's place frees: a second after the last request
for its address, and not before `n.until`. -/
noncomputable def heldUntil (n : Neighbour) : U64 :=
  if n.until > whenReadyAt n.asked RETRY_MS then n.until else whenReadyAt n.asked RETRY_MS

/-- The requests an unresolved place has left, as a `u64`. -/
def attemptsLeft (n : Neighbour) : U64 :=
  core.convert.num.FromU64U8.from (core.num.U8.saturating_sub ARP_ATTEMPTS n.sent)

/-- What one place does to the earliest time: an unresolved place frees
`attemptsLeft n` seconds and the configured hold (`unreachable_ms`) after
it may next be asked for, a
failed resolution's at `heldUntil n`, a held one once spaced. -/
inductive FreedAtStep (s : Link M A N O N6 R6 D6 Ow OU) (rows : Slice Neighbour) :
    Usize → U64 → U64 → Prop
  | unresolved {at_ : Usize} {earliest ready retries : U64} {n : Neighbour}
      (read : Slice.index_usize rows at_ = ok n) (kept : isPending n.kept)
      (readyAt : Link.ready_at mem s at_ = ok ready)
      (retry : attemptsLeft n * RETRY_MS = ok retries) :
      FreedAtStep s rows at_ earliest (lower (core.num.U64.saturating_add
        (core.num.U64.saturating_add ready retries) s.unreachable_ms) earliest)
  | empty {at_ : Usize} {earliest : U64} {n : Neighbour}
      (read : Slice.index_usize rows at_ = ok n) (kept : n.kept = .Empty) :
      FreedAtStep s rows at_ earliest (lower (heldUntil n) earliest)
  | resolved {at_ : Usize} {earliest : U64} {n : Neighbour}
      (read : Slice.index_usize rows at_ = ok n) (kept : n.kept = .Resolved) :
      FreedAtStep s rows at_ earliest (lower (whenReadyAt n.asked RETRY_MS) earliest)

/-- The effect relation of `Link::freed_at`: the places read, and the fold
of `FreedAtStep` over them from `u64::MAX`. -/
inductive FreedAtRun (s : Link M A N O N6 R6 D6 Ow OU) : U64 → Prop
  | scan {rows : Slice Neighbour} {r : U64}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (fold : Loop.LoopFold (Slice.len rows) (FreedAtStep mem s rows) 0#usize core.num.U64.MAX r) :
      FreedAtRun s r

private abbrev freedLoop (s : Link M A N O N6 R6 D6 Ow OU) (rows : Slice Neighbour) (earliest : U64)
    (at_ : Usize) : Result U64 :=
  Link.freed_at_loop mem s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
    s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms
    s.unreachable_ms s.resolution_serial s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len
    s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral rows earliest at_

private theorem lower_eq (free earliest : U64) :
    (if free < earliest then ok free else ok earliest : Result U64) = ok (lower free earliest) := by
  unfold lower
  split <;> rfl

private theorem held_eq (n : Neighbour) :
    (if (true && decide (n.until > whenReadyAt n.asked RETRY_MS)) = true then ok n.until
      else ok (whenReadyAt n.asked RETRY_MS) : Result U64) = ok (heldUntil n) := by
  unfold heldUntil
  by_cases later : n.until > whenReadyAt n.asked RETRY_MS
  · rw [ite_eq_left (by simp [later]), ite_eq_left later]
  · rw [ite_eq_right (by simp [later]), ite_eq_right later]

private theorem spaced_ite (n : Neighbour) :
    (if (false && decide (n.until > whenReadyAt n.asked RETRY_MS)) = true then ok n.until
      else ok (whenReadyAt n.asked RETRY_MS) : Result U64) = ok (whenReadyAt n.asked RETRY_MS) := by
  rw [ite_eq_right (by simp)]

/-- One iteration of the loop: below the bound, one `FreedAtStep` and on
from the next place. -/
private theorem freed_loop_step (s : Link M A N O N6 R6 D6 Ow OU) (rows : Slice Neighbour)
    (earliest : U64) (at_ at1 : Usize) (r : U64)
    (below : at_.val < (Slice.len rows).val) (inc : at_ + 1#usize = ok at1) :
    freedLoop mem s rows earliest at_ = ok r ↔
      ∃ earliest', FreedAtStep mem s rows at_ earliest earliest' ∧
        freedLoop mem s rows earliest' at1 = ok r := by
  have lt : at_ < Slice.len rows := below
  unfold freedLoop
  rw [Link.freed_at_loop.eq_1, ite_eq_left lt]
  constructor
  · intro h
    obtain ⟨n, read, h⟩ := Library.bind_ok_inv h
    rw [LinkLayerArp.spaced_from_eq, Std.bind_ok] at h
    cases kept : n.kept with
    | Wanted | Unresolved =>
      simp only [pending_eq, kept, isPending, Std.bind_ok, ↓reduceIte] at h
      obtain ⟨free, timed, h⟩ := Library.bind_ok_inv h
      simp only [lift, Std.bind_ok] at timed
      obtain ⟨retries, retry, timed⟩ := Library.bind_ok_inv timed
      obtain ⟨ready, readyAt, timed⟩ := Library.bind_ok_inv timed
      cases Result.ok_injective timed
      rw [lower_eq, Std.bind_ok, inc, Std.bind_ok] at h
      exact ⟨_, .unresolved read (by rw [kept]; rfl) readyAt retry, h⟩
    | Empty =>
      simp only [pending_eq, kept, isPending, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      rw [held_eq, Std.bind_ok, lower_eq, Std.bind_ok, inc, Std.bind_ok] at h
      exact ⟨_, .empty read kept, h⟩
    | Resolved =>
      simp only [pending_eq, kept, isPending, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      rw [spaced_ite, Std.bind_ok, lower_eq, Std.bind_ok, inc, Std.bind_ok] at h
      exact ⟨_, .resolved read kept, h⟩
  · rintro ⟨earliest', step, rest⟩
    cases step with
    | unresolved read kept readyAt retry =>
      rw [read, Std.bind_ok, LinkLayerArp.spaced_from_eq, Std.bind_ok]
      simp only [pending_eq, kept, Std.bind_ok, ↓reduceIte]
      simp only [lift, Std.bind_ok]
      unfold attemptsLeft at retry
      rw [retry, Std.bind_ok]
      erw [readyAt, Std.bind_ok]
      rw [Std.bind_ok, lower_eq, Std.bind_ok, inc, Std.bind_ok]
      exact rest
    | empty read kept =>
      rw [read, Std.bind_ok, LinkLayerArp.spaced_from_eq, Std.bind_ok]
      simp only [pending_eq, kept, isPending, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      rw [held_eq, Std.bind_ok, lower_eq, Std.bind_ok, inc, Std.bind_ok]
      exact rest
    | resolved read kept =>
      rw [read, Std.bind_ok, LinkLayerArp.spaced_from_eq, Std.bind_ok]
      simp only [pending_eq, kept, isPending, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      rw [spaced_ite, Std.bind_ok, lower_eq, Std.bind_ok, inc, Std.bind_ok]
      exact rest

private theorem freed_loop_done (s : Link M A N O N6 R6 D6 Ow OU) (rows : Slice Neighbour)
    (earliest : U64) (at_ : Usize) (r : U64) (past : ¬ at_.val < (Slice.len rows).val) :
    freedLoop mem s rows earliest at_ = ok r ↔ r = earliest := by
  have ge : ¬ at_ < Slice.len rows := past
  unfold freedLoop
  rw [Link.freed_at_loop.eq_1, ite_eq_right ge]
  exact ⟨fun h => (Result.ok_injective h).symm, fun h => by rw [h]⟩

theorem freed_at_effect (s : Link M A N O N6 R6 D6 Ow OU) (r : U64) :
    Link.freed_at mem s = ok r ↔ FreedAtRun mem s r := by
  have loop := fun rows => Loop.loopFold_iff (fun earliest at_ => freedLoop mem s rows earliest at_)
    (Slice.len rows) (FreedAtStep mem s rows)
    (fun earliest at_ r past => freed_loop_done mem s rows earliest at_ r past)
    (fun earliest at_ at1 r below inc => freed_loop_step mem s rows earliest at_ at1 r below inc)
  constructor
  · intro h
    unfold Link.freed_at at h
    obtain ⟨rows, asRef, h⟩ := Library.bind_ok_inv h
    exact .scan asRef ((loop rows 0#usize core.num.U64.MAX r).mp h)
  · rintro (⟨asRef, fold⟩)
    unfold Link.freed_at
    rw [asRef, Std.bind_ok]
    exact (loop _ 0#usize core.num.U64.MAX r).mpr fold

end LinkEffect
