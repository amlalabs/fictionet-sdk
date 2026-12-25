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
(`Link::ready_at`), and not while the hold of the failure it remembers runs;
any other place once a second has passed since the last request for its
address (a lookup of this host's may then take one with a link address,
call 6).

`freed_at_effect` states a run as `FreedAtRun`, the fold of `FreedAtStep`
over the places (`Loop.LoopFold`). It is the only proof that unfolds
`Link.freed_at` or names its loop. `lower` is the fold's minimum. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The earlier of `free` and `earliest`, `earliest` on a tie. -/
def lower (free earliest : U64) : U64 := if free < earliest then free else earliest

/-- When an unresolved place frees whose last request is a second old at `spent`: then, and not
while the hold of the failure it remembers runs. -/
def failsAt (n : Neighbour) (spent : U64) : U64 := if n.failed.until > spent then n.failed.until else spent

/-- The requests an unresolved place has left, as a `u64`. -/
def attemptsLeft (n : Neighbour) : U64 :=
  core.convert.num.FromU64U8.from (core.num.U8.saturating_sub ARP_ATTEMPTS n.sent)

/-- What one place does to the earliest time: an unresolved place frees
`attemptsLeft n` seconds after it may next be asked for, not before the hold
of the failure it remembers is over (`failsAt`), any other once spaced. -/
inductive FreedAtStep (s : Link M A N O N6 R6 D6 Ow OU) (rows : Slice Neighbour) :
    Usize → U64 → U64 → Prop
  | unresolved {at_ : Usize} {earliest ready retries : U64} {n : Neighbour}
      (read : Slice.index_usize rows at_ = ok n) (kept : isPending n.kept)
      (readyAt : Link.ready_at mem s at_ = ok ready)
      (retry : attemptsLeft n * RETRY_MS = ok retries) :
      FreedAtStep s rows at_ earliest (lower (failsAt n (core.num.U64.saturating_add ready retries)) earliest)
  | settled {at_ : Usize} {earliest : U64} {n : Neighbour}
      (read : Slice.index_usize rows at_ = ok n) (kept : isPending n.kept = false) :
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

private theorem fails_eq (n : Neighbour) (spent : U64) :
    (if n.failed.until > spent then ok n.failed.until else ok spent : Result U64) = ok (failsAt n spent) := by
  unfold failsAt
  split <;> rfl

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
    rw [pending_eq, Std.bind_ok] at h
    cases kept : isPending n.kept with
    | true =>
      simp only [kept, ↓reduceIte] at h
      obtain ⟨free, timed, h⟩ := Library.bind_ok_inv h
      simp only [lift, Std.bind_ok] at timed
      obtain ⟨retries, retry, timed⟩ := Library.bind_ok_inv timed
      obtain ⟨ready, readyAt, timed⟩ := Library.bind_ok_inv timed
      rw [fails_eq] at timed
      cases Result.ok_injective timed
      rw [lower_eq, Std.bind_ok, inc, Std.bind_ok] at h
      exact ⟨_, .unresolved read kept readyAt retry, h⟩
    | false =>
      simp only [kept, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      rw [lower_eq, Std.bind_ok, inc, Std.bind_ok] at h
      exact ⟨_, .settled read kept, h⟩
  · rintro ⟨earliest', step, rest⟩
    cases step with
    | unresolved read kept readyAt retry =>
      rw [read, Std.bind_ok, LinkLayerArp.spaced_from_eq, Std.bind_ok]
      simp only [pending_eq, kept, Std.bind_ok, ↓reduceIte]
      simp only [lift, Std.bind_ok]
      unfold attemptsLeft at retry
      rw [retry, Std.bind_ok]
      erw [readyAt, Std.bind_ok]
      rw [fails_eq, Std.bind_ok, lower_eq, Std.bind_ok, inc, Std.bind_ok]
      exact rest
    | settled read kept =>
      rw [read, Std.bind_ok, LinkLayerArp.spaced_from_eq, Std.bind_ok]
      simp only [pending_eq, kept, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      rw [lower_eq, Std.bind_ok, inc, Std.bind_ok]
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
