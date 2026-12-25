import Library
import FictionetLayerLink
import LinkLayer.Effect.Discovery.Confirmed

/-! # `discovery::Link::apply6`, the one place proofs read it

`apply6` applies one Neighbor Discovery step (RFC 4861 Appendix C) to the
neighbor cache: it drops the default router when the step says so, fails
address resolution when the queued packets are unreachable, and otherwise
writes the entry the step produced into the cache. With no entry it clears
the row of the address, if there is one. With an entry it updates the row of
the address, or takes a free or replaceable row (`claim_of` + `nd::Nd::victim`)
for an address the cache does not hold, gives up the evicted row
(`give_up_place`), notes its spacing (`note_ns_evicted`), and hands the new row
to `finish_apply6`.

`apply6_effect` states what a run does as `Apply6Run`, one constructor per
outcome, each naming the calls the run makes with the other translated
functions and what they answered. It is the only proof that unfolds
`discovery.Link.apply6`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-! ## The values the body computes inline -/

/-- Whether the step removes the default router. -/
def apply6Removes : nd.Routers → Bool
  | .Keep => false
  | .Remove => true

/-- Whether the step asks for a Neighbor Solicitation. -/
def apply6Solicits : nd.Solicit → Bool
  | .Nothing => false
  | .Multicast => true
  | .Unicast => true

/-- Whether the new entry is REACHABLE. -/
def apply6IsReachable : nd.Reach → Bool
  | .Reachable => true
  | _ => false

/-- The row `moved`: it is fresh, it had failed, or the entry changed state. -/
def apply6Moved (fresh : Bool) (before : nd.Neighbour6) (same : Bool) : Bool :=
  fresh || before.failed || !same

private def isIncomplete : nd.Reach → Bool
  | .Incomplete => true
  | _ => false

/-- An exhausted serial only blocks a new incomplete episode. -/
def apply6Exhausted (serial : U64) (reach : nd.Reach) (moved : Bool) : Bool :=
  decide (serial = core.num.U64.MAX) && moved && isIncomplete reach

theorem apply6Exhausted_eq_false (serial : U64) (reach : nd.Reach) (moved : Bool) :
    apply6Exhausted serial reach moved = false ↔
      (reach = .Incomplete → moved = true → serial ≠ core.num.U64.MAX) := by
  cases reach <;> cases moved <;> simp [apply6Exhausted, isIncomplete]

/-- The solicitation the row keeps: the step's, else none on a moved row,
else the one the row had. -/
def apply6WantNs (solicit : nd.Solicit) (moved : Bool) (kept : nd.Solicit) : nd.Solicit :=
  if apply6Solicits solicit then solicit else if moved then .Nothing else kept

/-- Whether the row's timers restart: it moved, a confirmation made it
REACHABLE, or an unmoved row is solicited again. -/
def apply6Restamp (moved : Bool) (confirmed : discovery.Confirmed) (reach : nd.Reach)
    (solicit : nd.Solicit) : Bool :=
  moved || (LinkLayerNdCore.readConfirmed confirmed && apply6IsReachable reach) || (!moved && apply6Solicits solicit)

/-- The last confirmation the row had: none for a fresh row. -/
def apply6Kept (fresh : Bool) (before : nd.Neighbour6) : When :=
  if fresh = true then .Never else before.confirmed

/-- When the row was last confirmed reachable: now, when its timers restart
in REACHABLE, else as before. -/
def apply6Confirmed (now : U64) (reach : nd.Reach) (fresh : Bool) (before : nd.Neighbour6)
    (restamp : Bool) : When :=
  if restamp = true then
    if apply6IsReachable reach = true then .At now else apply6Kept fresh before
  else apply6Kept fresh before

/-! ## The relation -/

/-- The router step: `remove_router` when the step removes the default
router, else nothing. -/
inductive Apply6Routers (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) (routers : nd.Routers) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  | keep (kept : routers = .Keep) : Apply6Routers s address routers s
  | remove {s1 : Link M A N O N6 R6 D6 Ow OU} (removed : routers = .Remove)
      (run : discovery.Link.remove_router mem s address = ok s1) :
      Apply6Routers s address routers s1

/-- The prefix of a run that does not fail resolution: the router step
(`s1`), the queued packets not unreachable, the row of the address (`pl`,
the cache length `len` when there is none) and the cache length. -/
structure Apply6Settle (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) (actions : nd.Actions)
    (s1 : Link M A N O N6 R6 D6 Ow OU) (pl len : Usize) : Prop where
  routers : Apply6Routers mem s address actions.routers s1
  kept : actions.queued ≠ .Unreachable
  place : nd.Nd.place mem s1.nd address = ok pl
  size : nd.Nd.cache_len mem s1.nd = ok len

/-- Taking a fresh row whose old entry was live gives up that place
(`give_up_place`) and notes its solicitation spacing (`note_ns_evicted`);
otherwise nothing. -/
inductive Apply6Evict (s1 : Link M A N O N6 R6 D6 Ow OU) (fresh : Bool) (before : nd.Neighbour6) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  | note {s1' s2 : Link M A N O N6 R6 D6 Ow OU} (isFresh : fresh = true) (held : before.address ≠ 0#u128)
      (giveUp : discovery.Link.give_up_place mem s1 before = ok (true, s1'))
      (run : discovery.Link.note_ns_evicted mem s1' before = ok s2) :
      Apply6Evict s1 fresh before s2
  | keep (spare : ¬ (fresh = true ∧ before.address ≠ 0#u128)) : Apply6Evict s1 fresh before s1

/-- The deadline a restamped row gets from its new state. -/
inductive Apply6Deadline (now reachableMs : U64) (reach : nd.Reach) : U64 → Prop
  | incomplete (state : reach = .Incomplete) : Apply6Deadline now reachableMs reach core.num.U64.MAX
  | reachable {d : U64} (state : reach = .Reachable)
      (timer : discovery.active_at (core.num.U64.saturating_add now reachableMs) = ok d) :
      Apply6Deadline now reachableMs reach d
  | stale (state : reach = .Stale) : Apply6Deadline now reachableMs reach core.num.U64.MAX
  | delay {d : U64} (state : reach = .Delay)
      (timer : discovery.active_at (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS) = ok d) :
      Apply6Deadline now reachableMs reach d
  | probe (state : reach = .Probe) : Apply6Deadline now reachableMs reach core.num.U64.MAX

/-- The row's `since`, `deadline` and `sent`: restarted at `now` (with `sent`
cleared on a moved row) when `restamp`, else the old row's. -/
inductive Apply6Stamp (now reachableMs : U64) (reach : nd.Reach) (before : nd.Neighbour6)
    (moved restamp : Bool) : U64 → U64 → U8 → Prop
  | stamp {deadline : U64} (stamped : restamp = true)
      (timer : Apply6Deadline now reachableMs reach deadline) :
      Apply6Stamp now reachableMs reach before moved restamp now deadline
        (if moved = true then 0#u8 else before.sent)
  | keep (kept : restamp = false) :
      Apply6Stamp now reachableMs reach before moved restamp before.since before.deadline before.sent

def nextResolution (serial : U64) : U64 :=
  core.num.U64.saturating_add serial 1#u64

def resolutionAfter (serial : U64) (reach : nd.Reach) (moved : Bool) : U64 :=
  match reach with
  | .Incomplete => if moved then nextResolution serial else serial
  | _ => serial

def rowResolution (serial : U64) (reach : nd.Reach) (moved : Bool) (before : U64) : U64 :=
  match reach with
  | .Incomplete => if moved then serial else before
  | _ => 0#u64

theorem resolution_for_eq (s : Link M A N O N6 R6 D6 Ow OU)
    (reach : nd.Reach) (moved : Bool) (before : U64) :
    discovery.Link.resolution_for mem s reach moved before =
      ok (rowResolution s.resolution_serial reach moved before,
        { s with resolution_serial := resolutionAfter s.resolution_serial reach moved }) := by
  cases s
  cases reach <;> cases moved <;>
    simp [discovery.Link.resolution_for, rowResolution, resolutionAfter, nextResolution, lift, Std.bind_ok]

theorem resolution_for_state {s resolved : Link M A N O N6 R6 D6 Ow OU}
    {reach : nd.Reach} {moved : Bool} {before token : U64}
    (run : discovery.Link.resolution_for mem s reach moved before = ok (token, resolved)) :
    resolved = { s with resolution_serial := resolved.resolution_serial } := by
  rw [resolution_for_eq, Result.ok.injEq, Prod.mk.injEq] at run
  rw [← run.2]

/-- Writing the entry `en` into row `slot` of `s1` (`fresh` when the cache
did not hold the address): the old row `before`, the eviction step (`s2`),
whether the entry kept its state (`same`), the time its solicitations are
spaced from (`spacedFrom`), the timers, and `finish_apply6` with the new row. -/
structure Apply6Place (s1 : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (fresh : Bool) (slot : Usize)
    (sl : Slice nd.Neighbour6) (before : nd.Neighbour6) (s2 : Link M A N O N6 R6 D6 Ow OU) (same : Bool)
    (since deadline : U64) (sent : U8) (token : U64) (spacedFrom : When)
    (resolved s' : Link M A N O N6 R6 D6 Ow OU) : Prop where
  slice : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s1.nd.cache = ok sl
  row : Slice.index_usize sl slot = ok before
  evict : Apply6Evict mem s1 fresh before s2
  sameReach : discovery.same_reach before.entry.reach en.reach = ok same
  room : apply6Exhausted s1.resolution_serial en.reach (apply6Moved fresh before same) = false
  spacing : (if fresh = true then unheld.Unheld.asked s2.nd.ns_unheld address
    else ok before.ns_spaced_from) = ok spacedFrom
  stamp : Apply6Stamp now resolved.nd.reachable_ms en.reach before (apply6Moved fresh before same)
    (apply6Restamp (apply6Moved fresh before same) confirmed en.reach actions.solicit)
    since deadline sent
  allocation : discovery.Link.resolution_for mem s2 en.reach (apply6Moved fresh before same)
    before.resolution = ok (token, resolved)
  finish : discovery.Link.finish_apply6 mem resolved now slot
    { address, entry := en, since, deadline, sent, failed := false,
      resolution := token,
      want_ns := apply6WantNs actions.solicit (apply6Moved fresh before same) before.want_ns,
      ns_spaced_from := spacedFrom
      confirmed := apply6Confirmed now en.reach fresh before
        (apply6Restamp (apply6Moved fresh before same) confirmed en.reach actions.solicit) } = ok s'

/-- What a run does after the prefix, by whether the step has an entry and
whether the cache holds the address. -/
inductive Apply6Rest (s1 : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (pl len : Usize) :
    Option nd.Entry → Link M A N O N6 R6 D6 Ow OU → Prop
  /-- No entry, a row for the address: its spacing is noted and the row cleared. -/
  | forget {sl : Slice nd.Neighbour6} {evicted : nd.Neighbour6} {s2 : Link M A N O N6 R6 D6 Ow OU}
      {sl2 sl3 : Slice nd.Neighbour6} {back : Slice nd.Neighbour6 → N6}
      (found : pl < len)
      (slice : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s1.nd.cache = ok sl)
      (row : Slice.index_usize sl pl = ok evicted)
      (note : discovery.Link.note_ns_evicted mem s1 evicted = ok s2)
      (borrow : mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s2.nd.cache = ok (sl2, back))
      (clear : Slice.update sl2 pl nd.NO_NEIGHBOUR6 = ok sl3) :
      Apply6Rest s1 now address actions confirmed pl len none
        { s2 with nd := { s2.nd with cache := back sl3 } }
  /-- No entry, no row for the address: nothing changes. -/
  | absent (missing : ¬ pl < len) : Apply6Rest s1 now address actions confirmed pl len none s1
  /-- An entry for an address the cache does not hold, and no row to take. -/
  | full {en : nd.Entry} {claim : nd.Claim} (missing : pl = len)
      (claimOf : discovery.Link.claim_of mem s1 address actions.solicit = ok claim)
      (victim : nd.Nd.victim mem s1.nd claim = ok len) :
      Apply6Rest s1 now address actions confirmed pl len (some en) s1
  /-- A free or replaceable row would start a new episode, but the serial is exhausted. -/
  | exhaustedFresh {en : nd.Entry} {claim : nd.Claim} {v : Usize} {sl : Slice nd.Neighbour6}
      {before : nd.Neighbour6} {same : Bool}
      (missing : pl = len)
      (claimOf : discovery.Link.claim_of mem s1 address actions.solicit = ok claim)
      (victim : nd.Nd.victim mem s1.nd claim = ok v) (spare : v ≠ len)
      (slice : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s1.nd.cache = ok sl)
      (row : Slice.index_usize sl v = ok before)
      (sameReach : discovery.same_reach before.entry.reach en.reach = ok same)
      (exhausted : apply6Exhausted s1.resolution_serial en.reach (apply6Moved true before same) = true) :
      Apply6Rest s1 now address actions confirmed pl len (some en) s1
  /-- A replacement of the existing row would start a new episode, but the serial is exhausted. -/
  | exhaustedUpdate {en : nd.Entry} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6} {same : Bool}
      (found : pl ≠ len)
      (slice : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s1.nd.cache = ok sl)
      (row : Slice.index_usize sl pl = ok before)
      (sameReach : discovery.same_reach before.entry.reach en.reach = ok same)
      (exhausted : apply6Exhausted s1.resolution_serial en.reach (apply6Moved false before same) = true) :
      Apply6Rest s1 now address actions confirmed pl len (some en) s1
  /-- An entry for an address the cache does not hold: row `v` is live, and
  `give_up_place` had no room for its failure notice. -/
  | evictRefused {en : nd.Entry} {claim : nd.Claim} {v : Usize} {sl : Slice nd.Neighbour6}
      {before : nd.Neighbour6} {same : Bool} {s2 : Link M A N O N6 R6 D6 Ow OU}
      (missing : pl = len)
      (claimOf : discovery.Link.claim_of mem s1 address actions.solicit = ok claim)
      (victim : nd.Nd.victim mem s1.nd claim = ok v) (spare : v ≠ len)
      (slice : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s1.nd.cache = ok sl)
      (row : Slice.index_usize sl v = ok before)
      (sameReach : discovery.same_reach before.entry.reach en.reach = ok same)
      (room : apply6Exhausted s1.resolution_serial en.reach (apply6Moved true before same) = false)
      (held : before.address ≠ 0#u128)
      (giveUp : discovery.Link.give_up_place mem s1 before = ok (false, s2)) :
      Apply6Rest s1 now address actions confirmed pl len (some en) s2
  /-- An entry for an address the cache does not hold: row `v` is taken. -/
  | fresh {en : nd.Entry} {claim : nd.Claim} {v : Usize} {sl : Slice nd.Neighbour6}
      {before : nd.Neighbour6} {s2 : Link M A N O N6 R6 D6 Ow OU} {same : Bool}
      {since deadline : U64} {sent : U8} {token : U64} {spacedFrom : When}
      {resolved s' : Link M A N O N6 R6 D6 Ow OU}
      (missing : pl = len)
      (claimOf : discovery.Link.claim_of mem s1 address actions.solicit = ok claim)
      (victim : nd.Nd.victim mem s1.nd claim = ok v) (spare : v ≠ len)
      (place : Apply6Place mem s1 now address en actions confirmed true v sl before s2 same
        since deadline sent token spacedFrom resolved s') :
      Apply6Rest s1 now address actions confirmed pl len (some en) s'
  /-- An entry for an address the cache holds at row `pl`: the row is updated. -/
  | update {en : nd.Entry} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6}
      {s2 : Link M A N O N6 R6 D6 Ow OU} {same : Bool} {since deadline : U64} {sent : U8}
      {token : U64} {spacedFrom : When} {resolved s' : Link M A N O N6 R6 D6 Ow OU}
      (found : pl ≠ len)
      (place : Apply6Place mem s1 now address en actions confirmed false pl sl before s2 same
        since deadline sent token spacedFrom resolved s') :
      Apply6Rest s1 now address actions confirmed pl len (some en) s'

/-- The effect relation of `discovery::Link::apply6`. -/
inductive Apply6Run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) :
    Option nd.Entry → Link M A N O N6 R6 D6 Ow OU → Prop
  /-- The queued packets are unreachable: `fail_resolution6` after the router step. -/
  | unreachable {after : Option nd.Entry} {s' s1 : Link M A N O N6 R6 D6 Ow OU}
      (routers : Apply6Routers mem s address actions.routers s1)
      (unreachable : actions.queued = .Unreachable)
      (fail : discovery.Link.fail_resolution6 mem s1 now address = ok s') :
      Apply6Run s now address actions confirmed after s'
  /-- Otherwise: the prefix, then the cache step. -/
  | kept {after : Option nd.Entry} {s' s1 : Link M A N O N6 R6 D6 Ow OU} {pl len : Usize}
      (settle : Apply6Settle mem s address actions s1 pl len)
      (rest : Apply6Rest mem s1 now address actions confirmed pl len after s') :
      Apply6Run s now address actions confirmed after s'

/-! ## Reading the body -/

private theorem ite_ok_cases {α : Type _} {c : Prop} [Decidable c] {x y : Result α} {z : α}
    (h : (if c then x else y) = ok z) : (c ∧ x = ok z) ∨ (¬ c ∧ y = ok z) := by
  by_cases hc : c
  · exact .inl ⟨hc, by rwa [ite_eq_left hc] at h⟩
  · exact .inr ⟨hc, by rwa [ite_eq_right hc] at h⟩

private theorem ite_ok_pos {α : Type _} {c : Prop} [Decidable c] {x y : Result α} {z : α}
    (hc : c) (h : (if c then x else y) = ok z) : x = ok z := by
  rwa [ite_eq_left hc] at h

private theorem ite_ok_neg {α : Type _} {c : Prop} [Decidable c] {x y : Result α} {z : α}
    (hc : ¬ c) (h : (if c then x else y) = ok z) : y = ok z := by
  rwa [ite_eq_right hc] at h

private theorem ite_intro_pos {α : Type _} {c : Prop} [Decidable c] {x y : Result α} {z : α}
    (hc : c) (h : x = ok z) : (if c then x else y) = ok z := by
  rw [ite_eq_left hc]
  exact h

private theorem ite_intro_neg {α : Type _} {c : Prop} [Decidable c] {x y : Result α} {z : α}
    (hc : ¬ c) (h : y = ok z) : (if c then x else y) = ok z := by
  rw [ite_eq_right hc]
  exact h

private theorem ite_ok {α : Type _} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b : Result α) = ok (if c then a else b) := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- The body's `moved` condition is `apply6Moved`. -/
private theorem moved_body (f failed same : Bool) :
    ((f || failed) || (¬ same)) = (f || failed || !same) := by
  cases f <;> cases failed <;> cases same <;> rfl

private theorem exhausted_body (serial : U64) (reach : nd.Reach) (f failed same : Bool) :
    (decide (serial = core.num.U64.MAX) && ((f || failed) || (¬same)) &&
      isIncomplete reach) =
    apply6Exhausted serial reach (f || failed || !same) := by
  rw [moved_body]
  rfl

private theorem incompleteRead (reach : nd.Reach) :
    (match reach with
    | .Incomplete => ok (nd.Reach.Incomplete, true)
    | .Reachable => ok (nd.Reach.Reachable, false)
    | .Stale => ok (nd.Reach.Stale, false)
    | .Delay => ok (nd.Reach.Delay, false)
    | .Probe => ok (nd.Reach.Probe, false)) = ok (reach, isIncomplete reach) := by
  cases reach <;> rfl

/-- The body's restamp condition is `apply6Restamp`. -/
private theorem restamp_body (f failed same y r s : Bool) :
    ((((f || failed) || (¬ same)) || (y && r)) || ((¬ ((f || failed) || (¬ same))) && (¬ (!s)))) =
      (f || failed || !same || (y && r) || (!(f || failed || !same) && s)) := by
  cases f <;> cases failed <;> cases same <;> cases y <;> cases r <;> cases s <;> rfl

private theorem want_ite (sol : nd.Solicit) (moved : Bool) (kept : nd.Solicit) :
    (if (!apply6Solicits sol) = true then (if moved = true then ok nd.Solicit.Nothing else ok kept)
      else ok sol : Result nd.Solicit) = ok (apply6WantNs sol moved kept) := by
  cases sol <;> cases moved <;> rfl

private theorem routers_of {s s1 : Link M A N O N6 R6 D6 Ow OU} {address : U128} {routers : nd.Routers}
    (h : (if apply6Removes routers = true then discovery.Link.remove_router mem s address
      else ok s) = ok s1) :
    Apply6Routers mem s address routers s1 := by
  cases routers
  · simp only [apply6Removes, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .keep rfl
  · simp only [apply6Removes, ↓reduceIte] at h
    exact .remove rfl h

private theorem routers_ite {s s1 : Link M A N O N6 R6 D6 Ow OU} {address : U128} {routers : nd.Routers}
    (h : Apply6Routers mem s address routers s1) :
    (if apply6Removes routers = true then discovery.Link.remove_router mem s address
      else ok s) = ok s1 := by
  cases h with
  | keep keep =>
    subst keep
    simp only [apply6Removes, Bool.false_eq_true, ↓reduceIte]
  | remove remove run =>
    subst remove
    simp only [apply6Removes, ↓reduceIte]
    exact run

private theorem kept_ite {pl len : Usize} {before : nd.Neighbour6} :
    (if pl = len then ok When.Never else ok before.confirmed) =
      ok (apply6Kept (decide (pl = len)) before) := by
  unfold apply6Kept
  by_cases fresh : pl = len <;> simp [fresh]

/-- A row whose timers do not restart did not move. -/
private theorem sent_kept {moved : Bool} {confirmed : discovery.Confirmed} {reach : nd.Reach}
    {solicit : nd.Solicit} {sent : U8} (kept : ¬ apply6Restamp moved confirmed reach solicit = true) :
    (if moved = true then 0#u8 else sent) = sent := by
  cases moved
  · rfl
  · exact absurd (by simp [apply6Restamp]) kept

private theorem asked_pair {α : Type} {c : Prop} [Decidable c] {s s' : α} {asked : Result When} {own from_ : When} :
    (if c then (do let time ← asked; ok (s, time)) else ok (s, own)) = ok (s', from_) ↔
      s = s' ∧ (if c then asked else ok own) = ok from_ := by
  by_cases taken : c <;> simp [taken, Library.bind_eq_ok, and_comm]

set_option hygiene false in
local macro "read_exhaustion" : tactic => `(tactic| (
    replace h := Library.bind_ok_inv h
    obtain ⟨same, hsame, h⟩ := h
    replace h := Library.bind_ok_inv h
    obtain ⟨⟨r, missingLink⟩, read, h⟩ := h
    obtain ⟨rfl, rfl⟩ : r = en.reach ∧ missingLink = isIncomplete en.reach := by
      cases reach : en.reach <;> simp only [reach, isIncomplete, ok.injEq, Prod.mk.injEq] at read ⊢ <;>
        exact ⟨read.1.symm, read.2.symm⟩
    simp only [uncurry_apply_pair, exhausted_body] at h
    change (if apply6Exhausted s1.resolution_serial en.reach
      (apply6Moved (decide (pl = len)) before same) = true then ok s1 else _) = ok s' at h))

set_option hygiene false in
/-- Reads the post-eviction write tail (up to `finish_apply6`)
given `hsl`, `hbefore`, `evict` and `spacing`, producing `place : Apply6Place … (decide (pl = len)) …`. -/
local macro "place_tail_to_run" : tactic => `(tactic| (
    replace h := Library.bind_ok_inv h
    obtain ⟨⟨w, b3⟩, hw, h⟩ := h
    try simp only [uncurry_apply_pair] at h
    replace h := Library.bind_ok_inv h
    obtain ⟨w1, hw1, h⟩ := h
    replace h := Library.bind_ok_inv h
    obtain ⟨⟨token, updated⟩, allocation, h⟩ := h
    simp only [uncurry_apply_pair] at h
    replace h := Library.bind_ok_inv h
    obtain ⟨sent, hs, h⟩ := h
    rw [moved_body, ite_ok, ok.injEq] at hs
    subst hs
    replace h := Library.bind_ok_inv h
    obtain ⟨kept, hkept, h⟩ := h
    rw [kept_ite, ok.injEq] at hkept
    subst hkept
    replace h := Library.bind_ok_inv h
    obtain ⟨b4, hb4, h⟩ := h
    replace h := Library.bind_ok_inv h
    obtain ⟨b5, hr, h⟩ := h
    replace h := Library.bind_ok_inv h
    obtain ⟨b6, hb6, h⟩ := h
    replace h := Library.bind_ok_inv h
    obtain ⟨⟨resolvedState, i1, i2, last⟩, ht, h⟩ := h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, rfl⟩ : w = actions.solicit ∧ b3 = !apply6Solicits actions.solicit := by
      cases hsol : actions.solicit <;> simp only [hsol, ok.injEq, Prod.mk.injEq] at hw <;>
        obtain ⟨rfl, rfl⟩ := hw <;> exact ⟨rfl, rfl⟩
    obtain rfl : b4 = LinkLayerNdCore.readConfirmed confirmed := by
      cases confirmed <;> simp only [ok.injEq] at hb4 <;> exact hb4.symm
    obtain rfl : b5 = apply6IsReachable en.reach := by
      cases hre : en.reach <;> simp only [hre, ok.injEq] at hr <;> exact hr.symm
    obtain rfl : b6 = !apply6Solicits actions.solicit := by
      cases hsol : actions.solicit <;> simp only [hsol, ok.injEq] at hb6 <;> exact hb6.symm
    rw [moved_body, want_ite, ok.injEq] at hw1
    subst hw1
    rw [moved_body] at allocation
    have result : (resolvedState = updated ∧ Apply6Stamp now updated.nd.reachable_ms en.reach before
        (apply6Moved (decide (pl = len)) before same)
        (apply6Restamp (apply6Moved (decide (pl = len)) before same) confirmed en.reach
          actions.solicit) i1 i2
        (if apply6Moved (decide (pl = len)) before same = true then 0#u8 else before.sent)) ∧
        last = apply6Confirmed now en.reach (decide (pl = len)) before
          (apply6Restamp (apply6Moved (decide (pl = len)) before same) confirmed en.reach
            actions.solicit) := by
      rcases ite_ok_cases ht with ⟨hc, ht⟩ | ⟨hc, ht⟩
      · rw [restamp_body] at hc
        obtain ⟨reachable, hreachable, ht⟩ := Library.bind_ok_inv ht
        obtain rfl : reachable = apply6IsReachable en.reach := by
          cases hre : en.reach <;> simp only [hre, ok.injEq] at hreachable <;> exact hreachable.symm
        obtain ⟨new, hnew, ht⟩ := Library.bind_ok_inv ht
        rw [ite_ok, ok.injEq] at hnew
        obtain ⟨⟨changed, deadline⟩, hd, ht⟩ := Library.bind_ok_inv ht
        have tuple := Library.ok_inj ht
        simp only [Prod.mk.injEq] at tuple
        obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple
        refine ⟨?_, hnew.symm.trans (ite_eq_left hc).symm⟩
        cases reach : en.reach with
        | Incomplete =>
          rw [reach] at hc
          simp only [reach] at hd
          obtain ⟨stateEq, timeEq⟩ := Prod.mk.inj (Library.ok_inj hd)
          exact ⟨stateEq.symm,
            by rw [← timeEq]; exact .stamp hc (.incomplete rfl)⟩
        | Reachable =>
          rw [reach] at hc
          simp only [reach, lift, Std.bind_ok] at hd
          obtain ⟨timer, call, reply⟩ := Library.bind_ok_inv hd
          obtain ⟨stateEq, timeEq⟩ := Prod.mk.inj (Library.ok_inj reply)
          exact ⟨stateEq.symm,
            by rw [← timeEq]; exact .stamp hc (.reachable rfl call)⟩
        | Stale =>
          rw [reach] at hc
          simp only [reach] at hd
          obtain ⟨stateEq, timeEq⟩ := Prod.mk.inj (Library.ok_inj hd)
          exact ⟨stateEq.symm,
            by rw [← timeEq]; exact .stamp hc (.stale rfl)⟩
        | Delay =>
          rw [reach] at hc
          simp only [reach, lift, Std.bind_ok] at hd
          obtain ⟨timer, call, reply⟩ := Library.bind_ok_inv hd
          obtain ⟨stateEq, timeEq⟩ := Prod.mk.inj (Library.ok_inj reply)
          exact ⟨stateEq.symm,
            by rw [← timeEq]; exact .stamp hc (.delay rfl call)⟩
        | Probe =>
          rw [reach] at hc
          simp only [reach] at hd
          obtain ⟨stateEq, timeEq⟩ := Prod.mk.inj (Library.ok_inj hd)
          exact ⟨stateEq.symm,
            by rw [← timeEq]; exact .stamp hc (.probe rfl)⟩
      · rw [restamp_body] at hc
        have tuple := Library.ok_inj ht
        simp only [Prod.mk.injEq] at tuple
        obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple
        exact ⟨⟨rfl, by
          rw [sent_kept (moved := apply6Moved (decide (pl = len)) before same) hc]
          exact .keep (Bool.eq_false_iff.mpr hc)⟩,
          (ite_eq_right hc).symm⟩
    obtain ⟨⟨rfl, stamp⟩, rfl⟩ := result
    have place := Apply6Place.mk (mem := mem) (slice := hsl) (row := hbefore) (evict := evict)
      (sameReach := hsame) (room := room) (spacing := by simpa only [decide_eq_true_eq] using spacing) (stamp := stamp) (allocation := allocation) (finish := h)))

set_option hygiene false in
/-- From `place : Apply6Place … (decide (pl = len)) …`, builds the post-eviction
write tail (after the time the row is spaced from, up to `finish_apply6`). -/
local macro "place_tail_of_run" : tactic => `(tactic| (
    refine Library.bind_eq_ok.mpr ⟨(actions.solicit, !apply6Solicits actions.solicit), ?_, ?_⟩
    · cases hsol : actions.solicit <;> rfl
    try simp only [uncurry_apply_pair]
    refine Library.bind_eq_ok.mpr
      ⟨apply6WantNs actions.solicit (apply6Moved (decide (pl = len)) before same) before.want_ns, ?_, ?_⟩
    · rw [moved_body]
      exact want_ite _ _ _
    refine Library.bind_eq_ok.mpr ⟨(token, resolved), ?_, ?_⟩
    · rw [moved_body]
      exact place.allocation
    simp only [uncurry_apply_pair]
    have sentEq : sent = if apply6Moved (decide (pl = len)) before same = true then 0#u8
        else before.sent := by
      cases place.stamp with
      | stamp _ _ => rfl
      | keep kept => exact (sent_kept (Bool.eq_false_iff.mp kept)).symm
    refine Library.bind_eq_ok.mpr ⟨sent, by rw [moved_body, sentEq]; exact ite_ok _ _ _, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨apply6Kept (decide (pl = len)) before, kept_ite, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨LinkLayerNdCore.readConfirmed confirmed, ?_, ?_⟩
    · cases confirmed <;> rfl
    refine Library.bind_eq_ok.mpr ⟨apply6IsReachable en.reach, ?_, ?_⟩
    · cases hre : en.reach <;> rfl
    try simp only [uncurry_apply_pair]
    refine Library.bind_eq_ok.mpr ⟨!apply6Solicits actions.solicit, ?_, ?_⟩
    · cases hsol : actions.solicit <;> rfl
    refine Library.bind_eq_ok.mpr ⟨(resolved, since, deadline,
      apply6Confirmed now en.reach (decide (pl = len)) before
        (apply6Restamp (apply6Moved (decide (pl = len)) before same) confirmed en.reach
          actions.solicit)), ?_, ?_⟩
    · cases place.stamp with
      | stamp stamped timer =>
        refine ite_intro_pos (by rw [restamp_body]; exact stamped) ?_
        refine Library.bind_eq_ok.mpr ⟨apply6IsReachable en.reach, ?_, ?_⟩
        · cases hre : en.reach <;> rfl
        refine Library.bind_eq_ok.mpr ⟨if apply6IsReachable en.reach = true then .At now
          else apply6Kept (decide (pl = len)) before, ite_ok _ _ _, ?_⟩
        refine Library.bind_eq_ok.mpr ⟨(resolved, deadline), ?_, ?_⟩
        · cases timer with
          | incomplete state => simp only [state, apply6Moved, moved_body]
          | reachable state timer => simp only [state, lift, Std.bind_ok, timer, apply6Moved, moved_body]
          | stale state => simp only [state, apply6Moved, moved_body]
          | delay state timer => simp only [state, lift, Std.bind_ok, timer, apply6Moved, moved_body]
          | probe state => simp only [state, apply6Moved, moved_body]
        rw [apply6Confirmed, ite_eq_left stamped]
        rfl
      | keep kept =>
        exact ite_intro_neg (by rw [restamp_body]; exact Bool.eq_false_iff.mp kept)
          (by rw [apply6Confirmed, ite_eq_right (Bool.eq_false_iff.mp kept)])
    try simp only [uncurry_apply_pair]
    exact place.finish))

/-- A run of `apply6` is an `Apply6Run`. -/
theorem apply6_to_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128)
    (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (s' : Link M A N O N6 R6 D6 Ow OU)
    (h : discovery.Link.apply6 mem s now address after actions confirmed = ok s') :
    Apply6Run mem s now address actions confirmed after s' := by
  unfold discovery.Link.apply6 at h
  replace h := Library.bind_ok_inv h
  obtain ⟨b, hb, h⟩ := h
  obtain rfl : b = apply6Removes actions.routers := by
    cases hr : actions.routers <;> simp only [hr, ok.injEq] at hb <;> exact hb.symm
  replace h := Library.bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := h
  have routers := routers_of mem hs1
  replace h := Library.bind_ok_inv h
  obtain ⟨b1, hb1, h⟩ := h
  by_cases hq : actions.queued = .Unreachable
  · obtain rfl : b1 = true := by
      simp only [hq, ok.injEq] at hb1
      exact hb1.symm
    exact .unreachable routers hq (ite_ok_pos rfl h)
  obtain rfl : b1 = false := by
    cases hq' : actions.queued <;> simp only [hq', ok.injEq] at hb1
    · exact hb1.symm
    · exact hb1.symm
    · exact absurd hq' hq
  replace h := ite_ok_neg Bool.false_ne_true h
  replace h := Library.bind_ok_inv h
  obtain ⟨pl, hpl, h⟩ := h
  cases after with
  | none =>
    try simp only [] at h
    replace h := Library.bind_ok_inv h
    obtain ⟨len, hlen, h⟩ := h
    have settle : Apply6Settle mem s address actions s1 pl len :=
      { routers := routers, kept := hq, place := hpl, size := hlen }
    replace h := ite_ok_cases h
    rcases h with ⟨found, h⟩ | ⟨missing, h⟩
    · obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
      replace h := Library.bind_ok_inv h
      obtain ⟨evicted, hrow, h⟩ := h
      replace h := Library.bind_ok_inv h
      obtain ⟨s2, hnote, h⟩ := h
      replace h := Library.bind_ok_inv h
      obtain ⟨⟨sl2, back⟩, hborrow, h⟩ := h
      try simp only [uncurry_apply_pair] at h
      replace h := Library.bind_ok_inv h
      obtain ⟨sl3, hclear, h⟩ := h
      simp only [ok.injEq] at h
      subst h
      exact .kept settle (.forget found hsl hrow hnote hborrow hclear)
    · rw [ok.injEq] at h
      subst h
      exact .kept settle (.absent missing)
  | some en =>
    try simp only [] at h
    replace h := Library.bind_ok_inv h
    obtain ⟨len, hlen, h⟩ := h
    have settle : Apply6Settle mem s address actions s1 pl len :=
      { routers := routers, kept := hq, place := hpl, size := hlen }
    replace h := ite_ok_cases h
    rcases h with ⟨missing, h⟩ | ⟨found, h⟩
    · obtain ⟨claim, hclaim, h⟩ := Library.bind_ok_inv h
      obtain ⟨v, hv, h⟩ := Library.bind_ok_inv h
      replace h := ite_ok_cases h
      rcases h with ⟨spare, h⟩ | ⟨spare, h⟩
      · rw [ok.injEq] at h
        subst h
        rw [spare] at hv
        exact .kept settle (.full missing hclaim hv)
      · obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
        obtain ⟨before, hbefore, h⟩ := Library.bind_ok_inv h
        read_exhaustion
        rcases ite_ok_cases h with ⟨exhausted, unchanged⟩ | ⟨available, h⟩
        · have stateEq := Library.ok_inj unchanged
          subst s'
          rw [decide_eq_true missing] at exhausted
          exact .kept settle (.exhaustedFresh missing hclaim hv spare hsl hbefore hsame exhausted)
        have room := Bool.eq_false_iff.mpr available
        replace h := ite_ok_cases h
        rcases h with ⟨hcond, h⟩ | ⟨hcond, h⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
          obtain ⟨⟨b2, s1'⟩, hgive, h⟩ := Library.bind_ok_inv h
          try simp only [uncurry_apply_pair] at h
          cases b2 with
          | true =>
            replace h := ite_ok_pos rfl h
            obtain ⟨s2, hnote, h⟩ := Library.bind_ok_inv h
            have evict : Apply6Evict mem s1 (decide (pl = len)) before s2 :=
              .note (decide_eq_true missing) hcond.2 hgive hnote
            obtain ⟨⟨_, spacedFrom⟩, spaced, h⟩ := Library.bind_ok_inv h
            obtain ⟨rfl, spacing⟩ := asked_pair.mp spaced
            simp only [uncurry_apply_pair] at h
            place_tail_to_run
            rw [decide_eq_true missing] at place
            exact .kept settle (.fresh missing hclaim hv spare place)
          | false =>
            replace h := ite_ok_neg Bool.false_ne_true h
            rw [ok.injEq] at h
            subst h
            exact .kept settle (.evictRefused missing hclaim hv spare hsl hbefore hsame
                (by simpa only [decide_eq_true missing] using room) hcond.2 hgive)
        · have evict : Apply6Evict mem s1 (decide (pl = len)) before s1 :=
            .keep (by simpa [missing] using hcond)
          obtain ⟨spacedFrom, spacing, h⟩ := Library.bind_ok_inv h
          place_tail_to_run
          rw [decide_eq_true missing] at place
          exact .kept settle (.fresh missing hclaim hv spare place)
    · obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
      obtain ⟨before, hbefore, h⟩ := Library.bind_ok_inv h
      read_exhaustion
      rcases ite_ok_cases h with ⟨exhausted, unchanged⟩ | ⟨available, h⟩
      · have stateEq := Library.ok_inj unchanged
        subst s'
        rw [decide_eq_false found] at exhausted
        exact .kept settle (.exhaustedUpdate found hsl hbefore hsame exhausted)
      have room := Bool.eq_false_iff.mpr available
      have hcond_false : ¬ ((decide (pl = len) && (before.address != 0#u128)) = true) := by
        simp [found]
      replace h := ite_ok_neg hcond_false h
      have evict : Apply6Evict mem s1 (decide (pl = len)) before s1 :=
        .keep (by simp [found])
      obtain ⟨spacedFrom, spacing, h⟩ := Library.bind_ok_inv h
      place_tail_to_run
      rw [decide_eq_false found] at place
      exact .kept settle (.update found place)

/-- An `Apply6Run` is a run of `apply6`. -/
theorem apply6_of_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128)
    (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (s' : Link M A N O N6 R6 D6 Ow OU) (run : Apply6Run mem s now address actions confirmed after s') :
    discovery.Link.apply6 mem s now address after actions confirmed = ok s' := by
  unfold discovery.Link.apply6
  refine Library.bind_eq_ok.mpr ⟨apply6Removes actions.routers, ?_, ?_⟩
  · cases hr : actions.routers <;> rfl
  cases run with
  | @unreachable s1 routers unreachable fail =>
    refine Library.bind_eq_ok.mpr ⟨_, (routers_ite mem routers), ?_⟩
    refine Library.bind_eq_ok.mpr ⟨true, ?_, ?_⟩
    · simp only [unreachable]
    exact ite_intro_pos rfl fail
  | @kept s1 pl len settle rest =>
    refine Library.bind_eq_ok.mpr ⟨_, (routers_ite mem settle.routers), ?_⟩
    refine Library.bind_eq_ok.mpr ⟨false, ?_, ?_⟩
    · cases hq : actions.queued
      · rfl
      · rfl
      · exact absurd hq settle.kept
    refine ite_intro_neg Bool.false_ne_true ?_
    refine Library.bind_eq_ok.mpr ⟨_, settle.place, ?_⟩
    cases rest with
    | forget found slice row note borrow clear =>
      try simp only []
      refine Library.bind_eq_ok.mpr ⟨_, settle.size, ?_⟩
      refine ite_intro_pos found ?_
      refine Library.bind_eq_ok.mpr ⟨_, slice, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, row, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, note, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, borrow, ?_⟩
      try simp only [uncurry_apply_pair]
      refine Library.bind_eq_ok.mpr ⟨_, clear, ?_⟩
      rfl
    | absent missing =>
      try simp only []
      refine Library.bind_eq_ok.mpr ⟨_, settle.size, ?_⟩
      exact ite_intro_neg missing rfl
    | full missing claimOf victim =>
      try simp only []
      refine Library.bind_eq_ok.mpr ⟨_, settle.size, ?_⟩
      refine ite_intro_pos missing ?_
      refine Library.bind_eq_ok.mpr ⟨_, claimOf, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, victim, ?_⟩
      exact ite_intro_pos rfl rfl
    | exhaustedFresh missing claimOf victim spare slice row sameReach exhausted =>
      try simp only []
      refine Library.bind_eq_ok.mpr ⟨_, settle.size, ?_⟩
      refine ite_intro_pos missing ?_
      refine Library.bind_eq_ok.mpr ⟨_, claimOf, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, victim, ?_⟩
      refine ite_intro_neg spare ?_
      refine Library.bind_eq_ok.mpr ⟨_, slice, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, row, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, sameReach, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, incompleteRead _, ?_⟩
      simp only [uncurry_apply_pair, exhausted_body]
      exact ite_intro_pos (by simpa only [decide_eq_true missing, apply6Moved] using exhausted) rfl
    | exhaustedUpdate found slice row sameReach exhausted =>
      try simp only []
      refine Library.bind_eq_ok.mpr ⟨_, settle.size, ?_⟩
      refine ite_intro_neg found ?_
      refine Library.bind_eq_ok.mpr ⟨_, slice, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, row, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, sameReach, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, incompleteRead _, ?_⟩
      simp only [uncurry_apply_pair, exhausted_body]
      exact ite_intro_pos (by simpa only [decide_eq_false found, apply6Moved] using exhausted) rfl
    | evictRefused missing claimOf victim spare slice row sameReach room held giveUp =>
      try simp only []
      refine Library.bind_eq_ok.mpr ⟨_, settle.size, ?_⟩
      refine ite_intro_pos missing ?_
      refine Library.bind_eq_ok.mpr ⟨_, claimOf, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, victim, ?_⟩
      refine ite_intro_neg spare ?_
      refine Library.bind_eq_ok.mpr ⟨_, slice, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, row, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, sameReach, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, incompleteRead _, ?_⟩
      simp only [uncurry_apply_pair, exhausted_body]
      refine ite_intro_neg (by simpa only [decide_eq_true missing, apply6Moved] using Bool.eq_false_iff.mp room) ?_
      refine ite_intro_pos (by simp [missing, held]) ?_
      refine Library.bind_eq_ok.mpr ⟨_, giveUp, ?_⟩
      try simp only [uncurry_apply_pair]
      exact ite_intro_neg Bool.false_ne_true rfl
    | @fresh en claim v sl before s2 same since deadline sent token spacedFrom resolved _ missing claimOf victim spare place =>
      try simp only []
      refine Library.bind_eq_ok.mpr ⟨_, settle.size, ?_⟩
      refine ite_intro_pos missing ?_
      refine Library.bind_eq_ok.mpr ⟨_, claimOf, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, victim, ?_⟩
      refine ite_intro_neg spare ?_
      rw [← decide_eq_true missing] at place
      have spacing := place.spacing
      simp only [decide_eq_true_eq] at spacing
      refine Library.bind_eq_ok.mpr ⟨_, place.slice, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, place.row, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, place.sameReach, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, incompleteRead _, ?_⟩
      simp only [uncurry_apply_pair, exhausted_body]
      refine ite_intro_neg (Bool.eq_false_iff.mp place.room) ?_
      cases hEv : place.evict with
      | note isFresh held giveUp noteRun =>
        refine ite_intro_pos (by simp [isFresh, held]) ?_
        refine Library.bind_eq_ok.mpr ⟨_, giveUp, ?_⟩
        try simp only [uncurry_apply_pair]
        refine ite_intro_pos (by simp) ?_
        refine Library.bind_eq_ok.mpr ⟨_, noteRun, ?_⟩
        refine Library.bind_eq_ok.mpr ⟨(_, _), asked_pair.mpr ⟨rfl, spacing⟩, ?_⟩
        simp only [uncurry_apply_pair]
        place_tail_of_run
      | keep spareEv =>
        refine ite_intro_neg (by simpa using spareEv) ?_
        refine Library.bind_eq_ok.mpr ⟨_, spacing, ?_⟩
        place_tail_of_run
    | @update en sl before s2 same since deadline sent token spacedFrom resolved _ found place =>
      try simp only []
      refine Library.bind_eq_ok.mpr ⟨_, settle.size, ?_⟩
      refine ite_intro_neg found ?_
      rw [← decide_eq_false found] at place
      refine Library.bind_eq_ok.mpr ⟨_, place.slice, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, place.row, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, place.sameReach, ?_⟩
      refine Library.bind_eq_ok.mpr ⟨_, incompleteRead _, ?_⟩
      simp only [uncurry_apply_pair, exhausted_body]
      refine ite_intro_neg (Bool.eq_false_iff.mp place.room) ?_
      have hEvEq : s2 = s1 := by
        cases place.evict with
        | note isFresh => simp [found] at isFresh
        | keep => rfl
      subst hEvEq
      refine ite_intro_neg (by simp [found]) ?_
      refine Library.bind_eq_ok.mpr ⟨_, by simpa only [decide_eq_true_eq] using place.spacing, ?_⟩
      place_tail_of_run

/-- The effect lemma of `discovery::Link::apply6`, the only proof that unfolds it. -/
theorem apply6_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128)
    (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.apply6 mem s now address after actions confirmed = ok s' ↔
      Apply6Run mem s now address actions confirmed after s' :=
  ⟨apply6_to_run mem s now address after actions confirmed s',
    apply6_of_run mem s now address after actions confirmed s'⟩

/-! ## Reading a run -/

variable {mem}

/-- A row the cache held is never noted as evicted. -/
theorem Apply6Evict.eq_of_held {s1 s2 : Link M A N O N6 R6 D6 Ow OU} {before : nd.Neighbour6}
    (h : Apply6Evict mem s1 false before s2) : s2 = s1 := by
  cases h with
  | note isFresh _ _ _ => cases isFresh
  | keep _ => rfl

/-- The router step keeps the link when the step keeps the router. -/
theorem Apply6Routers.eq_of_keep {s s1 : Link M A N O N6 R6 D6 Ow OU} {address : U128}
    {routers : nd.Routers} (h : Apply6Routers mem s address routers s1) (keep : routers = .Keep) :
    s1 = s := by
  cases h with
  | keep _ => rfl
  | remove remove _ => rw [keep] at remove; cases remove

end LinkEffect
