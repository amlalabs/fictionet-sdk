import FictionetLayerLink
import LinkLayer.Effect.Discovery.Confirmed
import ReceiveBufferProofs

/-! # `discovery::Link::apply6`, the one place proofs read it

`apply6` applies one Neighbor Discovery step (RFC 4861 Appendix C) to the
neighbor cache: it drops the default router when the step says so, fails
address resolution when the queued packets are unreachable, and otherwise
writes the entry the step produced into the cache. With no entry it clears
the row of the address, if there is one. With an entry it updates the row of
the address, or takes a free or replaceable row (`nd::Nd::victim`) for an
address the cache does not hold, and hands the row to `finish_apply6`.

`apply6_effect` states what a run does as `Apply6Run`, one constructor per
outcome, each naming the calls the run makes with the other translated
functions and what they answered. It is the only proof that unfolds
`discovery.Link.apply6`. A proof that needs a run builds the relation from the
facts it has (`(apply6_effect mem ..).mpr (.kept settle (.update found place))`);
a proof that starts from a run reads the facts off it
(`cases (apply6_effect mem ..).mp run with | unreachable .. | kept settle rest => ..`).

The translation writes the row twice (once for a row the cache holds, once
for a fresh row); here both are one `Apply6Place`. Values the body computes
inline are the small definitions `apply6Moved`, `apply6WantNs`,
`apply6Restamp` and `apply6NsFrom`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 Ow : Type} (mem : memory.Memory M A N O N6 R6 Ow)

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

/-- The solicitation the row keeps: the step's, else none on a moved row,
else the one the row had. -/
def apply6WantNs (solicit : nd.Solicit) (moved : Bool) (kept : nd.Solicit) : nd.Solicit :=
  if apply6Solicits solicit then solicit else if moved then .Nothing else kept

/-- Whether the row's timers restart: it moved, a confirmation made it
REACHABLE, or an unmoved row is solicited again. -/
def apply6Restamp (moved : Bool) (confirmed : discovery.Confirmed) (reach : nd.Reach)
    (solicit : nd.Solicit) : Bool :=
  moved || (LinkLayerNdCore.readConfirmed confirmed && apply6IsReachable reach) || (!moved && apply6Solicits solicit)

/-- The solicitation spacing the row starts from: the link's unheld time for
a fresh row, else the row's own. -/
def apply6NsFrom (fresh : Bool) (unheld : When) (before : nd.Neighbour6) : When :=
  if fresh then unheld else before.ns_spaced_from

/-! ## The relation -/

/-- The router step: `remove_router` when the step removes the default
router, else nothing. -/
inductive Apply6Routers (s : Link M A N O N6 R6 Ow) (address : U128) (routers : nd.Routers) :
    Link M A N O N6 R6 Ow → Prop
  | keep (kept : routers = .Keep) : Apply6Routers s address routers s
  | remove {s1 : Link M A N O N6 R6 Ow} (removed : routers = .Remove)
      (run : discovery.Link.remove_router mem s address = ok s1) :
      Apply6Routers s address routers s1

/-- The prefix of a run that does not fail resolution: the router step
(`s1`), the queued packets not unreachable, the row of the address (`pl`,
the cache length `len` when there is none) and the cache length. -/
structure Apply6Settle (s : Link M A N O N6 R6 Ow) (address : U128) (actions : nd.Actions)
    (s1 : Link M A N O N6 R6 Ow) (pl len : Usize) : Prop where
  routers : Apply6Routers mem s address actions.routers s1
  kept : actions.queued ≠ .Unreachable
  place : nd.Nd.place mem s1.nd address = ok pl
  size : nd.Nd.cache_len mem s1.nd = ok len

/-- Taking a fresh row whose old entry was live notes that entry's
solicitation spacing (`note_ns_evicted`); otherwise nothing. -/
inductive Apply6Evict (s1 : Link M A N O N6 R6 Ow) (fresh : Bool) (before : nd.Neighbour6) :
    Link M A N O N6 R6 Ow → Prop
  | note {s2 : Link M A N O N6 R6 Ow} (isFresh : fresh = true) (held : before.address ≠ 0#u128)
      (run : discovery.Link.note_ns_evicted mem s1 before.ns_spaced_from = ok s2) :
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

/-- Writing the entry `en` into row `slot` of `s1` (`fresh` when the cache
did not hold the address): the old row `before`, the eviction note (`s2`),
whether the entry kept its state (`same`), the timers, and `finish_apply6`
with the new row. -/
structure Apply6Place (s1 : Link M A N O N6 R6 Ow) (now : U64) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (fresh : Bool) (slot : Usize)
    (sl : Slice nd.Neighbour6) (before : nd.Neighbour6) (s2 : Link M A N O N6 R6 Ow) (same : Bool)
    (since deadline : U64) (sent : U8) (s' : Link M A N O N6 R6 Ow) : Prop where
  slice : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s1.nd.cache = ok sl
  row : Slice.index_usize sl slot = ok before
  evict : Apply6Evict mem s1 fresh before s2
  sameReach : discovery.same_reach before.entry.reach en.reach = ok same
  stamp : Apply6Stamp now s2.nd.reachable_ms en.reach before (apply6Moved fresh before same)
    (apply6Restamp (apply6Moved fresh before same) confirmed en.reach actions.solicit)
    since deadline sent
  finish : discovery.Link.finish_apply6 mem s2 now slot
    { address, entry := en, since, deadline, sent, failed := false,
      want_ns := apply6WantNs actions.solicit (apply6Moved fresh before same) before.want_ns,
      ns_spaced_from := apply6NsFrom fresh s2.nd.ns_unheld before } = ok s'

/-- What a run does after the prefix, by whether the step has an entry and
whether the cache holds the address. -/
inductive Apply6Rest (s1 : Link M A N O N6 R6 Ow) (now : U64) (address : U128)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (pl len : Usize) :
    Option nd.Entry → Link M A N O N6 R6 Ow → Prop
  /-- No entry, a row for the address: its spacing is noted and the row cleared. -/
  | forget {sl : Slice nd.Neighbour6} {evicted : nd.Neighbour6} {s2 : Link M A N O N6 R6 Ow}
      {sl2 sl3 : Slice nd.Neighbour6} {back : Slice nd.Neighbour6 → N6}
      (found : pl < len)
      (slice : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s1.nd.cache = ok sl)
      (row : Slice.index_usize sl pl = ok evicted)
      (note : discovery.Link.note_ns_evicted mem s1 evicted.ns_spaced_from = ok s2)
      (borrow : mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s2.nd.cache = ok (sl2, back))
      (clear : Slice.update sl2 pl nd.NO_NEIGHBOUR6 = ok sl3) :
      Apply6Rest s1 now address actions confirmed pl len none
        { s2 with nd := { s2.nd with cache := back sl3 } }
  /-- No entry, no row for the address: nothing changes. -/
  | absent (missing : ¬ pl < len) : Apply6Rest s1 now address actions confirmed pl len none s1
  /-- An entry for an address the cache does not hold, and no row to take. -/
  | full {en : nd.Entry} (missing : pl = len) (victim : nd.Nd.victim mem s1.nd = ok len) :
      Apply6Rest s1 now address actions confirmed pl len (some en) s1
  /-- An entry for an address the cache does not hold: row `v` is taken. -/
  | fresh {en : nd.Entry} {v : Usize} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6}
      {s2 : Link M A N O N6 R6 Ow} {same : Bool} {since deadline : U64} {sent : U8}
      {s' : Link M A N O N6 R6 Ow}
      (missing : pl = len) (victim : nd.Nd.victim mem s1.nd = ok v) (spare : v ≠ len)
      (place : Apply6Place mem s1 now address en actions confirmed true v sl before s2 same
        since deadline sent s') :
      Apply6Rest s1 now address actions confirmed pl len (some en) s'
  /-- An entry for an address the cache holds at row `pl`: the row is updated. -/
  | update {en : nd.Entry} {sl : Slice nd.Neighbour6} {before : nd.Neighbour6}
      {s2 : Link M A N O N6 R6 Ow} {same : Bool} {since deadline : U64} {sent : U8}
      {s' : Link M A N O N6 R6 Ow}
      (found : pl ≠ len)
      (place : Apply6Place mem s1 now address en actions confirmed false pl sl before s2 same
        since deadline sent s') :
      Apply6Rest s1 now address actions confirmed pl len (some en) s'

/-- The effect relation of `discovery::Link::apply6`. -/
inductive Apply6Run (s : Link M A N O N6 R6 Ow) (now : U64) (address : U128)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) :
    Option nd.Entry → Link M A N O N6 R6 Ow → Prop
  /-- The queued packets are unreachable: `fail_resolution6` after the router step. -/
  | unreachable {after : Option nd.Entry} {s' s1 : Link M A N O N6 R6 Ow}
      (routers : Apply6Routers mem s address actions.routers s1)
      (unreachable : actions.queued = .Unreachable)
      (fail : discovery.Link.fail_resolution6 mem s1 now address = ok s') :
      Apply6Run s now address actions confirmed after s'
  /-- Otherwise: the prefix, then the cache step. -/
  | kept {after : Option nd.Entry} {s' s1 : Link M A N O N6 R6 Ow} {pl len : Usize}
      (settle : Apply6Settle mem s address actions s1 pl len)
      (rest : Apply6Rest mem s1 now address actions confirmed pl len after s') :
      Apply6Run s now address actions confirmed after s'

/-! ## Reading the body -/

private theorem bind_ok_intro {α β : Type _} {m : Result α} {f : α → Result β} {x : α} {y : β}
    (hm : m = ok x) (hf : f x = ok y) : (do let a ← m; f a) = ok y := by
  subst hm
  simpa only [Std.bind_ok] using hf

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

/-- The body's restamp condition is `apply6Restamp`. -/
private theorem restamp_body (f failed same y r s : Bool) :
    ((((f || failed) || (¬ same)) || (y && r)) || ((¬ ((f || failed) || (¬ same))) && (¬ (!s)))) =
      (f || failed || !same || (y && r) || (!(f || failed || !same) && s)) := by
  cases f <;> cases failed <;> cases same <;> cases y <;> cases r <;> cases s <;> rfl

private theorem want_ite (sol : nd.Solicit) (moved : Bool) (kept : nd.Solicit) :
    (if (!apply6Solicits sol) = true then (if moved = true then ok nd.Solicit.Nothing else ok kept)
      else ok sol : Result nd.Solicit) = ok (apply6WantNs sol moved kept) := by
  cases sol <;> cases moved <;> rfl

private theorem ns_ite {c : Prop} [Decidable c] {unheld : When} {before : nd.Neighbour6} :
    (if c then ok unheld else ok before.ns_spaced_from : Result When) =
      ok (apply6NsFrom (decide c) unheld before) := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    simp [apply6NsFrom, hc]
  · rw [ite_eq_right hc]
    simp [apply6NsFrom, hc]

private theorem ns_of {c : Prop} [Decidable c] {unheld z : When} {before : nd.Neighbour6}
    (h : (if c then ok unheld else ok before.ns_spaced_from : Result When) = ok z) :
    z = apply6NsFrom (decide c) unheld before := by
  rw [ns_ite, ok.injEq] at h
  exact h.symm

private theorem routers_of {s s1 : Link M A N O N6 R6 Ow} {address : U128} {routers : nd.Routers}
    (h : (if apply6Removes routers = true then discovery.Link.remove_router mem s address
      else ok s) = ok s1) :
    Apply6Routers mem s address routers s1 := by
  cases routers
  · simp only [apply6Removes, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .keep rfl
  · simp only [apply6Removes, ↓reduceIte] at h
    exact .remove rfl h

private theorem routers_ite {s s1 : Link M A N O N6 R6 Ow} {address : U128} {routers : nd.Routers}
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

private theorem evict_of {s1 s2 : Link M A N O N6 R6 Ow} {fresh : Bool} {before : nd.Neighbour6}
    (h : (if (fresh && (before.address != 0#u128)) = true then
      discovery.Link.note_ns_evicted mem s1 before.ns_spaced_from else ok s1) = ok s2) :
    Apply6Evict mem s1 fresh before s2 := by
  replace h := ite_ok_cases h
  rcases h with ⟨hc, run⟩ | ⟨hc, run⟩
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    exact .note hc.1 hc.2 run
  · rw [ok.injEq] at run
    subst run
    exact .keep (by simpa using hc)

private theorem ite_of_evict {s1 s2 : Link M A N O N6 R6 Ow} {fresh : Bool}
    {before : nd.Neighbour6} (h : Apply6Evict mem s1 fresh before s2) :
    (if (fresh && (before.address != 0#u128)) = true then
      discovery.Link.note_ns_evicted mem s1 before.ns_spaced_from else ok s1) = ok s2 := by
  cases h with
  | note isFresh held run => exact ite_intro_pos (by simp [isFresh, held]) run
  | keep spare => exact ite_intro_neg (by simpa using spare) rfl

set_option hygiene false in
/-- A run's row write, read back into `place : Apply6Place … (decide (pl = len)) …`. -/
local macro "place_to_run" : tactic => `(tactic| (
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨sl, hsl, h⟩ := h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨before, hbefore, h⟩ := h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨s2, hs2, h⟩ := h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨same, hsame, h⟩ := h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨nsf, hns, h⟩ := h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨⟨w, b3⟩, hw, h⟩ := h
    try simp only [uncurry_apply_pair] at h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨w1, hw1, h⟩ := h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨b4, hb4, h⟩ := h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨⟨r, b5⟩, hr, h⟩ := h
    try simp only [uncurry_apply_pair] at h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨b6, hb6, h⟩ := h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨⟨i1, i2, i3⟩, ht, h⟩ := h
    try simp only [uncurry_apply_pair] at h
    have evict := evict_of mem hs2
    obtain rfl := ns_of hns
    obtain ⟨rfl, rfl⟩ : w = actions.solicit ∧ b3 = !apply6Solicits actions.solicit := by
      cases hsol : actions.solicit <;> simp only [hsol, ok.injEq, Prod.mk.injEq] at hw <;>
        obtain ⟨rfl, rfl⟩ := hw <;> exact ⟨rfl, rfl⟩
    obtain rfl : b4 = LinkLayerNdCore.readConfirmed confirmed := by
      cases confirmed <;> simp only [ok.injEq] at hb4 <;> exact hb4.symm
    obtain ⟨rfl, rfl⟩ : r = en.reach ∧ b5 = apply6IsReachable en.reach := by
      cases hre : en.reach <;> simp only [hre, ok.injEq, Prod.mk.injEq] at hr <;>
        obtain ⟨rfl, rfl⟩ := hr <;> exact ⟨rfl, rfl⟩
    obtain rfl : b6 = !apply6Solicits actions.solicit := by
      cases hsol : actions.solicit <;> simp only [hsol, ok.injEq] at hb6 <;> exact hb6.symm
    rw [moved_body, want_ite, ok.injEq] at hw1
    subst hw1
    have stamp : Apply6Stamp now s2.nd.reachable_ms en.reach before
        (apply6Moved (decide (pl = len)) before same)
        (apply6Restamp (apply6Moved (decide (pl = len)) before same) confirmed en.reach
          actions.solicit) i1 i2 i3 := by
      replace ht := ite_ok_cases ht
      rcases ht with ⟨hc, ht⟩ | ⟨hc, ht⟩
      · rw [restamp_body] at hc
        replace ht := ReceiveBufferProofs.bind_ok_inv ht
        obtain ⟨i4, hi4, ht⟩ := ht
        replace ht := ReceiveBufferProofs.bind_ok_inv ht
        obtain ⟨i5, hi5, ht⟩ := ht
        simp only [ok.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        rw [moved_body, ite_ok, ok.injEq] at hi4
        subst hi4
        refine .stamp hc ?_
        cases hre : en.reach <;> simp only [hre, lift, Std.bind_ok, ok.injEq] at hi5
        · subst hi5
          exact .incomplete rfl
        · exact .reachable rfl hi5
        · subst hi5
          exact .stale rfl
        · exact .delay rfl hi5
        · subst hi5
          exact .probe rfl
      · rw [restamp_body] at hc
        simp only [ok.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        exact .keep (Bool.eq_false_iff.mpr hc)
    have place := Apply6Place.mk (mem := mem) (slice := hsl) (row := hbefore) (evict := evict)
      (sameReach := hsame) (stamp := stamp) (finish := h)))

set_option hygiene false in
/-- From `place : Apply6Place … (decide (pl = len)) …`, the translation's row write answers. -/
local macro "place_of_run" : tactic => `(tactic| (
    refine bind_ok_intro place.slice ?_
    refine bind_ok_intro place.row ?_
    refine bind_ok_intro (ite_of_evict mem place.evict) ?_
    refine bind_ok_intro place.sameReach ?_
    refine bind_ok_intro ns_ite ?_
    refine bind_ok_intro (x := (actions.solicit, !apply6Solicits actions.solicit)) ?_ ?_
    · cases hsol : actions.solicit <;> rfl
    try simp only [uncurry_apply_pair]
    refine bind_ok_intro
      (x := apply6WantNs actions.solicit (apply6Moved (decide (pl = len)) before same) before.want_ns)
      ?_ ?_
    · rw [moved_body]
      exact want_ite _ _ _
    refine bind_ok_intro (x := LinkLayerNdCore.readConfirmed confirmed) ?_ ?_
    · cases confirmed <;> rfl
    refine bind_ok_intro (x := (en.reach, apply6IsReachable en.reach)) ?_ ?_
    · cases hre : en.reach <;> rfl
    try simp only [uncurry_apply_pair]
    refine bind_ok_intro (x := !apply6Solicits actions.solicit) ?_ ?_
    · cases hsol : actions.solicit <;> rfl
    refine bind_ok_intro (x := (since, deadline, sent)) ?_ ?_
    · cases place.stamp with
      | stamp stamped timer =>
        refine ite_intro_pos (by rw [restamp_body]; exact stamped) ?_
        refine bind_ok_intro
          (x := if apply6Moved (decide (pl = len)) before same = true then 0#u8 else before.sent)
          ?_ ?_
        · rw [moved_body]
          exact ite_ok _ _ _
        refine bind_ok_intro (x := deadline) ?_ ?_
        · cases timer with
          | incomplete state => simp only [state]
          | reachable state timer => simp only [state, lift, Std.bind_ok, timer]
          | stale state => simp only [state]
          | delay state timer => simp only [state, lift, Std.bind_ok, timer]
          | probe state => simp only [state]
        rfl
      | keep kept =>
        exact ite_intro_neg (by rw [restamp_body]; exact Bool.eq_false_iff.mp kept) rfl
    try simp only [uncurry_apply_pair]
    exact place.finish))

/-- A run of `apply6` is an `Apply6Run`. -/
theorem apply6_to_run (s : Link M A N O N6 R6 Ow) (now : U64) (address : U128)
    (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (s' : Link M A N O N6 R6 Ow)
    (h : discovery.Link.apply6 mem s now address after actions confirmed = ok s') :
    Apply6Run mem s now address actions confirmed after s' := by
  unfold discovery.Link.apply6 at h
  replace h := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨b, hb, h⟩ := h
  obtain rfl : b = apply6Removes actions.routers := by
    cases hr : actions.routers <;> simp only [hr, ok.injEq] at hb <;> exact hb.symm
  replace h := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := h
  have routers := routers_of mem hs1
  replace h := ReceiveBufferProofs.bind_ok_inv h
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
  replace h := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨pl, hpl, h⟩ := h
  cases after with
  | none =>
    try simp only [] at h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨len, hlen, h⟩ := h
    have settle : Apply6Settle mem s address actions s1 pl len :=
      { routers := routers, kept := hq, place := hpl, size := hlen }
    replace h := ite_ok_cases h
    rcases h with ⟨found, h⟩ | ⟨missing, h⟩
    · obtain ⟨sl, hsl, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      replace h := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨evicted, hrow, h⟩ := h
      replace h := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨s2, hnote, h⟩ := h
      replace h := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨⟨sl2, back⟩, hborrow, h⟩ := h
      try simp only [uncurry_apply_pair] at h
      replace h := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨sl3, hclear, h⟩ := h
      simp only [ok.injEq] at h
      subst h
      exact .kept settle (.forget found hsl hrow hnote hborrow hclear)
    · rw [ok.injEq] at h
      subst h
      exact .kept settle (.absent missing)
  | some en =>
    try simp only [] at h
    replace h := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨len, hlen, h⟩ := h
    have settle : Apply6Settle mem s address actions s1 pl len :=
      { routers := routers, kept := hq, place := hpl, size := hlen }
    replace h := ite_ok_cases h
    rcases h with ⟨missing, h⟩ | ⟨found, h⟩
    · obtain ⟨v, hv, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      replace h := ite_ok_cases h
      rcases h with ⟨spare, h⟩ | ⟨spare, h⟩
      · rw [ok.injEq] at h
        subst h
        rw [spare] at hv
        exact .kept settle (.full missing hv)
      · place_to_run
        rw [decide_eq_true missing] at place
        exact .kept settle (.fresh missing hv spare place)
    · place_to_run
      rw [decide_eq_false found] at place
      exact .kept settle (.update found place)

/-- An `Apply6Run` is a run of `apply6`. -/
theorem apply6_of_run (s : Link M A N O N6 R6 Ow) (now : U64) (address : U128)
    (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (s' : Link M A N O N6 R6 Ow) (run : Apply6Run mem s now address actions confirmed after s') :
    discovery.Link.apply6 mem s now address after actions confirmed = ok s' := by
  unfold discovery.Link.apply6
  refine bind_ok_intro (x := apply6Removes actions.routers) ?_ ?_
  · cases hr : actions.routers <;> rfl
  cases run with
  | @unreachable s1 routers unreachable fail =>
    refine bind_ok_intro (routers_ite mem routers) ?_
    refine bind_ok_intro (x := true) ?_ ?_
    · simp only [unreachable]
    exact ite_intro_pos rfl fail
  | @kept s1 pl len settle rest =>
    refine bind_ok_intro (routers_ite mem settle.routers) ?_
    refine bind_ok_intro (x := false) ?_ ?_
    · cases hq : actions.queued
      · rfl
      · rfl
      · exact absurd hq settle.kept
    refine ite_intro_neg Bool.false_ne_true ?_
    refine bind_ok_intro settle.place ?_
    cases rest with
    | forget found slice row note borrow clear =>
      try simp only []
      refine bind_ok_intro settle.size ?_
      refine ite_intro_pos found ?_
      refine bind_ok_intro slice ?_
      refine bind_ok_intro row ?_
      refine bind_ok_intro note ?_
      refine bind_ok_intro borrow ?_
      try simp only [uncurry_apply_pair]
      refine bind_ok_intro clear ?_
      rfl
    | absent missing =>
      try simp only []
      refine bind_ok_intro settle.size ?_
      exact ite_intro_neg missing rfl
    | full missing victim =>
      try simp only []
      refine bind_ok_intro settle.size ?_
      refine ite_intro_pos missing ?_
      refine bind_ok_intro victim ?_
      exact ite_intro_pos rfl rfl
    | @fresh en v sl before s2 same since deadline sent _ missing victim spare place =>
      try simp only []
      refine bind_ok_intro settle.size ?_
      refine ite_intro_pos missing ?_
      refine bind_ok_intro victim ?_
      refine ite_intro_neg spare ?_
      rw [← decide_eq_true missing] at place
      place_of_run
    | @update en sl before s2 same since deadline sent _ found place =>
      try simp only []
      refine bind_ok_intro settle.size ?_
      refine ite_intro_neg found ?_
      rw [← decide_eq_false found] at place
      place_of_run

/-- The effect lemma of `discovery::Link::apply6`, the only proof that unfolds it. -/
theorem apply6_effect (s : Link M A N O N6 R6 Ow) (now : U64) (address : U128)
    (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (s' : Link M A N O N6 R6 Ow) :
    discovery.Link.apply6 mem s now address after actions confirmed = ok s' ↔
      Apply6Run mem s now address actions confirmed after s' :=
  ⟨apply6_to_run mem s now address after actions confirmed s',
    apply6_of_run mem s now address after actions confirmed s'⟩

/-! ## Reading a run -/

variable {mem}

/-- A row the cache held is never noted as evicted. -/
theorem Apply6Evict.eq_of_held {s1 s2 : Link M A N O N6 R6 Ow} {before : nd.Neighbour6}
    (h : Apply6Evict mem s1 false before s2) : s2 = s1 := by
  cases h with
  | note isFresh _ _ => cases isFresh
  | keep _ => rfl

/-- The router step keeps the link when the step keeps the router. -/
theorem Apply6Routers.eq_of_keep {s s1 : Link M A N O N6 R6 Ow} {address : U128}
    {routers : nd.Routers} (h : Apply6Routers mem s address routers s1) (keep : routers = .Keep) :
    s1 = s := by
  cases h with
  | keep _ => rfl
  | remove remove _ => rw [keep] at remove; cases remove

end LinkEffect
