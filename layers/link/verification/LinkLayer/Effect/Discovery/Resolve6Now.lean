import Library
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Lemmas.Nd.HostRfc
import FictionetLayerLink.Groups.discovery_Link_resolve6_now

/-! # `discovery::Link::resolve6_now`, the one place proofs read it

`resolve6_now` starts address resolution (RFC 4861 section 7.2.2) for a next
hop the cache has no row for. It gives the hop an INCOMPLETE entry and asks for
a multicast solicitation through `apply6`. It changes nothing when the hop is
no address to resolve, the cache holds it, the interface has no address to ask
from, there is no room for the failure report the lookup may need, or no place
is left for the hop.

`resolve6_now_effect` states this as `Resolve6NowRun`. It is the only proof
that unfolds `discovery.Link.resolve6_now`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The entry a new lookup starts with. -/
def lookupEntry (listed : Bool) : nd.Entry :=
  { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8,
    router := if listed then .Yes else .No }

/-- What a new lookup asks for: a multicast solicitation. -/
def lookupActions : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }

/-- The hop has an address to resolve, and the cache of `len` rows has none for it. -/
structure Resolve6Wanted (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) (len : Usize) : Prop where
  serial : s.resolution_serial ≠ core.num.U64.MAX
  specified : address ≠ 0#u128
  notLoopback : address ≠ 1#u128
  unicast : nd.is_multicast address = ok false
  size : nd.Nd.cache_len mem s.nd = ok len
  absent : ∃ at_, nd.Nd.place mem s.nd address = ok at_ ∧ ¬ at_ < len

/-- The hop is wanted, there is an address to ask from and room for the report
of a failed lookup, and `listed` says whether the hop is a default router. -/
structure Resolve6Allowed (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) (len : Usize)
    (listed : Bool) : Prop where
  wanted : Resolve6Wanted mem s address len
  source : ∃ source, nd.Nd.assigned_source mem s.nd = ok source ∧ source ≠ 0#u128
  credit : Link.has_resolution_credit mem s true = ok true
  router : nd.Nd.is_router mem s.nd address = ok listed

/-- Why a call leaves the link as it was. -/
inductive Resolve6NowStays (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) : Prop
  /-- No unused resolution token, or no address a host resolves. -/
  | unaskable {group : Bool} (read : nd.is_multicast address = ok group)
      (no : s.resolution_serial = core.num.U64.MAX ∨ address = 0#u128 ∨ address = 1#u128 ∨
        group = true)
  /-- The cache has a row for the hop. -/
  | held {at_ len : Usize} (unicast : nd.is_multicast address = ok false)
      (place : nd.Nd.place mem s.nd address = ok at_)
      (size : nd.Nd.cache_len mem s.nd = ok len) (found : at_ < len)
  /-- The interface has no assigned address. -/
  | noSource {len : Usize} (wanted : Resolve6Wanted mem s address len)
      (source : nd.Nd.assigned_source mem s.nd = ok 0#u128)
  /-- No room for the report of a failed lookup. -/
  | noCredit {len : Usize} {source : U128} (wanted : Resolve6Wanted mem s address len)
      (assigned : nd.Nd.assigned_source mem s.nd = ok source) (some : source ≠ 0#u128)
      (credit : Link.has_resolution_credit mem s true = ok false)
  /-- The hop is no default router, and one more busy row would leave no other. -/
  | crowded {len active next : Usize} (allowed : Resolve6Allowed mem s address len false)
      (count : nd.Nd.active_count mem s.nd = ok active) (step : active + 1#usize = ok next)
      (crowd : next ≥ len)
  /-- No row gives way to the hop. -/
  | full {len active next : Usize} {listed : Bool} {claim : nd.Claim}
      (allowed : Resolve6Allowed mem s address len listed)
      (count : nd.Nd.active_count mem s.nd = ok active) (step : active + 1#usize = ok next)
      (spare : ¬ (listed = false ∧ next ≥ len))
      (claimOf : discovery.Link.claim_of mem s address .Multicast = ok claim)
      (victim : nd.Nd.victim mem s.nd claim = ok len)

/-- The effect relation of `discovery::Link::resolve6_now`. -/
inductive Resolve6NowRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  | stays (why : Resolve6NowStays mem s address) : Resolve6NowRun s now address s
  /-- A lookup starts in row `v`. -/
  | asks {len active next v : Usize} {listed : Bool} {claim : nd.Claim}
      {s' : Link M A N O N6 R6 D6 Ow OU}
      (allowed : Resolve6Allowed mem s address len listed)
      (count : nd.Nd.active_count mem s.nd = ok active) (step : active + 1#usize = ok next)
      (spare : ¬ (listed = false ∧ next ≥ len))
      (claimOf : discovery.Link.claim_of mem s address .Multicast = ok claim)
      (victim : nd.Nd.victim mem s.nd claim = ok v) (row : v ≠ len)
      (run : discovery.Link.apply6 mem s now address (some (lookupEntry listed)) lookupActions
        .No = ok s') :
      Resolve6NowRun s now address s'

/-- `resolve6_now` does exactly what `Resolve6NowRun` says. -/
theorem resolve6_now_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.resolve6_now mem s now address = ok s' ↔ Resolve6NowRun mem s now address s' := by
  have asked (listed : Bool) :
      (do
        let router ← if listed = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No
        let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
        discovery.Link.apply6 mem s now address after1 actions discovery.Confirmed.No) =
      discovery.Link.apply6 mem s now address (some (lookupEntry listed)) lookupActions .No := by
    cases listed <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, nud_step_none_send,
        Std.uncurry_apply_pair] <;> rfl
  constructor
  · intro h
    unfold discovery.Link.resolve6_now at h
    obtain ⟨group, unicast, h⟩ := Library.bind_ok_inv h
    split at h
    · rename_i no
      cases Library.ok_inj h
      exact .stays (.unaskable unicast (by simpa [or_assoc] using no))
    rename_i askable
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at askable
    obtain ⟨⟨⟨serial, specified⟩, notLoopback⟩, rfl⟩ := askable
    obtain ⟨at_, place, h⟩ := Library.bind_ok_inv h
    obtain ⟨len, size, h⟩ := Library.bind_ok_inv h
    split at h
    · rename_i found
      cases Library.ok_inj h
      exact .stays (.held unicast place size found)
    rename_i absent
    have wanted : Resolve6Wanted mem s address len :=
      ⟨serial, specified, notLoopback, unicast, size, at_, place, absent⟩
    obtain ⟨source, assigned, h⟩ := Library.bind_ok_inv h
    split at h
    · rename_i none_
      cases Library.ok_inj h
      exact .stays (.noSource wanted (none_ ▸ assigned))
    rename_i some_
    obtain ⟨credit, room, h⟩ := Library.bind_ok_inv h
    cases credit with
    | false =>
      cases Library.ok_inj h
      exact .stays (.noCredit wanted assigned some_ room)
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨listed, router, h⟩ := Library.bind_ok_inv h
      have allowed : Resolve6Allowed mem s address len listed :=
        ⟨wanted, ⟨source, assigned, some_⟩, room, router⟩
      obtain ⟨active, count, h⟩ := Library.bind_ok_inv h
      obtain ⟨next, step, h⟩ := Library.bind_ok_inv h
      split at h
      · rename_i crowd
        cases Library.ok_inj h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at crowd
        obtain ⟨rfl, crowd⟩ := crowd
        exact .stays (.crowded allowed count step crowd)
      rename_i spare
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at spare
      obtain ⟨claim, claimOf, h⟩ := Library.bind_ok_inv h
      obtain ⟨v, victim, h⟩ := Library.bind_ok_inv h
      split at h
      · rename_i none_
        cases Library.ok_inj h
        exact .stays (.full allowed count step spare claimOf (none_ ▸ victim))
      rename_i row
      rw [asked] at h
      exact .asks allowed count step spare claimOf victim row h
  · have reaches {len : Usize} (wanted : Resolve6Wanted mem s address len) :
        discovery.Link.resolve6_now mem s now address = (do
          let source ← nd.Nd.assigned_source mem s.nd
          if source = 0#u128 then ok s
          else do
            let credit ← Link.has_resolution_credit mem s true
            if credit then do
              let listed ← nd.Nd.is_router mem s.nd address
              let active ← nd.Nd.active_count mem s.nd
              let next ← active + 1#usize
              if (¬ listed) && (next >= len) then ok s
              else do
                let claim ← discovery.Link.claim_of mem s address nd.Solicit.Multicast
                let v ← nd.Nd.victim mem s.nd claim
                if v = len then ok s
                else do
                  let router ← if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No
                  let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
                  discovery.Link.apply6 mem s now address after1 actions discovery.Confirmed.No
            else ok s) := by
      obtain ⟨at_, place, absent⟩ := wanted.absent
      unfold discovery.Link.resolve6_now
      rw [wanted.unicast, Std.bind_ok, ite_eq_right (by
        simp [wanted.serial, wanted.specified, wanted.notLoopback]),
        place, Std.bind_ok, wanted.size, Std.bind_ok, ite_eq_right absent]
    have permits {len : Usize} {listed : Bool} (allowed : Resolve6Allowed mem s address len listed)
        {active next : Usize} (count : nd.Nd.active_count mem s.nd = ok active)
        (step : active + 1#usize = ok next) :
        discovery.Link.resolve6_now mem s now address = (do
          if (¬ listed) && (next >= len) then ok s
          else do
            let claim ← discovery.Link.claim_of mem s address nd.Solicit.Multicast
            let v ← nd.Nd.victim mem s.nd claim
            if v = len then ok s
            else
              discovery.Link.apply6 mem s now address (some (lookupEntry listed)) lookupActions .No) := by
      obtain ⟨source, assigned, some_⟩ := allowed.source
      rw [reaches allowed.wanted, assigned, Std.bind_ok, ite_eq_right some_, allowed.credit,
        Std.bind_ok, ite_eq_left rfl, allowed.router, Std.bind_ok, count, Std.bind_ok, step,
        Std.bind_ok]
      simp only [asked]
    intro h
    cases h with
    | stays why =>
      cases why with
      | unaskable read no =>
        unfold discovery.Link.resolve6_now
        rw [read, Std.bind_ok, ite_eq_left (by simpa [or_assoc] using no)]
      | held unicast place size found =>
        unfold discovery.Link.resolve6_now
        rw [unicast, Std.bind_ok]
        split
        · rfl
        · rw [place, Std.bind_ok, size, Std.bind_ok, ite_eq_left found]
      | noSource wanted source =>
        rw [reaches wanted, source, Std.bind_ok, ite_eq_left rfl]
      | noCredit wanted assigned some_ credit =>
        rw [reaches wanted, assigned, Std.bind_ok, ite_eq_right some_, credit, Std.bind_ok]
        rfl
      | crowded allowed count step crowd =>
        rw [permits allowed count step, ite_eq_left (by simpa using crowd)]
      | full allowed count step spare claimOf victim =>
        rw [permits allowed count step, ite_eq_right (by simpa using spare), claimOf, Std.bind_ok,
          victim, Std.bind_ok, ite_eq_left rfl]
    | asks allowed count step spare claimOf victim row run =>
      rw [permits allowed count step, ite_eq_right (by simpa using spare), claimOf, Std.bind_ok,
        victim, Std.bind_ok, ite_eq_right row]
      exact run

/-- With no unused token, a call keeps the link: a row and its lookup stay. -/
theorem resolve6_now_exhausted (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128)
    (exhausted : s.resolution_serial = core.num.U64.MAX) :
    discovery.Link.resolve6_now mem s now address = ok s := by
  obtain ⟨_, read, _⟩ := Library.ok_of_spec (LinkNdHostRfc.is_multicast_spec address)
  exact (resolve6_now_effect mem s now address s).mpr (.stays (.unaskable read (.inl exhausted)))

end LinkEffect
