import Library
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Lemmas.Nd.HostRfc
import FictionetLayerLink.Groups.discovery_Link_resolve6_now

/-! # `discovery::Link::resolve6_now`, the one place proofs read it

`resolve6_now` starts address resolution (RFC 4861 section 7.2.2) for a next
hop the cache has no row for. It gives the hop an INCOMPLETE entry and asks for
a multicast solicitation through `apply6`. It changes nothing when the hop is
no address to resolve, the cache holds it, IP is still owed the failure of an
earlier lookup of it, the interface has no address to ask from, there is no room for the failure report the lookup may need, or no place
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

/-- The hop has an address to resolve, the cache of `len` rows has none for it, and IP is not
owed the failure of an earlier lookup of it. -/
structure Resolve6Wanted (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) (len : Usize) : Prop where
  specified : address ≠ 0#u128
  notLoopback : address ≠ 1#u128
  unicast : nd.is_multicast address = ok false
  size : nd.Nd.cache_len mem s.nd = ok len
  absent : ∃ at_, nd.Nd.place mem s.nd address = ok at_ ∧ ¬ at_ < len
  told : Link.owes_failure mem s (.V6 (core.num.U128.to_be_bytes address)) = ok false

/-- The hop is wanted, and there is an address to ask from and room for the report
of a failed lookup. -/
structure Resolve6Allowed (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) (len : Usize) : Prop where
  wanted : Resolve6Wanted mem s address len
  source : ∃ source, nd.Nd.assigned_source mem s.nd = ok source ∧ source ≠ 0#u128
  credit : Link.has_resolution_credit mem s true = ok true

/-- Why a call leaves the link as it was. -/
inductive Resolve6NowStays (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) : Prop
  /-- No address a host resolves. -/
  | unaskable {group : Bool} (read : nd.is_multicast address = ok group)
      (no : address = 0#u128 ∨ address = 1#u128 ∨ group = true)
  /-- The cache has a row for the hop. -/
  | held {at_ len : Usize} (unicast : nd.is_multicast address = ok false)
      (place : nd.Nd.place mem s.nd address = ok at_)
      (size : nd.Nd.cache_len mem s.nd = ok len) (found : at_ < len)
  /-- IP is still owed the failure of an earlier lookup of the hop. -/
  | owed {at_ len : Usize} (specified : address ≠ 0#u128) (notLoopback : address ≠ 1#u128)
      (unicast : nd.is_multicast address = ok false)
      (place : nd.Nd.place mem s.nd address = ok at_)
      (size : nd.Nd.cache_len mem s.nd = ok len) (absent : ¬ at_ < len)
      (owes : Link.owes_failure mem s (.V6 (core.num.U128.to_be_bytes address)) = ok true)
  /-- The interface has no assigned address. -/
  | noSource {len : Usize} (wanted : Resolve6Wanted mem s address len)
      (source : nd.Nd.assigned_source mem s.nd = ok 0#u128)
  /-- No room for the report of a failed lookup. -/
  | noCredit {len : Usize} {source : U128} (wanted : Resolve6Wanted mem s address len)
      (assigned : nd.Nd.assigned_source mem s.nd = ok source) (some : source ≠ 0#u128)
      (credit : Link.has_resolution_credit mem s true = ok false)
  /-- No row gives way to the hop. -/
  | full {len : Usize} {claim : nd.Claim} (allowed : Resolve6Allowed mem s address len)
      (claimOf : discovery.Link.claim_of mem s address .Multicast = ok claim)
      (victim : nd.Nd.victim mem s.nd claim = ok len)

/-- The effect relation of `discovery::Link::resolve6_now`. -/
inductive Resolve6NowRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  | stays (why : Resolve6NowStays mem s address) : Resolve6NowRun s now address s
  /-- A lookup starts in row `v`; `listed` says whether the hop is a default router. -/
  | asks {len v : Usize} {listed : Bool} {claim : nd.Claim} {s' : Link M A N O N6 R6 D6 Ow OU}
      (allowed : Resolve6Allowed mem s address len)
      (claimOf : discovery.Link.claim_of mem s address .Multicast = ok claim)
      (victim : nd.Nd.victim mem s.nd claim = ok v) (row : v ≠ len)
      (router : nd.Nd.is_router mem s.nd address = ok listed)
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
    obtain ⟨⟨specified, notLoopback⟩, rfl⟩ := askable
    obtain ⟨at_, place, h⟩ := Library.bind_ok_inv h
    obtain ⟨len, size, h⟩ := Library.bind_ok_inv h
    split at h
    · rename_i found
      cases Library.ok_inj h
      exact .stays (.held unicast place size found)
    rename_i absent
    rw [lift, Std.bind_ok] at h
    obtain ⟨owes, owed, h⟩ := Library.bind_ok_inv h
    cases owes with
    | true =>
      cases Library.ok_inj h
      exact .stays (.owed specified notLoopback unicast place size absent owed)
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have wanted : Resolve6Wanted mem s address len :=
      ⟨specified, notLoopback, unicast, size, ⟨at_, place, absent⟩, owed⟩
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
      have allowed : Resolve6Allowed mem s address len := ⟨wanted, ⟨source, assigned, some_⟩, room⟩
      obtain ⟨claim, claimOf, h⟩ := Library.bind_ok_inv h
      obtain ⟨v, victim, h⟩ := Library.bind_ok_inv h
      split at h
      · rename_i none_
        cases Library.ok_inj h
        exact .stays (.full allowed claimOf (none_ ▸ victim))
      rename_i row
      obtain ⟨listed, router, h⟩ := Library.bind_ok_inv h
      rw [asked] at h
      exact .asks allowed claimOf victim row router h
  · have reaches {len : Usize} (wanted : Resolve6Wanted mem s address len) :
        discovery.Link.resolve6_now mem s now address = (do
          let source ← nd.Nd.assigned_source mem s.nd
          if source = 0#u128 then ok s
          else do
            let credit ← Link.has_resolution_credit mem s true
            if credit then do
              let claim ← discovery.Link.claim_of mem s address nd.Solicit.Multicast
              let v ← nd.Nd.victim mem s.nd claim
              if v = len then ok s
              else do
                let listed ← nd.Nd.is_router mem s.nd address
                let router ← if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No
                let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
                discovery.Link.apply6 mem s now address after1 actions discovery.Confirmed.No
            else ok s) := by
      obtain ⟨at_, place, absent⟩ := wanted.absent
      unfold discovery.Link.resolve6_now
      rw [wanted.unicast, Std.bind_ok, ite_eq_right (by
        simp [wanted.specified, wanted.notLoopback]),
        place, Std.bind_ok, wanted.size, Std.bind_ok, ite_eq_right absent, lift, Std.bind_ok,
        wanted.told, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    have permits {len : Usize} (allowed : Resolve6Allowed mem s address len) :
        discovery.Link.resolve6_now mem s now address = (do
          let claim ← discovery.Link.claim_of mem s address nd.Solicit.Multicast
          let v ← nd.Nd.victim mem s.nd claim
          if v = len then ok s
          else do
            let listed ← nd.Nd.is_router mem s.nd address
            discovery.Link.apply6 mem s now address (some (lookupEntry listed)) lookupActions .No) := by
      obtain ⟨source, assigned, some_⟩ := allowed.source
      rw [reaches allowed.wanted, assigned, Std.bind_ok, ite_eq_right some_, allowed.credit,
        Std.bind_ok, ite_eq_left rfl]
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
      | owed specified notLoopback unicast place size absent owes =>
        unfold discovery.Link.resolve6_now
        rw [unicast, Std.bind_ok, ite_eq_right (by simp [specified, notLoopback]), place, Std.bind_ok,
          size, Std.bind_ok, ite_eq_right absent, lift, Std.bind_ok, owes, Std.bind_ok, ite_eq_left rfl]
      | noSource wanted source =>
        rw [reaches wanted, source, Std.bind_ok, ite_eq_left rfl]
      | noCredit wanted assigned some_ credit =>
        rw [reaches wanted, assigned, Std.bind_ok, ite_eq_right some_, credit, Std.bind_ok]
        rfl
      | full allowed claimOf victim =>
        rw [permits allowed, claimOf, Std.bind_ok, victim, Std.bind_ok, ite_eq_left rfl]
    | asks allowed claimOf victim row router run =>
      rw [permits allowed, claimOf, Std.bind_ok, victim, Std.bind_ok, ite_eq_right row, router,
        Std.bind_ok]
      exact run

end LinkEffect
