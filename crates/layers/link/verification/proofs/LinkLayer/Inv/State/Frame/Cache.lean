import LinkLayer.Inv.State.Invariant
import PartFrame
import LinkLayer.Record.Link
import LinkLayer.Record.Spec

/-! # Frame for `StateInv`: ND Neighbor Cache and solicitation spacing

`CacheFld` names each field of `LinkLayerState.StateInv` in this group, with
`holds` (the field's statement, word for word), `reads` and `specReads`
(the native and RFC-state parts it reads), `ofInv`, and `frame`: a
field holds after any step that keeps every part it reads. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host
open LinkLayerState LinkRecord

set_option autoImplicit false
open PartFrame

namespace LinkStateFrame

variable {lm : _root_.Link.Calls.LinkMemory}

/-- One field of `StateInv` in this group. -/
inductive CacheFld where
  | cacheNodup | cacheNonmcast | cacheEq | cacheFields | cacheUnsendable | cacheFailed
  | ndCooldown | owedNsPerm | nsTimesBound | nsUnheldLe | nsSourced | cacheSpacedLeSince
  | retransChangedAtLe
  deriving DecidableEq, Repr

/-- The `Part`s of the native record that each field reads. -/
def CacheFld.reads : CacheFld → List Part
  | .cacheNodup => [.ndCache]
  | .cacheNonmcast => [.ndCache]
  | .cacheEq => [.ndCache]
  | .cacheFields => [.ndReachableMs, .ndRetransMs, .ndCache, .now]
  | .cacheUnsendable => [.ndCache]
  | .cacheFailed => [.ndCache]
  | .ndCooldown => [.ndCache, .now]
  | .owedNsPerm => [.ndCache]
  | .nsTimesBound | .nsSourced => [.ndCache, .ndNsUnheld]
  | .nsUnheldLe => [.ndNsUnheld, .now]
  | .cacheSpacedLeSince => [.ndCache]
  | .retransChangedAtLe => [.now]

/-- The `SpecPart`s of the RFC state that each field reads. -/
def CacheFld.specReads : CacheFld → List SpecPart
  | .cacheNodup => []
  | .cacheNonmcast => []
  | .cacheEq => [.ndCache]
  | .cacheFields => [.ndSince, .ndSent]
  | .cacheUnsendable => [.ndEntered, .ndNsTimes]
  | .cacheFailed => []
  | .ndCooldown => [.ndFailedUntil]
  | .owedNsPerm => [.ndOwedNs]
  | .nsTimesBound => [.ndNsTimes]
  | .nsSourced => [.ndCache, .ndNsTimes, .ndLost]
  | .nsUnheldLe => []
  | .cacheSpacedLeSince => []
  | .retransChangedAtLe => [.ndRetransChangedAt]

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def CacheFld.Touched (f : CacheFld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged

/-- Each field's exact statement in `StateInv`. -/
def CacheFld.holds (f : CacheFld) (_c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) : Prop :=
  match f with
  | .cacheNodup => ∀ i j, i < s.nd.cache.val.length → j < s.nd.cache.val.length → i ≠ j →
        ∀ n1 n2, s.nd.cache.val[i]? = some n1 → s.nd.cache.val[j]? = some n2 →
          n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address
  | .cacheNonmcast => ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.address.val / 2 ^ 120 ≠ 0xff
  | .cacheEq => ∀ a : _root_.Link.Nd.Ip6,
        q.nd.cache a =
          (s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
            (fun n => if n.failed then none else some (readEntry n.entry))
  | .cacheFields => ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
        CacheFields s.now.val (cacheDeadline s.nd n) (q.nd.since (ip6Of n.address)) (q.nd.sent (ip6Of n.address)) n
  | .cacheUnsendable => ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
        CacheUnsendable (q.nd.entered (ip6Of n.address)) (q.nd.nsTimes (ip6Of n.address)).getLast? n
  | .cacheFailed => ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = true →
        n.entry.reach = .Incomplete ∧ n.want_ns = .Nothing ∧ n.deadline.val < U64.max
  | .ndCooldown => NdCooldownInv s.nd.cache.val s.now.val q.nd
  | .owedNsPerm => q.nd.owedNs.Perm
        (s.nd.cache.val.filterMap fun n =>
          if n.address == 0#u128 then none
          else (readSolicit n.want_ns).map (ip6Of n.address, ·))
  | .nsTimesBound => ∀ a t, t ∈ q.nd.nsTimes a →
        (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
          ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
        ((∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
          ∃ u : U64, lastAsked s.nd.ns_unheld a = .At u ∧ t ≤ u.val)
  | .nsUnheldLe => NotAfter s.nd.ns_unheld s.now.val
  | .nsSourced => NsSourced s.nd.ns_unheld s.nd.cache.val q.nd.cache q.nd.nsTimes q.nd.lost
  | .cacheSpacedLeSince => ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
        ∀ l : U64, n.ns_spaced_from = .At l → l.val ≤ n.since.val
  | .retransChangedAtLe => q.nd.retransChangedAt ≤ s.now.val

/-- Every field of this group holds of a state satisfying `StateInv`. -/
theorem CacheFld.ofInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (h : StateInv c s q) :
    ∀ f : CacheFld, f.holds c s q := by
  intro f
  cases f with
  | cacheNodup => exact h.cache_nodup
  | cacheNonmcast => exact h.cache_nonmcast
  | cacheEq => exact h.cache_eq
  | cacheFields => exact h.cache_fields
  | cacheUnsendable => exact h.cache_unsendable
  | cacheFailed => exact h.cache_failed
  | ndCooldown => exact h.nd_cooldown
  | owedNsPerm => exact h.owedNs_perm
  | nsTimesBound => exact h.nsTimes_bound
  | nsSourced => exact h.ns_sourced
  | nsUnheldLe => exact h.ns_unheld_le
  | cacheSpacedLeSince => exact h.cache_spaced_le_since
  | retransChangedAtLe => exact h.retransChangedAt_le

/-- A field holds after a step that keeps every part it reads. -/
theorem CacheFld.frame (f : CacheFld) {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State}
    (ha : LinkAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds c s q) : f.holds c s' q' := by
  cases f with
  | cacheNodup =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0]
    exact h
  | cacheNonmcast =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0]
    exact h
  | cacheEq =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    have g0 : q'.nd.cache = q.nd.cache := hq .ndCache (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | cacheFields =>
    have e0 : s'.nd.reachable_ms = s.nd.reachable_ms := ha .ndReachableMs (by decide)
    have e1 : s'.nd.retrans_ms = s.nd.retrans_ms := ha .ndRetransMs (by decide)
    have e2 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    have e3 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.nd.since = q.nd.since := hq .ndSince (by decide)
    have g1 : q'.nd.sent = q.nd.sent := hq .ndSent (by decide)
    simp only [CacheFld.holds] at h ⊢
    unfold cacheDeadline at h ⊢
    simp only [e0, e1, e2, e3, g0, g1]
    exact h
  | cacheUnsendable =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    have g0 : q'.nd.entered = q.nd.entered := hq .ndEntered (by decide)
    have g1 : q'.nd.nsTimes = q.nd.nsTimes := hq .ndNsTimes (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0, g0, g1]
    exact h
  | cacheFailed =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0]
    exact h
  | ndCooldown =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.nd.failedUntil = q.nd.failedUntil := hq .ndFailedUntil (by decide)
    simp only [CacheFld.holds] at h ⊢
    unfold NdCooldownInv at h ⊢
    simp only [e0, e1, g0]
    exact h
  | owedNsPerm =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    have g0 : q'.nd.owedNs = q.nd.owedNs := hq .ndOwedNs (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | nsTimesBound =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    have e1 : s'.nd.ns_unheld = s.nd.ns_unheld := ha .ndNsUnheld (by decide)
    have g0 : q'.nd.nsTimes = q.nd.nsTimes := hq .ndNsTimes (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h
  | nsSourced =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    have e1 : s'.nd.ns_unheld = s.nd.ns_unheld := ha .ndNsUnheld (by decide)
    have g0 : q'.nd.cache = q.nd.cache := hq .ndCache (by decide)
    have g1 : q'.nd.nsTimes = q.nd.nsTimes := hq .ndNsTimes (by decide)
    have g2 : q'.nd.lost = q.nd.lost := hq .ndLost (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0, e1, g0, g1, g2]
    exact h
  | nsUnheldLe =>
    have e0 : s'.nd.ns_unheld = s.nd.ns_unheld := ha .ndNsUnheld (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | cacheSpacedLeSince =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0]
    exact h
  | retransChangedAtLe =>
    have e0 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.nd.retransChangedAt = q.nd.retransChangedAt := hq .ndRetransChangedAt (by decide)
    simp only [CacheFld.holds] at h ⊢
    simp only [e0, g0]
    exact h

end LinkStateFrame
