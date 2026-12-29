import LinkLayer.Inv.State.Invariant
import PartFrame
import LinkLayer.Record.Link
import LinkLayer.Record.Spec

/-! # Frame for `StateInv`: owed-frame and owed-up rings

`OwedFld` names each field of `LinkLayerState.StateInv` in this group, with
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
inductive OwedFld where
  | owedStartLt | owedLenLe | deferredLe | deferredLast | lastDeferralLe | priorDeferralLt
  | deferralsRel | deferredNowFresh
  | owedArpRel | owedNdRel | owedUpStartLt | owedUpLenLe | owedUpEq
  deriving DecidableEq, Repr

/-- The `Part`s of the native record that each field reads. -/
def OwedFld.reads : OwedFld → List Part
  | .owedStartLt => [.owedStart]
  | .owedLenLe => [.owedLen]
  | .deferredLe => [.deferred, .now]
  | .deferredLast => [.deferred, .lastDeferral]
  | .lastDeferralLe => [.lastDeferral, .now]
  | .priorDeferralLt => [.lastDeferral, .priorDeferral]
  | .deferralsRel => [.lastDeferral, .priorDeferral, .now]
  | .deferredNowFresh => [.lastDeferral, .priorDeferral, .now, .owed, .owedStart, .owedLen]
  | .owedArpRel => [.address, .owed, .owedStart, .owedLen]
  | .owedNdRel => [.now, .address, .owed, .owedStart, .owedLen]
  | .owedUpStartLt => [.owedUpStart, .owedUp]
  | .owedUpLenLe => [.owedUpLen, .owedUp]
  | .owedUpEq => [.owedUp, .owedUpStart, .owedUpLen]

/-- The `SpecPart`s of the RFC state that each field reads. -/
def OwedFld.specReads : OwedFld → List SpecPart
  | .owedStartLt => []
  | .owedLenLe => []
  | .deferredLe => []
  | .deferredLast => []
  | .lastDeferralLe => []
  | .priorDeferralLt => []
  | .deferralsRel => [.ndDeferrals]
  | .deferredNowFresh => [.ndDeferrals]
  | .owedArpRel => [.arpOwed]
  | .owedNdRel => [.arpClock, .ndOwn, .ndCache, .ndOwedNa, .ndMissedDeadline, .ndDeferrals]
  | .owedUpStartLt => []
  | .owedUpLenLe => []
  | .owedUpEq => [.ndOwedUp]

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def OwedFld.Touched (f : OwedFld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged

/-- Each field's exact statement in `StateInv`. -/
def OwedFld.holds (f : OwedFld) (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) : Prop :=
  match f with
  | .owedStartLt => s.owed_start.val < 8
  | .owedLenLe => s.owed_len.val ≤ 8
  | .deferredLe => ∀ t : U64, s.deferred = .At t → t.val ≤ s.now.val
  | .deferredLast => ∀ t : U64, s.deferred = .At t → s.last_deferral = .At t
  | .lastDeferralLe => ∀ u : U64, s.last_deferral = .At u → u.val ≤ s.now.val
  | .priorDeferralLt => ∀ u : U64, s.prior_deferral = .At u →
        ∃ v : U64, s.last_deferral = .At v ∧ u.val < v.val
  | .deferralsRel => ∀ t : Nat, s.now.val ≤ t + 1 →
        (LinkEffect.whenAt s.last_deferral t || LinkEffect.whenAt s.prior_deferral t) = true → (q.nd.deferrals t).isSome
  | .deferredNowFresh => DeferredNowFresh q.nd.deferrals s
  | .owedArpRel => List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
        (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) q.arp.owed
  | .owedNdRel => ∃ dropped live,
        q.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, (q.nd.assigned x.target = true ∧
            (q.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
          (q.nd.missedDeadline = true ∨
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none)) ∧
        List.Forall₂ (NdNaRel c q s.address)
          (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live
  | .owedUpStartLt => s.owed_up_start.val < s.owed_up.val.length
  | .owedUpLenLe => s.owed_up_len.val ≤ s.owed_up.val.length
  | .owedUpEq => q.nd.owedUp =
        (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp

/-- Every field of this group holds of a state satisfying `StateInv`. -/
theorem OwedFld.ofInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (h : StateInv c s q) :
    ∀ f : OwedFld, f.holds c s q := by
  intro f
  cases f with
  | owedStartLt => exact h.owed_start_lt
  | owedLenLe => exact h.owed_len_le
  | deferredLe => exact h.deferred_le
  | deferredLast => exact h.deferred_last
  | lastDeferralLe => exact h.last_deferral_le
  | priorDeferralLt => exact h.prior_deferral_lt
  | deferralsRel => exact h.deferrals_rel
  | deferredNowFresh => exact h.deferred_now_fresh
  | owedArpRel => exact h.owed_arp_rel
  | owedNdRel => exact h.owed_nd_rel
  | owedUpStartLt => exact h.owed_up_start_lt
  | owedUpLenLe => exact h.owed_up_len_le
  | owedUpEq => exact h.owed_up_eq

/-- A field holds after a step that keeps every part it reads. -/
theorem OwedFld.frame (f : OwedFld) {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State}
    (ha : LinkAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds c s q) : f.holds c s' q' := by
  cases f with
  | owedStartLt =>
    have e0 : s'.owed_start = s.owed_start := ha .owedStart (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0]
    exact h
  | owedLenLe =>
    have e0 : s'.owed_len = s.owed_len := ha .owedLen (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0]
    exact h
  | deferredLe =>
    have e0 : s'.deferred = s.deferred := ha .deferred (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | deferredLast =>
    have e0 : s'.deferred = s.deferred := ha .deferred (by decide)
    have e1 : s'.last_deferral = s.last_deferral := ha .lastDeferral (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | lastDeferralLe =>
    have e0 : s'.last_deferral = s.last_deferral := ha .lastDeferral (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | priorDeferralLt =>
    have e0 : s'.last_deferral = s.last_deferral := ha .lastDeferral (by decide)
    have e1 : s'.prior_deferral = s.prior_deferral := ha .priorDeferral (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | deferralsRel =>
    have e0 : s'.last_deferral = s.last_deferral := ha .lastDeferral (by decide)
    have e1 : s'.prior_deferral = s.prior_deferral := ha .priorDeferral (by decide)
    have e2 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.nd.deferrals = q.nd.deferrals := hq .ndDeferrals (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0, e1, e2, g0]
    exact h
  | deferredNowFresh =>
    have e0 : s'.last_deferral = s.last_deferral := ha .lastDeferral (by decide)
    have e1 : s'.prior_deferral = s.prior_deferral := ha .priorDeferral (by decide)
    have e2 : s'.now = s.now := ha .now (by decide)
    have e3 : s'.owed = s.owed := ha .owed (by decide)
    have e4 : s'.owed_start = s.owed_start := ha .owedStart (by decide)
    have e5 : s'.owed_len = s.owed_len := ha .owedLen (by decide)
    have g0 : q'.nd.deferrals = q.nd.deferrals := hq .ndDeferrals (by decide)
    simp only [OwedFld.holds] at h ⊢
    rw [g0]
    exact ⟨by simpa only [LinkEffect.deferredBefore, e0, e1, e2, e3, e4, e5] using h.1,
      by simpa only [e0, e1, e2, e3, e4, e5] using h.2⟩
  | owedArpRel =>
    have e0 : s'.address = s.address := ha .address (by decide)
    have e1 : s'.owed = s.owed := ha .owed (by decide)
    have e2 : s'.owed_start = s.owed_start := ha .owedStart (by decide)
    have e3 : s'.owed_len = s.owed_len := ha .owedLen (by decide)
    have g0 : q'.arp.owed = q.arp.owed := hq .arpOwed (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0, e1, e2, e3, g0]
    exact h
  | owedNdRel =>
    have e0 : s'.now = s.now := ha .now (by decide)
    have e1 : s'.address = s.address := ha .address (by decide)
    have e2 : s'.owed = s.owed := ha .owed (by decide)
    have e3 : s'.owed_start = s.owed_start := ha .owedStart (by decide)
    have e4 : s'.owed_len = s.owed_len := ha .owedLen (by decide)
    have g0 : q'.arp.clock = q.arp.clock := hq .arpClock (by decide)
    have g1 : q'.nd.own = q.nd.own := hq .ndOwn (by decide)
    have g2 : q'.nd.cache = q.nd.cache := hq .ndCache (by decide)
    have g3 : q'.nd.owedNa = q.nd.owedNa := hq .ndOwedNa (by decide)
    have g4 : q'.nd.missedDeadline = q.nd.missedDeadline := hq .ndMissedDeadline (by decide)
    have g5 : q'.nd.deferrals = q.nd.deferrals := hq .ndDeferrals (by decide)
    simp only [OwedFld.holds] at h ⊢
    unfold NdNaRel _root_.Link.Calls.NdState.assigned at h ⊢
    simp only [e0, e1, e2, e3, e4, g0, g1, g2, g3, g4, g5]
    exact h
  | owedUpStartLt =>
    have e0 : s'.owed_up_start = s.owed_up_start := ha .owedUpStart (by decide)
    have e1 : s'.owed_up = s.owed_up := ha .owedUp (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | owedUpLenLe =>
    have e0 : s'.owed_up_len = s.owed_up_len := ha .owedUpLen (by decide)
    have e1 : s'.owed_up = s.owed_up := ha .owedUp (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | owedUpEq =>
    have e0 : s'.owed_up = s.owed_up := ha .owedUp (by decide)
    have e1 : s'.owed_up_start = s.owed_up_start := ha .owedUpStart (by decide)
    have e2 : s'.owed_up_len = s.owed_up_len := ha .owedUpLen (by decide)
    have g0 : q'.nd.owedUp = q.nd.owedUp := hq .ndOwedUp (by decide)
    simp only [OwedFld.holds] at h ⊢
    simp only [e0, e1, e2, g0]
    exact h

end LinkStateFrame
