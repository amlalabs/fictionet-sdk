import LinkLayer.Inv.State.Invariant
import PartFrame
import LinkLayer.Record.Link
import LinkLayer.Record.Spec

/-! # Frame for `StateInv`: ND own addresses and DAD

`OwnFld` names each field of `LinkLayerState.StateInv` in this group, with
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
inductive OwnFld where
  | ipv6Enabled | ownLenLe | ownNonzero | ownNodup | ownEq | dupsMem | dupsFalse | ownDadInv
  | ownRefusedInv | ownNonceInv
  deriving DecidableEq, Repr

/-- The `Part`s of the native record that each field reads. -/
def OwnFld.reads : OwnFld → List Part
  | .ipv6Enabled => []
  | .ownLenLe => [.ndOwnLen]
  | .ownNonzero => [.ndOwnLen, .ndOwn]
  | .ownNodup => [.ndOwn, .ndOwnLen]
  | .ownEq => [.ndOwn, .ndOwnLen]
  | .dupsMem => [.ndOwn, .ndOwnLen]
  | .dupsFalse => []
  | .ownDadInv => [.ndOwnLen, .ndOwn, .ndRetransMs, .now]
  | .ownRefusedInv => [.ndOwnLen, .ndOwn, .now]
  | .ownNonceInv => [.ndOwnLen, .ndOwn]

/-- The `SpecPart`s of the RFC state that each field reads. -/
def OwnFld.specReads : OwnFld → List SpecPart
  | .ipv6Enabled => [.ndIpv6Disabled]
  | .ownLenLe => []
  | .ownNonzero => []
  | .ownNodup => []
  | .ownEq => [.ndOwn]
  | .dupsMem => [.dups]
  | .dupsFalse => [.dups]
  | .ownDadInv => [.ndStarted, .ndDadTimes]
  | .ownRefusedInv => [.ndDadRefused, .ndStarted]
  | .ownNonceInv => [.ndDadNonce]

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def OwnFld.Touched (f : OwnFld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged

/-- Each field's exact statement in `StateInv`. -/
def OwnFld.holds (f : OwnFld) (_c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) : Prop :=
  match f with
  | .ipv6Enabled => q.nd.ipv6Disabled = false
  | .ownLenLe => s.nd.own_len.val ≤ 4
  | .ownNonzero => ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o →
        o.address ≠ 0#u128 ∧ o.address ≠ 1#u128 ∧ o.address.val / 2 ^ 120 ≠ 0xff
  | .ownNodup => ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup
  | .ownEq => (q.nd.own =
        (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
          match o.state with
          | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
          | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
          | .Duplicate => none)
  | .dupsMem => ∀ a : _root_.Link.Nd.Ip6, (∃ d, (a, d) ∈ q.dups) ↔
        ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Duplicate ∧ ip6Of o.address = a
  | .dupsFalse => ∀ p ∈ q.dups, p.2 = false
  | .ownDadInv => ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
        OwnDadFacts s.now.val s.nd.retrans_ms (q.nd.started (ip6Of o.address)) (q.nd.dadTimes (ip6Of o.address)) o
  | .ownRefusedInv => (∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o →
        o.state = .Tentative →
        q.nd.dadRefused (ip6Of o.address) =
          (match o.refused with | .Never => none | .At t => some t.val) ∧
        (∀ t : U64, o.refused = .At t →
          o.dad.sent.val = 0 ∧ q.nd.started (ip6Of o.address) ≤ t.val ∧ t.val ≤ s.now.val))
  | .ownNonceInv => ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o →
        o.state = .Tentative →
        o.nonce.val < 2 ^ 48 ∧
        q.nd.dadNonce (ip6Of o.address) = (if o.nonce = 0#u64 then none else some o.nonce.val)

/-- Every field of this group holds of a state satisfying `StateInv`. -/
theorem OwnFld.ofInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (h : StateInv c s q) :
    ∀ f : OwnFld, f.holds c s q := by
  intro f
  cases f with
  | ipv6Enabled => exact h.ipv6_enabled
  | ownLenLe => exact h.own_len_le
  | ownNonzero => exact h.own_nonzero
  | ownNodup => exact h.own_nodup
  | ownEq => exact h.own_eq
  | dupsMem => exact h.dups_mem
  | dupsFalse => exact h.dups_false
  | ownDadInv => exact h.own_dad_inv
  | ownRefusedInv => exact h.own_refused_inv
  | ownNonceInv => exact h.own_nonce_inv

/-- A field holds after a step that keeps every part it reads. -/
theorem OwnFld.frame (f : OwnFld) {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State}
    (ha : LinkAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds c s q) : f.holds c s' q' := by
  cases f with
  | ipv6Enabled =>
    have g0 : q'.nd.ipv6Disabled = q.nd.ipv6Disabled := hq .ndIpv6Disabled (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [g0]
    exact h
  | ownLenLe =>
    have e0 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [e0]
    exact h
  | ownNonzero =>
    have e0 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    have e1 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | ownNodup =>
    have e0 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    have e1 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | ownEq =>
    have e0 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    have e1 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    have g0 : q'.nd.own = q.nd.own := hq .ndOwn (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h
  | dupsMem =>
    have e0 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    have e1 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    have g0 : q'.dups = q.dups := hq .dups (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h
  | dupsFalse =>
    have g0 : q'.dups = q.dups := hq .dups (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [g0]
    exact h
  | ownDadInv =>
    have e0 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    have e1 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    have e2 : s'.nd.retrans_ms = s.nd.retrans_ms := ha .ndRetransMs (by decide)
    have e3 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.nd.started = q.nd.started := hq .ndStarted (by decide)
    have g1 : q'.nd.dadTimes = q.nd.dadTimes := hq .ndDadTimes (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [e0, e1, e2, e3, g0, g1]
    exact h
  | ownRefusedInv =>
    have e0 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    have e1 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    have e2 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.nd.dadRefused = q.nd.dadRefused := hq .ndDadRefused (by decide)
    have g1 : q'.nd.started = q.nd.started := hq .ndStarted (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [e0, e1, e2, g0, g1]
    exact h
  | ownNonceInv =>
    have e0 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    have e1 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    have g0 : q'.nd.dadNonce = q.nd.dadNonce := hq .ndDadNonce (by decide)
    simp only [OwnFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h

end LinkStateFrame
