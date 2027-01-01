import LinkLayer.Inv.State.Invariant
import PartFrame
import LinkLayer.Record.Link
import LinkLayer.Record.Spec

/-! # Frame for `StateInv`: clock, IPv4 addresses, ARP cache and spacing

`ArpFld` names each field of `LinkLayerState.StateInv` in this group, with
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
inductive ArpFld where
  | clockEq | addrs4Len | addrs4Nodup | addrs4Perm | nbNodup | nbUnfailed | nbResolvedInTable
  | tablePro | tableNodup | askedBound | askedSpacing | nbAskedLe | arpDueBound
  | nbWantUnicast | nbArpUnresolvedWanted | nbTold | nbArpAttempts | nbArpCounted | nbHoldEnds | nbArpWaiting
  | nbArpCooldown
  | nbUsedBound | nbHintValid | nbEmptyCleared
  deriving DecidableEq, Repr

/-- The `Part`s of the native record that each field reads. -/
def ArpFld.reads : ArpFld → List Part
  | .clockEq => [.now]
  | .addrs4Len => [.addressesLen]
  | .addrs4Nodup => [.addresses, .addressesLen]
  | .addrs4Perm => [.addresses, .addressesLen]
  | .nbNodup => [.neighbours]
  | .nbUnfailed => [.neighbours, .now]
  | .nbResolvedInTable => [.neighbours, .now, .keepMs]
  | .tablePro => [.now]
  | .tableNodup => []
  | .askedBound => [.neighbours, .now]
  | .askedSpacing => []
  | .nbAskedLe => [.neighbours, .now]
  | .nbEmptyCleared => [.neighbours]
  | .arpDueBound => [.addressesLen, .neighbours, .arpDue]
  | .nbWantUnicast => [.neighbours]
  | .nbArpUnresolvedWanted => [.neighbours]
  | .nbTold => [.neighbours]
  | .nbArpAttempts => [.neighbours]
  | .nbArpCounted => [.neighbours]
  | .nbHoldEnds => [.neighbours, .now, .unreachableMs]
  | .nbArpWaiting => [.neighbours, .now, .keepMs]
  | .nbArpCooldown => [.now, .neighbours]
  | .nbUsedBound => [.neighbours, .neighboursUsed]
  | .nbHintValid => [.neighbours, .neighboursUsed, .neighbourHint]

/-- The `SpecPart`s of the RFC state that each field reads. -/
def ArpFld.specReads : ArpFld → List SpecPart
  | .clockEq => [.arpClock]
  | .addrs4Len => []
  | .addrs4Nodup => []
  | .addrs4Perm => [.addrs4]
  | .nbNodup => []
  | .nbUnfailed => [.failed4]
  | .nbResolvedInTable => [.arpTable]
  | .tablePro => [.arpTable]
  | .tableNodup => [.arpTable]
  | .askedBound => [.arpAsked]
  | .askedSpacing => [.arpAsked]
  | .nbAskedLe => []
  | .nbEmptyCleared => []
  | .arpDueBound => []
  | .nbWantUnicast => []
  | .nbArpUnresolvedWanted => []
  | .nbTold => [.ndOwedUp]
  | .nbArpAttempts => [.arpUnanswered, .failed4]
  | .nbArpCounted => [.arpUnanswered, .failed4]
  | .nbHoldEnds => []
  | .nbArpWaiting => [.arpTable]
  | .nbArpCooldown => [.failed4]
  | .nbUsedBound => []
  | .nbHintValid => []

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def ArpFld.Touched (f : ArpFld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged

/-- Each field's exact statement in `StateInv`. -/
def ArpFld.holds (f : ArpFld) (_c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) : Prop :=
  match f with
  | .clockEq => q.arp.clock = s.now.val
  | .addrs4Len => s.addresses_len.val ≤ 4
  | .addrs4Nodup => (s.addresses.val.take s.addresses_len.val).Nodup
  | .addrs4Perm => q.addrs4.Perm
        ((s.addresses.val.take s.addresses_len.val).map (fun a => (0x0800, bytes4 a)))
  | .nbNodup => ∀ i j, i < s.neighbours.val.length → j < s.neighbours.val.length → i ≠ j →
        ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
          n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address
  | .nbUnfailed => ∀ n ∈ s.neighbours.val, n.kept ≠ .Empty →
        ∀ expiry, (bytes4 n.address, expiry) ∈ q.failed4 → expiry ≤ s.now.val
  | .nbResolvedInTable => ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val →
        ∃ t, HeldEntry s.keep_ms q.arp.table n t
  | .tablePro => ∀ ea ∈ q.arp.table, ea.1.pro = 0x0800 ∧ ea.1.spa.length = 4 ∧ ea.1.sha.length = 6 ∧
        ea.2.merged ≤ s.now.val
  | .tableNodup => (q.arp.table.map (fun ea => ea.1.spa)).Nodup
  | .askedBound => ∀ p ∈ q.arp.asked,
        (∃ n ∈ s.neighbours.val, n.kept ≠ .Empty ∧ bytes4 n.address = p.1 ∧
          ∃ a : U64, n.asked = .At a ∧ p.2 ≤ a.val) ∨
        p.2 + 1000 ≤ s.now.val
  | .askedSpacing => ∀ target, _root_.Link.Arp.RequestSpacing ((q.arp.asked.filter (·.1 = target)).map (·.2))
  | .nbAskedLe => ∀ n ∈ s.neighbours.val, ∀ a : U64, n.asked = .At a → a.val ≤ s.now.val
  | .nbEmptyCleared => ∀ n ∈ s.neighbours.val, n.kept = .Empty → n.asked = .Never ∧ n.until = 0#u64
  | .arpDueBound => s.addresses_len.val > 0 →
        ∀ n ∈ s.neighbours.val, LinkEffect.isPending n.kept → n.want = .Yes →
          s.arp_due.val ≤ activeAt (arpRetryAt n)
  | .nbWantUnicast => ∀ n ∈ s.neighbours.val, LinkEffect.isPending n.kept → n.want = .Yes →
        n.address ≠ core.num.U32.MAX ∧ n.address.val / 2 ^ 28 ≠ 14
  | .nbArpUnresolvedWanted => ∀ row ∈ s.neighbours.val, LinkEffect.isPending row.kept → row.want = .Yes
  | .nbTold => LookupsTold s.neighbours.val q.nd.owedUp
  | .nbArpAttempts => ∀ row ∈ s.neighbours.val, LinkEffect.isPending row.kept →
        row.sent.val ≤ 3 ∧ (0 < row.sent.val → row.want = .Yes ∧ ArpFailureAttemptHistory q row)
  | .nbArpCounted => ArpCounted s.neighbours.val q.arp.unanswered q.failed4
  | .nbHoldEnds => ∀ row ∈ s.neighbours.val, HoldEnds s.now.val s.unreachable_ms.val row
  | .nbArpWaiting => ∀ row ∈ s.neighbours.val, LinkEffect.isPending row.kept →
        0 < row.sent.val → ∀ entry ∈ q.arp.table, entry.1.spa = bytes4 row.address →
          entry.2.merged + s.keep_ms.val ≤ s.now.val
  | .nbArpCooldown => ∀ (address : U32) (expiry : Nat), s.now.val < expiry →
        ((bytes4 address, expiry) ∈ q.failed4 ↔
          ∃ row ∈ s.neighbours.val, row.failed.address = address ∧ row.failed.until.val = expiry)
  | .nbUsedBound => s.neighbours_used.val ≤ s.neighbours.val.length ∧
        ∀ j, s.neighbours_used.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n →
          n.kept = .Empty ∧ n.failed.until = 0#u64
  | .nbHintValid => s.neighbour_hint.until ≠ 0#u64 →
        s.neighbour_hint.at.val < s.neighbours_used.val ∧
        ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
          n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
          n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until

/-- Every field of this group holds of a state satisfying `StateInv`. -/
theorem ArpFld.ofInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (h : StateInv c s q) :
    ∀ f : ArpFld, f.holds c s q := by
  intro f
  cases f with
  | clockEq => exact h.clock_eq
  | addrs4Len => exact h.addrs4_len
  | addrs4Nodup => exact h.addrs4_nodup
  | addrs4Perm => exact h.addrs4_perm
  | nbNodup => exact h.nb_nodup
  | nbUnfailed => exact h.nb_unfailed
  | nbResolvedInTable => exact h.nb_resolved_in_table
  | tablePro => exact h.table_pro
  | tableNodup => exact h.table_nodup
  | askedBound => exact h.asked_bound
  | askedSpacing => exact h.asked_spacing
  | nbAskedLe => exact h.nb_asked_le
  | nbEmptyCleared => exact h.nb_empty_cleared
  | arpDueBound => exact h.arp_due_bound
  | nbWantUnicast => exact h.nb_want_unicast
  | nbArpUnresolvedWanted => exact h.nb_arp_unresolved_wanted
  | nbTold => exact h.nb_told
  | nbArpAttempts => exact h.nb_arp_attempts
  | nbArpCounted => exact h.nb_arp_counted
  | nbHoldEnds => exact h.nb_hold_ends
  | nbArpWaiting => exact h.nb_arp_waiting
  | nbArpCooldown => exact h.nb_arp_cooldown
  | nbUsedBound => exact h.nb_used_bound
  | nbHintValid => exact h.nb_hint_valid

/-- A field holds after a step that keeps every part it reads. -/
theorem ArpFld.frame (f : ArpFld) {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State}
    (ha : LinkAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds c s q) : f.holds c s' q' := by
  cases f with
  | clockEq =>
    have e0 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.arp.clock = q.arp.clock := hq .arpClock (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | addrs4Len =>
    have e0 : s'.addresses_len = s.addresses_len := ha .addressesLen (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0]
    exact h
  | addrs4Nodup =>
    have e0 : s'.addresses = s.addresses := ha .addresses (by decide)
    have e1 : s'.addresses_len = s.addresses_len := ha .addressesLen (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | addrs4Perm =>
    have e0 : s'.addresses = s.addresses := ha .addresses (by decide)
    have e1 : s'.addresses_len = s.addresses_len := ha .addressesLen (by decide)
    have g0 : q'.addrs4 = q.addrs4 := hq .addrs4 (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h
  | nbNodup =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0]
    exact h
  | nbUnfailed =>
    have rows : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have clock : s'.now = s.now := ha .now (by decide)
    have failures : q'.failed4 = q.failed4 := hq .failed4 (by decide)
    simpa only [ArpFld.holds, rows, clock, failures] using h
  | nbResolvedInTable =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    have e2 : s'.keep_ms = s.keep_ms := ha .keepMs (by decide)
    have g0 : q'.arp.table = q.arp.table := hq .arpTable (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1, e2, g0]
    exact h
  | tablePro =>
    have e0 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.arp.table = q.arp.table := hq .arpTable (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | tableNodup =>
    have g0 : q'.arp.table = q.arp.table := hq .arpTable (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [g0]
    exact h
  | askedBound =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.arp.asked = q.arp.asked := hq .arpAsked (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h
  | askedSpacing =>
    have g0 : q'.arp.asked = q.arp.asked := hq .arpAsked (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [g0]
    exact h
  | nbAskedLe =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | nbEmptyCleared =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0]
    exact h
  | arpDueBound =>
    have e0 : s'.addresses_len = s.addresses_len := ha .addressesLen (by decide)
    have e1 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have e2 : s'.arp_due = s.arp_due := ha .arpDue (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1, e2]
    exact h
  | nbWantUnicast =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0]
    exact h
  | nbArpUnresolvedWanted =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0]
    exact h
  | nbTold =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have g0 : q'.nd.owedUp = q.nd.owedUp := hq .ndOwedUp (by decide)
    simpa only [ArpFld.holds, e0, g0] using h
  | nbArpAttempts =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have g0 : q'.arp.unanswered = q.arp.unanswered := hq .arpUnanswered (by decide)
    have g1 : q'.failed4 = q.failed4 := hq .failed4 (by decide)
    simp only [ArpFld.holds] at h ⊢
    unfold ArpFailureAttemptHistory at h ⊢
    simp only [e0, g0, g1]
    exact h
  | nbArpCounted =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have g0 : q'.arp.unanswered = q.arp.unanswered := hq .arpUnanswered (by decide)
    have g1 : q'.failed4 = q.failed4 := hq .failed4 (by decide)
    simpa only [ArpFld.holds, e0, g0, g1] using h
  | nbHoldEnds =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    have e2 : s'.unreachable_ms = s.unreachable_ms := ha .unreachableMs (by decide)
    simpa only [ArpFld.holds, e0, e1, e2] using h
  | nbArpWaiting =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    have e2 : s'.keep_ms = s.keep_ms := ha .keepMs (by decide)
    have g0 : q'.arp.table = q.arp.table := hq .arpTable (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1, e2, g0]
    exact h
  | nbArpCooldown =>
    have e0 : s'.now = s.now := ha .now (by decide)
    have e1 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have g0 : q'.failed4 = q.failed4 := hq .failed4 (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h
  | nbUsedBound =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have e1 : s'.neighbours_used = s.neighbours_used := ha .neighboursUsed (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | nbHintValid =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have e1 : s'.neighbours_used = s.neighbours_used := ha .neighboursUsed (by decide)
    have e2 : s'.neighbour_hint = s.neighbour_hint := ha .neighbourHint (by decide)
    simp only [ArpFld.holds] at h ⊢
    simp only [e0, e1, e2]
    exact h

end LinkStateFrame
