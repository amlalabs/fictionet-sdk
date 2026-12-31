import RouterAcceptance.Contained
import RouterProofs.Contained.Ways.Find
import RouterProofs.Contained.Ways.TableReport
import FictionetLayerLink.Groups.Link_new
import FictionetLayerLink.Groups.Link_call
import FictionetLayerLink.Groups.Link_set_ipv4_broadcasts_loop0
import FictionetLayerLink.Groups.Link_advance
import FictionetLayerLink.Groups.Link_resolving
import FictionetLayerLink.Groups.Link_owes_failure_loop
import FictionetLayerLink.Groups.Link_resolution_failed
import FictionetLayerLink.Groups.Link_hardware_addr
import FictionetLayerLink.Groups.Link_supports_family
import FictionetLayerLink.Groups.Link_mtu_for
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_header
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_wrap
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_want
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_prepare
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_emit
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_deferred
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_unblocked
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_wake
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple_arrive
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple_pull
import FictionetLayerLink.Groups.discovery_Link_timers_loop0
import FictionetLayerLink.Groups.nd_Nd_resolved
import FictionetLayerLink.Groups.nd_Nd_assigned_source_loop
import FictionetLayerLink.Groups.nd_Nd_has_tentative_loop

/-! # Abstract link containment contract

Defines the memory-layout-independent link contract `LinkContainedContract`
connecting every `fictionet_layer_link.Link` operation used by the router to
`RouterAccept.View`, together with focused projections (`LinkHeaderSpec`,
`LinkConfigSpec`) and glue theorems instantiating `Ways.LinkMtuSpec` and
`Ways.NeighborLookupSpec`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Polymorphic link abbreviations and port-view framing -/

/-- Polymorphic link state parameterized over its backing memory layout. -/
abbrev LinkOf (M A N O N6 R6 D6 Ow OwUp : Type) :=
  fictionet_layer_link.Link M A N O N6 R6 D6 Ow OwUp

/-- Polymorphic link memory trait instance. -/
abbrev MemOf (M A N O N6 R6 D6 Ow OwUp : Type) :=
  fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OwUp

/-- Relation linking port `p` (configured with `set`) in a router `View` to a `Link` state. -/
abbrev LinkViewRel (M A N O N6 R6 D6 Ow OwUp : Type) :=
  ∀ {R : Type}, Nat → PortSet → View R → LinkOf M A N O N6 R6 D6 Ow OwUp → Prop

/-- Two views agree on every component observed by port `p`'s link. -/
structure PortViewEq {R : Type} (p : Nat) (v1 v2 : View R) : Prop where
  port_eq : v1.ports[p]? = v2.ports[p]?
  ms_eq : v1.ms = v2.ms
  heard_eq :
    v1.heard.filter (fun x => decide (x.1 = p)) = v2.heard.filter (fun x => decide (x.1 = p))
  owed_eq :
    v1.owed.filter (fun x => decide (x.1 = p)) = v2.owed.filter (fun x => decide (x.1 = p))
  lookups_eq :
    v1.lookups.filter (fun l => decide (l.hop.1 = p)) =
      v2.lookups.filter (fun l => decide (l.hop.1 = p))
  wanted_eq :
    v1.wanted.filter (fun x => decide (x.1 = p)) = v2.wanted.filter (fun x => decide (x.1 = p))
  asked_eq :
    v1.asked.filter (fun x => decide (x.1 = p)) = v2.asked.filter (fun x => decide (x.1 = p))
  untested_eq :
    v1.untested.filter (fun x => decide (x.1 = p)) = v2.untested.filter (fun x => decide (x.1 = p))
  tested_eq :
    v1.tested.filter (fun x => decide (x.1 = p)) = v2.tested.filter (fun x => decide (x.1 = p))
  failed_eq :
    v1.failed.filter (fun x => decide (x.1 = p)) = v2.failed.filter (fun x => decide (x.1 = p))
  asked_backed :
    ∀ a, (∃ k ∈ v2.held, k.Asked (p, a)) →
      (∃ k ∈ v1.held, k.Asked (p, a)) ∨ (∃ lk ∈ v2.lookups, lk.hop = (p, a))

theorem portViewEq_refl {R : Type} (p : Nat) (v : View R) : PortViewEq p v v :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem portViewEq_trans {R : Type} {p : Nat} {v1 v2 v3 : View R}
    (h1 : PortViewEq p v1 v2) (h2 : PortViewEq p v2 v3) : PortViewEq p v1 v3 :=
  ⟨h1.port_eq.trans h2.port_eq, h1.ms_eq.trans h2.ms_eq, h1.heard_eq.trans h2.heard_eq,
    h1.owed_eq.trans h2.owed_eq, h1.lookups_eq.trans h2.lookups_eq, h1.wanted_eq.trans h2.wanted_eq,
    h1.asked_eq.trans h2.asked_eq, h1.untested_eq.trans h2.untested_eq,
    h1.tested_eq.trans h2.tested_eq, h1.failed_eq.trans h2.failed_eq,
    fun a ha3 =>
      (h2.asked_backed a ha3).elim
        (fun ha2 => (h1.asked_backed a ha2).elim Or.inl (fun ⟨lk, hlk2, hhop⟩ =>
          have hmem : lk ∈ v2.lookups.filter (fun l => decide (l.hop.1 = p)) :=
            List.mem_filter.mpr ⟨hlk2, decide_eq_true (congrArg Prod.fst hhop)⟩
          Or.inr ⟨lk, (List.mem_filter.mp (h2.lookups_eq ▸ hmem)).1, hhop⟩))
        Or.inr⟩

private theorem filter_filter_ne {α : Type} (l : List α) (f : α → Nat) {p q : Nat} (hne : q ≠ p) :
    (l.filter (fun x => decide (f x ≠ q))).filter (fun x => decide (f x = p)) =
      l.filter (fun x => decide (f x = p)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases h1 : f a = p
    · have h2 : f a ≠ q := fun hq => hne (hq.symm.trans h1)
      rw [decide_eq_true h2, decide_eq_true h1]
      simp only [↓reduceIte, List.filter_cons, decide_eq_true h1, ih]
    · by_cases h2 : f a ≠ q
      · rw [decide_eq_true h2, decide_eq_false h1]
        simp only [↓reduceIte, Bool.false_eq_true, List.filter_cons, decide_eq_false h1, ih]
      · rw [decide_eq_false h2, decide_eq_false h1]
        simp only [Bool.false_eq_true, ↓reduceIte, ih]

private theorem filter_filter_pair_ne {α : Type} (l : List α) (g : α → Nat × Octets)
    {p q : Nat} {a : Octets} (hne : q ≠ p) :
    (l.filter (fun x => decide (g x ≠ (q, a)))).filter (fun x => decide ((g x).1 = p)) =
      l.filter (fun x => decide ((g x).1 = p)) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.filter_cons]
    by_cases h1 : (g x).1 = p
    · have h2 : g x ≠ (q, a) := fun hq => hne ((congrArg Prod.fst hq).symm.trans h1)
      rw [decide_eq_true h2, decide_eq_true h1]
      simp only [↓reduceIte, List.filter_cons, decide_eq_true h1, ih]
    · by_cases h2 : g x ≠ (q, a)
      · rw [decide_eq_true h2, decide_eq_false h1]
        simp only [↓reduceIte, Bool.false_eq_true, List.filter_cons, decide_eq_false h1, ih]
      · rw [decide_eq_false h2, decide_eq_false h1]
        simp only [Bool.false_eq_true, ↓reduceIte, ih]

private theorem filter_map_fst_ne (xs : List Octets) {p q : Nat} (hne : q ≠ p) :
    (xs.map (q, ·)).filter (fun x => decide (x.1 = p)) = [] := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons, hne, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

private theorem filter_filter_or_ne {α : Type} (l : List α) (f : α → Nat) (g : α → Bool)
    {p q : Nat} (hne : q ≠ p) :
    (l.filter (fun x => f x != q || g x)).filter (fun x => decide (f x = p)) =
      l.filter (fun x => decide (f x = p)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases h1 : f a = p
    · have h2 : (f a != q) = true := bne_iff_ne.mpr (fun hq => hne (hq.symm.trans h1))
      simp only [h2, Bool.true_or, ↓reduceIte, List.filter_cons, decide_eq_true h1, ih]
    · cases hc : (f a != q || g a)
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false h1, ih]
      · simp only [↓reduceIte, List.filter_cons, decide_eq_false h1, Bool.false_eq_true, ih]

theorem portViewEq_without_ne {R : Type} (v : View R) {p : Nat} {q : Usize} (hne : q.val ≠ p) :
    PortViewEq p v (v.without q) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ⟨k, hk, hka⟩ => ?_⟩
  · unfold View.without; dsimp only; exact (List.getElem?_set_ne hne).symm
  · unfold View.without; dsimp only; exact (filter_filter_ne v.heard Prod.fst hne).symm
  · unfold View.without; dsimp only; exact (filter_filter_ne v.owed Prod.fst hne).symm
  · unfold View.without; dsimp only
    exact (filter_filter_ne v.lookups (fun l => l.hop.1) hne).symm
  · unfold View.without; dsimp only; exact (filter_filter_ne v.wanted Prod.fst hne).symm
  · unfold View.without; dsimp only; exact (filter_filter_ne v.asked Prod.fst hne).symm
  · unfold View.without; dsimp only; exact (filter_filter_ne v.untested Prod.fst hne).symm
  · unfold View.without; dsimp only; exact (filter_filter_ne v.tested Prod.fst hne).symm
  · unfold View.without; dsimp only; exact (filter_filter_ne v.failed Prod.fst hne).symm
  · unfold View.without at hk; exact Or.inl ⟨k, (List.mem_filter.mp hk).1, hka⟩

theorem portViewEq_set_ne {R : Type} (v : View R) {p : Nat} {q : Usize} (os : Option PortSet)
    (hne : q.val ≠ p) :
    PortViewEq p v (v.set q os) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun _ h => Or.inl h⟩
  · unfold View.set; dsimp only; exact (List.getElem?_set_ne hne).symm
  · unfold View.set; dsimp only
    rw [List.filter_append, filter_map_fst_ne _ hne, List.append_nil]
    exact (filter_filter_or_ne v.untested Prod.fst _ hne).symm
  · unfold View.set; dsimp only
    exact (filter_filter_or_ne v.tested Prod.fst _ hne).symm
  · unfold View.set; dsimp only
    exact (filter_filter_or_ne v.failed Prod.fst _ hne).symm

theorem portViewEq_went_ne {R : Type} (v : View R) {p q : Nat} (a : Octets) (hne : q ≠ p) :
    PortViewEq p v (v.went (q, a)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩
  · unfold View.went; dsimp only
    exact (filter_filter_pair_ne v.lookups Lookup.hop hne).symm
  · unfold View.went; dsimp only
    rw [List.filter_append, filter_filter_pair_ne v.wanted (fun x => x) hne,
      show List.replicate 3 (q, a) = [(q, a), (q, a), (q, a)] from rfl]
    simp only [List.filter_cons, List.filter_nil, hne, decide_false,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem portViewEq_with_held {R : Type} (p : Nat) (v : View R) (held : List Kept)
    (hheld : ∀ a, (∃ k ∈ held, k.Asked (p, a)) →
      (∃ k ∈ v.held, k.Asked (p, a)) ∨ (∃ lk ∈ v.lookups, lk.hop = (p, a))) :
    PortViewEq p v { v with held } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hheld⟩

theorem portViewEq_with_held_sublist {R : Type} (p : Nat) (v : View R) {held : List Kept}
    (hsub : held.Sublist v.held) :
    PortViewEq p v { v with held } :=
  portViewEq_with_held p v held fun _ ⟨k, hk, hka⟩ => Or.inl ⟨k, hsub.subset hk, hka⟩

theorem portViewEq_with_routes {R : Type} (p : Nat) (v : View R) (routes : List RouteBy) :
    PortViewEq p v { v with routes } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem portViewEq_with_rule {R : Type} (p : Nat) (v : View R) (rule : R) :
    PortViewEq p v { v with rule } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem portViewEq_with_written {R : Type} (p : Nat) (v : View R)
    (written : Option (Octets × Instant)) :
    PortViewEq p v { v with written } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem portViewEq_with_coming {R : Type} (p : Nat) (v : View R) (coming : Nat → List Octets) :
    PortViewEq p v { v with coming } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

/-! ## 2. Pure postcondition predicates for link operations -/

/-- A stack device medium matches a link layer medium. -/
def MediumMatches (dm : fictionet_stack.device.Medium) (lm : fictionet_layer_link.Medium) : Prop :=
  (dm = .Ethernet ∧ lm = .Ethernet) ∨ (dm = .Ip ∧ lm = .Ip)

/-- A 6-byte station address matches `set` (vacuous on point-to-point IP ports). -/
def StationMatches (set : PortSet) (station : Array U8 6#usize) : Prop :=
  set.device.medium = .Ip ∨ set.Station station.val

/-- Port `p` has no accumulated link history in `v`, and all its own addresses are untested. -/
def PortFresh {R : Type} (p : Nat) (v : View R) : Prop :=
  (∀ x ∈ v.heard, x.1 ≠ p) ∧
  (∀ x ∈ v.owed, x.1 ≠ p) ∧
  (∀ l ∈ v.lookups, l.hop.1 ≠ p) ∧
  (∀ x ∈ v.wanted, x.1 ≠ p) ∧
  (∀ x ∈ v.asked, x.1 ≠ p) ∧
  (∀ x ∈ v.tested, x.1 ≠ p) ∧
  (∀ x ∈ v.failed, x.1 ≠ p) ∧
  (∀ a ∈ v.own p, (p, a) ∈ v.untested)

/-- Duplicate addresses appended to `v.failed` by `Move.reads` on port `p` with frame `f`. -/
def readFailed {R : Type} (v : View R) (p : Nat) (set : PortSet) (f : Octets) : List (Nat × Octets) :=
  match set.device.medium with
  | .Ethernet =>
    ((v.own p).filter fun a => v.underTest p a && v.conflicts p f a).map (p, ·)
  | .Ip => []

/-- Assemble a link frame from link-header octets, IP packet octets, and zero-padding to `least`. -/
def assembleFrame (hdrBytes pkt : Octets) (least : Nat) : Octets :=
  hdrBytes ++ pkt ++ List.replicate (least - (hdrBytes.length + pkt.length)) 0#u8

/-- What `Link.arrive` guarantees about the payload carried inside an incoming frame. -/
def ArrivalPayload (set : PortSet) (frame : Octets) :
    fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device → Prop
  | .Up (.Packet (.Ipv4 pkt link)) =>
      (set.device.medium = .Ip ∧ pkt.val <+: frame) ∨
      (set.device.medium = .Ethernet ∧ (∃ data, EthCarries frame 0x0800 data ∧ pkt.val <+: data) ∧
        (link = .Unicast → byte frame 0 % 2 = 0))
  | .Up (.Packet (.Ipv6 pkt mcast)) =>
      (set.device.medium = .Ip ∧ pkt.val <+: frame) ∨
      (set.device.medium = .Ethernet ∧ (∃ data, EthCarries frame 0x86dd data ∧ pkt.val <+: data) ∧
        (mcast = false → byte frame 0 % 2 = 0))
  | _ => True

theorem arrivalPayload_carries_v4 {R : Type} {v : View R} {set : PortSet} {frame p : Octets}
    {pkt : Slice U8} {link : fictionet_interface_packets.LinkCast}
    (harr : ArrivalPayload set frame (.Up (.Packet (.Ipv4 pkt link))))
    (hpre : p <+: pkt.val) (hwhole : Whole p) (hv4 : IsV4 p)
    (hmany : link ≠ .Unicast → Group (destination p) ∨ v.BroadcastAnywhere (destination p)) :
    v.Carries set frame p := by
  refine ⟨hwhole, ?_⟩
  rcases harr with ⟨hm, hpf⟩ | ⟨hm, ⟨data, heth, hpf⟩, huni⟩
  · rw [hm]; exact hpre.trans hpf
  · rw [hm]; simp only [hv4, ↓reduceIte]
    refine ⟨⟨data, heth, hpre.trans hpf⟩, fun hodd => ?_⟩
    cases link with
    | Unicast => have hz := huni rfl; omega
    | Multicast => exact hmany (by intro h; cases h)
    | Broadcast => exact hmany (by intro h; cases h)

theorem arrivalPayload_carries_v6 {R : Type} {v : View R} {set : PortSet} {frame p : Octets}
    {pkt : Slice U8} {mcast : Bool}
    (harr : ArrivalPayload set frame (.Up (.Packet (.Ipv6 pkt mcast))))
    (hpre : p <+: pkt.val) (hwhole : Whole p) (hnv4 : ¬ IsV4 p)
    (hmany : mcast = true → Group (destination p) ∨ v.BroadcastAnywhere (destination p)) :
    v.Carries set frame p := by
  refine ⟨hwhole, ?_⟩
  rcases harr with ⟨hm, hpf⟩ | ⟨hm, ⟨data, heth, hpf⟩, huni⟩
  · rw [hm]; exact hpre.trans hpf
  · rw [hm]; simp only [hnv4, ↓reduceIte]
    refine ⟨⟨data, heth, hpre.trans hpf⟩, fun hodd => ?_⟩
    cases mcast with
    | false => have hz := huni rfl; omega
    | true => exact hmany rfl

/-- Rule-independent view transition corresponding to one link-generated frame (`asks`, `tests`,
or `answers`). -/
inductive LinkEmittedMove {R : Type} (p : Nat) (f : Octets) (v : View R) : View R → Prop where
  | asks {me a : Octets} {after : View R}
      (link : v.Station p me) (may : v.MayAsk (p, a) after)
      (spaced : ∀ times : List Nat, (times.map (p, a, ·)).Sublist (v.asked ++ [(p, a, v.ms)]) →
        _root_.Link.Arp.RequestSpacing times)
      (question : v.Question p me a f) :
      LinkEmittedMove p f v { after with asked := v.asked ++ [(p, a, v.ms)] }
  | tests {me a : Octets} {before others : List (Nat × Octets)}
      (link : v.Station p me)
      (untested : v.untested = before ++ (p, a) :: others)
      (test : v.Test p me a f) :
      LinkEmittedMove p f v { v with untested := before ++ others, tested := v.tested ++ [(p, a, v.ms, probeNonce f)] }
  | answers {me q : Octets} {before others : List (Nat × Octets)}
      (link : v.Station p me)
      (owed : v.owed = before ++ (p, q) :: others)
      (answer : v.Answer p me q f) :
      LinkEmittedMove p f v { v with owed := before ++ others }

theorem LinkEmittedMove.toMove {R : Type} (rule : Rule R) {p : Nat} {f : Octets} {v v' : View R}
    (h : LinkEmittedMove p f v v') : Move rule v [.frame p f] v' := by
  cases h with
  | asks hst hmay hsp hq => exact Move.asks hst hmay hsp hq
  | tests hst hun ht => exact Move.tests hst hun ht
  | answers hst how ha => exact Move.answers hst how ha

/-- View transition for ending zero or more unawaited lookups on port `p`. -/
def UnawaitedLookupShrink {R : Type} (p : Nat) (v : View R) (lookups' : List Lookup) : Prop :=
  lookups'.Sublist v.lookups ∧
  (∀ l ∈ v.lookups, l ∉ lookups' → l.hop.1 = p ∧ ∀ k ∈ v.held, ¬ k.Asked l.hop)

/-- Next hop `hop` on link `l` is either actively resolving or already has an
unreported resolution failure queued in `l.owed_up`. -/
def HopBacked {M A N O N6 R6 D6 Ow OwUp : Type}
    (inst : MemOf M A N O N6 R6 D6 Ow OwUp)
    (l : LinkOf M A N O N6 R6 D6 Ow OwUp) (hop : fictionet_core.addresses.Address) : Prop :=
  fictionet_layer_link.Link.resolving inst l hop = ok true ∨
  fictionet_layer_link.Link.owes_failure inst l hop = ok true

/-! ## 3. Instance-independence of read-only `Link` queries -/

theorem mtu_for_inst_eq {M A N O N6 R6 D6 Ow OwUp : Type}
    (inst1 inst2 : MemOf M A N O N6 R6 D6 Ow OwUp)
    (l : LinkOf M A N O N6 R6 D6 Ow OwUp)
    (addr : fictionet_core.addresses.Address) :
    fictionet_layer_link.Link.mtu_for inst1 l addr =
      fictionet_layer_link.Link.mtu_for inst2 l addr := by
  unfold fictionet_layer_link.Link.mtu_for
  cases addr <;> rfl

/-! ## 4. Focused sub-contracts and full `LinkContainedContract` -/

/-- Framing law: `LinkInv p set v l` depends only on port `p`'s slice of `v`. -/
structure LinkFrameSpec {M A N O N6 R6 D6 Ow OwUp : Type}
    (LinkInv : LinkViewRel M A N O N6 R6 D6 Ow OwUp) : Prop where
  frame : ∀ {R : Type} {p : Nat} {set : PortSet} {v1 v2 : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp},
      LinkInv p set v1 l → PortViewEq p v1 v2 → LinkInv p set v2 l

instance : DecidableEq fictionet_stack.device.Medium
  | .Ethernet, .Ethernet => Decidable.isTrue rfl
  | .Ethernet, .Ip => Decidable.isFalse (fun h => by cases h)
  | .Ip, .Ethernet => Decidable.isFalse (fun h => by cases h)
  | .Ip, .Ip => Decidable.isTrue rfl

/-- Mode-specific guard predicates carried by a `LinkContainedContract`. -/
structure LinkModeOpts (M A N O N6 R6 D6 Ow OwUp : Type) where
  sendGuard : Nat → Nat → LinkOf M A N O N6 R6 D6 Ow OwUp → Prop := fun _ _ _ => True
  canArrive : Nat → Prop := fun _ => True
  canPull : Nat → Prop := fun _ => True
  isKnown6 : Nat → U128 → Prop := fun _ _ => False

/-- Focused link sub-contract for `Router::send_from` and `Router::send_waiting`. -/
structure LinkHeaderSpec {M A N O N6 R6 D6 Ow OwUp : Type}
    (inst : MemOf M A N O N6 R6 D6 Ow OwUp)
    (LinkInv : LinkViewRel M A N O N6 R6 D6 Ow OwUp)
    (opts : LinkModeOpts M A N O N6 R6 D6 Ow OwUp) : Prop
    extends LinkFrameSpec LinkInv where
  sendGuard_of_owed_up_zero : ∀ {p ms : Nat} {l : LinkOf M A N O N6 R6 D6 Ow OwUp},
      l.owed_up_len = 0#usize → opts.sendGuard p ms l
  advance : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (now : U64),
      LinkInv p set v l → now.val = v.ms →
      ∃ l', fictionet_layer_link.Link.advance inst l now = ok l' ∧ LinkInv p set v l' ∧
        (opts.sendGuard p v.ms l → opts.sendGuard p v.ms l')
  header : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (req : fictionet_interface_packets.Frame U32),
      LinkInv p set v l →
      ∃ s l',
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          inst l req = ok (s, l') ∧
        LinkInv p set v l' ∧
        (opts.sendGuard p v.ms l → opts.sendGuard p v.ms l') ∧
        match s with
        | .Now hdr =>
            hdr.len.val = (if set.device.medium = .Ip then 0 else 14) ∧
            hdr.least.val = (if set.device.medium = .Ip then 0 else 60) ∧
            ∀ (now : U64) (out : Slice U8),
              opts.sendGuard p v.ms l' →
              now.val = v.ms →
              max (hdr.len.val + req.bytes.val) hdr.least.val ≤ out.length →
              ∃ l'' out1,
                fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
                  inst l' now req out = ok (l'', out1) ∧
                out1.length = out.length ∧
                LinkInv p set (v.went (p, octetsOf req.next_hop)) l'' ∧
                opts.sendGuard p v.ms l'' ∧
                ∀ pkt : Octets, pkt.length = req.bytes.val →
                  (IsV4 pkt ↔ (octetsOf req.next_hop).length = 4) →
                  v.Frames p (octetsOf req.next_hop) pkt
                    (assembleFrame (out1.val.take hdr.len.val) pkt hdr.least.val)
        | .Later => ∀ a, req.next_hop = .V4 a →
            core.num.U32.from_be_bytes a ≠ fictionet_layer_link.LINK_LOCAL_BROADCAST ∧
            l'.addresses_len ≠ 0#usize
        | .Never _ => True
  want : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (now : U64)
      (req : fictionet_interface_packets.Frame U32),
      LinkInv p set v l → opts.sendGuard p v.ms l → now.val = v.ms →
      (∀ a, req.next_hop = .V4 a →
        core.num.U32.from_be_bytes a ≠ fictionet_layer_link.LINK_LOCAL_BROADCAST ∧
        l.addresses_len ≠ 0#usize) →
      (HopBacked inst l req.next_hop ∨ ∀ k ∈ v.held, ¬ k.Asked (p, octetsOf req.next_hop)) →
      ∃ l',
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
          inst l now req = ok l' ∧
        opts.sendGuard p v.ms l' ∧
        ∃ b, fictionet_layer_link.Link.resolving inst l' req.next_hop = ok b ∧
          (b = true → ∃ lookupsMid lookups,
            UnawaitedLookupShrink p v lookupsMid ∧
            { v with lookups := lookupsMid }.Looks (p, octetsOf req.next_hop) lookups ∧
            LinkInv p set { v with lookups } l') ∧
          (b = false → LinkInv p set v l')
  resolving_ok : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (hop : fictionet_core.addresses.Address),
      LinkInv p set v l →
      ∃ b, fictionet_layer_link.Link.resolving inst l hop = ok b
  hopBacked_advance : ∀ {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
      {l l' : LinkOf M A N O N6 R6 D6 Ow OwUp} {now : U64},
      LinkInv p set v l → LinkInv p set v' l' →
      fictionet_layer_link.Link.advance inst l now = ok l' →
      ∀ hop, HopBacked inst l hop → HopBacked inst l' hop
  hopBacked_header : ∀ {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
      {l l' : LinkOf M A N O N6 R6 D6 Ow OwUp} {req s},
      LinkInv p set v l → LinkInv p set v' l' →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        inst l req = ok (s, l') →
      ∀ hop, HopBacked inst l hop → HopBacked inst l' hop
  hopBacked_deferred : ∀ {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
      {l l' : LinkOf M A N O N6 R6 D6 Ow OwUp} {now : U64},
      LinkInv p set v l → LinkInv p set v' l' →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
        inst l now = ok l' →
      ∀ hop, HopBacked inst l hop → HopBacked inst l' hop
  hopBacked_wrap : ∀ {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
      {l l' : LinkOf M A N O N6 R6 D6 Ow OwUp} {now : U64} {req out out1},
      LinkInv p set v l → LinkInv p set v' l' →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        inst l now req out = ok (l', out1) →
      ∀ hop, HopBacked inst l hop → HopBacked inst l' hop
  hopBacked_want : ∀ {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
      {l l' : LinkOf M A N O N6 R6 D6 Ow OwUp} {now : U64} {req},
      LinkInv p set v l → LinkInv p set v' l' → now.val = v.ms →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        inst l now req = ok l' →
      ∀ hop, HopBacked inst l hop → HopBacked inst l' hop
  wrap_v4_no_later : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l0 l l1 l2 l3 l4 : LinkOf M A N O N6 R6 D6 Ow OwUp} {now : U64}
      {a : Std.Array U8 4#usize} {bytes bytes' : U32} {out out1 : Slice U8} {hdr},
      LinkInv p set v l →
      fictionet_layer_link.Link.advance inst l0 now = ok l →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        inst l { next_hop := .V4 a, bytes, tos := 0#u8 } = ok (.Now hdr, l1) →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        inst l1 now { next_hop := .V4 a, bytes, tos := 0#u8 } out = ok (l2, out1) →
      fictionet_layer_link.Link.advance inst l2 now = ok l3 →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        inst l3 { next_hop := .V4 a, bytes := bytes', tos := 0#u8 } = ok (.Later, l4) →
      False
  resolution_failed : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (hop : fictionet_core.addresses.Address),
      LinkInv p set v l →
      ∃ b, fictionet_layer_link.Link.resolution_failed inst l hop = ok b
  deferred : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (now : U64),
      LinkInv p set v l → now.val = v.ms →
      ∃ l',
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
          inst l now = ok l' ∧
        LinkInv p set v l' ∧
        (opts.sendGuard p v.ms l → opts.sendGuard p v.ms l')
  mtu_for : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (addr : fictionet_core.addresses.Address),
      LinkInv p set v l →
      ∃ m : U32, fictionet_layer_link.Link.mtu_for inst l addr = ok m ∧
        ∃ dm, set.device.ip_mtu = ok dm ∧ dm.val = m.val ∧ 68 ≤ m.val

/-- No queued upward link notice in `l.owed_up` is an IPv4 or IPv6
resolution-timeout failure (`.Unreachable4` or `.Unreachable`). -/
def OwedUpNoUnreach {M A N O N6 R6 D6 Ow OwUp : Type}
    (inst : MemOf M A N O N6 R6 D6 Ow OwUp)
    (l : LinkOf M A N O N6 R6 D6 Ow OwUp) : Prop :=
  ∀ ring : Slice fictionet_layer_link.OwedUp,
    inst.coreconvertAsRefSelf_OwedUpSliceOwedUpInst.as_ref l.owed_up = ok ring →
    ∀ k < l.owed_up_len.val, ∀ item,
      ring.val[(l.owed_up_start.val + k) % ring.length]? = some item →
      match item with
      | .Unreachable4 _ | .Unreachable _ => False
      | _ => True

/-- No IPv6 `Incomplete` neighbor in `l.nd.cache` is due to fail resolution at `ms`. -/
def NoDueFailV6 {M A N O N6 R6 D6 Ow OwUp : Type}
    (inst : MemOf M A N O N6 R6 D6 Ow OwUp) (ms : Nat)
    (l : LinkOf M A N O N6 R6 D6 Ow OwUp) : Prop :=
  ∀ cache : Slice fictionet_layer_link.nd.Neighbour6,
    inst.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref l.nd.cache = ok cache →
    ∀ n ∈ cache.val, n.address ≠ 0#u128 → n.failed = false →
      n.entry.reach = .Incomplete → n.want_ns = .Nothing → 3 ≤ n.sent.val →
      ms < n.deadline.val

/-- Complete abstract containment contract for a link implementation backed by `inst`,
relating every link call invoked by `fictionet_router` during polling and packet forwarding
to `RouterAccept.View`. -/
structure LinkContainedContract {M A N O N6 R6 D6 Ow OwUp : Type}
    (inst : MemOf M A N O N6 R6 D6 Ow OwUp)
    (LinkInv : LinkViewRel M A N O N6 R6 D6 Ow OwUp)
    (opts : LinkModeOpts M A N O N6 R6 D6 Ow OwUp) : Prop
    extends LinkHeaderSpec inst LinkInv opts where
  unblocked : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp},
      LinkInv p set v l →
      ∃ l',
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked
          inst l = ok l' ∧
        LinkInv p set v l' ∧
        (opts.sendGuard p v.ms l → opts.sendGuard p v.ms l')
  wake : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp},
      LinkInv p set v l →
      ∃ w : U64,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
          inst l = ok w
  arrive : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (now : U64)
      (wire : fictionet_interface_frames.Wire (Slice U8)) (more : List Octets),
      LinkInv p set v l → opts.canArrive p → OwedUpNoUnreach inst l → NoDueFailV6 inst v.ms l →
      now.val = v.ms → v.coming p = wire.bytes.val :: more →
      ∃ arr l',
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
          inst l now wire = ok (arr, l') ∧
        ArrivalPayload set wire.bytes.val arr ∧
        LinkInv p set { v with
          coming := Function.update v.coming p more
          heard := v.heard ++ [(p, wire.bytes.val)]
          owed := v.owed ++ [(p, wire.bytes.val)]
          failed := v.failed ++ readFailed v p set wire.bytes.val } l'
  pull : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (now : U64),
      LinkInv p set v l → opts.canPull p → now.val = v.ms →
      ∃ pulled l' lookups',
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
          inst l now = ok (pulled, l') ∧
        UnawaitedLookupShrink p v lookups' ∧
        (pulled = .Nothing ∨ pulled = .Taken → l'.owed_up_len = 0#usize) ∧
        (∀ u, pulled = .Up (.Unreachable u) →
          match u.reason with
          | .NoAnswer =>
            (∃ lk ∈ lookups', lk.hop = (p, octetsOf u.next_hop) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∨
            match u.next_hop with
            | .V4 _ => ∀ own ∈ v.own p, own.length ≠ 4
            | .V6 _ => fictionet_layer_link.nd.Nd.assigned_source inst l'.nd = ok 0#u128
          | .NoSource =>
            set.device.medium = .Ethernet ∧
            ∃ a : Std.Array U8 16#usize, u.next_hop = .V6 a ∧
              core.num.U128.from_be_bytes a ≠ 0#u128 ∧
              (((∃ k ∈ v.held, k.Asked (p, a.val)) → ∃ lk ∈ lookups', lk.hop = (p, a.val)) ∨
                opts.isKnown6 p (core.num.U128.from_be_bytes a))
          | .PlaceNeeded => True) ∧
        LinkInv p set { v with lookups := lookups' } l'
  nd_no_source6 : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp},
      LinkInv p set v l → set.device.medium = .Ethernet →
      fictionet_layer_link.nd.Nd.assigned_source inst l.nd = ok 0#u128 →
      fictionet_layer_link.nd.Nd.has_tentative inst l.nd = ok false →
      ∀ own ∈ v.own p, own.length = 16 → (p, own) ∈ v.failed
  prepare : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (now : U64),
      LinkInv p set v l → opts.sendGuard p v.ms l → now.val = v.ms →
      ∃ o l',
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
          inst l now = ok (o, l') ∧
        LinkInv p set v l' ∧
        opts.sendGuard p v.ms l' ∧
        ∀ own, o = some own →
          ∀ out : Slice U8, out.length = own.len.val →
            ∃ l'' out' v',
              fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
                inst l' now out = ok (l'', out') ∧
              out'.length = own.len.val ∧
              LinkEmittedMove p out'.val v v' ∧
              LinkInv p set v' l'' ∧
              opts.sendGuard p v'.ms l''
  hardware_addr : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp},
      LinkInv p set v l →
      ∃ o, fictionet_layer_link.Link.hardware_addr inst l = ok o ∧
        (∀ mac, o = some mac → set.Station mac.val) ∧
        (o.isSome ↔ set.device.medium = .Ethernet)
  supports_family : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (addr : fictionet_core.addresses.Address),
      LinkInv p set v l →
      ∃ b, fictionet_layer_link.Link.supports_family inst l addr = ok b ∧
        (b = false → (octetsOf addr).length = 16 ∧ ∃ m, set.device.ip_mtu = ok m ∧ m.val < 1280)
  nd_resolved : ∀ {R : Type} {p : Nat} {set : PortSet} {v : View R}
      {l : LinkOf M A N O N6 R6 D6 Ow OwUp} (a : Array U8 16#usize),
      LinkInv p set v l →
      ∃ o, fictionet_layer_link.nd.Nd.resolved inst l.nd (core.num.U128.from_be_bytes a) = ok o ∧
        ∀ mac, o = some mac → v.Reaches p a.val mac.val

/-! ## 5. Port-list lift and glue theorems to `Ways.LinkMtuSpec` and `Ways.NeighborLookupSpec` -/

/-- Lift a per-port `LinkInv` to every active port in a router's port list. -/
def PortsLinkRel {D R : Type} {M A N O N6 R6 D6 Ow OwUp : Type}
    (LinkInv : LinkViewRel M A N O N6 R6 D6 Ow OwUp)
    (linkOf : interface.Used D → LinkOf M A N O N6 R6 D6 Ow OwUp)
    (ports : List (interface.Port D)) (v : View R) : Prop :=
  ∀ (p : Nat) (used : interface.Used D) (set : PortSet),
    (ports[p]?).bind (fun pt : interface.Port D => pt.used) = some used →
    v.At p set →
    LinkInv p set v (linkOf used)

/-- Metadata-only port updates preserve `PortsLinkRel` when `linkOf` depends only on `used.link`. -/
theorem portsLinkRel_of_onlyMeta {D R : Type} {M A N O N6 R6 D6 Ow OwUp : Type}
    {LinkInv : LinkViewRel M A N O N6 R6 D6 Ow OwUp}
    {linkOf : interface.Used D → LinkOf M A N O N6 R6 D6 Ow OwUp}
    (hlinkOf : ∀ u1 u2 : interface.Used D, u1.link = u2.link → linkOf u1 = linkOf u2)
    {ps ps' : List (interface.Port D)} {v : View R}
    (hrel : PortsLinkRel LinkInv linkOf ps v) (hmeta : Table.PortsOnlyMeta ps ps') :
    PortsLinkRel LinkInv linkOf ps' v := by
  intro p u' set hu' hat
  have hm := hmeta.2 p
  cases h1 : ps[p]? with
  | none =>
    cases h2 : ps'[p]? with
    | none => rw [h2] at hu'; cases hu'
    | some _ => simp only [h1, h2] at hm; cases hm
  | some pt1 =>
    cases h2 : ps'[p]? with
    | none => simp only [h1, h2] at hm; cases hm
    | some pt2 =>
      simp only [h1, h2] at hm
      rw [h2, Option.bind_some] at hu'
      cases hu1 : pt1.used with
      | none =>
        simp only [hu1, hu'] at hm; cases hm
      | some u1 =>
        simp only [hu1, hu'] at hm
        have hrel1 := hrel p u1 set (by rw [h1, Option.bind_some, hu1]) hat
        rw [hlinkOf u' u1 hm.2.1]
        exact hrel1

/-- Any `PortViewEq`-preserving view change preserves `PortsLinkRel`. -/
theorem portsLinkRel_of_frame {D R : Type} {M A N O N6 R6 D6 Ow OwUp : Type}
    {inst : MemOf M A N O N6 R6 D6 Ow OwUp}
    {LinkInv : LinkViewRel M A N O N6 R6 D6 Ow OwUp}
    {opts : LinkModeOpts M A N O N6 R6 D6 Ow OwUp}
    (hc : LinkContainedContract inst LinkInv opts)
    {linkOf : interface.Used D → LinkOf M A N O N6 R6 D6 Ow OwUp}
    {ps : List (interface.Port D)} {v1 v2 : View R}
    (hrel : PortsLinkRel LinkInv linkOf ps v1)
    (heq : ∀ p : Nat, PortViewEq p v1 v2) :
    PortsLinkRel LinkInv linkOf ps v2 := by
  intro p used set hu hat2
  have hat1 : v1.At p set := by
    unfold View.At at hat2 ⊢
    rw [(heq p).port_eq]
    exact hat2
  exact hc.frame (hrel p used set hu hat1) (heq p)

private theorem addrOctets_eq_octetsOf (a : fictionet_core.addresses.Address) :
    Ways.addrOctets a = octetsOf a := by
  cases a <;> rfl

/-- Instantiate `Ways.LinkMtuSpec` directly from `LinkContainedContract` without naming
the router's concrete memory layout. -/
theorem LinkContainedContract.toLinkMtuSpec {D R : Type}
    {M A N O N6 R6 D6 Ow OwUp : Type}
    {inst : MemOf M A N O N6 R6 D6 Ow OwUp}
    {LinkInv : LinkViewRel M A N O N6 R6 D6 Ow OwUp}
    {opts : LinkModeOpts M A N O N6 R6 D6 Ow OwUp}
    (hc : LinkContainedContract inst LinkInv opts)
    {ports : List (interface.Port D)} {v : View R}
    (hrel : ∀ (p : Nat) (used : interface.Used D) (set : PortSet),
      (ports[p]?).bind (fun pt : interface.Port D => pt.used) = some used →
      v.At p set →
      ∃ l : LinkOf M A N O N6 R6 D6 Ow OwUp,
        LinkInv p set v l ∧
        (∀ a {inst'}, fictionet_layer_link.Link.supports_family inst' used.link a =
          fictionet_layer_link.Link.supports_family inst l a) ∧
        (∀ a, interface.Used.mtu used a = fictionet_layer_link.Link.mtu_for inst l a)) :
    Ways.LinkMtuSpec ports v where
  supports_family := fun {p used set} hu hat addr {inst'} => by
    obtain ⟨l, hinv, hsf, _⟩ := hrel p used set hu hat
    obtain ⟨b, hb, hfalse⟩ := hc.supports_family addr hinv
    refine ⟨b, (hsf addr).trans hb, fun hbf => ?_⟩
    rw [addrOctets_eq_octetsOf]
    exact hfalse hbf
  mtu := fun {p used set} hu hat addr => by
    obtain ⟨l, hinv, _, hmtu⟩ := hrel p used set hu hat
    obtain ⟨m, hm, dm, hdm, hdmv, h68⟩ := hc.mtu_for addr hinv
    exact ⟨m, (hmtu addr).trans hm, dm, hdm, hdmv, h68⟩

/-- Instantiate `Ways.NeighborLookupSpec` directly from `LinkContainedContract` without naming
the router's concrete memory layout. -/
theorem LinkContainedContract.toNeighborLookupSpec {D R : Type}
    {M A N O N6 R6 D6 Ow OwUp : Type}
    {inst : MemOf M A N O N6 R6 D6 Ow OwUp}
    {LinkInv : LinkViewRel M A N O N6 R6 D6 Ow OwUp}
    {opts : LinkModeOpts M A N O N6 R6 D6 Ow OwUp}
    (hc : LinkContainedContract inst LinkInv opts)
    {ports : List (interface.Port D)} {v : View R}
    (hrel : ∀ (p : Nat) (used : interface.Used D) (set : PortSet),
      (ports[p]?).bind (fun pt : interface.Port D => pt.used) = some used →
      v.At p set →
      ∃ l : LinkOf M A N O N6 R6 D6 Ow OwUp,
        LinkInv p set v l ∧
        (∀ {inst'}, fictionet_layer_link.Link.hardware_addr inst' used.link =
          fictionet_layer_link.Link.hardware_addr inst l) ∧
        (∀ (a : Array U8 16#usize),
          interface.Used.neighbor used (.V6 a) = do
            let hardware ← fictionet_layer_link.nd.Nd.resolved inst l.nd
              (core.num.U128.from_be_bytes a)
            ok { address := .V6 a, hardware })) :
    Ways.NeighborLookupSpec ports v where
  hardware_addr := fun {p used set} hu hat {inst'} => by
    obtain ⟨l, hinv, hhw, _⟩ := hrel p used set hu hat
    obtain ⟨o, ho, _, _⟩ := hc.hardware_addr hinv
    exact ⟨o, hhw.trans ho⟩
  neighbor := fun {p used set} hu hat addr => by
    obtain ⟨l, hinv, _, hnbr⟩ := hrel p used set hu hat
    cases addr with
    | V4 a =>
      refine ⟨{ address := .V4 a, hardware := none }, ?_, rfl, fun _ h => (by cases h)⟩
      unfold interface.Used.neighbor
      rfl
    | V6 a =>
      obtain ⟨o, ho, hreach⟩ := hc.nd_resolved a hinv
      refine ⟨{ address := .V6 a, hardware := o }, ?_, rfl, fun mac hmac => ?_⟩
      · rw [hnbr a, ho, bind_ok]
      · exact hreach mac hmac

end RouterProofs.Contained.Link
