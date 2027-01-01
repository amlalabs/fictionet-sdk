import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollConfigureLinkClockRel
import StackProofs.Top.Glue.PollEntryLinkConfiguredClockOps
import StackProofs.Top.Glue.PollEntryAddressedConfig

/-! # A whole `Stack.configure`, for IP and for Link

1. `IpConfigureCommitStep`: a committed `Stack.configure = ok (true, out)`, on IP.
2. `LinkStagedClockLaws`: Link across `Stack.configure`, whose clock may lag until its next call. It holds of a Link
   related directly (`linkStagedClockLaws_of_direct`) and of an Ethernet Link with IPv6
   (`linkStagedClockLaws_of_ethernetClock`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (networkTakes transportsTakes)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

open LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section NativeBatchLaws

variable {im : IpMemory}
variable {E₁ E₂ : Type}
variable {Rel₁ : lm.State → List E₁ → List PollLinkEv → Prop}
variable {Rel₂ : StackDriven.IpState im → List E₂ → List PollIpEv → Prop}

/-! ## Section 1: Minimal native batch and staged admission interfaces -/

/-- Whole-batch IP commit law for a successful native `Stack.configure`,
eliminating any per-call `IpRoutesStep` premise. -/
def IpConfigureCommitStep (Rel₂ : StackDriven.IpState im → List E₂ → List PollIpEv → Prop) : Prop :=
  ∀ {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List E₂} {h₂ : List PollIpEv},
    Rel₂ before.ip g₂ h₂ →
    Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out) →
    ∃ es₂, Rel₂ out.ip (g₂ ++ es₂) h₂

/-- Staged Link configuration and fused clock-recovery laws across native
`Stack.configure`, `lm.takes.arrive`, `lm.takes.pull`, `lm.layer.prepare`,
and `tx.Stack.prepare_lower`, eliminating any unrestricted `LinkRoutesStep` and
any `clockAligned` premise. -/
structure LinkStagedClockLaws (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory)
    (Rel₁ : lm.State → List E₁ → List PollLinkEv → Prop) where
  Stage : lm.State → U64 → List E₁ → List PollLinkEv → Prop
  atTarget : lm.State → U64 → lm.State
  of_rel : ∀ {link g h}, Rel₁ link g h → Stage link link.now g h
  to_rel : ∀ {link t g h}, Stage link t g h → link.now = t → Rel₁ link g h
  at_target : ∀ {link t g h}, Stage link t g h → Rel₁ (atTarget link t) g h
  clock_le : ∀ {link t g h}, Stage link t g h → link.now.val ≤ t.val
  atTarget_clock : ∀ {link t g h}, Stage link t g h → (atTarget link t).now = t
  atTarget_fields : ∀ {link t g h}, Stage link t g h →
    (atTarget link t).medium = link.medium ∧
    (atTarget link t).due = link.due ∧
    (atTarget link t).arp_due = link.arp_due ∧
    (atTarget link t).owed_len = link.owed_len ∧
    (atTarget link t).owed_up_len = link.owed_up_len ∧
    (atTarget link t).device_mtu = link.device_mtu
  atTarget_rows : ∀ {link t g h}, Stage link t g h → (atTarget link t).neighbours = link.neighbours
  configure_batch : ∀ {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {t₀ : U64} {g : List E₁} {h : List PollLinkEv},
    Stage before.link t₀ g h →
    t₀.val ≤ before.last_now.val →
    before.link.now.val ≤ before.last_now.val →
    Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out) →
    ∃ t₁ es₁, t₁.val ≤ out.last_now.val ∧ Stage out.link t₁ (g ++ es₁) h
  arrive_bridge : ∀ {link : lm.State} {t now : U64} {g h}
    (below : fictionet_interface_frames.Wire (Slice U8)),
    Stage link t g h →
    t.val ≤ (Machines.callNow now).val →
    lm.takes.arrive link now below = lm.takes.arrive (atTarget link t) now below
  pull_bridge : ∀ {link : lm.State} {t now : U64} {g h},
    Stage link t g h →
    t.val ≤ (Machines.callNow now).val →
    lm.takes.pull link now = ok (.Nothing, link) ∨
    lm.takes.pull link now = lm.takes.pull (atTarget link t) now
  prepare_bridge : ∀ {link : lm.State} {t now : U64} {g h},
    Stage link t g h →
    t.val ≤ (Machines.callNow now).val →
    lm.layer.prepare link now = lm.layer.prepare (atTarget link t) now
  prepare_lower_bridge : ∀ {stack : stackOn! lm im} {t : U64} {g h},
    Stage stack.link t g h →
    t.val ≤ (Machines.callNow stack.last_now).val →
    tx.Stack.prepare_lower lm.mem im.mem stack =
      tx.Stack.prepare_lower lm.mem im.mem { stack with link := atTarget stack.link t }

/-- Direct (zero-lag) instance of `LinkStagedClockLaws` for any Link relation
whose `Stack.configure` stays directly inside `Rel₁` (such as bare IP or
disabled-IPv6 Ethernet). -/
def linkStagedClockLaws_of_direct (im : IpMemory)
    (configureDirect : ∀ {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
      {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
      {g : List E₁} {h : List PollLinkEv},
      Rel₁ before.link g h →
      before.link.now.val ≤ before.last_now.val →
      Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out) →
      ∃ es₁, Rel₁ out.link (g ++ es₁) h) :
    LinkStagedClockLaws lm im Rel₁ where
  Stage link t g h := Rel₁ link g h ∧ link.now = t
  atTarget link _ := link
  of_rel rel := ⟨rel, rfl⟩
  to_rel h _ := h.1
  at_target h := h.1
  clock_le h := by rw [h.2]
  atTarget_clock h := h.2
  atTarget_fields _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  atTarget_rows _ := rfl
  configure_batch := by
    intro before out addrs4 addrs4Len addrs6 addrs6Len routing _ g h rel _ hle run
    obtain ⟨es₁, rel'⟩ := configureDirect rel.1 hle run
    obtain ⟨_, hSt, _, _, hLast⟩ := stack_configure_factor run
    exact ⟨out.link.now, es₁, by rw [hSt.2.1, hLast]; exact hle, ⟨rel', rfl⟩⟩
  arrive_bridge _ _ _ := rfl
  pull_bridge _ _ := Or.inr rfl
  prepare_bridge _ _ := rfl
  prepare_lower_bridge _ _ := rfl

/-- Concrete IPv6-capable Ethernet instance of `LinkStagedClockLaws` for
`LinkConfigRel c₀`, discharged directly from `LinkClockRel` and the native
chronology and first-crossing recovery lemmas. -/
def linkStagedClockLaws_of_ethernetClock (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) (c₀ : _root_.Link.Calls.Config) :
    LinkStagedClockLaws lm im (LinkConfigRel c₀) where
  Stage link t l h := LinkClockRel c₀ link t l h
  atTarget link t := { link with now := t }
  of_rel rel := .of_linkConfigRel rel
  to_rel stage := stage.to_linkConfigRel
  at_target := fun ⟨cs, body⟩ => ⟨cs, body.at_target⟩
  clock_le := fun ⟨_, body⟩ => body.clock_le
  atTarget_clock _ := rfl
  atTarget_fields _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  atTarget_rows _ := rfl
  configure_batch := by
    intro before out addrs4 addrs4Len addrs6 addrs6Len routing t₀ g h hrel ht₀ _ run
    obtain ⟨es₁, hrel', _, _⟩ :=
      stack_configure_link_preserves_linkClockRel_from_lag run (Or.inr ht₀) hrel
    have hLast := (stack_configure_factor run).2.2.2.2
    refine ⟨if addrs6Len = 0#usize then t₀ else before.last_now, es₁, ?_, hrel'⟩
    rw [hLast]
    split
    · exact ht₀
    · exact Nat.le_refl _
  arrive_bridge below := fun ⟨_, body⟩ reach =>
    LinkLayerTop.ReachedClock.arrive body.clock_le reach body.at_target.inv.medium below
  pull_bridge := fun ⟨_, body⟩ reach => LinkLayerTop.ReachedClock.pull body.clock_le reach
  prepare_bridge := fun ⟨_, body⟩ reach => LinkLayerTop.ReachedClock.prepare body.clock_le reach
  prepare_lower_bridge := fun ⟨_, body⟩ hreach =>
    stack_prepare_lower_eq_at_link_target _ body.clock_le hreach

/-! ## Section 2: Mixed-stage outer chain invariant and atomic batch lifts -/

end NativeBatchLaws

end StackGlue.Poll
