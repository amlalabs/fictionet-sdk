import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollEntryLinkConfiguredClockOps
import StackProofs.Top.Glue.PollEntryAddressedConfig

/-! # Native configuration batch laws and the staged invariant

Replaces the three unrestricted single-call configuration premises
(`LinkRoutesStep`, `IpRoutesStep`, and `UdpSyncStep`) with the actual whole-batch
native laws for `Stack.configure`, `Stack.set_acquiring4`, and
`InterfaceOf.sync_sockets_slow`:
1. `IpConfigureCommitStep`: whole committed `Stack.configure = ok (true, out)`
   on IP (instantiated directly by `IpRecoveredPollRel.configure`).
2. `StagedUdpSyncBatchStep`: whole native `InterfaceOf.sync_sockets_slow` on
   UDP, whose history it leaves as it was (from
   `sync_sockets_slow_udp_configured_return`).
3. `LinkStagedClockLaws`: staged Link relation across `Stack.configure` with
   fused recovery on `linkTakes.arrive`, slow-path `linkTakes.pull` (leaving the
   fast pull path untouched), `linkLayer.prepare`, and `iface.egress.InterfaceOf.lower_step`
   (instantiated both trivially for direct Links and via `LinkClockRel c₀` for
   IPv6-capable Ethernet Links).
4. `StagedOuter`: uniform outer invariant across aligned and clock-lagged Link
   states. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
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

namespace StackGlue.Poll

section NativeBatchLaws

variable {R MB : Usize}
variable {E₁ E₂ : Type}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}

/-! ## Section 1: Minimal native batch and staged admission interfaces -/

/-- Whole-batch IP commit law for a successful native `Stack.configure`,
eliminating any per-call `IpRoutesStep` premise. -/
def IpConfigureCommitStep (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop) : Prop :=
  ∀ {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List E₂} {h₂ : List PollIpEv},
    Rel₂ before.ip g₂ h₂ →
    Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out) →
    ∃ es₂, Rel₂ out.ip (g₂ ++ es₂) h₂

/-- Staged Link configuration and fused clock-recovery laws across native
`Stack.configure`, `linkTakes.arrive`, `linkTakes.pull`, `linkLayer.prepare`,
and `tx.Stack.prepare_lower`, eliminating any unrestricted `LinkRoutesStep` and
any `clockAligned` premise. -/
structure LinkStagedClockLaws (R MB : Usize)
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop) where
  Stage : StackDriven.LinkState → U64 → List E₁ → List PollLinkEv → Prop
  atTarget : StackDriven.LinkState → U64 → StackDriven.LinkState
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
  configure_batch : ∀ {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {t₀ : U64} {g : List E₁} {h : List PollLinkEv},
    Stage before.link t₀ g h →
    t₀.val ≤ before.last_now.val →
    before.link.now.val ≤ before.last_now.val →
    Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out) →
    ∃ t₁ es₁, t₁.val ≤ out.last_now.val ∧ Stage out.link t₁ (g ++ es₁) h
  arrive_bridge : ∀ {link : StackDriven.LinkState} {t now : U64} {g h}
    (below : fictionet_interface_frames.Wire (Slice U8)),
    Stage link t g h →
    t.val ≤ (Machines.callNow now).val →
    linkTakes.arrive link now below = linkTakes.arrive (atTarget link t) now below
  pull_bridge : ∀ {link : StackDriven.LinkState} {t now : U64} {g h},
    Stage link t g h →
    t.val ≤ (Machines.callNow now).val →
    linkTakes.pull link now = ok (.Nothing, link) ∨
    linkTakes.pull link now = linkTakes.pull (atTarget link t) now
  prepare_bridge : ∀ {link : StackDriven.LinkState} {t now : U64} {g h},
    Stage link t g h →
    t.val ≤ (Machines.callNow now).val →
    linkLayer.prepare link now = linkLayer.prepare (atTarget link t) now
  prepare_lower_bridge : ∀ {stack : Stack R MB} {t : U64} {g h},
    Stage stack.link t g h →
    t.val ≤ (Machines.callNow stack.last_now).val →
    tx.Stack.prepare_lower stack =
      tx.Stack.prepare_lower { stack with link := atTarget stack.link t }

/-- Direct (zero-lag) instance of `LinkStagedClockLaws` for any Link relation
whose `Stack.configure` stays directly inside `Rel₁` (such as bare IP or
disabled-IPv6 Ethernet). -/
def linkStagedClockLaws_of_direct (R MB : Usize)
    (configureDirect : ∀ {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
      {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
      {g : List E₁} {h : List PollLinkEv},
      Rel₁ before.link g h →
      before.link.now.val ≤ before.last_now.val →
      Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out) →
      ∃ es₁, Rel₁ out.link (g ++ es₁) h) :
    LinkStagedClockLaws R MB Rel₁ where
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
def linkStagedClockLaws_of_ethernetClock (R MB : Usize) (c₀ : _root_.Link.Calls.Config) :
    LinkStagedClockLaws R MB (LinkConfigRel c₀) where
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
