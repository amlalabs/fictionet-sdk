import StackProofs.Top.Glue.PollEntryLinkConfiguredNativeClock
import StackProofs.Top.Glue.PollEntryIpRecoveredPoll
import StackProofs.Top.Glue.PollUdpConfiguredSync
import StackProofs.Top.Glue.PollEntryAddressedConfig

/-! # Native admitted configuration batch laws and staged prefix preservation

Replaces the three unrestricted single-call configuration premises
(`LinkRoutesStep`, `IpRoutesStep`, and `UdpSyncStep`) with the actual whole-batch
native laws for `Stack.configure`, `Stack.set_acquiring4`, and
`InterfaceOf.sync_sockets_slow`, and carries the resulting staged outer chain
invariant through every native step of `pollBeforeEgress`:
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
   states, preserved through `advance_time`, `routes_due`, `sync_sockets_slow`,
   `prepare_sockets_bootstrap`, `Stack.set_acquiring4`, `receive_frames`, and
   `pull_phase` (`poll_before_egress_native_admitted`). -/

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

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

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

/-- `IpRecoveredPollRel.configure` immediately discharges `IpConfigureCommitStep`
without any per-call `IpRoutesStep` premise. -/
theorem ipConfigureCommitStep_of_recoveredPollRel
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ctor : FictionetSpec.Ip.Host.Whole.State → Prop) :
    IpConfigureCommitStep (R := R) (MB := MB) (IpRecoveredPollRel hosts ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing g₂ h₂ live run
  obtain ⟨added, _, kept⟩ := live.configure run
  exact ⟨added, kept⟩

/-- One native `InterfaceOf.sync_sockets_slow` keeps the relation at the history it had. -/
def StagedUdpSyncBatchStep
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List UdpPullHistoryItem → Prop) : Prop :=
  ∀ {s : iface.InterfaceOf R MB} {ss ss' : Socks} {h₄ : List UdpPullHistoryItem},
    LowerStackReady s.stack →
    PrefixUdp.socketReady udp ss →
    (∃ log, Rel₄ ss.udp.udp log h₄) →
    iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
    ∃ log', Rel₄ ss'.udp.udp log' h₄

/-- Reuse the native synchronization law with readiness established at the same
interface state as the returned call. -/
def StagedUdpSyncBatchStepWhen
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (sourceReady : Stack R MB → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List UdpPullHistoryItem → Prop) : Prop :=
  ∀ {s : iface.InterfaceOf R MB} {ss ss' : Socks} {h₄ : List UdpPullHistoryItem},
    LowerStackReady s.stack →
    PrefixUdp.socketReady udp ss →
    sourceReady s.stack →
    (∃ log, Rel₄ ss.udp.udp log h₄) →
    iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
    ∃ log', Rel₄ ss'.udp.udp log' h₄

/-- Socket-aware staged UDP sync law allowing the readiness predicate to depend
on both the interface stack and the live socket set. -/
def StagedUdpSyncBatchStepWhenSocket
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (readyPred : Stack R MB → Socks → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List UdpPullHistoryItem → Prop) : Prop :=
  ∀ {s : iface.InterfaceOf R MB} {ss ss' : Socks} {h₄ : List UdpPullHistoryItem},
    LowerStackReady s.stack →
    PrefixUdp.socketReady udp ss →
    readyPred s.stack ss →
    (∃ log, Rel₄ ss.udp.udp log h₄) →
    iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
    ∃ log', Rel₄ ss'.udp.udp log' h₄

/-- Any stack-only `StagedUdpSyncBatchStepWhen` lifts trivially to
`StagedUdpSyncBatchStepWhenSocket`. -/
theorem StagedUdpSyncBatchStepWhen.toSocket
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {sourceReady : Stack R MB → Prop}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List UdpPullHistoryItem → Prop}
    (h : StagedUdpSyncBatchStepWhen (R := R) (MB := MB) tcp udp sourceReady Rel₄) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st _ => sourceReady st) Rel₄ :=
  fun low sock src live ran => h low sock src live ran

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
  Stage link t l h := LinkClockRel c₀ link t l h ∧ LinkLayerArp.EmptySpaced link
  atTarget link t := { link with now := t }
  of_rel rel := ⟨.of_linkConfigRel rel, rel.emptySpaced⟩
  to_rel stage := stage.1.to_linkConfigRel
  at_target := fun ⟨⟨cs, body⟩, _⟩ => ⟨cs, body.at_target⟩
  clock_le := fun ⟨⟨_, body⟩, _⟩ => body.clock_le
  atTarget_clock _ := rfl
  atTarget_fields _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  atTarget_rows _ := rfl
  configure_batch := by
    intro before out addrs4 addrs4Len addrs6 addrs6Len routing t₀ g h ⟨hrel, spaced⟩ ht₀ _ run
    obtain ⟨es₁, hrel', _, _⟩ :=
      stack_configure_link_preserves_linkClockRel_from_lag run (Or.inr ht₀) hrel fun _ => spaced
    have hLast := (stack_configure_factor run).2.2.2.2
    refine ⟨if addrs6Len = 0#usize then t₀ else before.last_now, es₁, ?_, hrel',
      stack_configure_emptySpaced run spaced⟩
    rw [hLast]
    split
    · exact ht₀
    · exact Nat.le_refl _
  arrive_bridge := by
    intro link t now g h below hrel hreach
    obtain ⟨⟨_, body⟩, _⟩ := hrel
    have hle := body.clock_le
    have hmed := body.at_target.inv.medium
    have hreach_call : t.val ≤ (Machines.callNow (Machines.callNow now)).val := by
      rw [LinkLayerState.callNow_callNow]; exact hreach
    have hadv1 : LinkEffect.advancedNow link.now (Machines.callNow now) =
        Machines.callNow (Machines.callNow now) := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadv2 : LinkEffect.advancedNow t (Machines.callNow now) =
        Machines.callNow (Machines.callNow now) := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadvEq : Link.advance Mem { link with medium := .Ethernet } (Machines.callNow now) =
        Link.advance Mem { { link with now := t } with medium := .Ethernet } (Machines.callNow now) := by
      rw [LinkEffect.advance_eq, LinkEffect.advance_eq]
      simp only [LinkEffect.advancedLink, hadv1, hadv2]
    dsimp only [linkTakes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    rw [Machines.call_time_eq, bind_ok, hmed]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hmed_t : ({ { link with now := t } with medium := .Ethernet } : StackDriven.LinkState) =
        { { link with medium := .Ethernet } with now := t } := rfl
    rw [hmed_t, hadvEq]
  pull_bridge := by
    intro link t now g h hrel hreach
    obtain ⟨⟨_, body⟩, _⟩ := hrel
    have hle := body.clock_le
    by_cases hfast : link.owed_up_len = 0#usize ∧ now < link.due ∧ now < link.arp_due
    · left
      have hcond : ((link.owed_up_len = 0#usize) && (now < link.due) && (now < link.arp_due)) = true := by
        simp [hfast.1, hfast.2.1, hfast.2.2]
      dsimp only [linkTakes,
        Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hcond, ↓reduceIte]
    · right
      have hcf : ((link.owed_up_len = 0#usize) && (now < link.due) && (now < link.arp_due)) = false := by
        cases hc : ((link.owed_up_len = 0#usize) && (now < link.due) && (now < link.arp_due))
        · rfl
        · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hfast ⟨hc.1.1, hc.1.2, hc.2⟩
      have hadv1 : LinkEffect.advancedNow link.now now = Machines.callNow now := by
        apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
      have hadv2 : LinkEffect.advancedNow t now = Machines.callNow now := by
        apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
      have hadvEq : Link.advance Mem link now = Link.advance Mem { link with now := t } now := by
        rw [LinkEffect.advance_eq, LinkEffect.advance_eq]
        simp only [LinkEffect.advancedLink, hadv1, hadv2]
      have hPull1 : linkTakes.pull link now = Link.pull_owed Mem link now := by
        dsimp only [linkTakes,
          Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
        unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hPull2 : linkTakes.pull { link with now := t } now = Link.pull_owed Mem { link with now := t } now := by
        dsimp only [linkTakes,
          Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
        unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rw [hPull1, hPull2]
      unfold Link.pull_owed
      rw [hadvEq]
  prepare_bridge := by
    intro link t now g h hrel hreach
    obtain ⟨⟨_, body⟩, _⟩ := hrel
    have hle := body.clock_le
    have hadv1 : LinkEffect.advancedNow link.now now = Machines.callNow now := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadv2 : LinkEffect.advancedNow t now = Machines.callNow now := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadvEq : Link.advance Mem link now = Link.advance Mem { link with now := t } now := by
      rw [LinkEffect.advance_eq, LinkEffect.advance_eq]
      simp only [LinkEffect.advancedLink, hadv1, hadv2]
    dsimp only [linkLayer, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal]
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    rw [hadvEq]
  prepare_lower_bridge := fun ⟨⟨_, body⟩, _⟩ hreach =>
    stack_prepare_lower_eq_at_link_target _ body.clock_le hreach

/-- Complete bundle of minimal native batch/staged laws replacing unrestricted
`LinkRoutesStep`, `IpRoutesStep`, and `UdpSyncStep`. -/
structure NativeConfigBatchLaws
    (R MB : Usize) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (allowTcp : Bool)
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List UdpPullHistoryItem → Prop)
    (sourceReady : Stack R MB → Prop := fun _ => True) where
  event : Bool → E₂
  ipAcquire : IpAcquireStep
    (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
      fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
        (acquiringEnabled link.medium active))
    (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
    event RfcFormIpReading.IpCall.acquiring Rel₂
  ipConfigure : IpConfigureCommitStep Rel₂
  linkLaws : LinkStagedClockLaws R MB Rel₁
  udpSyncBatch : StagedUdpSyncBatchStepWhen tcp udp sourceReady Rel₄
  fixedTcp : allowTcp = false → ∀ {state log history}, Rel₃ state log history → state.device_mtu = deviceMtu
  tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
    (fun state history => ∃ log, Rel₃ state log history)

/-! ## Section 2: Mixed-stage outer chain invariant and atomic batch lifts -/

/-- Replace only Link with `linkLaws.atTarget s.lower.lower targetClock`. -/
def joinedWithLinkStage (linkLaws : LinkStagedClockLaws R MB Rel₁)
    (s : Layers) (targetClock : U64) : Layers :=
  { s with lower := { s.lower with lower := linkLaws.atTarget s.lower.lower targetClock } }

/-- Four-layer outer chain invariant generalized over `linkLaws.Stage` at
`targetClock`. -/
def OuterChainInvAtLinkStage
    {bundleInitial : Layers} {deviceMtu : U32}
    (bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial)
    (linkLaws : LinkStagedClockLaws R MB Rel₁) (targetClock : U64) (s : Layers) : Prop :=
  let _ := bundle
  ∃ H, ChainInv (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB)
        (fun link h => ∃ l, linkLaws.Stage link targetClock l h)
        (fun ip h => ∃ l, Rel₂ ip l h)))
    (PairInv ipUpRouted (fun t h => ∃ l, Rel₃ t l h) (fun u h => ∃ l, Rel₄ u l h))
    s H

/-- Uniform outer invariant across aligned and clock-lagged Link stages within a
native poll prefix: `targetClock ≤ stack.last_now`. -/
def StagedOuter
    {bundleInitial : Layers} {deviceMtu : U32}
    (bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial)
    (linkLaws : LinkStagedClockLaws R MB Rel₁) (stack : Stack R MB) (s : Layers) : Prop :=
  OuterChainInv bundle s ∨
    ∃ targetClock, targetClock.val ≤ stack.last_now.val ∧
      OuterChainInvAtLinkStage bundle linkLaws targetClock s

theorem OuterChainInvAtLinkStage.of_outerChainInv
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {s : Layers}
    (inv : OuterChainInv bundle s) :
    OuterChainInvAtLinkStage bundle linkLaws s.lower.lower.now s := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ := inv
  exact ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, linkLaws.of_rel hL⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩

theorem OuterChainInvAtLinkStage.at_target_outerChainInv
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {targetClock : U64} {s : Layers}
    (inv : OuterChainInvAtLinkStage bundle linkLaws targetClock s) :
    OuterChainInv bundle (joinedWithLinkStage linkLaws s targetClock) ∧
    LayerStatesLive bundle (joinedWithLinkStage linkLaws s targetClock) := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ := inv
  have hOuter : OuterChainInv bundle (joinedWithLinkStage linkLaws s targetClock) :=
    ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, linkLaws.at_target hL⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩
  exact ⟨hOuter, layerStatesLive_of_outerChainInv hOuter⟩

theorem StagedOuter.to_stage
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {stack : Stack R MB} {s : Layers}
    (hLinkEq : s.lower.lower = stack.link)
    (hClk : stack.link.now.val ≤ stack.last_now.val)
    (st : StagedOuter bundle linkLaws stack s) :
    ∃ targetClock, targetClock.val ≤ stack.last_now.val ∧
      OuterChainInvAtLinkStage bundle linkLaws targetClock s := by
  rcases st with hOut | hLag
  · exact ⟨s.lower.lower.now, by rw [hLinkEq]; exact hClk, OuterChainInvAtLinkStage.of_outerChainInv hOut⟩
  · exact hLag

theorem StagedOuter.tcp_live
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {stack : Stack R MB} {s : Layers}
    (st : StagedOuter bundle linkLaws stack s) :
    ∃ g₃ h₃, Rel₃ s.upper.first g₃ h₃ := by
  rcases st with hOut | ⟨_, _, hClk⟩
  · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, hT⟩, _, _⟩, _⟩ := hOut
    exact ⟨g₃, _, hT⟩
  · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, hT⟩, _, _⟩, _⟩ := hClk
    exact ⟨g₃, _, hT⟩


end NativeBatchLaws

#print axioms ipConfigureCommitStep_of_recoveredPollRel
#print axioms OuterChainInvAtLinkStage.of_outerChainInv
#print axioms OuterChainInvAtLinkStage.at_target_outerChainInv
#print axioms StagedOuter.to_stage
#print axioms StagedOuter.tcp_live

end StackGlue.Poll
