import StackProofs.Top.Glue.PollEntryLinkConfiguredClockOps
import StackProofs.Top.Glue.PollEntryCombinedClockRoutesReplay
import StackProofs.Top.Glue.PollAddressedTransportReplay
import StackProofs.Top.Glue.PollEgressNetworkHistory

/-! # Mixed Link-clock outer chain invariant, routes replay, and configured prefix bridge

Provides the mixed-clock four-layer outer chain invariant and configured-prefix
integration for IPv6-capable Ethernet links under `LinkConfigRel c₀` without any
`clockAligned` assumption at future-clock `.request6` installs:
1. `OuterChainInvAtLinkClock`: exact four-layer `OuterChainInv` with only Link
   relaxed to `LinkClockRel c₀ · targetClock` while the native Link clock lags,
   preserving `h₁`, `h₂`, `h₃`, `h₄`, `H`, IP boundary ordering, and FIFO
   pending reports.
2. `OuterChainInvAtLinkClock.of_outerChainInv`, `.to_outerChainInv`,
   `.at_target_outerChainInv`: zero-loss entry, zero-lag collapse, and exact
   target-clock view proving equivalence with the first advancing Link crossing.
3. `outerChainInv_clock_link_routes_step`, `outerChainInv_clock_ip_routes_step`,
   `outerChainInv_clock_stack_configure`, and `outerChainInv_of_routes_clock_from`:
   monotonic-clock replacement for `outerChainInv_of_routes_from`.
4. Fused recovery into `OuterChainInv` / `LayerStatesLive` on `Link.advance`,
   `linkTakes.arrive`, `linkTakes.pull` (preserving the fast pull branch while
   recovering on the slow path), `linkLayer.prepare`, and both active/quiet
   branches of `tx.Stack.prepare_lower`.
5. `routes_applied_clock_outer_in_addressed_config_by_rows`: configured prefix /
   cursor receipt linking `Stack.configure = ok (true, next)` into
   `openPollAddressedConfigApi` (`allowTcp`-parametric) with immediate fast/slow
   `pull` and active/quiet `tx.Stack.prepare_lower` recovery hooks for downstream
   configured poll composition. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open Machines Machines.Calls
open StackHeadlineJoin (ipUpRouted)
open StackIpTold StackIpLessons
open StackDriven.Prepare (chainPrepare ifacePrepare networkTakes transportsTakes)
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

section MixedClockOuter

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {c₀ : _root_.Link.Calls.Config} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "EthBundle" =>
  ParametricJoinedBundle R MB tcp udp a₃ a₄
    (linkConfigRfc c₀) _root_.Link.Calls.linkReading b₁ bk₁ (LinkConfigRel c₀) sz₁ sz₁d
    r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial

/-- Set only the Link layer's native clock to `targetClock` inside a joined stack view. -/
def joinedWithLinkClock (s : Layers) (targetClock : U64) : Layers :=
  { s with lower := { s.lower with lower := { s.lower.lower with now := targetClock } } }

/-- Four-layer outer chain invariant while the Ethernet Link clock lags at
`s.lower.lower.now ≤ targetClock`: identical to `OuterChainInv bundle s` except
Link carries `LinkClockRel c₀ · targetClock` instead of `LinkConfigRel c₀`. -/
def OuterChainInvAtLinkClock (bundle : EthBundle) (targetClock : U64) (s : Layers) : Prop :=
  let _ := bundle
  ∃ H, ChainInv (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB)
        (fun link h => ∃ l, LinkClockRel c₀ link targetClock l h)
        (fun ip h => ∃ l, Rel₂ ip l h)))
    (PairInv ipUpRouted (fun t h => ∃ l, Rel₃ t l h) (fun u h => ∃ l, Rel₄ u l h))
    s H

/-- Zero-loss lift of `OuterChainInv bundle s` into `OuterChainInvAtLinkClock` at
`targetClock := s.lower.lower.now`. -/
theorem OuterChainInvAtLinkClock.of_outerChainInv {bundle : EthBundle} {s : Layers}
    (inv : OuterChainInv bundle s) :
    OuterChainInvAtLinkClock bundle s.lower.lower.now s := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ := inv
  exact ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, LinkClockRel.of_linkConfigRel hL⟩, hI, hLk1, hF1⟩, hEq⟩,
    hUp, hRest⟩

/-- Exact zero-lag collapse back to `OuterChainInv bundle s` (and `LayerStatesLive`)
whenever `s.lower.lower.now = targetClock`. -/
theorem OuterChainInvAtLinkClock.to_outerChainInv {bundle : EthBundle} {targetClock : U64}
    {s : Layers} (inv : OuterChainInvAtLinkClock bundle targetClock s)
    (heq : s.lower.lower.now = targetClock) :
    OuterChainInv bundle s ∧ LayerStatesLive bundle s := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ := inv
  have hOuter : OuterChainInv bundle s :=
    ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL.to_linkConfigRel heq⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩
  exact ⟨hOuter, layerStatesLive_of_outerChainInv hOuter⟩

/-- Core view equivalence: any lagging `OuterChainInvAtLinkClock bundle targetClock s`
satisfies full ordinary `OuterChainInv bundle (joinedWithLinkClock s targetClock)`
(and `LayerStatesLive`) on the target-clock view! -/
theorem OuterChainInvAtLinkClock.at_target_outerChainInv {bundle : EthBundle} {targetClock : U64}
    {s : Layers} (inv : OuterChainInvAtLinkClock bundle targetClock s) :
    s.lower.lower.now.val ≤ targetClock.val ∧
    OuterChainInv bundle (joinedWithLinkClock s targetClock) ∧
    LayerStatesLive bundle (joinedWithLinkClock s targetClock) := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, cs, body⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ := inv
  have hOuter : OuterChainInv bundle (joinedWithLinkClock s targetClock) :=
    ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, cs, body.at_target⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩
  exact ⟨body.clock_le, hOuter, layerStatesLive_of_outerChainInv hOuter⟩

/-- Extract Link clock bound, Ethernet medium, and exact FIFO pending Link reports
directly from `OuterChainInvAtLinkClock`. -/
theorem OuterChainInvAtLinkClock.link_facts {bundle : EthBundle} {targetClock : U64}
    {s : Layers} (inv : OuterChainInvAtLinkClock bundle targetClock s) :
    s.lower.lower.now.val ≤ targetClock.val ∧
    s.lower.lower.medium = .Ethernet ∧
    ∃ g₁ h₁ cs, LinkClockRelBody c₀ s.lower.lower targetClock g₁ h₁ cs ∧
      cs.state.nd.owedUp = (linkPendingReports s.lower.lower).map readOwedUp := by
  obtain ⟨_, _, _, ⟨_, ⟨h₁, _, ⟨g₁, cs, body⟩, _, _, _⟩, rfl⟩, _, _⟩ := inv
  exact ⟨body.clock_le, body.at_target.inv.medium, g₁, h₁, cs, body,
    LinkClockRel.pending_reports_eq body⟩

/-- Target Link clock after a single `LinkRoutesCall`. -/
def nextLinkTarget (t : U64) : LinkRoutesCall → U64
  | .request6 reqNow (.Install _ _ _ _) => reqNow
  | _ => t

/-- Single monotonic `applyLinkRoutesCall` step on `OuterChainInvAtLinkClock`:
requires ONLY `targetClock ≤ reqNow` on `.request6 reqNow (.Install ...)` (no
`clockAligned` assumption!), updating only `s.lower.lower` while preserving
`h₁`, `h₂`, `h₃`, `h₄`, `H`, and IP boundary ordering verbatim. -/
theorem outerChainInv_clock_link_routes_step {bundle : EthBundle} {targetClock : U64}
    {s : Layers} (inv : OuterChainInvAtLinkClock bundle targetClock s) (lc : LinkRoutesCall)
    (hmono : match lc with
      | .request6 reqNow (.Install _ _ _ _) => targetClock.val ≤ reqNow.val
      | _ => True) :
    ∃ link', applyLinkRoutesCall s.lower.lower lc = ok link' ∧
      link'.now = s.lower.lower.now ∧
      OuterChainInvAtLinkClock bundle (nextLinkTarget targetClock lc)
        { s with lower := { s.lower with lower := link' } } := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ := inv
  have hStep : ∃ link' es, applyLinkRoutesCall s.lower.lower lc = ok link' ∧
      link'.now = s.lower.lower.now ∧
      LinkClockRel c₀ link' (nextLinkTarget targetClock lc) (g₁ ++ es) h₁ := by
    cases lc with
    | address4 rq => exact hL.applyLinkRoutesCall_step (.address4 rq) trivial
    | setIpv4Broadcasts bs => exact hL.applyLinkRoutesCall_step (.setIpv4Broadcasts bs) trivial
    | request6 reqNow rq =>
      cases rq with
      | Install a anyc pref val =>
        exact hL.applyLinkRoutesCall_step (.request6 reqNow (.Install a anyc pref val)) hmono
      | Withdraw a =>
        exact hL.applyLinkRoutesCall_step (.request6 reqNow (.Withdraw a)) trivial
  obtain ⟨link', es, hrun, hnow, hL'⟩ := hStep
  exact ⟨link', hrun, hnow, H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es, hL'⟩, hI, hLk1, hF1⟩, hEq⟩,
    hUp, hRest⟩

/-- Single `applyIpRoutesCall` step on `OuterChainInvAtLinkClock`, preserving
`LinkClockRel` and `targetClock` verbatim and updating only `s.lower.upper`. -/
theorem outerChainInv_clock_ip_routes_step {bundle : EthBundle} {targetClock : U64}
    {s : Layers} {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (ipStep : IpRoutesStep (applyIpRoutesCall (R := R) (MB := MB)) callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (inv : OuterChainInvAtLinkClock bundle targetClock s) (ic : IpRoutesCall) :
    ∃ ip', applyIpRoutesCall s.lower.upper ic = ok ip' ∧
      OuterChainInvAtLinkClock bundle targetClock
        { s with lower := { s.lower with upper := ip' } } := by
  obtain ⟨H, hOuter⟩ := inv
  have ⟨_, _, ⟨_, ⟨_, h₂, _, ⟨g₂, hI⟩, _, _⟩, rfl⟩, _, _⟩ := hOuter
  obtain ⟨ip', es₂, hrun, hI'⟩ := ipStep s.lower.upper g₂ h₂ ic hI
  refine ⟨ip', hrun, H, ?_⟩
  exact chain_outer_ip_routes_step (ci := ipLessonCall) (ai := ipLessonAnswer)
    (oq := callOf ic) (fun q hq => internalCall ic q hq) hOuter (fun h₂' ⟨g₂', hI₂⟩ => by
      obtain ⟨ip'', es₂', hrun', hI₂'⟩ := ipStep s.lower.upper g₂' h₂' ic hI₂
      cases Library.ok_inj (hrun.symm.trans hrun')
      exact ⟨g₂' ++ es₂', hI₂'⟩)

/-- Lift native `Stack.configure self ... = ok (true, out)` directly from
`OuterChainInv bundle pre` to `OuterChainInvAtLinkClock bundle targetClock post`
under ONLY `CombinedLinkMonotonicGuard self addrs6Len` (zero `clockAligned`!),
collapsing immediately to `OuterChainInv bundle post` when
`addrs6Len = 0#usize ∨ self.link.now = self.last_now`. -/
theorem outerChainInv_clock_stack_configure {bundle : EthBundle}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {pre : Layers}
    (hLinkEq : pre.lower.lower = self.link) (hIpEq : pre.lower.upper = self.ip)
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hMono : CombinedLinkMonotonicGuard self addrs6Len)
    (ipConfigure : ∀ {g₂ h₂}, Rel₂ self.ip g₂ h₂ →
      ∃ es₂, Rel₂ out.ip (g₂ ++ es₂) h₂)
    (inv : OuterChainInv bundle pre) :
    let targetClock : U64 := if addrs6Len = 0#usize then self.link.now else self.last_now
    let post : Layers := { pre with lower := { pre.lower with lower := out.link, upper := out.ip } }
    OuterChainInvAtLinkClock bundle targetClock post ∧
    out.link.now = self.link.now ∧ out.last_now = self.last_now ∧
    (addrs6Len = 0#usize ∨ self.link.now = self.last_now →
      OuterChainInv bundle post ∧ LayerStatesLive bundle post) ∧
    (∃ g₁ h₁ cs', LinkClockRelBody c₀ out.link targetClock g₁ h₁ cs' ∧
      cs'.state.nd.owedUp = (linkPendingReports out.link).map readOwedUp) := by
  intro targetClock post
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, ⟨g₂, hI⟩, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ := inv
  rw [hLinkEq] at hL
  rw [hIpEq] at hI
  obtain ⟨es₁, hChron⟩ := stack_configure_link_chronology hcfg hMono hL
  obtain ⟨_, _, _, hNowEq, hLastNowEq, _, _, hClkRel, hZeroLag, hPending⟩ := hChron
  obtain ⟨es₂, hI'⟩ := ipConfigure hI
  have hPostClk : OuterChainInvAtLinkClock bundle targetClock post :=
    ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es₁, hClkRel⟩, ⟨g₂ ++ es₂, hI'⟩, hLk1, hF1⟩, hEq⟩,
      hUp, hRest⟩
  refine ⟨hPostClk, hNowEq, hLastNowEq, fun hzl => ?_, ?_⟩
  · have hOut : OuterChainInv bundle post :=
      ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es₁, hZeroLag hzl⟩, ⟨g₂ ++ es₂, hI'⟩, hLk1, hF1⟩, hEq⟩,
        hUp, hRest⟩
    exact ⟨hOut, layerStatesLive_of_outerChainInv hOut⟩
  · obtain ⟨cs', body', hrep⟩ := hPending
    exact ⟨g₁ ++ es₁, h₁, cs', body', hrep⟩

/-! ## Section 2: Fused recovery from `OuterChainInvAtLinkClock` to `OuterChainInv` -/

/-- Native `Link.advance` at `targetClock ≤ callNow pollNow` recovers full
`OuterChainInv bundle` and `LayerStatesLive bundle` with `link'.now = callNow pollNow`. -/
theorem outerChainInv_clock_recover_by_advance {bundle : EthBundle}
    {targetClock pollNow : U64} {s : Layers}
    (inv : OuterChainInvAtLinkClock bundle targetClock s)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ link', Link.advance StackEffect.Tx.linkMem s.lower.lower pollNow = ok link' ∧
      link'.now = Machines.callNow pollNow ∧
      OuterChainInv bundle { s with lower := { s.lower with lower := link' } } ∧
      LayerStatesLive bundle { s with lower := { s.lower with lower := link' } } := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ := inv
  obtain ⟨link', es, hadv, hnow, hL'⟩ := hL.recover_by_advance hreach
  have hOuter : OuterChainInv bundle { s with lower := { s.lower with lower := link' } } :=
    ⟨H, hNet, hTrans,
      ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es.map LinkConfigEv.normal, hL'⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩
  exact ⟨link', hadv, hnow, hOuter, layerStatesLive_of_outerChainInv hOuter⟩

/-- A lower receipt out of the staged point carries stable Link/IP history to
its actual writeback. The target-clock view supplies the invariant for the
same prepare equation recorded by the receipt. -/
theorem LowerCall.keeps_network_history_at_link_target
    {D : Type} {driver : device.Device D} {now : time.Instant} {bundle : EthBundle}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went} {frame : Option (Slice U8)} {targetClock : U64}
    (staged : OuterChainInvAtLinkClock bundle targetClock before.joined)
    (reached : targetClock.val ≤ (Machines.callNow before.concrete.ifaceState.stack.last_now).val)
    (call : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before went frame after) :
    ∃ history, ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB)
      (fun state h => ∃ log, LinkConfigRel c₀ state log h)
      (fun state h => ∃ log, Rel₂ state log h) after.joined.lower history := by
  obtain ⟨clock, outer, _⟩ := staged.at_target_outerChainInv
  obtain ⟨_, _, _, ⟨_, lowerLive, _⟩, _, _⟩ := outer
  have laws := chain_lawful bundle.joini.toHeldLessons bundle.insideRetry bundle.resi
    bundle.m₁.lawful bundle.m₁.answers bundle.m₂.lawful bundle.p₂.ofRel
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁
  exact call.keeps_network_history_of_prepare_eq laws lowerLive
    (chain_prepare_eq_at_link_target before.joined.lower clock reached)

/-- Replay the exact first lower call and preserve all four component histories
from the local scheduler segment at the target Link clock. -/
theorem lower_step_replay_at_link_target_with_outer
    {D : Type} {driver : device.Device D} {now : time.Instant} {bundle : EthBundle}
    {point : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went} {stack : Stack R MB} {dev : D} {targetClock : U64}
    (staged : OuterChainInvAtLinkClock bundle targetClock point.joined)
    (reached : targetClock.val ≤ (Machines.callNow point.concrete.ifaceState.stack.last_now).val)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (exactDevice : DeviceTransmitExact driver point.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (went, stack, dev)) :
    ∃ control joined frame,
      let next : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr :=
        ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst point went frame next ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      LayerStatesLive bundle next.joined := by
  let s := point.concrete.ifaceState.stack
  let atTarget := { s with link := { s.link with now := targetClock } }
  let shifted : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr :=
    { point with
      concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack := atTarget } }
      joined := joinedWithLinkClock point.joined targetClock }
  obtain ⟨clock, outer, shiftedLive⟩ := staged.at_target_outerChainInv
  have clockNative : s.link.now.val ≤ targetClock.val := by
    have sameLink := congrArg (fun l : Layers => l.lower.lower) related.2
    change point.joined.lower.lower = s.link at sameLink
    rw [← sameLink]
    exact clock
  have shiftedRelated : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      shifted.concrete.ifaceState shifted.concrete.sockets shifted.control shifted.joined :=
    ⟨related.1, congrArg (fun l : Layers => joinedWithLinkClock l targetClock) related.2⟩
  have readyShifted : LowerStackReady atTarget := by
    exact ⟨ready.linkDue, reached.trans (by rw [Machines.callNow_val]; exact Nat.min_le_left _ _), ready.ipClock⟩
  have stepShifted : iface.egress.InterfaceOf.lower_step driver atTarget now point.concrete.dev = ok (went, stack, dev) :=
    (lower_step_eq_at_link_target driver s now point.concrete.dev clockNative reached).symm.trans step
  obtain ⟨_, _, _, ⟨_, ⟨linkHistory, ipHistory, ⟨linkLog, linkLive⟩, ⟨ipLog, ipLive⟩, _⟩, _⟩, _, _⟩ := outer
  obtain ⟨control, joined, frame, fromShifted, rows⟩ := lower_step_replay_of_network_live
    (bundle := bundle) (point := shifted) ⟨linkLog, linkHistory, linkLive⟩ ⟨ipLog, ipHistory, ipLive⟩
    shiftedRelated readyShifted sizeBound exactDevice stepShifted
  let next : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr :=
    ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
  change LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
    udp.fictionet_layer_udpmemoryMemoryInst shifted went frame next at fromShifted
  have schedulerReach : PollReach tcp udp
      (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄)))
      shifted.joined next.joined := by
    by_cases idle : went = .Nothing
    · subst went
      cases fromShifted with
      | idle native prepared upper pending device =>
        exact lower_idle_reaches .start (.idle native prepared upper pending device)
    · exact lower_transmit_reaches .start fromShifted idle
  have live := layerStatesLive_of_schedule_from shiftedLive schedulerReach
  have chainEq := chain_prepare_eq_at_link_target point.joined.lower clock reached
  have ifaceEq :
      ifacePrepare tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst
        R MB point.joined s.last_now =
      ifacePrepare tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst
        R MB shifted.joined s.last_now := by
    unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    have networkEq := chainEq
    change (networkTakes R MB).LayerInst.prepare point.joined.lower s.last_now =
      (networkTakes R MB).LayerInst.prepare shifted.joined.lower s.last_now at networkEq
    rw [networkEq]
    rfl
  have actual : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst point went frame next := by
    cases fromShifted with
    | idle _ prepared upper pending device =>
      exact .idle step (chainEq.trans prepared) upper pending device
    | denied _ network prepared size tx empty writeback =>
      exact .denied step (chainEq.trans network) (ifaceEq.trans prepared) size tx empty writeback
    | sent _ network prepared size tx grant emit send =>
      exact .sent step (chainEq.trans network) (ifaceEq.trans prepared) size tx grant emit send
  exact ⟨control, joined, frame, actual, rows, live⟩

/-- The native first lower call returns stable Link/IP history at its exact writeback. -/
theorem lower_step_replay_at_link_target
    {D : Type} {driver : device.Device D} {now : time.Instant} {bundle : EthBundle}
    {point : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went} {stack : Stack R MB} {dev : D} {targetClock : U64}
    (staged : OuterChainInvAtLinkClock bundle targetClock point.joined)
    (reached : targetClock.val ≤ (Machines.callNow point.concrete.ifaceState.stack.last_now).val)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (exactDevice : DeviceTransmitExact driver point.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (went, stack, dev)) :
    ∃ control joined frame,
      let next : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr :=
        ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst point went frame next ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      ∃ history, ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB)
        (fun state h => ∃ log, LinkConfigRel c₀ state log h)
        (fun state h => ∃ log, Rel₂ state log h) next.joined.lower history := by
  obtain ⟨control, joined, frame, call, rows, _⟩ :=
    lower_step_replay_at_link_target_with_outer staged reached related ready sizeBound exactDevice step
  exact ⟨control, joined, frame, call, rows, call.keeps_network_history_at_link_target staged reached⟩

/-- Native `tx.Stack.prepare_lower` entry recovery lifted directly onto
`OuterChainInvAtLinkClock`: BOTH the active `needs_link_drain = true` branch
(`tx.Stack.prepare_link`) AND the quiet `needs_link_drain = false` branch
(`Link.advance` matching `linkLayer.prepare = ok (none, link1)`) unconditionally
recover full `OuterChainInv bundle` and `LayerStatesLive bundle` before any IP
preparation, `header`, `wake`, or transport egress step! -/
theorem outerChainInv_clock_prepare_lower_entry_recovers {bundle : EthBundle}
    {self : Stack R MB} {targetClock : U64} {s : Layers}
    (hLinkEq : s.lower.lower = self.link)
    (inv : OuterChainInvAtLinkClock bundle targetClock s)
    (hreach : targetClock.val ≤ (Machines.callNow self.last_now).val)
    (hDue : self.link_due.val = min self.link.due.val self.link.arp_due.val) :
    (tx.Stack.needs_link_drain self = ok true ∧
      ∃ o self1,
        tx.Stack.prepare_link self = ok (o, self1) ∧
        self1.link.now = Machines.callNow self.last_now ∧
        self1.ip = self.ip ∧ self1.last_now = self.last_now ∧
        OuterChainInv bundle { s with lower := { s.lower with lower := self1.link } } ∧
        LayerStatesLive bundle { s with lower := { s.lower with lower := self1.link } }) ∨
    (tx.Stack.needs_link_drain self = ok false ∧
      ∃ link1,
        Link.advance StackEffect.Tx.linkMem self.link self.last_now = ok link1 ∧
        linkLayer.prepare self.link self.last_now = ok (none, link1) ∧
        link1.now = Machines.callNow self.last_now ∧
        OuterChainInv bundle { s with lower := { s.lower with lower := link1 } } ∧
        LayerStatesLive bundle { s with lower := { s.lower with lower := link1 } }) := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ := inv
  rw [hLinkEq] at hL
  rcases linkClockRel_prepare_lower_entry_recovers hL hreach hDue with
    ⟨hnd, o, self1, es, hpl, hnow1, hip1, hln1, hL', -⟩ |
    ⟨hnd, link1, es, hadv, hprepNone, hnow1, hL', -⟩
  · left
    have hOuter : OuterChainInv bundle { s with lower := { s.lower with lower := self1.link } } :=
      ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es, hL'⟩, hI, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩
    exact ⟨hnd, o, self1, hpl, hnow1, hip1, hln1, hOuter, layerStatesLive_of_outerChainInv hOuter⟩
  · right
    have hOuter : OuterChainInv bundle { s with lower := { s.lower with lower := link1 } } :=
      ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es.map LinkConfigEv.normal, hL'⟩, hI, hLk1, hF1⟩, hEq⟩,
        hUp, hRest⟩
    exact ⟨hnd, link1, hadv, hprepNone, hnow1, hOuter, layerStatesLive_of_outerChainInv hOuter⟩

/-- Fast-path `linkTakes.pull` (`owed_up_len = 0 ∧ pollNow < due ∧ pollNow < arp_due`)
returns `(.Nothing, s.lower.lower)` untouched and preserves `OuterChainInvAtLinkClock`
verbatim (leaving the lagged outer invariant ready for `tx.Stack.prepare_lower`);
slow-path `linkTakes.pull` agrees identically with pulling from
`joinedWithLinkClock s targetClock` where full `OuterChainInv bundle` already holds! -/
theorem outerChainInv_clock_pull_bridge {bundle : EthBundle}
    {targetClock pollNow : U64} {s : Layers}
    (inv : OuterChainInvAtLinkClock bundle targetClock s)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    (s.lower.lower.owed_up_len = 0#usize ∧ pollNow < s.lower.lower.due ∧ pollNow < s.lower.lower.arp_due ∧
      linkTakes.pull s.lower.lower pollNow = ok (.Nothing, s.lower.lower) ∧
      OuterChainInvAtLinkClock bundle targetClock s) ∨
    (¬ (s.lower.lower.owed_up_len = 0#usize ∧ pollNow < s.lower.lower.due ∧ pollNow < s.lower.lower.arp_due) ∧
      linkTakes.pull s.lower.lower pollNow =
        linkTakes.pull (joinedWithLinkClock s targetClock).lower.lower pollNow ∧
      OuterChainInv bundle (joinedWithLinkClock s targetClock) ∧
      LayerStatesLive bundle (joinedWithLinkClock s targetClock)) := by
  obtain ⟨hle, hOuterT, hLiveT⟩ := inv.at_target_outerChainInv
  by_cases hfast : s.lower.lower.owed_up_len = 0#usize ∧ pollNow < s.lower.lower.due ∧
      pollNow < s.lower.lower.arp_due
  · left
    have hcond : ((s.lower.lower.owed_up_len = 0#usize) && (pollNow < s.lower.lower.due) &&
        (pollNow < s.lower.lower.arp_due)) = true := by simp [hfast.1, hfast.2.1, hfast.2.2]
    refine ⟨hfast.1, hfast.2.1, hfast.2.2, ?_, inv⟩
    dsimp only [linkTakes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hcond, ↓reduceIte]
  · right
    have hcf : ((s.lower.lower.owed_up_len = 0#usize) && (pollNow < s.lower.lower.due) &&
        (pollNow < s.lower.lower.arp_due)) = false := by
      cases hc : ((s.lower.lower.owed_up_len = 0#usize) && (pollNow < s.lower.lower.due) &&
          (pollNow < s.lower.lower.arp_due))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hfast ⟨hc.1.1, hc.1.2, hc.2⟩
    have hadv1 : LinkEffect.advancedNow s.lower.lower.now pollNow = Machines.callNow pollNow := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadv2 : LinkEffect.advancedNow targetClock pollNow = Machines.callNow pollNow := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadvEq : Link.advance Mem s.lower.lower pollNow =
        Link.advance Mem (joinedWithLinkClock s targetClock).lower.lower pollNow := by
      rw [LinkEffect.advance_eq, LinkEffect.advance_eq]
      simp only [joinedWithLinkClock, LinkEffect.advancedLink, hadv1, hadv2]
    have hPull1 : linkTakes.pull s.lower.lower pollNow = Link.pull_owed Mem s.lower.lower pollNow := by
      dsimp only [linkTakes,
        Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hPull2 : linkTakes.pull (joinedWithLinkClock s targetClock).lower.lower pollNow =
        Link.pull_owed Mem (joinedWithLinkClock s targetClock).lower.lower pollNow := by
      have hcf2 : (((joinedWithLinkClock s targetClock).lower.lower.owed_up_len = 0#usize) &&
          (pollNow < (joinedWithLinkClock s targetClock).lower.lower.due) &&
          (pollNow < (joinedWithLinkClock s targetClock).lower.lower.arp_due)) = false := hcf
      dsimp only [linkTakes,
        Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hcf2, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hfast, ?_, hOuterT, hLiveT⟩
    rw [hPull1, hPull2]
    unfold Link.pull_owed
    rw [hadvEq]

/-- Native Ethernet `linkTakes.arrive` at `targetClock ≤ callNow pollNow` agrees
identically with arriving on `joinedWithLinkClock s targetClock` where full
`OuterChainInv bundle` already holds (so any `OuterChainInv`-preserving arrival
step immediately lands in `OuterChainInv bundle` and `LayerStatesLive bundle`)! -/
theorem outerChainInv_clock_arrive_bridge {bundle : EthBundle}
    {targetClock pollNow : U64} {s : Layers}
    (inv : OuterChainInvAtLinkClock bundle targetClock s)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (below : fictionet_interface_frames.Wire (Slice U8)) :
    linkTakes.arrive s.lower.lower pollNow below =
      linkTakes.arrive (joinedWithLinkClock s targetClock).lower.lower pollNow below ∧
    OuterChainInv bundle (joinedWithLinkClock s targetClock) ∧
    LayerStatesLive bundle (joinedWithLinkClock s targetClock) := by
  obtain ⟨hle, hmed, -, -, -, -, -⟩ := inv.link_facts
  obtain ⟨-, hOuterT, hLiveT⟩ := inv.at_target_outerChainInv
  have hreach_call : targetClock.val ≤ (Machines.callNow (Machines.callNow pollNow)).val := by
    rw [LinkLayerState.callNow_callNow]; exact hreach
  have hadv1 : LinkEffect.advancedNow s.lower.lower.now (Machines.callNow pollNow) =
      Machines.callNow (Machines.callNow pollNow) := by
    apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
  have hadv2 : LinkEffect.advancedNow targetClock (Machines.callNow pollNow) =
      Machines.callNow (Machines.callNow pollNow) := by
    apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
  have hadvEq : Link.advance Mem { s.lower.lower with medium := .Ethernet } (Machines.callNow pollNow) =
      Link.advance Mem { (joinedWithLinkClock s targetClock).lower.lower with medium := .Ethernet }
        (Machines.callNow pollNow) := by
    rw [LinkEffect.advance_eq, LinkEffect.advance_eq]
    simp only [joinedWithLinkClock, LinkEffect.advancedLink, hadv1, hadv2]
  refine ⟨?_, hOuterT, hLiveT⟩
  dsimp only [linkTakes,
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
  rw [Machines.call_time_eq, bind_ok]
  simp only [joinedWithLinkClock, hmed, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  dsimp only [joinedWithLinkClock] at hadvEq
  rw [hadvEq]

/-! ## Section 3: Monotonic-clock `outerChainInv_of_routes_clock_from` -/

/-- Monotonic-clock route/advance trace over `chainRoutesApi base`: replaces
single-clock `outerChainInv_of_routes_from` without requiring `clockAligned` on
future-clock `.request6 (.Install ...)` calls. -/
inductive ClockTrackedRoutesTrace
    {Q A : Type} (base : Api Layers Q A)
    (callOf : IpRoutesCall → Option RfcFormIpReading.IpCall)
    (t₀ : U64) (s₀ : Layers) :
    U64 → Layers → Prop where
  | refl : ClockTrackedRoutesTrace base callOf t₀ s₀ t₀ s₀
  | baseStep {t₁ : U64} {s₁ s₂ : Layers}
      (prev : ClockTrackedRoutesTrace base callOf t₀ s₀ t₁ s₁)
      (aligned : s₁.lower.lower.now = t₁)
      (run : PollReach tcp udp base s₁ s₂) :
      ClockTrackedRoutesTrace base callOf t₀ s₀ s₂.lower.lower.now s₂
  | linkRoute {t₁ : U64} {s₁ : Layers} {link' : StackDriven.LinkState}
      (prev : ClockTrackedRoutesTrace base callOf t₀ s₀ t₁ s₁)
      (lc : LinkRoutesCall)
      (hmono : match lc with
        | .request6 reqNow (.Install _ _ _ _) => t₁.val ≤ reqNow.val
        | _ => True)
      (hrun : applyLinkRoutesCall s₁.lower.lower lc = ok link') :
      ClockTrackedRoutesTrace base callOf t₀ s₀ (nextLinkTarget t₁ lc)
        { s₁ with lower := { s₁.lower with lower := link' } }
  | ipRoute {t₁ : U64} {s₁ : Layers} {ip' : StackDriven.IpState R MB}
      (prev : ClockTrackedRoutesTrace base callOf t₀ s₀ t₁ s₁)
      (ic : IpRoutesCall)
      (hrun : applyIpRoutesCall s₁.lower.upper ic = ok ip') :
      ClockTrackedRoutesTrace base callOf t₀ s₀ t₁
        { s₁ with lower := { s₁.lower with upper := ip' } }
  | linkAdvance {t₁ pollNow : U64} {s₁ : Layers} {link' : StackDriven.LinkState}
      (prev : ClockTrackedRoutesTrace base callOf t₀ s₀ t₁ s₁)
      (hreach : t₁.val ≤ (Machines.callNow pollNow).val)
      (hadv : Link.advance StackEffect.Tx.linkMem s₁.lower.lower pollNow = ok link') :
      ClockTrackedRoutesTrace base callOf t₀ s₀ (Machines.callNow pollNow)
        { s₁ with lower := { s₁.lower with lower := link' } }

/-- Monotonic-clock generalization of `outerChainInv_of_routes_from`: tracks
`OuterChainInvAtLinkClock` across arbitrary monotonic `LinkRoutesCall` (including
future-clock `.request6` installs), `IpRoutesCall`, aligned base `PollReach`
steps, and native `Link.advance` catch-up transitions! -/
theorem outerChainInv_of_routes_clock_from
    {Q A : Type} {base : Api Layers Q A} {bundle : EthBundle}
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    {t₀ t₁ : U64} {pre s : Layers}
    (baseStep : ∀ {before after}, PollReach tcp udp base before after →
      OuterChainInv bundle before → OuterChainInv bundle after)
    (ipStep : IpRoutesStep (applyIpRoutesCall (R := R) (MB := MB)) callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (live : OuterChainInvAtLinkClock bundle t₀ pre)
    (trace : ClockTrackedRoutesTrace (tcp := tcp) (udp := udp) base callOf t₀ pre t₁ s) :
    OuterChainInvAtLinkClock bundle t₁ s := by
  induction trace with
  | refl => exact live
  | baseStep _ aligned run ih =>
    have hOut := baseStep run (ih.to_outerChainInv aligned).1
    exact OuterChainInvAtLinkClock.of_outerChainInv hOut
  | linkRoute _ lc hmono hrun ih =>
    obtain ⟨link', hrun', _, hNext⟩ := outerChainInv_clock_link_routes_step ih lc hmono
    cases Library.ok_inj (hrun.symm.trans hrun')
    exact hNext
  | ipRoute _ ic hrun ih =>
    obtain ⟨ip', hrun', hNext⟩ := outerChainInv_clock_ip_routes_step ipStep internalCall ih ic
    cases Library.ok_inj (hrun.symm.trans hrun')
    exact hNext
  | linkAdvance _ hreach hadv ih =>
    obtain ⟨link', hadv', hnow', hOut, -⟩ := outerChainInv_clock_recover_by_advance ih hreach
    cases Library.ok_inj (hadv.symm.trans hadv')
    have hClk := OuterChainInvAtLinkClock.of_outerChainInv hOut
    simpa [hnow'] using hClk

/-! ## Section 4: Configured prefix / cursor receipt -/

/-- End-to-end configured-prefix receipt linking native `Stack.configure = ok (true, next)`
in `openPollAddressedConfigApi tcp udp deviceMtu allowTcp` directly into
`OuterChainInvAtLinkClock` + clock bounds (`last_now ≤ facade.MAX_INSTANT_MS`) +
immediate fast/slow `pull` and active/quiet `tx.Stack.prepare_lower` recovery hooks
into `OuterChainInv bundle` and `LayerStatesLive bundle` (zero `clockAligned`!). -/
theorem routes_applied_clock_outer_in_addressed_config_by_rows
    {bundle : EthBundle} {deviceMtu : U32} {allowTcp : Bool}
    {s : iface.InterfaceOf R MB} {next : Stack R MB}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {joined : Layers}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hLinkLe : s.stack.link.now.val ≤ s.stack.last_now.val)
    (hLastMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hLinkDue : next.link_due.val = min next.link.due.val next.link.arp_due.val)
    (ipConfigure : ∀ {g₂ h₂}, Rel₂ s.stack.ip g₂ h₂ →
      ∃ es₂, Rel₂ next.ip (g₂ ++ es₂) h₂)
    (outer : OuterChainInv bundle joined) :
    let targetClock : U64 := if s.cx.addressing.n6 = 0#usize then s.stack.link.now else s.stack.last_now
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        { s with stack := next, changed := false } ss control final ∧
      final.upper = joined.upper ∧
      next.link.medium = .Ethernet ∧
      next.link.now = s.stack.link.now ∧
      next.last_now = s.stack.last_now ∧
      next.link.now.val ≤ targetClock.val ∧
      targetClock.val ≤ (Machines.callNow next.last_now).val ∧
      OuterChainInvAtLinkClock bundle targetClock final ∧
      (s.cx.addressing.n6 = 0#usize ∨ s.stack.link.now = s.stack.last_now →
        OuterChainInv bundle final ∧ LayerStatesLive bundle final) ∧
      ((next.link.owed_up_len = 0#usize ∧ next.last_now < next.link.due ∧
          next.last_now < next.link.arp_due ∧
          linkTakes.pull next.link next.last_now = ok (.Nothing, next.link) ∧
          OuterChainInvAtLinkClock bundle targetClock final) ∨
       (¬ (next.link.owed_up_len = 0#usize ∧ next.last_now < next.link.due ∧
            next.last_now < next.link.arp_due) ∧
          linkTakes.pull next.link next.last_now =
            linkTakes.pull (joinedWithLinkClock final targetClock).lower.lower next.last_now ∧
          OuterChainInv bundle (joinedWithLinkClock final targetClock) ∧
          LayerStatesLive bundle (joinedWithLinkClock final targetClock))) ∧
      ((tx.Stack.needs_link_drain next = ok true ∧
          ∃ o self1,
            tx.Stack.prepare_link next = ok (o, self1) ∧
            self1.link.now = next.last_now ∧
            self1.ip = next.ip ∧ self1.last_now = next.last_now ∧
            OuterChainInv bundle { final with lower := { final.lower with lower := self1.link } } ∧
            LayerStatesLive bundle { final with lower := { final.lower with lower := self1.link } }) ∨
       (tx.Stack.needs_link_drain next = ok false ∧
          ∃ link1,
            Link.advance StackEffect.Tx.linkMem next.link next.last_now = ok link1 ∧
            linkLayer.prepare next.link next.last_now = ok (none, link1) ∧
            link1.now = next.last_now ∧
            OuterChainInv bundle { final with lower := { final.lower with lower := link1 } } ∧
            LayerStatesLive bundle { final with lower := { final.lower with lower := link1 } })) := by
  intro targetClock
  obtain ⟨final, hReach, hRelRows, hUpper, -⟩ :=
    routes_applied_reaches_in_addressed_config_by_rows prior related hcfg
  have hLink0 : joined.lower.lower = s.stack.link := by rw [related.2]; rfl
  have hIp0 : joined.lower.upper = s.stack.ip := by rw [related.2]; rfl
  have hFinalEq : final = { joined with lower := { joined.lower with lower := next.link, upper := next.ip } } := by
    have h1 := hRelRows.2
    have h2 := related.2
    have hTurn : next.turn = s.stack.turn := (stack_configure_factor hcfg).2.2.2.1
    have hRowsEq : final.upper.first.rows = joined.upper.first.rows := by rw [hUpper]
    rw [h1, h2]
    simp [joinedView, withTcpRows, hTurn, hRowsEq]
  obtain ⟨hPostClk, hNowEq, hLastEq, hZeroLag, -⟩ :=
    outerChainInv_clock_stack_configure hLink0 hIp0 hcfg
      (Or.inr hLinkLe) ipConfigure outer
  rw [← hFinalEq] at hPostClk hZeroLag
  obtain ⟨hClkLe, hMedEth, -, -, -, -, -⟩ := hPostClk.link_facts
  have hLinkF : final.lower.lower = next.link := by rw [hFinalEq]
  rw [hLinkF] at hClkLe hMedEth
  have hCallLast : Machines.callNow next.last_now = next.last_now :=
    (callNow_eq_of_le_max_instant_ms (hLastEq.symm ▸ hLastMax)).2
  have hReachLast : targetClock.val ≤ (Machines.callNow next.last_now).val := by
    rw [hCallLast, hLastEq]
    by_cases hz : s.cx.addressing.n6 = 0#usize
    · simp [targetClock, hz]; exact hLinkLe
    · simp [targetClock, hz]
  have hPullBr := outerChainInv_clock_pull_bridge hPostClk hReachLast
  rw [hLinkF] at hPullBr
  have hPrepBr := outerChainInv_clock_prepare_lower_entry_recovers hLinkF hPostClk hReachLast hLinkDue
  rw [hCallLast] at hPrepBr
  exact ⟨final, hReach, hRelRows, hUpper, hMedEth, hNowEq, hLastEq, hClkLe, hReachLast,
    hPostClk, hZeroLag, hPullBr, hPrepBr⟩

end MixedClockOuter

#print axioms OuterChainInvAtLinkClock.of_outerChainInv
#print axioms OuterChainInvAtLinkClock.to_outerChainInv
#print axioms OuterChainInvAtLinkClock.at_target_outerChainInv
#print axioms OuterChainInvAtLinkClock.link_facts
#print axioms outerChainInv_clock_link_routes_step
#print axioms outerChainInv_clock_ip_routes_step
#print axioms outerChainInv_clock_stack_configure
#print axioms outerChainInv_clock_recover_by_advance
#print axioms LowerCall.keeps_network_history_at_link_target
#print axioms lower_step_replay_at_link_target_with_outer
#print axioms lower_step_replay_at_link_target
#print axioms outerChainInv_clock_prepare_lower_entry_recovers
#print axioms outerChainInv_clock_pull_bridge
#print axioms outerChainInv_clock_arrive_bridge
#print axioms outerChainInv_of_routes_clock_from
#print axioms routes_applied_clock_outer_in_addressed_config_by_rows

end StackGlue.Poll
