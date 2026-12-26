import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollEntryLinkClockSpec
import StackProofs.Top.Glue.PollClosingTcpCalls
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! # Native poll entry steps for the staged invariant

Carries `StagedOuter` (aligned `OuterChainInv` or clock-lagged
`OuterChainInvAtLinkStage`) through these steps:
1. `stagedOuter_prepare_bootstrap`: bootstrap socket sync + `refresh_ipv4_bootstrap`.
2. `stagedOuter_receive_frames`: 0 frames keeps `StagedOuter`; any received frame
   recovers full `OuterChainInv` on frame 1 via `laws.linkLaws.arrive_bridge`.
3. `stagedOuter_pull_transports`: TCP/UDP report pulls preserve `StagedOuter`
   via upper-only `call` lifts without touching Link.
4. `stagedOuter_drain_link_up`: fast-path `linkTakes.pull` leaves Link untouched
   in `StagedOuter`. Slow-path `linkTakes.pull` recovers `OuterChainInv` via
   `laws.linkLaws.pull_bridge`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (networkTakes transportsTakes)
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrefix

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

/-! ## Section 1: Bootstrap, RX arrival, and transport/link maintenance on `StagedOuter` -/

theorem ifaceArrive_eq_of_linkArrive_eq
    {j : Layers} {link' : StackDriven.LinkState} {now : U64}
    {frame : Slice U8}
    (hArr : linkTakes.arrive j.lower.lower now { bytes := frame } =
      linkTakes.arrive link' now { bytes := frame }) :
    StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB j now { bytes := frame } =
    StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB
      { j with lower := { j.lower with lower := link' } } now { bytes := frame } := by
  unfold StackGlue.ifaceArrive
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive]
  unfold layer.arrive_through
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive]
  unfold layer.arrive_through
  rw [hArr]

theorem tcp_pull_steps_preserves
    {deviceMtu : U32} {now : U64} {Inv : Layers → Prop}
    {joined : Layers} {tOut : fictionet_layer_tcp.Tcp TM B G C O} {reports : List _}
    (steps : TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst now joined.upper.first reports tOut)
    (callStep : ∀ {j : Layers} {t' : fictionet_layer_tcp.Tcp TM B G C O} {rep},
      Inv j →
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu).call
        j.upper.first now (.inr (.inr ())) = ok (.inr (.inr rep), t') →
      Inv { j with upper := { j.upper with first := t' } })
    (inv : Inv joined) :
    Inv { joined with upper := { joined.upper with first := tOut } } := by
  generalize hStart : joined.upper.first = t0 at steps
  induction steps generalizing joined with
  | nil _ =>
    cases hStart
    exact inv
  | @cons _ mid _ rep _ read _ ih =>
    cases hStart
    have hCall : (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu).call
        joined.upper.first now (.inr (.inr ())) = ok (.inr (.inr rep), mid) := by
      dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
      dsimp only [tcpTakesOf] at read
      rw [read, Std.bind_ok]; rfl
    have hMid := callStep inv hCall
    exact ih (joined := { joined with upper := { joined.upper with first := mid } }) hMid rfl

theorem udp_pull_run_preserves
    {now : U64} {Inv : Layers → Prop}
    {joined : Layers} {uOut : fictionet_layer_udp.Udp UM U P Rows Addr}
    (steps : UdpPullRun udp.fictionet_layer_udpmemoryMemoryInst now joined.upper.second uOut)
    (callStep : ∀ {j : Layers} {u' : fictionet_layer_udp.Udp UM U P Rows Addr} {rep},
      Inv j →
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).call
        j.upper.second now (.inr ()) = ok (.inr rep, u') →
      Inv { j with upper := { j.upper with second := u' } })
    (inv : Inv joined) :
    Inv { joined with upper := { joined.upper with second := uOut } } := by
  generalize hStart : joined.upper.second = u0 at steps
  induction steps generalizing joined with
  | nil pulled =>
    cases hStart
    have hCall : (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).call
        joined.upper.second now (.inr ()) = ok (.inr .Nothing, joined.upper.second) := by
      dsimp only [UdpLayerTop.udpApiWithPull]
      dsimp only [udpLayerTakes] at pulled
      rw [pulled, Std.bind_ok]; rfl
    exact callStep inv hCall
  | @single _ u1 rep pulled =>
    cases hStart
    have hCall : (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).call
        joined.upper.second now (.inr ()) = ok (.inr rep, u1) := by
      dsimp only [UdpLayerTop.udpApiWithPull]
      dsimp only [udpLayerTakes] at pulled
      rw [pulled, Std.bind_ok]; rfl
    exact callStep inv hCall
  | @cons _ mid _ rep pulled _ ih =>
    cases hStart
    have hCall : (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).call
        joined.upper.second now (.inr ()) = ok (.inr rep, mid) := by
      dsimp only [UdpLayerTop.udpApiWithPull]
      dsimp only [udpLayerTakes] at pulled
      rw [pulled, Std.bind_ok]; rfl
    have hMid := callStep inv hCall
    exact ih (joined := { joined with upper := { joined.upper with second := mid } }) hMid rfl

private theorem tcp_pull_run_steps_local
    {tick : U64} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (run : TcpPullRun tcp.fictionet_layer_tcpmemoryMemoryInst tick t t') :
    ∃ reports, TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst tick t reports t' := by
  induction run with
  | stop read => exact ⟨[.Nothing], .cons read (.nil _)⟩
  | step _ read _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .cons read rest⟩

private theorem tcp_report_steps_by_rows_local
    (law : RowsLawful TcpRows)
    {tick : U64} {before after : fictionet_layer_tcp.Tcp TM B G C O} {reports : List _}
    (steps : TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst tick before reports after) :
    ∀ {other : C}, RowsAgree TcpRows before.rows other →
      ∃ written, TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst tick { before with rows := other } reports
        { after with rows := written } ∧
        RowsAgree TcpRows after.rows written := by
  induction steps with
  | nil =>
    intro other same
    exact ⟨other, .nil _, same⟩
  | cons read _ ih =>
    intro other same
    obtain ⟨written, pull, agreed⟩ := tcp_pull_rows law same read
    obtain ⟨last, rest, kept⟩ := ih agreed
    exact ⟨last, .cons pull rest, kept⟩

/-- Replacing the initial Link state leaves the native drain return intact
when the first pull has the same result. -/
theorem drain_link_up_of_first_pull_eq {S : Type} {upper : Upper S}
    {stack next : Stack R MB} {before after : S} {shifted : StackDriven.LinkState}
    (pull : StackEffect.linkPull stack.link stack.last_now = StackEffect.linkPull shifted stack.last_now)
    (native : Stack.drain_link_up upper stack before = ok (next, after)) :
    Stack.drain_link_up upper { stack with link := shifted } before = ok (next, after) := by
  unfold Stack.drain_link_up at native ⊢
  obtain ⟨⟨link1, ip1, middle1⟩, hLoop, native⟩ := Library.bind_ok_inv native
  obtain ⟨_, hSync, native⟩ := Library.bind_ok_inv native
  obtain ⟨hNextEq, hAfterEq⟩ := Library.ok_pair_inj native
  have hRun := (StackEffect.drain_link_up_loop_iff upper stack.link stack.ip
    before stack.last_now (link1, ip1, middle1)).1 hLoop
  have hRunT : StackEffect.DrainRun upper stack.last_now
      shifted stack.ip
      before (link1, ip1, middle1) := by
    cases hRun with
    | stop hRead => exact .stop (pull.symm.trans hRead)
    | taken hRead hUnb hRest => exact .taken (pull.symm.trans hRead) hUnb hRest
    | up hRead hDel hFail hHand hUnb hRest =>
      exact .up (pull.symm.trans hRead) hDel hFail hHand hUnb hRest
  have hLoopT := (StackEffect.drain_link_up_loop_iff upper
    shifted stack.ip
    before stack.last_now (link1, ip1, middle1)).2 hRunT
  simp only [hLoopT, Std.bind_ok, uncurry_apply_pair, hSync, hNextEq, hAfterEq]

/-- An idle first pull that leaves Link untouched only updates the due cache. -/
theorem drain_link_up_idle_keeps_layers {S : Type} {upper : Upper S}
    {stack next : Stack R MB} {before after : S}
    (pull : StackEffect.linkPull stack.link stack.last_now = ok (.Nothing, stack.link))
    (native : Stack.drain_link_up upper stack before = ok (next, after)) :
    next.link = stack.link ∧ next.ip = stack.ip ∧ next.turn = stack.turn ∧ after = before := by
  unfold Stack.drain_link_up at native
  obtain ⟨⟨link, ip, middle⟩, loop, native⟩ := Library.bind_ok_inv native
  obtain ⟨_, sync, native⟩ := Library.bind_ok_inv native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj native
  have run := (StackEffect.drain_link_up_loop_iff upper stack.link stack.ip before
    stack.last_now (link, ip, middle)).1 loop
  cases run with
  | stop read =>
    have same := (Library.ok_pair_inj (read.symm.trans pull)).2
    rw [StackEffect.sync_link_due_eq] at sync
    split at sync <;> (cases Library.ok_inj sync; exact ⟨same, rfl, rfl, rfl⟩)
  | taken read _ _ => cases (Library.ok_pair_inj (read.symm.trans pull)).1
  | up read _ _ _ _ _ => cases (Library.ok_pair_inj (read.symm.trans pull)).1

end NativePrefix

end StackGlue.Poll
