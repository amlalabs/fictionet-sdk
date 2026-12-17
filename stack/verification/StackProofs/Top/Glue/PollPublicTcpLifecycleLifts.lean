import StackProofs.Top.Glue.PollPublicTcpLifecycleStreamRows
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveSequence
import StackProofs.Top.Glue.PollClosingSweepRows

/-! # Live-state lifts for public TCP host calls, report pulls, and settles

Lifts admitted `TcpSettleCall` steps, non-data `Tcp.host_call` operations,
`TcpSockets.pull_reports`, `Tcp.settle`, `stream.Tcp.close_at`,
`stream.Tcp.abort_at`, socket-only metadata updates, and ephemeral-port draws
through `PollLiveStateByRows` over `AdmittedNativeEmptyRoutesStagedLive`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section TcpLifecycleLifts

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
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
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Empty byte slice for non-data `inPlaceCall` requests. -/
def emptyByteSlice : Slice U8 :=
  Slice.from [] (by decide)

private theorem related_first_host_eq
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers}
    (rel : RelatedByRows TcpRows s ss control joined) :
    joined.upper.first = { ss.tcp.host with rows := joined.upper.first.rows } := by
  have h := congrArg (fun j : Layers => j.upper.first) rel.2
  exact h

private theorem tcp_settle_keeps_too_big_local
    {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {settled : Bool}
    (run : Tcp.settle Tcp host at_ = ok (settled, next)) :
    next.too_big = host.too_big := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, -, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    dsimp only at run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
  | some row =>
    dsimp only at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, _⟩, -, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases o1 with
        | none =>
          dsimp only at run
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
        | some _ =>
          dsimp only at run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        split at run
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
        · obtain ⟨s1, hfl, run⟩ := Library.bind_ok_inv run
          have htb1 := tcp_flush_row_reset_too_big hfl
          obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, _⟩, -, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          cases o1 with
          | none =>
            dsimp only at run
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
            exact htb1
          | some _ =>
            dsimp only at run
            obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
            exact htb1

/-- Lift any admitted `TcpSettleCall` on `joined.upper.first` into `PollReach`
over `openPollAddressedConfigApi` and preserve `AdmittedStagedOuter`. -/
theorem tcp_settle_call_reaches_and_staged
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {stack : Stack R MB} {now : U64} {q : TcpSettleCall} {a : TcpSettleAnswer}
    {nextHost : fictionet_layer_tcp.Tcp TM B G C O}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (staged : AdmittedStagedOuter bundle linkLaws stack joined)
    (adm : (tcpHostApiWithSettleOn Tcp deviceMtu).admits joined.upper.first q)
    (called : (tcpHostApiWithSettleOn Tcp deviceMtu).call joined.upper.first now q = ok (a, nextHost)) :
    let final : Layers := { joined with upper := { joined.upper with first := nextHost } }
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
    AdmittedStagedOuter bundle linkLaws stack final := by
  intro final
  have stepOpen : PollReach tcp udp (openPollApi tcp udp deviceMtu) joined final := by
    refine Reach.call (now := now) (q := .inl (.First q)) (x := .inl (.First a)) Reach.start adm ?_
    have hc := called
    dsimp only [tcpHostApiWithSettleOn] at hc
    simp only [openPollApi, pollUdpCallsApi, chainScheduleApi, chainApi, pairApi, final]
    rw [hc, Std.bind_ok, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair,
      Std.bind_ok, Std.uncurry_apply_pair]
  have reached := prior.append (with_addressed_config_api stepOpen allowTcp)
  have advance : ∀ {h : List (PollTcpEv TcpSettleCall TcpSettleAnswer)},
      (∃ log, Rel₃ joined.upper.first log h) →
      ∃ log, Rel₃ nextHost log (h ++ [.above (.call q), .up (.answer a)]) := by
    rintro h ⟨_, comp⟩
    obtain ⟨_, _, _, native, after, _, _⟩ := bundle.m₃.call now q adm comp
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (called.symm.trans native)
    exact ⟨_, after⟩
  refine ⟨reached, ?_⟩
  rcases staged with ⟨_, chain⟩ | ⟨target, bounded, _, chain⟩
  · exact Or.inl (chainInv_upper_first_call chain advance)
  · exact Or.inr ⟨target, bounded, chainInv_upper_first_call chain advance⟩

/-- Any socket-only update leaving `ss.tcp.host` and `ss.udp` unchanged preserves
`PollLiveStateByRows` over `AdmittedNativeEmptyRoutesStagedLive`. -/
theorem tcp_meta_update_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined)
    (hHost : ss'.tcp.host = ss.tcp.host) (hUdp : ss'.udp = ss.udp) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss' control joined := by
  refine ⟨⟨hHost ▸ live.related.1, ?_⟩, live.prior, live.lastNowLeMax, live.clockMicros,
    live.linkDue, ⟨hHost ▸ live.quiet.1, hUdp ▸ live.quiet.2⟩,
    ⟨⟨by unfold PrefixUdp.socketReady; rw [hUdp]; exact live.startLive.1.socketsReady,
      live.startLive.1.lowerReady, live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩,
      live.startLive.2.1, live.startLive.2.2.1, live.startLive.2.2.2⟩⟩
  rw [live.related.2]
  simp only [joinedView, withTcpRows, hHost, hUdp]

/-- Any interface context update leaving `device_ip_mtu` and `addressing` unchanged
(such as `Context.draw_port`) preserves `PollLiveStateByRows`. -/
theorem iface_context_ports_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {cx' : iface.context.Context} {ss : Socks} {control : Control}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined)
    (hMtu : cx'.device_ip_mtu = s.cx.device_ip_mtu)
    (hAddr : cx'.addressing = s.cx.addressing) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial { s with cx := cx' } ss control joined := by
  refine ⟨⟨live.related.1, ?_⟩, live.prior, live.lastNowLeMax, live.clockMicros,
    live.linkDue, live.quiet,
    ⟨⟨live.startLive.1.socketsReady, live.startLive.1.lowerReady,
        live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩,
      hMtu.trans live.startLive.2.1,
      by unfold EmptyContextRoutes; rw [hAddr]; exact live.startLive.2.2.1,
      live.startLive.2.2.2⟩⟩
  exact live.related.2

/-- Lift a single admitted `TcpSettleCall` whose joined writeback agrees with
`ss'.tcp.host` by rows into `PollLiveStateByRows`. -/
theorem tcp_settle_call_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {now : U64} {q : TcpSettleCall} {a : TcpSettleAnswer} {outRows : C}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined)
    (hUdp : ss'.udp = ss.udp)
    (hTooBig : ss'.tcp.host.too_big = ss.tcp.host.too_big)
    (adm : (tcpHostApiWithSettleOn Tcp deviceMtu).admits joined.upper.first q)
    (called : (tcpHostApiWithSettleOn Tcp deviceMtu).call joined.upper.first now q =
      ok (a, { ss'.tcp.host with rows := outRows }))
    (agree : RowsAgree TcpRows ss'.tcp.host.rows outRows) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss' control final := by
  obtain ⟨reached, staged⟩ := tcp_settle_call_reaches_and_staged live.prior live.startLive.2.2.2 adm called
  refine ⟨{ joined with upper := { joined.upper with first := { ss'.tcp.host with rows := outRows } } },
    ⟨⟨agree, ?_⟩, reached, live.lastNowLeMax, live.clockMicros, live.linkDue,
      ⟨hTooBig.trans live.quiet.1, hUdp ▸ live.quiet.2⟩,
      ⟨⟨by unfold PrefixUdp.socketReady; rw [hUdp]; exact live.startLive.1.socketsReady,
        live.startLive.1.lowerReady, live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩,
        live.startLive.2.1, live.startLive.2.2.1, staged⟩⟩⟩
  conv_lhs => rw [live.related.2]
  simp only [joinedView, withTcpRows, hUdp]

/-- Lift any admitted non-data `Tcp.host_call` (`OpenPassive`, `OpenActive`, `Close`,
`Release`, `Abort`, `Status`, `Set`) on `ss.tcp.host` through `PollLiveStateByRows`. -/
theorem tcp_plain_host_call_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {now : U64} {c : fictionet_interface_streams.tcp.TcpHostCall}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (hNotSend : ∀ nm n u, c ≠ .SendWritten nm n u)
    (hNotRecv : ∀ nm n, c ≠ .ReceiveRead nm n)
    (adm : TcpProtoSpec.HostCalls.tcpAdmits deviceMtu (c, emptyByteSlice))
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined)
    (hUdp : ss'.udp = ss.udp)
    (run : Tcp.host_call Tcp ss.tcp.host now c = ok (ans, ss'.tcp.host)) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss' control final := by
  have hHostEq := related_first_host_eq live.related
  obtain ⟨outRows, hcall', hagree, htb⟩ := tcp_host_call_rows law live.related.1 run
  have hInPlace : (tcpHostApiWithSettleOn Tcp deviceMtu).call joined.upper.first now
      (.inl (c, emptyByteSlice)) =
      ok (.inl (ans, []), { ss'.tcp.host with rows := outRows }) := by
    rw [hHostEq]
    dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
    cases c with
    | SendWritten nm n u => exact (hNotSend nm n u rfl).elim
    | ReceiveRead nm n => exact (hNotRecv nm n rfl).elim
    | OpenActive _ _ _ _ _ | OpenPassive _ _ _ | Close _ | Release _ | Abort _ | Status _ | Set _ _ =>
      dsimp only
      rw [hcall', Std.bind_ok, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair]
  exact tcp_settle_call_preserves_live live hUdp htb adm hInPlace hagree

/-- Lift `TcpSockets.pull_reports` through `PollLiveStateByRows`. -/
theorem tcp_pull_reports_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : sockets.tcp.TcpSockets TM TE B G C O}
    {control : Control} {now : U64} {pulled : Bool}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined)
    (run : sockets.tcp.TcpSockets.pull_reports tcp ss.tcp now = ok (pulled, ts')) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s { ss with tcp := ts' } control final := by
  have hHostEq := related_first_host_eq live.related
  obtain ⟨outRows, reports, hsteps, hagree, _⟩ := tcp_pull_reports_rows law live.related.1 run
  have hwalk : ∀ {a b : fictionet_layer_tcp.Tcp TM B G C O} {reps} {j0 : Layers},
      j0.upper.first = a →
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial j0 →
      AdmittedStagedOuter bundle linkLaws s.stack j0 →
      TcpPullSteps Tcp now a reps b →
      b.too_big = a.too_big ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
        { j0 with upper := { j0.upper with first := b } } ∧
      AdmittedStagedOuter bundle linkLaws s.stack
        { j0 with upper := { j0.upper with first := b } } := by
    intro a b reps j0 hj0 hpr hst steps
    induction steps generalizing j0 with
    | nil a0 =>
      subst hj0
      have hjEq : ({ j0 with upper := { j0.upper with first := j0.upper.first } } : Layers) = j0 := by
        cases j0 with | mk lo up tp => cases up; rfl
      rw [hjEq]
      exact ⟨rfl, hpr, hst⟩
    | @cons a0 m0 b0 rep rest hpull _ ih =>
      subst hj0
      have htb0 : m0.too_big = j0.upper.first.too_big := tcp_pull_keeps_too_big Tcp hpull
      have hcall : (tcpHostApiWithSettleOn Tcp deviceMtu).call j0.upper.first now
          (Sum.inr (Sum.inr ())) = ok (Sum.inr (Sum.inr rep), m0) := by
        dsimp only [tcpHostApiWithSettleOn]
        change (Std.bind ((tcpTakesOf Tcp).pull j0.upper.first now) (fun x =>
          ok (Sum.inr (Sum.inr x.1), x.2))) = _
        rw [hpull, Std.bind_ok]
      obtain ⟨hpr1, hst1⟩ := tcp_settle_call_reaches_and_staged hpr hst trivial hcall
      obtain ⟨htb2, hpr2, hst2⟩ :=
        ih (j0 := { j0 with upper := { j0.upper with first := m0 } }) rfl hpr1 hst1
      exact ⟨htb2.trans htb0, hpr2, hst2⟩
  obtain ⟨htb, hpr', hst'⟩ := hwalk hHostEq live.prior live.startLive.2.2.2 hsteps
  refine ⟨{ joined with upper := { joined.upper with first := { ts'.host with rows := outRows } } },
    ⟨⟨hagree, ?_⟩, hpr', live.lastNowLeMax, live.clockMicros, live.linkDue,
      ⟨by simpa using htb.trans live.quiet.1, live.quiet.2⟩,
      ⟨⟨live.startLive.1.socketsReady, live.startLive.1.lowerReady,
          live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩,
        live.startLive.2.1, live.startLive.2.2.1, hst'⟩⟩⟩
  conv_lhs => rw [live.related.2]
  simp only [joinedView, withTcpRows]

/-- Lift `Tcp.settle` on `ss.tcp.host` through `PollLiveStateByRows`. -/
theorem tcp_settle_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {at_ : Usize} {settled : Bool}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined)
    (hUdp : ss'.udp = ss.udp)
    (run : Tcp.settle Tcp ss.tcp.host at_ = ok (settled, ss'.tcp.host)) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss' control final := by
  have hHostEq := related_first_host_eq live.related
  obtain ⟨outRows, hset', hagree, _⟩ := tcp_settle_rows law live.related.1 run
  have htb := tcp_settle_keeps_too_big_local (tcp := tcp) run
  have hcall : (tcpHostApiWithSettleOn Tcp deviceMtu).call joined.upper.first ss.tcp.now
      (Sum.inr (Sum.inl at_)) = ok (Sum.inr (Sum.inl settled), { ss'.tcp.host with rows := outRows }) := by
    rw [hHostEq]
    dsimp only [tcpHostApiWithSettleOn]
    rw [hset', Std.bind_ok, Std.uncurry_apply_pair]
  exact tcp_settle_call_preserves_live live hUdp htb trivial hcall hagree

/-- Lift `stream.Tcp.close_at` on `ss.tcp.host` through `PollLiveStateByRows`. -/
theorem tcp_close_at_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {now : U64} {at_ : Usize}
    {res : Option (core.result.Result Unit fictionet_interface_streams.tcp.TcpError)}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined)
    (hUdp : ss'.udp = ss.udp)
    (run : stream.Tcp.close_at Tcp ss.tcp.host now at_ = ok (res, ss'.tcp.host)) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss' control final := by
  have hHostEq := related_first_host_eq live.related
  obtain ⟨nm, ans, outRows, hcall', hagree, htb⟩ := tcp_close_at_to_host_call_rows law live.related.1 run
  have hcall : (tcpHostApiWithSettleOn Tcp deviceMtu).call joined.upper.first now
      (.inl (.Close nm, emptyByteSlice)) =
      ok (.inl (ans, []), { ss'.tcp.host with rows := outRows }) := by
    rw [hHostEq]
    dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
    rw [hcall', Std.bind_ok, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair]
  exact tcp_settle_call_preserves_live live hUdp htb trivial hcall hagree

/-- Lift `stream.Tcp.abort_at` on `ss.tcp.host` through `PollLiveStateByRows`. -/
theorem tcp_abort_at_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {now : U64} {at_ : Usize} {res : Option Bool}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined)
    (hUdp : ss'.udp = ss.udp)
    (run : stream.Tcp.abort_at Tcp ss.tcp.host now at_ = ok (res, ss'.tcp.host)) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss' control final := by
  have hHostEq := related_first_host_eq live.related
  obtain ⟨nm, ans, outRows, hcall', hagree, htb⟩ := tcp_abort_at_to_host_call_rows law live.related.1 run
  have hcall : (tcpHostApiWithSettleOn Tcp deviceMtu).call joined.upper.first now
      (.inl (.Abort nm, emptyByteSlice)) =
      ok (.inl (ans, []), { ss'.tcp.host with rows := outRows }) := by
    rw [hHostEq]
    dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
    rw [hcall', Std.bind_ok, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair]
  exact tcp_settle_call_preserves_live live hUdp htb trivial hcall hagree

end TcpLifecycleLifts

#print axioms tcp_settle_call_reaches_and_staged
#print axioms tcp_meta_update_preserves_live
#print axioms iface_context_ports_preserves_live
#print axioms tcp_settle_call_preserves_live
#print axioms tcp_plain_host_call_preserves_live
#print axioms tcp_pull_reports_preserves_live
#print axioms tcp_settle_preserves_live
#print axioms tcp_close_at_preserves_live
#print axioms tcp_abort_at_preserves_live

end StackGlue.Poll
