import StackProofs.Top.Glue.PollAdmittedClockNativeReceive

/-! Native maintenance replay for the two transport report queues. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (networkTakes transportsTakes)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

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
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem admitted_staged_outer_tcp_report_call
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {stack : Stack R MB} {joined : Layers}
    {out : fictionet_layer_tcp.Tcp TM B G C O} {report : _}
    (live : AdmittedStagedOuter bundle linkLaws stack joined)
    (called : (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu).call
      joined.upper.first stack.last_now (.inr (.inr ())) = ok (.inr (.inr report), out)) :
    AdmittedStagedOuter bundle linkLaws stack { joined with upper := { joined.upper with first := out } } := by
  have advance : ∀ {h : List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer)},
      (∃ log, Rel₃ joined.upper.first log h) →
      ∃ log, Rel₃ out log (h ++ [.above (.call (.inr (.inr ()))), .up (.answer (.inr (.inr report)))]) := by
    rintro h ⟨_, component⟩
    obtain ⟨_, _, _, native, after, _, _⟩ := bundle.m₃.call stack.last_now (.inr (.inr ())) trivial component
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (called.symm.trans native)
    exact ⟨_, after⟩
  rcases live with ⟨_, chain⟩ | ⟨target, bounded, _, chain⟩
  · exact Or.inl (chainInv_upper_first_call chain advance)
  · exact Or.inr ⟨target, bounded, chainInv_upper_first_call chain advance⟩

private theorem admitted_staged_outer_udp_report_call
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {stack : Stack R MB} {joined : Layers}
    {out : fictionet_layer_udp.Udp UM U P Rows Addr} {report : _}
    (live : AdmittedStagedOuter bundle linkLaws stack joined)
    (called : (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp)).call
      joined.upper.second stack.last_now (.inr ()) = ok (.inr report, out)) :
    AdmittedStagedOuter bundle linkLaws stack { joined with upper := { joined.upper with second := out } } := by
  have advance : ∀ {h : List (UdpPullHistoryItem)},
      (∃ log, Rel₄ joined.upper.second log h) →
      ∃ log, Rel₄ out log (h ++ [.above (.call (.inr ())), .up (.answer (.inr report))]) := by
    rintro h ⟨_, component⟩
    obtain ⟨_, _, _, native, after, _, _⟩ := bundle.m₄.call stack.last_now (.inr ()) trivial component
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (called.symm.trans native)
    exact ⟨_, after⟩
  rcases live with ⟨_, chain⟩ | ⟨target, bounded, _, chain⟩
  · exact Or.inl (chainInv_upper_second_call chain advance)
  · exact Or.inr ⟨target, bounded, chainInv_upper_second_call chain advance⟩

/-- Native transport report pulls preserve the admitted history at the current Link
stage, along with rows, UDP readiness, and the exact report readbacks. -/
theorem admitted_staged_outer_pull_transports
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    {s : iface.InterfaceOf R MB} {before after : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s before control joined)
    (ready : AdmittedNativePollReady udp s before)
    (live : AdmittedStagedOuter bundle linkLaws s.stack joined)
    (run : sockets.upper.SocketSet.pull_transports tcp udp before s.stack.last_now = ok after) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s after control final ∧ AdmittedNativePollReady udp s after ∧
      after.tcp.host.reports_owed = false ∧
      after.tcp.host.too_big = before.tcp.host.too_big ∧
      after.udp.udp.too_big = before.udp.udp.too_big ∧
      (after.udp_quiet = true →
        after.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp after.udp = ok false) ∧
      AdmittedStagedOuter bundle linkLaws s.stack final := by
  obtain ⟨final, reached, rows, history⟩ :=
    native_pull_transports_preserves (Inv := AdmittedStagedOuter bundle linkLaws s.stack) tcpRows prior related
      (fun steps inv => tcp_pull_steps_preserves (deviceMtu := deviceMtu) steps
        (fun current called => admitted_staged_outer_tcp_report_call current called) inv)
      (fun steps inv => udp_pull_run_preserves steps
        (fun current called => admitted_staged_outer_udp_report_call current called) inv)
      live run
  obtain ⟨reports, tcpNotice, udpNotice, quiet⟩ := pull_transports_facts tcp udp run
  have udpReady : PrefixUdp.socketReady udp after := by
    unfold sockets.upper.SocketSet.pull_transports at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨skip, _, run⟩ := Library.bind_ok_inv run
    cases skip with
    | true =>
      cases Library.ok_inj run
      exact ready.socketsReady
    | false =>
      obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ready.socketsReady.pull_all_ready udpRows pulled
  exact ⟨final, reached, rows, { ready with socketsReady := udpReady },
    reports, tcpNotice, udpNotice, quiet, history⟩

#print axioms admitted_staged_outer_pull_transports

end StackGlue.Poll
