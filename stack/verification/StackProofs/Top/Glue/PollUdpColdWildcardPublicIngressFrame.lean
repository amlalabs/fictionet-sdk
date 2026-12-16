import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressIp

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams fictionet_interface_packets
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem link_frame_ip_admission
    {E : Type} {base before after : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack base mtu E)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    {l : List E} {h : List PollLinkEv} {now : U64} {frame : Slice U8} {packet : ToIp (Slice U8)}
    (state : pack.Rel₁ before l h)
    (native : linkTakes.arrive before now { bytes := frame } = ok (.Up packet, after)) :
    linkSixNoticeMtuOk mtu packet := by
  obtain ⟨answer, returned, arrival, _, continuation⟩ := pack.m₁.arrive now { bytes := frame } state
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (arrival.symm.trans native))
  rcases continuation with ⟨es, stepped, _, _, _, _⟩ | ⟨done, _⟩
  · exact hands returned _ packet ⟨l ++ es, stepped (by simp)⟩ (by simp [Machines.Calls.answer])
  · cases done

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Memory" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "SocketOps" => socketUpper tcp udp

/-- Recover the wildcard and retained UDP history along an actual native
frame. Link's record must come from its current layer state, and the admitted
IP operation constructs the exact UDP evidence from that record. -/
theorem coldWildcard_deliver_configured_frame
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} (layerFacts : LayerFactsOf cfg facts)
    {n : Usize} {occ : ColdWildcardOccurrence} {wcLog : List ColdWildcardEvent}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {marked : Bool}
    {before after : Socks} {start final : Stack R MB} {frame : Slice U8}
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    {linkLog : List E} {linkHistory : List PollLinkEv}
    (link : pack.Rel₁ start.link linkLog linkHistory)
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpEv}
    (ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor start.ip ipLog ipHistory)
    (ipMtu : ipCfg.mtu.val = mtu.val)
    (clock : start.ip.host.now.val ≤ callTime start.last_now)
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (run : Stack.deliver_frame SocketOps start before frame = ok (final, after)) :
    ∃ es hs, ColdWildcardPulledState Memory cfg facts n occ wcLog after.udp.udp
      (l ++ es) (h ++ hs) marked := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨arrived, _⟩, linkRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, deliveries, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  cases arrived with
  | Done =>
    unfold Stack.link_took at deliveries
    obtain ⟨_, _, deliveries⟩ := Library.bind_ok_inv deliveries
    obtain ⟨_, unblocked, deliveries⟩ := Library.bind_ok_inv deliveries
    cases (Library.ok_pair_inj deliveries).2
    exact ⟨[], [], by simpa using state.unblocked storage (socket_unblock_udp_run tcp udp unblocked)⟩
  | Refused why =>
    cases (Library.ok_pair_inj deliveries).2
    exact ⟨[], [], by simpa using state⟩
  | Held =>
    obtain ⟨_, unblocked, deliveries⟩ := Library.bind_ok_inv deliveries
    cases (Library.ok_pair_inj deliveries).2
    exact ⟨[], [], by simpa using state.unblocked storage (socket_unblock_udp_run tcp udp unblocked)⟩
  | Up packet =>
    obtain ⟨⟨refused, _, _⟩, native, deliveries⟩ := Library.bind_ok_inv deliveries
    have packetAllowed := link_frame_ip_admission pack hands link linkRun
    have receipt := ipNativeUnifiedRel_arrive ipMtu start.last_now packet ip clock packetAllowed
    obtain ⟨es, hs, next⟩ := coldWildcard_deliver_ip_packet tcp udp storage entries layerFacts state receipt native
    cases refused with
    | none =>
      cases (Library.ok_pair_inj deliveries).2
      exact ⟨es, hs, next⟩
    | some why =>
      unfold Stack.ip_refused at deliveries
      obtain ⟨_, _, deliveries⟩ := Library.bind_ok_inv deliveries
      obtain ⟨_, unblocked, deliveries⟩ := Library.bind_ok_inv deliveries
      cases (Library.ok_pair_inj deliveries).2
      exact ⟨es, hs, next.unblocked storage (socket_unblock_udp_run tcp udp unblocked)⟩

#print axioms coldWildcard_deliver_configured_frame

end StackGlue.Poll
