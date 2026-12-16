import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressSocket
import StackProofs.Top.Glue.PollNativeUnifiedIpUdpEvidence

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams fictionet_interface_packets
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Memory" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "SocketOps" => socketUpper tcp udp

variable {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {occ : ColdWildcardOccurrence}
variable {wcLog : List ColdWildcardEvent} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
variable {marked : Bool}

private theorem coldWildcard_error_taken
    {before after : Socks} {ip out : StackDriven.IpState R MB} {now : U64}
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (run : error_taken SocketOps ip before now = ok (out, after)) :
    ColdWildcardPulledState Memory cfg facts n occ wcLog after.udp.udp l h marked := by
  unfold error_taken at run
  obtain ⟨⟨lesson, learned⟩, read, run⟩ := Library.bind_ok_inv run
  have next := state.follow_socket_learn tcp udp read
  cases lesson with
  | none =>
    cases (Library.ok_pair_inj run).2
    exact next
  | some report =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact next

private theorem coldWildcard_deliver_ip_held
    {before after : Socks} {ip out : StackDriven.IpState R MB} {now : U64}
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf cfg facts)
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (evidence : ∀ record, (ipTakes R MB).held ip = ok (some record) → Udp.Host.udpArrivalEvidence record)
    (run : deliver_ip_held SocketOps ip before now = ok (out, after)) :
    ∃ es hs, ColdWildcardPulledState Memory cfg facts n occ wcLog after.udp.udp
      (l ++ es) (h ++ hs) marked := by
  unfold deliver_ip_held at run
  obtain ⟨held, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨delivered, _⟩, handed, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  cases held with
  | none =>
    cases (Library.ok_pair_inj handed).1
    exact ⟨[], [], by simpa using coldWildcard_error_taken tcp udp state learned⟩
  | some record =>
    obtain ⟨⟨_, _⟩, native, handed⟩ := Library.bind_ok_inv handed
    obtain ⟨_, _, handed⟩ := Library.bind_ok_inv handed
    cases (Library.ok_pair_inj handed).1
    obtain ⟨es, hs, next, _⟩ :=
      state.follow_socket_arrival tcp udp storage entries layerFacts (fun _ => evidence record read) native
    exact ⟨es, hs, coldWildcard_error_taken tcp udp next learned⟩

/-- An actual native IP input preserves the queued-or-refused wildcard
through the exact UDP callback, optional path lesson and hold release.
The admitted UDP record comes from the same native IP arrival receipt. -/
theorem coldWildcard_deliver_ip_packet
    {before after : Socks} {ip out : StackDriven.IpState R MB} {now : U64}
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf cfg facts)
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpEv}
    {packet : ToIp (Slice U8)} {refused : Option Taken}
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (receipt : IpNativeUnifiedArrives ipCfg e4 g4 g6 six ctor ip ipLog ipHistory now packet)
    (run : deliver_ip_packet SocketOps ip before now packet = ok (refused, out, after)) :
    ∃ es hs, ColdWildcardPulledState Memory cfg facts n occ wcLog after.udp.udp
      (l ++ es) (h ++ hs) marked := by
  unfold deliver_ip_packet at run
  obtain ⟨⟨arrival, reached⟩, native, run⟩ := Library.bind_ok_inv run
  cases arrival with
  | Done =>
    obtain ⟨_, unblocked, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    have kept := state.unblocked storage (socket_unblock_udp_run tcp udp unblocked)
    exact ⟨[], [], by simpa using kept⟩
  | Refused why =>
    cases Library.ok_inj run
    exact ⟨[], [], by simpa using state⟩
  | Held =>
    obtain ⟨⟨_, _⟩, held, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact coldWildcard_deliver_ip_held tcp udp storage entries layerFacts state
      (fun _ read => receipt.udp_evidence_held native read) held
  | Up record =>
    obtain ⟨err, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, arrive, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨es, hs, next, _⟩ := state.follow_socket_arrival tcp udp storage entries layerFacts
      (fun _ => receipt.udp_evidence_up native) arrive
    cases err with
    | false =>
      cases Library.ok_inj run
      exact ⟨es, hs, next⟩
    | true =>
      obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨es, hs, coldWildcard_error_taken tcp udp next learned⟩

#print axioms coldWildcard_deliver_ip_packet

end StackGlue.Poll
