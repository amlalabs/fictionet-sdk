import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressSocket
import StackProofs.Top.Glue.PollNativeUnifiedIpUdpEvidence

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_udp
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

/-- UDP state and history actions for the calls actually made during IP
delivery. Link and IP establish the exact native input evidence. -/
structure SocketUdpIngress (Rel : Socks → List RetainedUdpEvent → List UdpPullHistoryItem → Prop) : Prop where
  unblock : ∀ {before after : Socks} {l h}, Rel before l h →
    (SocketOps).unblocked before = ok after → Rel after l h
  learn : ∀ {before after : Socks} {l h lesson}, Rel before l h →
    (SocketOps).too_big_taken before = ok (lesson, after) → Rel after l h
  arrive : ∀ {before after : Socks} {l h now record refused}, Rel before l h →
    (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok fictionet_layer_udp.PROTOCOL → Udp.Host.udpArrivalEvidence record) →
    (SocketOps).arrive before now record = ok (refused, after) →
    ∃ events history, Rel after (l ++ events) (h ++ history)

variable {Rel : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr →
  List RetainedUdpEvent → List UdpPullHistoryItem → Prop}
variable {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}

private theorem udp_ingress_error_taken
    {before after : Socks} {ip out : StackDriven.IpState R MB} {now : U64}
    (actions : SocketUdpIngress tcp udp Rel) (state : Rel before l h)
    (run : error_taken SocketOps ip before now = ok (out, after)) :
    Rel after l h := by
  unfold error_taken at run
  obtain ⟨⟨lesson, learned⟩, read, run⟩ := Library.bind_ok_inv run
  have next : Rel learned l h := actions.learn state read
  cases lesson with
  | none =>
    cases (Library.ok_pair_inj run).2
    exact next
  | some report =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact next

private theorem udp_ingress_deliver_ip_held
    {before after : Socks} {ip out : StackDriven.IpState R MB} {now : U64}
    (actions : SocketUdpIngress tcp udp Rel) (state : Rel before l h)
    (evidence : ∀ record, (ipTakes R MB).held ip = ok (some record) → Udp.Host.udpArrivalEvidence record)
    (run : deliver_ip_held SocketOps ip before now = ok (out, after)) :
    ∃ es hs, Rel after (l ++ es) (h ++ hs) := by
  unfold deliver_ip_held at run
  obtain ⟨held, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨delivered, _⟩, handed, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  cases held with
  | none =>
    cases (Library.ok_pair_inj handed).1
    exact ⟨[], [], by simpa using udp_ingress_error_taken tcp udp actions state learned⟩
  | some record =>
    obtain ⟨⟨_, _⟩, native, handed⟩ := Library.bind_ok_inv handed
    obtain ⟨_, _, handed⟩ := Library.bind_ok_inv handed
    cases (Library.ok_pair_inj handed).1
    obtain ⟨es, hs, next⟩ :=
      actions.arrive state (fun _ => evidence record read) native
    exact ⟨es, hs, udp_ingress_error_taken tcp udp actions next learned⟩

/-- Replay the actual socket callbacks for native IP arrival, held delivery
and any path lesson. The same IP receipt supplies UDP input evidence. -/
theorem udp_ingress_deliver_ip_packet
    {before after : Socks} {ip out : StackDriven.IpState R MB} {now : U64}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpEv}
    {packet : ToIp (Slice U8)} {refused : Option Taken}
    (actions : SocketUdpIngress tcp udp Rel) (state : Rel before l h)
    (receipt : IpNativeUnifiedArrives ipCfg e4 g4 g6 six ctor ip ipLog ipHistory now packet)
    (run : deliver_ip_packet SocketOps ip before now packet = ok (refused, out, after)) :
    ∃ es hs, Rel after (l ++ es) (h ++ hs) := by
  unfold deliver_ip_packet at run
  obtain ⟨ended, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨mid, hmid, run⟩ := Library.bind_ok_inv run
  have state1 : Rel mid l h := by
    cases ended with
    | false => cases Library.ok_inj hmid; exact state
    | true => exact actions.unblock state hmid
  obtain ⟨⟨arrival, reached⟩, native, run⟩ := Library.bind_ok_inv run
  cases arrival with
  | Done =>
    obtain ⟨next, unblocked, run⟩ := Library.bind_ok_inv run
    have kept : Rel next l h := actions.unblock state1 unblocked
    cases Library.ok_inj run
    exact ⟨[], [], by simpa using kept⟩
  | Refused why =>
    cases Library.ok_inj run
    exact ⟨[], [], by simpa using state1⟩
  | Held =>
    obtain ⟨⟨_, _⟩, held, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact udp_ingress_deliver_ip_held tcp udp actions state1
      (fun _ read => receipt.udp_evidence_held native read) held
  | Up record =>
    obtain ⟨err, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, arrive, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨es, hs, next⟩ := actions.arrive state1
      (fun _ => receipt.udp_evidence_up native) arrive
    cases err with
    | false =>
      cases Library.ok_inj run
      exact ⟨es, hs, next⟩
    | true =>
      obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨es, hs, udp_ingress_error_taken tcp udp actions next learned⟩

variable {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {occ : ColdWildcardOccurrence}
variable {wcLog : List ColdWildcardEvent} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
variable {marked : Bool}

/-- Instantiate the native ingress callbacks for the original single-wildcard relation. -/
theorem coldWildcard_socketUdpIngress
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf cfg facts) :
    SocketUdpIngress tcp udp
      (fun ss l h => ColdWildcardPulledState Memory cfg facts n occ wcLog ss.udp.udp l h marked) where
  unblock state run := state.unblocked storage (socket_unblock_udp_run tcp udp run)
  learn state run := state.follow_socket_learn tcp udp run
  arrive state evidence run := by
    obtain ⟨events, history, next, _⟩ := state.follow_socket_arrival tcp udp storage entries layerFacts evidence run
    exact ⟨events, history, next⟩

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
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpEv}
    {packet : ToIp (Slice U8)} {refused : Option Taken}
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (receipt : IpNativeUnifiedArrives ipCfg e4 g4 g6 six ctor ip ipLog ipHistory now packet)
    (run : deliver_ip_packet SocketOps ip before now packet = ok (refused, out, after)) :
    ∃ es hs, ColdWildcardPulledState Memory cfg facts n occ wcLog after.udp.udp
      (l ++ es) (h ++ hs) marked := by
  exact udp_ingress_deliver_ip_packet tcp udp (coldWildcard_socketUdpIngress tcp udp storage entries layerFacts)
    state receipt run

end StackGlue.Poll
