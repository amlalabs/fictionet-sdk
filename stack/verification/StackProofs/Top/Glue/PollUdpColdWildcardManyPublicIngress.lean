import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenance
import StackProofs.Top.Glue.PollUdpColdWildcardManyArrive

/-! # Indexed wildcard history on the actual configured Link and IP receive -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams fictionet_interface_packets
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Memory" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "SocketOps" => socketUpper tcp udp

variable {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
variable {tracked : List ColdWildcardTracked} {wcLog : List ColdWildcardEvent}
variable {refusal : Option (ColdWildcardOccurrence × SendRefusal)}

/-- The actual socket callbacks retain all indexed wildcard occurrences, and
only a real UDP arrival appends to the ordinary model history. -/
theorem coldWildcardMany_socketUdpIngress
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf cfg facts) :
    SocketUdpIngress tcp udp
      (fun ss l h => ColdWildcardManyRel Memory cfg facts n ss.udp.udp l h tracked refusal wcLog) where
  unblock state run := by
    obtain ⟨_, _, _, _, next⟩ := coldWildcardMany_unblocked_of_run storage.rows state
      (socket_unblock_udp_run tcp udp run)
    exact next
  learn := by
    intro before after l h lesson state run
    rcases socket_learn_udp_frame tcp udp run with preserved | cleared
    · rwa [preserved]
    · have native :
          (Udp.Insts.Fictionet_coreLayerLearnsTooBig Memory).learned before.udp.udp =
            ok (before.udp.udp.too_big, after.udp.udp) := by
        rw [cleared]
        rfl
      obtain ⟨_, _, _, next⟩ := coldWildcardMany_learned_of_run storage.rows state native
      exact next
  arrive state evidence run := by
    rcases socket_arrive_udp_run tcp udp entries run with ⟨routed, result, native⟩ | ⟨_, _, _, preserved⟩
    · obtain ⟨event, _, _, _, _, _, _, _, _, next⟩ :=
        coldWildcardMany_arrive_of_run storage layerFacts state (evidence routed) native
      exact ⟨[.configured (.pull (.base (.ordinary event)))], _, next⟩
    · exact ⟨[], [], by simpa [preserved] using state⟩

/-- The actual native frame supplies its own UDP arrival evidence, and all
indexed wildcard occurrences survive its Link/IP and transport callbacks. -/
theorem coldWildcardMany_deliver_configured_frame
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf cfg facts)
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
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
    (state : ColdWildcardManyRel Memory cfg facts n before.udp.udp l h tracked refusal wcLog)
    (run : Stack.deliver_frame SocketOps start before frame = ok (final, after)) :
    ∃ es hs, ColdWildcardManyRel Memory cfg facts n after.udp.udp
      (l ++ es) (h ++ hs) tracked refusal wcLog := by
  exact udp_ingress_deliver_configured_frame tcp udp
    (coldWildcardMany_socketUdpIngress tcp udp storage entries layerFacts) pack hands link ip ipMtu clock state run

#print axioms coldWildcardMany_socketUdpIngress
#print axioms coldWildcardMany_deliver_configured_frame

end StackGlue.Poll
