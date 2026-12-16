import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicIngress
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome

/-! # Native ingress with a refusal already owed to a wildcard -/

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

/-- The actual transport callbacks can run before the owed report is pulled.
They preserve the occupied slot and the conditional invariant at vacancy. -/
theorem coldWildcardManyOwing_socketUdpIngress
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf cfg facts) :
    SocketUdpIngress tcp udp (fun ss l h => ∃ q tagged,
      ColdWildcardManyOwingState Memory cfg facts n ss.udp.udp l h q tagged tracked refusal) where
  unblock state run := by
    obtain ⟨q, tagged, state⟩ := state
    obtain ⟨_, _, _, error, body⟩ :=
      state.body.unblocked storage.rows (socket_unblock_udp_run tcp udp run)
    exact ⟨q, tagged, state.run, state.kept, by rw [error.1, error.2]; exact state.notUnfit, body,
      fun empty => state.slotSound (error.1.symm.trans empty)⟩
  learn := by
    intro before after l h lesson initial run
    rcases socket_learn_udp_frame tcp udp run with preserved | cleared
    · rwa [preserved]
    · rw [cleared]
      obtain ⟨q, tagged, initial⟩ := initial
      exact ⟨q, tagged, { initial with body := { initial.body with } }⟩
  arrive state evidence run := by
    rcases socket_arrive_udp_run tcp udp entries run with ⟨routed, result, native⟩ | ⟨_, _, _, preserved⟩
    · obtain ⟨q, tagged, state⟩ := state
      obtain ⟨event, udp', _, _, _, _, _, _, _, _, rx, _, _, runs, kept, body, sound⟩ :=
        state.body.arrive storage layerFacts state.run state.kept (evidence routed) native
      have error := rx.sendError
      exact ⟨[.configured (.pull (.base (.ordinary event)))], _, { q with res := { q.res with udp := udp' } },
        tagged, runs, kept, by rw [error.1, error.2]; exact state.notUnfit, body,
        fun empty => sound (state.slotSound (error.1.symm.trans empty))⟩
    · exact ⟨[], [], by simpa [preserved] using state⟩

/-- Follow actual configured Link/IP delivery while the earlier wildcard
report is owed, retaining the exact native state until that report is pulled. -/
theorem coldWildcardManyOwing_deliver_configured_frame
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
    (state : ∃ q tagged,
      ColdWildcardManyOwingState Memory cfg facts n before.udp.udp l h q tagged tracked refusal)
    (run : Stack.deliver_frame SocketOps start before frame = ok (final, after)) :
    ∃ es hs q tagged, ColdWildcardManyOwingState Memory cfg facts n after.udp.udp
      (l ++ es) (h ++ hs) q tagged tracked refusal := by
  exact udp_ingress_deliver_configured_frame tcp udp
    (coldWildcardManyOwing_socketUdpIngress tcp udp storage entries layerFacts)
    pack hands link ip ipMtu clock state run

#print axioms coldWildcardManyOwing_socketUdpIngress
#print axioms coldWildcardManyOwing_deliver_configured_frame

end StackGlue.Poll
