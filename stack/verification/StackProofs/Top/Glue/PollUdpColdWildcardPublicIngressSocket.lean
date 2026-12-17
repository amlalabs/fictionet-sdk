import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngress
import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollReceiveUpperEffects

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open StackGlue

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpUnblock" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

section SocketOperations

variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Memory" => udp.fictionet_layer_udpmemoryMemoryInst

/-- The native socket callback either sends the record to UDP or leaves
its entire layer state alone. -/
theorem socket_arrive_udp_run
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {now : U64} {record : Bl} {refusal}
    (run : (socketUpper tcp udp).arrive before now record = ok (refusal, after)) :
    (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok fictionet_layer_udp.PROTOCOL ∧
      ∃ answer, (UdpTakes Memory).arrive before.udp.udp now record = ok (answer, after.udp.udp)) ∨
    (∃ number, fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok number ∧ number ≠ fictionet_layer_udp.PROTOCOL ∧ after.udp.udp = before.udp.udp) := by
  obtain ⟨number, routed⟩ := upward_protocol_total record
  let turn := layer.Turn.First
  have projected : (do
      let (refused, out) ← sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before now record
      ok (refused, StackGlue.socketTransports out)) = ok (refusal, StackGlue.socketTransports after) := by
    change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before now record =
      ok (refusal, after) at run
    simp [run]
  by_cases isUdp : number = fictionet_layer_udp.PROTOCOL
  · subst number
    have projected := (socket_arrive_udp_pair_eq tcp udp entries before turn turn now record routed).symm.trans projected
    rw [← transport_arrive_eq tcp.fictionet_layer_tcpmemoryMemoryInst Memory
        (StackGlue.socketTransports before) turn turn now record] at projected
    unfold upper.Transports.Insts.Fictionet_stackUpper.arrive at projected
    have different : fictionet_layer_udp.PROTOCOL ≠ fictionet_layer_tcp.PROTOCOL := by
      simp only [fictionet_layer_udp.PROTOCOL, fictionet_layer_tcp.PROTOCOL]
      decide
    simp only [routed, different, ↓reduceIte, Std.bind_ok] at projected
    obtain ⟨⟨answer, reached⟩, native, finish⟩ := Library.bind_ok_inv projected
    have kept : reached = after.udp.udp := by
      cases answer <;>
        exact congrArg upper.Transports.udp (Library.ok_pair_inj finish).2
    exact Or.inl ⟨routed, answer, by rwa [← kept]⟩
  · have projected := (socket_arrive_except_udp_eq tcp udp before turn turn now record number routed isUdp).symm.trans projected
    rw [← transport_arrive_eq tcp.fictionet_layer_tcpmemoryMemoryInst Memory
        (StackGlue.socketTransports before) turn turn now record] at projected
    unfold upper.Transports.Insts.Fictionet_stackUpper.arrive at projected
    have kept : after.udp.udp = before.udp.udp := by
      by_cases isTcp : number = fictionet_layer_tcp.PROTOCOL
      · simp only [routed, isTcp, ↓reduceIte, Std.bind_ok] at projected
        obtain ⟨⟨answer, reached⟩, native, finish⟩ := Library.bind_ok_inv projected
        cases answer <;>
          exact (congrArg upper.Transports.udp (Library.ok_pair_inj finish).2).symm
      · simp only [routed, isTcp, isUdp, ↓reduceIte, Std.bind_ok] at projected
        exact (congrArg upper.Transports.udp (Library.ok_pair_inj projected).2).symm
    exact Or.inr ⟨number, routed, isUdp, kept⟩

/-- The native typed set's UDP shortcut preserves the same unblock result. -/
theorem socket_unblock_udp_run {before after : Socks}
    (run : (socketUpper tcp udp).unblocked before = ok after) :
    (UdpUnblock Memory) before.udp.udp = ok after.udp.udp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp before = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked
    sockets.upper.SocketSet.unblocked_cold at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, udpRun, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  unfold sockets.udp.UdpSockets.unblock at udpRun
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  split at udpRun
  · rename_i notIdle
    simp only [notIdle, ↓reduceIte]
    obtain ⟨_, clear, udpRun⟩ := Library.bind_ok_inv udpRun
    cases Library.ok_inj udpRun
    simpa only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked,
      notIdle, ↓reduceIte] using clear
  · rename_i idle
    cases Library.ok_inj udpRun
    simp [idle]

/-- The typed set asks TCP first. If UDP supplies the lesson, the only UDP
write is clearing the stored path report. -/
theorem socket_learn_udp_frame {before after : Socks} {lesson : Option fictionet_interface_datagrams.TooBig}
    (run : (socketUpper tcp udp).too_big_taken before = ok (lesson, after)) :
    after.udp.udp = before.udp.udp ∨ after.udp.udp = { before.udp.udp with too_big := none } := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp before =
    ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
  obtain ⟨⟨tcpLesson, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases tcpLesson with
  | some report =>
    cases (Library.ok_pair_inj run).2
    exact Or.inl rfl
  | none =>
    unfold Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
    simp only [Std.bind_ok, uncurry_apply_pair] at run
    exact Or.inr (congrArg (fun st : Socks => st.udp.udp) (Library.ok_pair_inj run).2).symm

/-- An ICMP path lesson changes no UDP row, queued occurrence or
ordinary observation. -/
theorem ColdWildcardPulledState.follow_socket_learn
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {occ : ColdWildcardOccurrence}
    {wcLog : List ColdWildcardEvent} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {marked : Bool} {before after : Socks} {lesson : Option fictionet_interface_datagrams.TooBig}
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (run : (socketUpper tcp udp).too_big_taken before = ok (lesson, after)) :
    ColdWildcardPulledState Memory cfg facts n occ wcLog after.udp.udp l h marked := by
  rcases socket_learn_udp_frame tcp udp run with preserved | cleared
  · rw [preserved]
    exact state
  · rw [cleared]
    cases state with
    | @queued q tagged pos phase state phaseReady idle =>
      have next : ColdWildcardBody Memory (cfgWithLive cfg q.live) { before.udp.udp with too_big := none }
          q.res (ups (projectUdpHistory h)) n tagged occ pos phase := by
        have body := state.body
        cases phase <;> cases body <;> constructor <;> assumption
      exact .queued ⟨state.run, state.kept, state.notUnfit, next, state.slotSound⟩ phaseReady idle
    | refused state =>
      exact .refused ⟨state.run, state.kept, state.notUnfit, state.body.clear_too_big, state.slotSound⟩

/-- Read the UDP effect of an actual typed socket arrival. A UDP record
supplies the exact native and model arrival, and every other record keeps
the UDP state and observations. -/
theorem ColdWildcardPulledState.follow_socket_arrival
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} (layerFacts : LayerFactsOf cfg facts)
    {n : Usize} {occ : ColdWildcardOccurrence} {wcLog : List ColdWildcardEvent}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {marked : Bool}
    {before after : Socks} {now : U64} {record : Bl} {refusal}
    (state : ColdWildcardPulledState Memory cfg facts n occ wcLog before.udp.udp l h marked)
    (evidence : fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok fictionet_layer_udp.PROTOCOL → Udp.Host.udpArrivalEvidence record)
    (run : (socketUpper tcp udp).arrive before now record = ok (refusal, after)) :
    ∃ events history, ColdWildcardPulledState Memory cfg facts n occ wcLog after.udp.udp
      (l ++ events) (h ++ history) marked ∧
      ((events = [] ∧ history = []) ∨
        ∃ result, (UdpTakes Memory).arrive before.udp.udp now record = ok (result, after.udp.udp) ∧
          history = .below record :: answer result ∧ Hands Udp.Host.udpBack record result) := by
  rcases socket_arrive_udp_run tcp udp entries run with ⟨routed, result, native⟩ | ⟨_, _, _, preserved⟩
  · obtain ⟨events, _, hands, next⟩ := state.arrive storage layerFacts (evidence routed) native
    exact ⟨events, _, next, Or.inr ⟨result, native, rfl, hands⟩⟩
  · exact ⟨[], [], by simpa [preserved] using state, Or.inl ⟨rfl, rfl⟩⟩

end SocketOperations

#print axioms ColdWildcardPulledState.follow_socket_learn
#print axioms ColdWildcardPulledState.follow_socket_arrival
#print axioms socket_arrive_udp_run
#print axioms socket_unblock_udp_run
#print axioms socket_learn_udp_frame

end StackGlue.Poll
