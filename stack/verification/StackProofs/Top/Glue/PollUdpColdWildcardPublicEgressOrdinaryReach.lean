import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryUdp
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryIpSent
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetSent
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun

/-! # The indexed UDP history after a public step sent an ordinary datagram

On either medium, at the socket set the step returned. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The history after the send `w` from row `slot`: one more ordinary send, one
more unit handed to IP, no wildcard event. -/
abbrev ColdWildcardEgressHistory.afterOrdinarySent (history : ColdWildcardEgressHistory) (c₀ : Cfg)
    (w : ColdWildcardOrdinaryValues) (slot : Usize)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (wire : Slice U8) :
    ColdWildcardEgressHistory where
  events := history.events.append ⟨[w.event c₀], [.down (.unit unit.requested wire.val)], []⟩
  tracked := history.tracked.map fun t => t.settled.behindHead slot
  refusal := none

/-- Native `prepare` answers a SEND only when no SEND error is owed. -/
private theorem udp_prepare_some_noError {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {u prepared : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : udpPrepare mem u now = ok (some unit, prepared)) : u.send_error = none := by
  cases owed : u.send_error with
  | none => rfl
  | some _ =>
    simp [fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare,
      owed] at run

theorem coldWildcard_udp_step_ordinary_reached (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    (initial : history.At udp c₀ facts₀ n set) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (ordinary : ∀ unit prepared, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp
      s.stack.last_now = ok (some unit, prepared) →
      coldWildcardAt history.tracked prepared.chosen 0 = false) :
    ∃ unit prepared wire w,
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
        ok (some unit, prepared) ∧
      history.refusal = none ∧
      ColdWildcardOrdinarySent udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp prepared
        set'.udp.udp history.events.ordinary history.events.pulls history.tracked
        history.events.wildcards unit wire w ∧
      set' = { set with udp := { set.udp with udp := set'.udp.udp } } ∧
      (history.afterOrdinarySent c₀ w prepared.chosen unit wire).At udp c₀ facts₀ n set' := by
  obtain ⟨count, table⟩ := initial
  obtain ⟨unit, prepared, wire, body, ranPrepare, size, ranEmit, sockets⟩ : ∃ unit prepared wire, ∃ body : Slice U8,
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
        ok (some unit, prepared) ∧
      body.length = unit.len.val ∧
      udpEmit udp.fictionet_layer_udpmemoryMemoryInst prepared s.stack.last_now body =
        ok (set'.udp.udp, wire) ∧
      set' = { set with udp := { set.udp with udp := set'.udp.udp } } := by
    cases isIp with
    | true =>
      obtain ⟨v, sent⟩ := udp_step_ip_sent_of_run driver tcp udp step
      exact ⟨_, _, _, _, sent.prepare, sent.bodyLength, sent.emit, sent.sockets⟩
    | false =>
      obtain ⟨v, sent⟩ := udp_step_ethernet_sent_of_run driver tcp udp step
      exact ⟨_, _, _, _, sent.prepare, by rw [sent.written.bodyLength, sent.payloadRange]; omega,
        sent.written.udp, sent.sockets⟩
  have noError := udp_prepare_some_noError ranPrepare
  have rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp
      history.events.ordinary history.events.pulls history.tracked history.refusal
      history.events.wildcards := by
    rcases table with rel | ⟨q, tagged, owing⟩
    · exact rel
    · exact ⟨q, tagged, owing.toTableState noError _⟩
  obtain ⟨none_, w, send⟩ := coldWildcard_ordinary_sent_of_runs storage rel sendFacts ranPrepare
    (ordinary _ _ ranPrepare) size ranEmit
  have finish : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set'.udp.udp
      (history.events.ordinary ++ [w.event c₀])
      (history.events.pulls ++ [.down (.unit unit.requested wire.val)])
      (history.tracked.map fun t => t.settled.behindHead prepared.chosen) none
      (history.events.wildcards ++ []) := by
    rw [List.append_nil]; exact ⟨_, _, send.finish⟩
  exact ⟨unit, prepared, wire, w, ranPrepare, none_, send, sockets,
    (congrArg (·.udp.count) sockets).trans count, .inl finish⟩

/-- The same as the extension the egress loop reads. -/
theorem coldWildcard_udp_step_ordinary_reaches (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    (initial : history.At udp c₀ facts₀ n set) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (ordinary : ∀ unit prepared, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp
      s.stack.last_now = ok (some unit, prepared) →
      coldWildcardAt history.tracked prepared.chosen 0 = false) :
    history.Reaches udp c₀ facts₀ n set' := by
  obtain ⟨_, _, _, _, _, _, _, _, at_⟩ :=
    coldWildcard_udp_step_ordinary_reached isIp driver tcp udp storage initial sendFacts step ordinary
  exact ⟨_, _, at_, rfl⟩

#print axioms coldWildcard_udp_step_ordinary_reached
#print axioms coldWildcard_udp_step_ordinary_reaches

end StackGlue.Poll
