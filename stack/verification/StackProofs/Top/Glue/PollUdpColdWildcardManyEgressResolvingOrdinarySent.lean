import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryTable

/-! # Native `udp_step` that sent an ordinary packet while wildcards wait -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The native step sent the ordinary packet first on the row `prepare` chose. -/
theorem coldWildcardResolving_udp_step_ordinary_sent_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {history : ColdWildcardResolvingHistory}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Sent, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set)
    (ordinary : ∀ header ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
      ok (some header, ready) → coldWildcardAt history.base.tracked ready.chosen 0 = false) :
    ∃ unit prepared wire w,
      OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp prepared s.stack.last_now
        history.base.tracked prepared.chosen unit ∧
      history.base.refusal = none ∧
      ColdWildcardResolvingOrdinaryMedia driver udp s s' now dev dev' set set' isIp unit prepared wire ∧
      ColdWildcardResolvingOrdinarySent udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp prepared
        set'.udp.udp history.base.events.ordinary history.base.events.pulls history.base.tracked
        history.lookups unit wire w ∧
      set' = { set with udp := { set.udp with udp := set'.udp.udp } } ∧
      (history.next ⟨[w.event c₀], [.down (.unit unit.requested wire.val)], []⟩
        (history.base.tracked.map fun t => t.settled.behindHead prepared.chosen) none
        history.lookups []).At udp c₀ facts₀ n set' := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨unit, prepared, wire, body, prepare, size, emit, sockets, media⟩ : ∃ unit prepared wire, ∃ body : Slice U8,
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
        ok (some unit, prepared) ∧
      body.length = unit.len.val ∧
      udpEmit udp.fictionet_layer_udpmemoryMemoryInst prepared s.stack.last_now body =
        ok (set'.udp.udp, wire) ∧
      set' = { set with udp := { set.udp with udp := set'.udp.udp } } ∧
      ColdWildcardResolvingOrdinaryMedia driver udp s s' now dev dev' set set' isIp unit prepared wire := by
    cases isIp with
    | true =>
      obtain ⟨v, sent⟩ := udp_step_ip_sent_of_run driver tcp udp step
      exact ⟨_, _, _, _, sent.prepare, sent.bodyLength, sent.emit, sent.sockets, .bareIp sent⟩
    | false =>
      obtain ⟨v, sent⟩ := udp_step_ethernet_sent_of_run driver tcp udp step
      exact ⟨_, _, _, _, sent.prepare, by rw [sent.written.bodyLength, sent.payloadRange]; omega,
        sent.written.udp, sent.sockets, .ethernet sent⟩
  have ordinary := ordinary _ _ prepare
  obtain ⟨clear, sound, idle, head, q, tagged, p, readyP, cleared, clearedR, prepareP, start, next, _, _⟩ :=
    coldWildcardResolving_prepare_ordinary storage initial prepare ordinary
  obtain ⟨p', emitP, cleared'⟩ := udp_emit_idle_cleared rows idle clearedR emit
  have chosen := clearedR.choice.1
  obtain ⟨_, w, send⟩ := coldWildcard_ordinary_sent_of_runs storage ⟨q, tagged, start⟩ sendFacts prepareP
    (by rw [chosen]; exact ordinary) size emitP
  obtain ⟨count, logged, _, _, st⟩ := initial
  have oldHead := st.body.lookupHead
  have keptHeads := ColdWildcardHeadsKept.behind_idle idle history.base.tracked
  have settledHeads := ColdWildcardHeadsKept.settled history.base.tracked history.lookups
  have emitted := send.emitted.put_back rows clearedR cleared' idle
  have finish := send.finish.toOwing.of_ready rows cleared'
    (by rw [chosen]; exact keptHeads.lookupHead oldHead) fun _ => sound
  rw [chosen] at finish
  have behind := send.behind
  rw [chosen] at behind
  -- The prepared table with its lookups, where each wildcard is read.
  have begun := send.start.toOwing.of_ready rows cleared oldHead fun _ => sound
  have moved : ∀ t ∈ history.base.tracked, t.settled.KeptBehindHead udp.fictionet_layer_udpmemoryMemoryInst
      prepared.rows set'.udp.udp.rows prepared.chosen := by
    have ready := next.toOwing.of_ready rows clearedR (settledHeads.lookupHead oldHead) fun _ => sound
    obtain ⟨_, _, _, _, _, _, read, read', view, _, view'⟩ := emitted.row
    exact fun t ht => ready.body.kept_behind_head read read' view view' emitted.other (List.mem_map_of_mem ht)
      (behind t ht)
  exact ⟨unit, prepared, wire, w, head, clear, media,
    { start := begun
      idle := idle
      kept := fun t ht => (send.kept t ht).put_back cleared clearedR
      selected := send.selected.put_back rows clearedR idle
      source := send.source
      destination := send.destination
      emitted := emitted
      down := send.down
      behind := behind
      moved := moved
      finish := finish },
    sockets, (congrArg (·.udp.count) sockets).trans count, keptHeads.logged logged [], _, _, finish⟩

#print axioms coldWildcardResolving_udp_step_ordinary_sent_of_run

end StackGlue.Poll
