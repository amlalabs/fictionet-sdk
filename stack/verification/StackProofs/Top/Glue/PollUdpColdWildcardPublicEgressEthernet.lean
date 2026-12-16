import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetSent
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressEmit
import StackProofs.Top.Glue.PollNativeUnifiedIpHeader4

/-! # A tracked wildcard sent by the public Ethernet step

Native `udp_step` answered `.Sent` on Ethernet, and the row UDP chose is the one
whose first entry is a tracked wildcard. The UDP table, the IP history and the
frame all come from that one run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Native `prepare` then `emit` on the tracked head. A Held and an Unchecked
wildcard give the same table. -/
private theorem prepare_emit_head {UM U P Rows Addr : Type}
    {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg₀ : UdpLayerSim.Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u prepared next : Udp UM U P Rows Addr} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64} {unit : layer.Header (IpSend U32 Unit)}
    {body wire : Slice U8}
    (rel : ColdWildcardManyRel mem cfg₀ facts₀ n u l h (before ++ ⟨occ, 0, phase⟩ :: after) refusal wcLog)
    (ranPrepare : udpPrepare mem u now = ok (some unit, prepared)) (selected : prepared.chosen = occ.slot)
    (size : body.length = unit.len.val) (ranEmit : udpEmit mem prepared now body = ok (next, wire)) :
    let resolvedAddr := coldWildcardResolvedAddr occ.family u.source4 u.source6
    refusal = none ∧ resolvedAddr ≠ coldWildcardZeroAddr occ.family ∧
    (∃ s1, ColdWildcardPrepared mem n u s1 prepared now occ unit) ∧
    ColdWildcardEmitted mem prepared next occ wire ∧
    (∀ t ∈ before ++ after, t.occ.slot = occ.slot → 0 < t.pos) ∧
    ColdWildcardManyRel mem cfg₀ facts₀ n next l h
      ((before ++ after).map fun t => t.settled.behindHead occ.slot) none
      (wcLog ++ [.prepareSelectSource occ resolvedAddr, .emitReachedSource occ resolvedAddr wire.val]) := by
  intro resolvedAddr
  have ahead : ∀ t ∈ before ++ after, t.occ.slot = occ.slot → 0 < t.pos := by
    obtain ⟨_, _, st⟩ := rel
    exact coldWildcard_behind_head st.body.ordered rfl
  have phases : phase.queuedCheck = some .Held ∨ phase = .unchecked := by
    obtain ⟨_, _, st⟩ := rel
    have queued := st.body.queuedPhase _ (List.mem_append_right _ List.mem_cons_self)
    cases phase with
    | unchecked => exact .inr rfl
    | syncedHeld | prepared _ => exact .inl rfl
    | pendingUnsentRefusal _ => exact queued.elim
  have sources {s1 : Udp UM U P Rows Addr} (made : ColdWildcardPrepared mem n u s1 prepared now occ unit) :
      prepared.send_error = none ∧ prepared.source4 = u.source4 ∧ prepared.source6 = u.source6 := by
    have frame := made.select.frame
    unfold UdpPullFrame at frame
    rw [made.state]
    dsimp only
    rw [frame]
    exact ⟨made.noError, rfl, rfl⟩
  rcases phases with held | rfl
  · obtain ⟨none_, nonzero, ⟨s1, made⟩, _, _, mid⟩ :=
      coldWildcardMany_prepare_selected_of_run storage rel held ranPrepare selected
    obtain ⟨_, _, _, _, emitted, _, done⟩ :=
      coldWildcardMany_emit_selected_of_run storage mid (size.trans made.len) made.small ranEmit
    simp only [← List.map_append, List.map_map, List.append_assoc, List.singleton_append] at done
    exact ⟨none_, nonzero, ⟨s1, made⟩, emitted, ahead, done⟩
  · obtain ⟨none_, nonzero, _, ⟨s1, made⟩, _, _, mid⟩ :=
      coldWildcardMany_prepare_unchecked_of_run storage rel ranPrepare selected
    obtain ⟨noError, same4, same6⟩ := sources made
    obtain ⟨_, emitted, _, done⟩ :=
      coldWildcardMany_emit_unchecked_of_run storage mid selected noError (size.trans made.len) made.small ranEmit
    rw [same4, same6] at done
    simp only [← List.map_append, List.map_map, List.append_assoc, List.singleton_append] at done
    exact ⟨none_, nonzero, ⟨s1, made⟩, emitted, ahead, done⟩

private theorem payload_length {UM U P Rows Addr : Type}
    {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {n : Usize} {u s1 prepared : Udp UM U P Rows Addr}
    {now : U64} {occ : ColdWildcardOccurrence} {unit : layer.Header (IpSend U32 Unit)}
    (made : ColdWildcardPrepared mem n u s1 prepared now occ unit) :
    unit.requested.payload.val = unit.len.val := by
  have small := made.small
  have len := made.len
  have asked := congrArg (fun hd : layer.Header (IpSend U32 Unit) => hd.requested.payload.val) made.request
  change _ = (UScalar.cast .U32 unit.len).val at asked
  rw [asked, UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt ?_
  unfold Udp.maxLength at small
  change unit.len.val < 2 ^ 32
  omega

/-- The wildcard's datagram is the payload of the IP packet in the frame. The
wildcard leaves its row, the entries behind it move up one place, and `l` and
`h` stay as they were. IP gains the SEND and the packet. -/
theorem coldWildcardMany_udp_step_ethernet_of_run (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {cfg₀ : UdpLayerSim.Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    {c₀ : fictionet_layer_ip.Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {li : List IpNativeRoutedEv} {hi : List IpEv}
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg₀ facts₀ n set.udp.udp l h
      (before ++ ⟨occ, 0, phase⟩ :: after) refusal wcLog)
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s.stack.ip li hi)
    (fresh : Last6Fresh (liveRoutes6 s.stack.ip) s.stack.ip)
    (admitted : s.stack.ip.host.now.val ≤ callTime s.stack.last_now)
    (step : iface.egress.InterfaceOf.udp_step false driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (selected : ∀ unit prepared, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp
      s.stack.last_now = ok (some unit, prepared) → prepared.chosen = occ.slot) :
    let resolvedAddr := coldWildcardResolvedAddr occ.family set.udp.udp.source4 set.udp.udp.source6
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ (v : EthernetUdpValues D UM U P Rows Addr) (es : List IpNativeRoutedEv),
      EthernetUdpSent driver udp s s' ts dev dev' set set' v ∧
      refusal = none ∧ resolvedAddr ≠ coldWildcardZeroAddr occ.family ∧
      (∃ s1, ColdWildcardPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp s1 v.prepared
        s.stack.last_now occ v.unit) ∧
      ColdWildcardEmitted udp.fictionet_layer_udpmemoryMemoryInst v.prepared set'.udp.udp occ
        v.slices.wire ∧
      v.slices.ipWire.length = v.header.len.val + (8 + occ.payload.length) ∧
      v.slices.ipWire.val.drop v.header.len.val = v.slices.wire.val ∧
      (∀ t ∈ before ++ after, t.occ.slot = occ.slot → 0 < t.pos) ∧
      ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg₀ facts₀ n set'.udp.udp l h
        ((before ++ after).map fun t => t.settled.behindHead occ.slot) none
        (wcLog ++ [.prepareSelectSource occ resolvedAddr,
          .emitReachedSource occ resolvedAddr v.slices.wire.val]) ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s'.stack.ip (li ++ es)
        (hi ++ [.above (.unit v.unit.requested v.slices.wire.val),
          .down (.unit v.header.requested v.slices.ipWire.val)]) ∧
      r.At (r.clock li s.stack.last_now) es ∧
      OnTime r li es (r.clock li s.stack.last_now) (r.clock li s.stack.last_now) := by
  intro resolvedAddr r
  obtain ⟨v, sent⟩ := udp_step_ethernet_sent_of_run driver tcp udp step
  have w := sent.written
  have bodySize : v.slices.body.length = v.unit.len.val := by
    rw [w.bodyLength, sent.payloadRange]; omega
  obtain ⟨none_, nonzero, ⟨s1, made⟩, emitted, ahead, done⟩ := prepare_emit_head storage rel sent.prepare
    (selected _ _ sent.prepare) bodySize w.udp
  have asked := payload_length made
  have packetSize : v.slices.packet.length = v.header.len.val + v.unit.len.val := by
    rw [w.packetLength, sent.payloadRange, sent.headerRange]; omega
  have payloadBehind : v.slices.packet.val.drop v.header.len.val = v.slices.wire.val := by
    have sizes := congrArg List.length w.packet
    have wireSize : v.slices.wire.val.length = v.unit.len.val := w.wireLength.trans bodySize
    change v.slices.packet.val.length = _ at packetSize
    rw [List.length_append] at sizes
    rw [w.packet]
    exact List.drop_left' (by omega)
  obtain ⟨o, header, wrap, _, _⟩ := live.header v.unit.requested fresh
  have answer : o = .Now v.header := Library.ok_inj (header.symm.trans sent.ipHeader)
  obtain ⟨ip, out, es, actual, suffix, reached, timed, ordered⟩ :=
    (wrap v.header answer).1 s.stack.last_now admitted v.slices.packet (by omega) (by omega)
  have request : v.plan.ip_request = v.unit.requested := by rw [sent.plan]
  have ran := w.ip
  rw [request] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (actual.symm.trans ran)
  rw [payloadBehind] at suffix reached
  exact ⟨v, es, sent, none_, nonzero, ⟨s1, made⟩, emitted, by rw [w.ipLength, packetSize, made.len], suffix,
    ahead, done, reached, timed, ordered⟩

/-- The same when it was the only wildcard tracked: the returned table is in the
ordinary retained relation, on the same run and history. -/
theorem coldWildcard_udp_step_ethernet_last_of_run (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {cfg₀ : UdpLayerSim.Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg₀ facts₀ n set.udp.udp l h
      [⟨occ, 0, phase⟩] refusal wcLog)
    (step : iface.egress.InterfaceOf.udp_step false driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (selected : ∀ unit prepared, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp
      s.stack.last_now = ok (some unit, prepared) → prepared.chosen = occ.slot) :
    ∃ v : EthernetUdpValues D UM U P Rows Addr,
      EthernetUdpSent driver udp s s' ts dev dev' set set' v ∧
      ColdWildcardEmitted udp.fictionet_layer_udpmemoryMemoryInst v.prepared set'.udp.udp occ
        v.slices.wire ∧
      RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst cfg₀ facts₀ n set'.udp.udp l h := by
  obtain ⟨v, sent⟩ := udp_step_ethernet_sent_of_run driver tcp udp step
  obtain ⟨_, _, _, emitted, _, done⟩ := prepare_emit_head (before := []) (after := []) storage rel sent.prepare
    (selected _ _ sent.prepare) (by rw [sent.written.bodyLength, sent.payloadRange]; omega) sent.written.udp
  exact ⟨v, sent, emitted, coldWildcardMany_nil_iff.mp done⟩

#print axioms coldWildcardMany_udp_step_ethernet_of_run
#print axioms coldWildcard_udp_step_ethernet_last_of_run

end StackGlue.Poll
