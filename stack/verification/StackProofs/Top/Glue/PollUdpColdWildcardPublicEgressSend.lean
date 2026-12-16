import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressStep
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressEmit
import StackProofs.Top.Glue.PollNativeUnifiedIpHeader4

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV4
open StackEffect.StorageSliceVec
open UdpLayerRfc UdpLayerSim UdpLayerTop Machines Machines.Calls
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem bare_header_ready {s : Stack R MB} {rq : IpSend U32 Unit}
    {header : layer.Header (Frame U32)}
    (ran : tx.Stack.tx_ip_header { s with turn := .Second } rq = ok (.Now header)) :
    Host.header_for (ipMem R MB) s.ip.host rq = ok (.Now header) := by
  unfold tx.Stack.tx_ip_header at ran
  obtain ⟨carried, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨answer, read, ran⟩ := Library.bind_ok_inv ran
  have exactAnswer : { rq with options := () } = rq := by cases rq; congr
  rw [exactAnswer] at read
  cases carried with
  | true =>
    change ok answer = ok (.Now header) at ran
    rwa [Library.ok_inj ran] at read
  | false =>
    cases answer <;> simp [Std.bind_ok] at ran

private theorem bare_packet_udp_bytes
    {driver : device.Device D} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start final : iface.InterfaceOf R MB} {ts : time.Instant}
    {before after : Socks} {dev dev' : D}
    (step : BareUdpStepSent driver udp start final ts before after dev dev')
    (wireLen : step.udpBytes.length = step.offer.len.val) :
    step.packet.length = step.total.val ∧
      step.packet.val.drop step.header.len.val = step.udpBytes.val := by
  have size := Counted.uscalar_add_ok step.size
  have fit := (Counted.len_index_mut_range' step.sliced).2
  change step.total.val ≤ step.buffer.val.length at fit
  have head : step.header.len.val ≤ step.total.val := by omega
  obtain ⟨part, put, sliced, range⟩ :=
    slice_range_mut_ok step.buffer ⟨step.header.len, step.total⟩ head fit
  have eq := Prod.mk.inj (Library.ok_inj (sliced.symm.trans step.sliced))
  obtain ⟨_, putEq⟩ := eq
  have room : step.total.val ≤ (step.putPayload step.udpBytes).length := by
    change step.total.val ≤ (step.putPayload step.udpBytes).val.length
    rw [← putEq, range.back_eq, List.length_setSlice!]
    exact fit
  obtain ⟨packet, _, prefixed, window⟩ :=
    slice_to_mut_ok (step.putPayload step.udpBytes) ⟨step.total⟩ room
  have pktEq := (Prod.mk.inj (Library.ok_inj (prefixed.symm.trans step.prefixed))).1
  refine ⟨pktEq ▸ window.length_eq, ?_⟩
  rw [← pktEq, window.val_eq, ← putEq, range.back_eq]
  simp only [List.slice, List.drop_take, List.drop_zero, Nat.sub_zero]
  rw [drop_setSlice_same]
  · have take : step.total.val - step.header.len.val = step.udpBytes.val.length := by
      change step.udpBytes.val.length = _ at wireLen
      omega
    rw [take, List.take_left]
  · change step.udpBytes.val.length = _ at wireLen
    omega

/-- In a successful native bare-IP step that selects a tracked head, the
actual UDP emitter removes that occurrence and its exact UDP bytes are carried
by the actual routed packet and device write. An oversized buffer remains valid. -/
theorem bare_udp_step_indexed_wildcard_of_run
    {driver : device.Device D} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start final : iface.InterfaceOf R MB} {ts : time.Instant}
    {before after : Socks} {dev dev' : D}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpEv}
    {udpConfig : Cfg} {udpFacts : Udp.Host.Facts} {n : Usize}
    {udpLog : List RetainedUdpEvent} {pullHistory : List UdpPullHistoryItem}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × SendRefusal)} {wcLog : List ColdWildcardEvent}
    (step : BareUdpStepSent driver udp start final ts before after dev dev')
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst udpConfig udpFacts n before.udp.udp
      udpLog pullHistory (older ++ ⟨occ, 0, phase⟩ :: newer) refusal wcLog)
    (phaseReady : phase.queuedCheck = some .Held ∨ phase = .unchecked)
    (selected : step.prepared.chosen = occ.slot)
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor start.stack.ip l h)
    (fresh : Last6Fresh (liveRoutes6 start.stack.ip) start.stack.ip)
    (admitted : start.stack.ip.host.now.val ≤ callTime start.stack.last_now) :
    let mem := udp.fictionet_layer_udpmemoryMemoryInst
    let resolved := coldWildcardResolvedAddr occ.family before.udp.udp.source4 before.udp.udp.source6
    let rq := step.offer.requested
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    refusal = none ∧ ColdWildcardEmitted mem step.prepared after.udp.udp occ step.udpBytes ∧
    (∀ t ∈ (older ++ newer).map (·.settled), t.occ.slot = occ.slot → 0 < t.pos) ∧
    ColdWildcardManyRel mem udpConfig udpFacts n after.udp.udp udpLog pullHistory
      (((older ++ newer).map (·.settled)).map (·.behindHead occ.slot)) none
      (wcLog ++ [.prepareSelectSource occ resolved] ++ [.emitReachedSource occ resolved step.udpBytes.val]) ∧
    step.wire.length = step.total.val ∧ step.wire.val.drop step.header.len.val = step.udpBytes.val ∧
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor final.stack.ip (l ++ es)
      (h ++ [.above (.unit rq step.udpBytes.val), .down (.unit step.header.requested step.wire.val)]) ∧
      r.At (r.clock l start.stack.last_now) es ∧
      OnTime r l es (r.clock l start.stack.last_now) (r.clock l start.stack.last_now) := by
  intro mem resolved rq r
  have prepare : udpPrepare mem before.udp.udp start.stack.last_now = ok (some step.offer, step.prepared) :=
    step.prepare
  have emit : udpEmit mem step.prepared start.stack.last_now step.payload = ok (after.udp.udp, step.udpBytes) :=
    step.emit
  obtain ⟨none_, picked, prepared, emitted, positions, remaining⟩ :
      refusal = none ∧ ∃ picked, ColdWildcardPrepared mem n before.udp.udp picked step.prepared
        start.stack.last_now occ step.offer ∧
        ColdWildcardEmitted mem step.prepared after.udp.udp occ step.udpBytes ∧
        (∀ t ∈ (older ++ newer).map (·.settled), t.occ.slot = occ.slot → 0 < t.pos) ∧
        ColdWildcardManyRel mem udpConfig udpFacts n after.udp.udp udpLog pullHistory
          (((older ++ newer).map (·.settled)).map (·.behindHead occ.slot)) none
          (wcLog ++ [.prepareSelectSource occ resolved] ++ [.emitReachedSource occ resolved step.udpBytes.val]) := by
    have eqLists : older.map (·.settled) ++ newer.map (·.settled) = (older ++ newer).map (·.settled) :=
      List.map_append.symm
    rcases phaseReady with held | rfl
    · obtain ⟨none_, _, ⟨picked, prepared⟩, _, _, next⟩ :=
        coldWildcardMany_prepare_selected_of_run storage rel held prepare selected
      have len := step.payloadLen.trans prepared.len
      obtain ⟨_, _, _, _, emitted, positions, remaining⟩ :=
        coldWildcardMany_emit_selected_of_run storage next len prepared.small emit
      rw [eqLists] at positions remaining
      exact ⟨none_, picked, prepared, emitted, positions, remaining⟩
    · obtain ⟨none_, _, _, ⟨picked, prepared⟩, _, _, next⟩ :=
        coldWildcardMany_prepare_unchecked_of_run storage rel prepare selected
      have len := step.payloadLen.trans prepared.len
      have frame := prepared.select.frame
      unfold UdpPullFrame at frame
      have noError : step.prepared.send_error = none := by
        rw [prepared.state, frame]
        exact prepared.noError
      have sameSource :
          coldWildcardResolvedAddr occ.family step.prepared.source4 step.prepared.source6 = resolved := by
        rw [prepared.state, frame]
      obtain ⟨_, emitted, positions, remaining⟩ :=
        coldWildcardMany_emit_unchecked_of_run storage next selected noError len prepared.small emit
      rw [eqLists] at positions remaining
      rw [sameSource] at remaining
      exact ⟨none_, picked, prepared, emitted, positions, remaining⟩
  have length := emitted.length.trans prepared.len.symm
  obtain ⟨packetLen, packetBody⟩ := bare_packet_udp_bytes step length
  have ready := bare_header_ready step.headerRead
  obtain ⟨_, _, size⟩ := IpLayerPads.header_shape (ipMem R MB) start.stack.ip rq step.header ready
  have small := prepared.small
  unfold Udp.maxLength at small
  have bound : step.offer.len.val < 2 ^ 32 := by have := prepared.len; omega
  have cast : (UScalar.cast .U32 step.offer.len).val = step.offer.len.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt bound
  have payload := congrArg (fun hd : layer.Header (IpSend U32 Unit) => hd.requested.payload.val) prepared.request
  change rq.payload.val = (UScalar.cast .U32 step.offer.len).val at payload
  rw [cast] at payload
  have total := Counted.uscalar_add_ok step.size
  have head : step.header.len.val ≤ step.packet.length := by omega
  have body : step.packet.length - step.header.len.val = rq.payload.val := by omega
  obtain ⟨decision, checked, wrap, _, _⟩ := live.header rq fresh
  have exactAnswer := Library.ok_inj (checked.symm.trans ready)
  obtain ⟨ip, frame, es, native, suffix, reached, at_, onTime⟩ :=
    (wrap step.header exactAnswer).1 start.stack.last_now admitted step.packet head body
  have result := Prod.mk.inj (Library.ok_inj (native.symm.trans step.wrap))
  obtain ⟨ipEq, frameEq⟩ := result
  rw [packetBody, ipEq, frameEq] at reached
  exact ⟨none_, emitted, positions, remaining, (ip_wrap_length step.wrap).trans packetLen,
    frameEq ▸ suffix.trans packetBody, es, reached, at_, onTime⟩

#print axioms bare_udp_step_indexed_wildcard_of_run

end StackGlue.Poll
