import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressEmit
import StackProofs.Top.Glue.PollNativeUnifiedIpHeader4
import StackProofs.Top.Glue.PollDeviceGrantLengths
import UdpLayer.Lemmas.Rfc.RangeMut

/-! An indexed wildcard's native wire octets are the payload of the actual
native IP wrap. The UDP and IP histories advance on their own exact calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open UdpLayerRfc UdpLayerSim UdpLayerTop Machines Machines.Calls
open StackEffect.StorageSliceVec
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {R MB : Usize}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem exact_suffix_writeback {input data : Slice U8} {offset : Nat}
    (size : offset + data.length = input.length) :
    (input.setSlice! offset data.val).val = input.val.take offset ++ data.val := by
  rw [Slice.setSlice!_val]
  have length : offset + data.val.length = input.val.length := size
  have take : min data.val.length (input.val.length - offset) = data.val.length := by omega
  simp only [List.setSlice!, take, List.take_length, length, List.drop_length, List.append_nil]

private theorem exact_prefix_open (input : Slice U8) (length : Usize) (size : input.len = length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) input
      { «end» := length } = ok (input, fun frame => input.setSlice! 0 frame.val) := by
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
  have full : length.val = input.val.length := congrArg UScalar.val size.symm
  rw [ite_eq_left (le_of_eq full)]
  congr 1
  apply Prod.ext
  · apply Slice.ext
    simp [List.slice, full]
  · rfl

private theorem wildcard_prepared_payload_length {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {n : Usize} {before picked selected : UdpState} {now : U64} {occ : ColdWildcardOccurrence}
    {udpHeader : layer.Header (IpSend U32 Unit)}
    (prepared : ColdWildcardPrepared mem n before picked selected now occ udpHeader) :
    udpHeader.requested.payload.val = 8 + occ.payload.length := by
  have small := prepared.small
  have len := prepared.len
  have bound : udpHeader.len.val < 2 ^ 32 := by
    unfold Udp.maxLength at small
    omega
  have cast : (UScalar.cast .U32 udpHeader.len).val = udpHeader.len.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt bound
  have rq := congrArg (fun h : layer.Header (IpSend U32 Unit) => h.requested.payload.val) prepared.request
  change udpHeader.requested.payload.val = (UScalar.cast .U32 udpHeader.len).val at rq
  exact rq.trans (cast.trans len)

/-- The exact native UDP emitter wrote into the IP payload range. A native
ready IP header constructs the wrap on that same buffer, preserving all UDP
octets and advancing the actual routed IP relation. -/
theorem coldWildcard_wrap_emitted_of_run
    {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {n : Usize}
    {before picked selected next : UdpState} {occ : ColdWildcardOccurrence}
    {stack : Stack R MB} {udpHeader : layer.Header (IpSend U32 Unit)} {ipHeader : layer.Header (Frame U32)}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpEv}
    {input body wire : Slice U8} {put : Slice U8 → Slice U8}
    (prepared : ColdWildcardPrepared mem n before picked selected stack.last_now occ udpHeader)
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor stack.ip l h)
    (fresh : Last6Fresh (liveRoutes6 stack.ip) stack.ip)
    (ready : fictionet_layer_ip.Host.header_for (ipMem R MB) stack.ip.host udpHeader.requested = ok (.Now ipHeader))
    (admitted : stack.ip.host.now.val ≤ callTime stack.last_now)
    (grant : input.length = ipHeader.requested.bytes.val)
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) input
      { start := ipHeader.len, «end» := input.len } = ok (body, put))
    (udpRun : udpEmit mem selected stack.last_now body = ok (next, wire))
    (emitted : ColdWildcardEmitted mem selected next occ wire) :
    let rq := udpHeader.requested
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ ip frame es,
      (ipLayer R MB).wrap stack.ip stack.last_now rq (put wire) = ok (ip, frame) ∧
      frame.length = input.length ∧ frame.val.drop ipHeader.len.val = wire.val ∧
      tx.Stack.emit_udp_ip mem stack selected ⟨ipHeader.len, input.len, rq⟩ input =
        ok ({ stack with ip, turn := .First }, next, frame) ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip (l ++ es)
        (h ++ [.above (.unit rq wire.val), .down (.unit ipHeader.requested frame.val)]) ∧
      r.At (r.clock l stack.last_now) es ∧ OnTime r l es (r.clock l stack.last_now) (r.clock l stack.last_now) := by
  intro rq r
  obtain ⟨_, _, packetSize⟩ := IpLayerPads.header_shape (ipMem R MB) stack.ip rq ipHeader ready
  have wireSize : wire.length = rq.payload.val :=
    emitted.length.trans (wildcard_prepared_payload_length prepared).symm
  have head : ipHeader.len ≤ input.len := by
    change ipHeader.len.val ≤ input.length
    omega
  have room : input.len ≤ input.length := le_rfl
  obtain ⟨sub, back, subRun, sliced⟩ := range_mut_spec ⟨ipHeader.len, input.len⟩ input head room
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, subRun] at part
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj part)
  let packet := back wire
  have assembled : packet.val = input.val.take ipHeader.len.val ++ wire.val := by
    change (back wire).val = _
    rw [sliced.write]
    apply exact_suffix_writeback
    rw [wireSize, ← packetSize]
    exact grant.symm
  have prefixLen : (input.val.take ipHeader.len.val).length = ipHeader.len.val := by
    rw [List.length_take, Nat.min_eq_left (le_trans head room)]
  have packetLen : packet.length = ipHeader.requested.bytes.val := by
    change packet.val.length = _
    rw [assembled, List.length_append, prefixLen, show wire.val.length = _ from wireSize, packetSize]
  have packetBody : packet.val.drop ipHeader.len.val = wire.val := by
    rw [assembled]
    exact List.drop_left' prefixLen
  obtain ⟨o, header, wrap, _, _⟩ := live.header rq fresh
  have answer : o = .Now ipHeader := Library.ok_inj (header.symm.trans ready)
  have fits : ipHeader.len.val ≤ packet.length := by rw [packetLen, packetSize]; omega
  have payload : packet.length - ipHeader.len.val = rq.payload.val := by
    rw [packetLen, packetSize]
    omega
  obtain ⟨ip, frame, es, actual, suffix, reached, timed, ordered⟩ :=
    (wrap ipHeader answer).1 stack.last_now admitted packet fits payload
  have frameLength : frame.length = packet.length := ip_wrap_length actual
  have frameFits : frame.length = input.length := frameLength.trans (packetLen.trans grant.symm)
  have restored : packet.setSlice! 0 frame.val = frame := by
    apply Slice.ext
    rw [Slice.setSlice!_val]
    have preserved : frame.val.length = packet.val.length := frameLength
    simp [List.setSlice!, preserved]
  have subCall : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) input
      { start := ipHeader.len, «end» := input.len } = ok (sub, back) := by
    rwa [Slice.index_mut_SliceIndexRangeUsizeSliceInst]
  have prefixOpen := exact_prefix_open packet input.len
    (UScalar.eq_of_val_eq (show packet.len.val = input.len.val from packetLen.trans grant.symm))
  have native : tx.Stack.emit_udp_ip mem stack selected ⟨ipHeader.len, input.len, rq⟩ input =
      ok ({ stack with ip, turn := .First }, next, frame) := by
    have nativeWrap := actual
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      (ipMem R MB) stack.ip stack.last_now rq packet = _ at nativeWrap
    unfold ipMem at nativeWrap
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at prefixOpen
    unfold tx.Stack.emit_udp_ip
    simp [head, subCall, udpRun]
    dsimp only [packet] at prefixOpen nativeWrap restored
    rw [prefixOpen, Std.bind_ok, uncurry_apply_pair, nativeWrap, Std.bind_ok, uncurry_apply_pair]
    exact congrArg (fun bytes => ok ({ stack with ip, turn := .First }, next, bytes)) restored
  rw [packetBody] at reached
  exact ⟨ip, frame, es, actual, frameFits, suffix.trans packetBody, native, reached, timed, ordered⟩

/-- Wrap the actual emission of the indexed wildcard chosen by native
prepare. The same UDP call removes just that occurrence. The other tracked
entries and ordinary UDP run follow the exact lane of native emission. -/
theorem coldWildcardMany_wrap_prepared_of_run
    {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {n : Usize}
    {before picked selected next : UdpState} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {older newer : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × SendRefusal)} {wcLog : List ColdWildcardEvent}
    {udpConfig : Cfg} {udpFacts : Udp.Host.Facts}
    {udpLog : List RetainedUdpEvent} {pullHistory : List UdpPullHistoryItem}
    {stack : Stack R MB} {udpHeader : layer.Header (IpSend U32 Unit)} {ipHeader : layer.Header (Frame U32)}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpEv}
    {input body wire : Slice U8} {put : Slice U8 → Slice U8}
    (storage : UdpStorageLaws mem)
    (prepared : ColdWildcardPrepared mem n before picked selected stack.last_now occ udpHeader)
    (udp : ColdWildcardManyRel mem udpConfig udpFacts n selected udpLog pullHistory
      (older ++ ⟨occ, 0, phase⟩ :: newer) refusal wcLog)
    (phaseReady : phase = .prepared (coldWildcardResolvedAddr occ.family before.source4 before.source6) ∨
      phase = .unchecked)
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor stack.ip l h)
    (fresh : Last6Fresh (liveRoutes6 stack.ip) stack.ip)
    (ready : Host.header_for (ipMem R MB) stack.ip.host udpHeader.requested = ok (.Now ipHeader))
    (admitted : stack.ip.host.now.val ≤ callTime stack.last_now)
    (grant : input.length = ipHeader.requested.bytes.val)
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) input
      { start := ipHeader.len, «end» := input.len } = ok (body, put))
    (udpRun : udpEmit mem selected stack.last_now body = ok (next, wire)) :
    let rq := udpHeader.requested
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    refusal = none ∧ ColdWildcardEmitted mem selected next occ wire ∧
    (∀ t ∈ older ++ newer, t.occ.slot = occ.slot → 0 < t.pos) ∧
    ColdWildcardManyRel mem udpConfig udpFacts n next udpLog pullHistory
      ((older ++ newer).map (·.behindHead occ.slot)) none
      (wcLog ++ [.emitReachedSource occ (coldWildcardResolvedAddr occ.family before.source4 before.source6) wire.val]) ∧
    ∃ ip frame es,
      (ipLayer R MB).wrap stack.ip stack.last_now rq (put wire) = ok (ip, frame) ∧
      frame.length = input.length ∧ frame.val.drop ipHeader.len.val = wire.val ∧
      tx.Stack.emit_udp_ip mem stack selected ⟨ipHeader.len, input.len, rq⟩ input =
        ok ({ stack with ip, turn := .First }, next, frame) ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip (l ++ es)
        (h ++ [.above (.unit rq wire.val), .down (.unit ipHeader.requested frame.val)]) ∧
      r.At (r.clock l stack.last_now) es ∧ OnTime r l es (r.clock l stack.last_now) (r.clock l stack.last_now) := by
  let resolved := coldWildcardResolvedAddr occ.family before.source4 before.source6
  have payload := wildcard_prepared_payload_length prepared
  obtain ⟨_, _, length⟩ := IpLayerPads.header_shape (ipMem R MB) stack.ip udpHeader.requested ipHeader ready
  have room := (Counted.len_index_mut_range part).1
  have bodyLen : body.length = 8 + occ.payload.length := by
    change body.length + ipHeader.len.val = input.length at room
    omega
  have kept := prepared.select.frame
  unfold UdpPullFrame at kept
  have chosen : selected.chosen = occ.slot := by rw [prepared.state]
  have noError : selected.send_error = none := by rw [prepared.state, kept]; exact prepared.noError
  have sameSource : coldWildcardResolvedAddr occ.family selected.source4 selected.source6 = resolved := by
    rw [prepared.state, kept]
  obtain ⟨noRefusal, emitted, positions, remaining⟩ : refusal = none ∧ ColdWildcardEmitted mem selected next occ wire ∧
      (∀ t ∈ older ++ newer, t.occ.slot = occ.slot → 0 < t.pos) ∧
      ColdWildcardManyRel mem udpConfig udpFacts n next udpLog pullHistory
        ((older ++ newer).map (·.behindHead occ.slot)) none
        (wcLog ++ [.emitReachedSource occ resolved wire.val]) := by
    rcases phaseReady with rfl | rfl
    · obtain ⟨noRefusal, _, _, _, emitted, positions, remaining⟩ :=
        coldWildcardMany_emit_selected_of_run storage udp bodyLen prepared.small udpRun
      exact ⟨noRefusal, emitted, positions, remaining⟩
    · obtain ⟨noRefusal, emitted, positions, remaining⟩ :=
        coldWildcardMany_emit_unchecked_of_run storage udp chosen noError bodyLen prepared.small udpRun
      rw [sameSource] at remaining
      exact ⟨noRefusal, emitted, positions, remaining⟩
  exact ⟨noRefusal, emitted, positions, remaining,
    coldWildcard_wrap_emitted_of_run prepared live fresh ready admitted grant part udpRun emitted⟩

#print axioms coldWildcard_wrap_emitted_of_run
#print axioms coldWildcardMany_wrap_prepared_of_run

end StackGlue.Poll
