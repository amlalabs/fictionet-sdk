import StackProofs.Top.Glue.PollNetTraceWriteProducerTurn
import StackProofs.Top.Glue.PollNetTraceWriteProducerPosition
import StackProofs.Top.Glue.PollNetTraceWriteProducerCalls
import StackProofs.Top.Glue.PollPublicPollJoinTurnRan
import StackProofs.Top.Glue.PollNativeOwedLinkPayload
import StackProofs.Top.Glue.PollNativeTransportRouteSuffix
import StackProofs.Top.Glue.PollNetTraceWriteProducerMediumLink

/-! # The unit of the model is the one the native turn wrapped

The law of a transport turn finds the unit in the frame, behind the two headers. The listed call
of `wrap` has the unit as the native code handed it over. Both are read from one run, so they
are one unit. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes udpTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The unit this transport offers in this state. -/
def TurnAsks (p : PublicProfile) (turn : layer.Turn) (before : p.State)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop :=
  match turn with
  | .First => ∃ host, (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare before.sockets.tcp.host
      before.ifaceState.stack.last_now = ok (some unit, host)
  | .Second => ∃ host, (udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare before.sockets.udp.udp
      before.ifaceState.stack.last_now = ok (some unit, host)

/-- A frame on either medium: the link's octets, the packet, and zeros. -/
theorem FrameOf.parts {s s' : Stack p.R p.MB} {request : _} {packet frame : List U8} {bare : Bool}
    (made : FrameOf s s' request packet bare frame) : ∃ front zeros, front.length = linkRoom bare ∧
      frame = front ++ packet ++ List.replicate zeros 0#u8 := by
  cases made with
  | bare => exact ⟨[], 0, by simp [linkRoom], by simp⟩
  | @ethernet mac link _ =>
    refine ⟨mac.val ++ s'.link.address.val ++
      (core.num.U16.to_be_bytes (ethernetKind request.next_hop)).val, _, ?_, rfl⟩
    simp [linkRoom, fictionet_layer_link.HEADER]

/-- The stretch behind the headers is the same whichever way the frame is cut. -/
private theorem stretch {front front' body packet : List U8} {zeros zeros' header : Nat}
    (same : front ++ body ++ List.replicate zeros 0#u8 = front' ++ packet ++ List.replicate zeros' 0#u8)
    (length : front.length = front'.length + header) (whole : packet.length = header + body.length) :
    body = packet.drop header := by
  have cut := congrArg (fun l => (l.drop front.length).take body.length) same
  simp only [List.append_assoc, List.drop_left', List.take_left'] at cut
  rw [cut, length, ← List.drop_drop, List.drop_left', List.drop_append_of_le_length (by omega), List.take_left']
  · rw [List.length_drop]; omega
  · rfl

/-- One turn that wrote: the listed unit is the one cut from its frame. -/
private theorem produced_unit {isIp : Bool} {s s' : Stack p.R p.MB} {now : time.Instant}
    {calls : List (IpCallAt p.R p.MB)} {prepared : _ → Prop} {writer : Slice U8 → Slice U8 → Prop}
    {device : List (PublicDeviceCall p.D)} (made : TurnProduced isIp s s' now calls prepared writer .Sent device)
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {head : layer.Header (fictionet_interface_packets.Frame U32)} (unique : ∀ other, prepared other → other = unit)
    (lengths : ∀ {lent body : Slice U8}, writer lent body → body.length = lent.length)
    (header : (ipTakes p.R p.MB).LayerInst.header s.ip unit.requested = ok (.Now head, s.ip))
    (behind : ∀ {room written : Slice U8} {ip : _}, room.length = head.len.val + unit.len.val →
      (ipTakes p.R p.MB).LayerInst.wrap s.ip s.last_now unit.requested room = ok (ip, written) →
        written.val.drop head.len.val = room.val.drop head.len.val)
    {now' : time.Instant} {len : Nat} {front octets : List U8} {padding : Nat}
    (extent : front.length = linkRoom isIp + head.len.val) (size : octets.length = unit.len.val)
    (frame : (deviceWrites device).map (fun frame =>
      (frame.1, frame.2.operation.len.val, frame.2.operation.emitted.val)) =
        [(now', len, front ++ octets ++ List.replicate padding 0#u8)]) :
    ipCallsUnits calls = [(unit.requested, octets)] := by
  cases made with
  | unwritten unsent => exact (unsent rfl).elim
  | @wrap write unit' head' lent body room written asked header' used length wrote one ran unitOf wrapped =>
    obtain rfl := unique _ asked
    obtain ⟨same, -⟩ := Library.ok_pair_inj (header.symm.trans header')
    cases same
    have bodyLen : body.val.length = unit'.len.val := (lengths wrote).trans length
    have bodyIs : body.val = room.val.drop head.len.val := by
      change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
        (StackEffect.Tx.ipMem p.R p.MB) s.ip unit'.requested = _ at header
      simp only [ipCallUnit, header, Result.match.ok, Option.some.injEq, Prod.mk.injEq] at unitOf
      exact unitOf.2.symm
    rw [← ipCallsUnits_writing, one, ipCallsUnits, List.filterMap_cons, unitOf]
    refine congrArg (fun o => [(unit'.requested, o)]) ?_
    by_cases empty : unit'.len.val = 0
    · rw [List.eq_nil_of_length_eq_zero (bodyLen.trans empty), List.eq_nil_of_length_eq_zero (size.trans empty)]
    · have roomLen : room.length = head.len.val + unit'.len.val := by
        have count := congrArg List.length bodyIs
        rw [List.length_drop, bodyLen] at count
        change room.val.length = _; omega
      have keeps := behind roomLen ran
      have writtenLen : written.val.length = head.len.val + octets.length := by
        rw [size]; exact (ip_wrap_length ran).trans roomLen
      obtain ⟨link, zeros, linkLen, whole⟩ := wrapped.parts
      have emitted := (Prod.mk.inj (Prod.mk.inj (List.cons.inj frame).1).2).2
      rw [publicWriteOf_operation, whole] at emitted
      rw [bodyIs, ← keeps]
      exact (stretch emitted.symm (by rw [extent, linkLen]) writtenLen).symm

theorem turn_unit_native {turn : layer.Turn} {isIp : Bool} {now : time.Instant} {before after : p.State}
    {went : iface.Went} (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) {entries : List (PublicDeviceEntry p.D)}
    (recorded : PublicTurnStep (p := p.recording) turn isIp (recordingDevice p.driver) now
      (PublicProfile.withEntries before []) (PublicProfile.withEntries after entries) went)
    {write : DeviceTransmitFrame p.D} {now' : time.Instant}
    (order : PublicStepOrder p.driver now isIp before.dev went entries [.wrote now' write] after.dev)
    {made : List (IpCallAt p.R p.MB)} (listed : turnStepCalls p turn isIp now before = ok made)
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {head : layer.Header (fictionet_interface_packets.Frame U32)} (asks : TurnAsks p turn before unit)
    (header : (ipTakes p.R p.MB).LayerInst.header before.ifaceState.stack.ip unit.requested =
      ok (.Now head, before.ifaceState.stack.ip))
    (behind : ∀ {room written : Slice U8} {ip : _}, room.length = head.len.val + unit.len.val →
      (ipTakes p.R p.MB).LayerInst.wrap before.ifaceState.stack.ip before.ifaceState.stack.last_now unit.requested
        room = ok (ip, written) → written.val.drop head.len.val = room.val.drop head.len.val)
    {front octets : List U8} {padding : Nat} (extent : front.length = linkRoom isIp + head.len.val)
    (size : octets.length = unit.len.val)
    (frame : write.operation.emitted.val = front ++ octets ++ List.replicate padding 0#u8) :
    ipCallsUnits made = [(unit.requested, octets)] := by
  have sent : went = .Sent := by
    have copy := order
    generalize same : ([.wrote now' write] : List (PublicDeviceCall p.D)) = device at copy
    generalize after.dev = next at copy
    cases copy with | idle => cases same | full => cases same | sent => rfl
  subst sent
  have theirs := order.order.1.writes
  have written : entryWrites entries =
      [(now', write.operation.len.val, front ++ octets ++ List.replicate padding 0#u8)] := by
    rw [← theirs, ← frame]; rfl
  cases turn with
  | First =>
    obtain ⟨entries', device, order', all, host, wrote⟩ := tcp_step_produced medium step listed
    have same := Library.ok_inj ((all []).symm.trans recorded)
    have list : entries' = entries := congrArg (fun r => r.2.2.1.2) same
    subst list
    obtain ⟨host', asked⟩ := asks
    exact produced_unit wrote (fun other prepared => by
        cases (Library.ok_pair_inj (prepared.symm.trans asked)).1; rfl)
      (tcp_emit_length (now := before.ifaceState.stack.last_now) ·) header
      behind extent size (order'.order.1.writes.trans written)
  | Second =>
    obtain ⟨entries', device, order', all, host, wrote⟩ := udp_step_produced medium step listed
    have same := Library.ok_inj ((all []).symm.trans recorded)
    have list : entries' = entries := congrArg (fun r => r.2.2.1.2) same
    subst list
    obtain ⟨host', asked⟩ := asks
    exact produced_unit wrote (fun other prepared => by
        cases (Library.ok_pair_inj (prepared.symm.trans asked)).1; rfl)
      (udp_emit_length (now := before.ifaceState.stack.last_now) ·) header
      behind extent size (order'.order.1.writes.trans written)

/-- A step that sent nothing gave IP no unit. -/
theorem turn_unsent_units {turn : layer.Turn} {isIp : Bool} {now : time.Instant} {before after : p.State}
    {went : iface.Went} (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) {made : List (IpCallAt p.R p.MB)}
    (listed : turnStepCalls p turn isIp now before = ok made) (unsent : went ≠ .Sent) : ipCallsUnits made = [] := by
  have quiet : ipCallsWriting made = [] := by
    cases turn with
    | First =>
      obtain ⟨_, _, _, _, _, wrote⟩ := tcp_step_produced medium step listed
      cases wrote with | unwritten _ none_ => exact none_ | wrap => exact (unsent rfl).elim
    | Second =>
      obtain ⟨_, _, _, _, _, wrote⟩ := udp_step_produced medium step listed
      cases wrote with | unwritten _ none_ => exact none_ | wrap => exact (unsent rfl).elim
  rw [← ipCallsUnits_writing, quiet]; rfl

/-- The header the two lower layers announce together is Link's and IP's, one after the other. -/
theorem network_header_length {lower prepared : Network p.R p.MB}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {outer : layer.Header fictionet_interface_frames.Device}
    (run : (StackDriven.Prepare.networkTakes p.R p.MB).LayerInst.header lower request = ok (.Now outer, prepared)) :
    ∃ head, (ipTakes p.R p.MB).LayerInst.header lower.upper request = ok (.Now head, lower.upper) ∧
      outer.len.val = linkRoom (isIpMediumBool lower.lower.medium) + head.len.val := by
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes p.R p.MB) (StackDriven.Prepare.ipLayer p.R p.MB)
    StackDriven.Prepare.linkTakes StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns p.R p.MB) lower request =
      _ at run
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through at run
  obtain ⟨⟨_, _, _⟩, run, same⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, _⟩ := same
  obtain ⟨⟨answer, _⟩, ip, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain rfl := ip_header_keeps_ip ip
  cases answer with
  | Later | Never => cases (Prod.mk.inj (Library.ok_inj run)).1
  | Now head =>
    obtain ⟨⟨link, _⟩, linked, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases link with
    | Later => cases (Prod.mk.inj (Library.ok_inj run)).1
    | Never _ => obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; cases (Prod.mk.inj (Library.ok_inj run)).1
    | Now first =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨sum, added, run⟩ := Library.bind_ok_inv run
      have whole := UScalar.add_equiv first.len head.len
      rw [added] at whole
      have offset := native_link_header_payload_offset linked
      rw [link_header_keeps_medium linked] at offset
      refine ⟨head, ip, ?_⟩
      have length : outer.len = sum := by
        split at run <;> (obtain ⟨is_, _⟩ := Prod.mk.inj (Library.ok_inj run); rw [← layer.Sending.Now.inj is_])
      rw [length, whole.2.1, offset, linkRoom]
      cases lower.lower.medium <;> simp [isIpMediumBool, fictionet_layer_link.HEADER]

/-- IP's wrap on a reached state keeps the body behind its header. -/
theorem PublicPollAt.wrap_behind {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (fresh : IpLast6FreshAtPollClock state.ifaceState.stack)
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {head : layer.Header (fictionet_interface_packets.Frame U32)}
    (header : (ipTakes p.R p.MB).LayerInst.header state.ifaceState.stack.ip unit.requested =
      ok (.Now head, state.ifaceState.stack.ip)) (payload : unit.len.val = unit.requested.payload.val)
    {room written : Slice U8} {ip : _} (length : room.length = head.len.val + unit.len.val)
    (ran : (ipTakes p.R p.MB).LayerInst.wrap state.ifaceState.stack.ip state.ifaceState.stack.last_now unit.requested
      room = ok (ip, written)) : written.val.drop head.len.val = room.val.drop head.len.val := by
  have ready : fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem p.R p.MB) state.ifaceState.stack.ip.host
      unit.requested = ok (.Now head) := by
    have again := header
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      _ _ _ = _ at again
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at again
    obtain ⟨_, read, again⟩ := Library.bind_ok_inv again
    rw [read, (Library.ok_pair_inj again).1]
  have live : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart state.ifaceState.stack.ip
      m.ipLog m.ipEvents := by
    rcases at_.lower.lower with staged | aligned
    · exact staged.ip
    · exact aligned.ip
  have admitted : state.ifaceState.stack.ip.host.now.val ≤ Machines.callTime state.ifaceState.stack.last_now := by
    rw [(callTime_eq_val_of_le_max_instant at_.lower.maxTime).2.2]; exact at_.lower.ready.ipClock
  have bytes := (IpLayerPads.header_shape (StackEffect.Tx.ipMem p.R p.MB) state.ifaceState.stack.ip _ _ ready).2.2
  obtain ⟨_, _, _, _, _, behind, _⟩ := live.transport_wrap_suffix ready (fun _ _ =>
    ⟨fun live some_ => (fresh.2 live).resolve_left some_, admitted⟩)
    (by omega) ran
  exact behind

#print axioms turn_unit_native
#print axioms turn_unsent_units
#print axioms network_header_length
#print axioms PublicPollAt.wrap_behind

end StackGlue.Poll
