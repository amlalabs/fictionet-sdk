import StackProofs.Top.Glue.PollNetTraceWriteProducerTurn
import StackProofs.Top.Glue.PollNetTraceWriteProducerPosition
import StackProofs.Top.Glue.PollNetTraceWriteProducerCalls
import IpLayer.Top.WrapBehind
import StackProofs.Top.Glue.PollPublicPollJoinTurnRan
import StackProofs.Top.Glue.PollNativeOwedLinkPayload
import LinkLayer.Top.Reading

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

/-- The unit this transport offers in this state, and that it writes `octets` for it: IP may complete what stands in the options, so
they are not read from the frame. TCP has none. -/
def TurnAsks (p : PublicProfile) (turn : layer.Turn) (before : p.State)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (octets : List U8) : Prop :=
  match turn with
  | .First => ∃ host, (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare before.sockets.tcp.host
      before.ifaceState.stack.last_now = ok (some unit, host) ∧ unit.requested.options.len = 0#u8
  | .Second => ∃ host, (udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare before.sockets.udp.udp
      before.ifaceState.stack.last_now = ok (some unit, host) ∧ ∀ {lent out : Slice U8} {left}, lent.length = unit.len.val →
        (udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.emit host before.ifaceState.stack.last_now lent =
          ok (left, out) → out.val = octets

/-- A frame on either medium: the link's octets, the packet, and zeros. -/
theorem FrameOf.parts {s s' : stackOn! p.link p.ip} {request : _} {packet frame : List U8} {bare : Bool}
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

/-- One turn that wrote: behind its options the listed unit is the one cut from its frame, and `front` gives the options. -/
private theorem produced_unit {isIp : Bool} {s s' : stackOn! p.link p.ip} {now : fictionet_core.Time}
    {calls : List (IpCallAt p.ip)} {prepared : _ → Prop} {Host : Type} {writer : Slice U8 → Result (Host × Slice U8)}
    {left : Host} {device : List (PublicDeviceCall p.D)}
    (made : TurnProduced isIp s s' now calls prepared writer left .Sent device)
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {head : layer.Header (fictionet_interface_packets.Frame U32)} (unique : ∀ other, prepared other → other = unit)
    (header : (ipTakes p.ip).LayerInst.header s.ip unit.requested = ok (.Now head, s.ip))
    {now' : fictionet_core.Time} {len : Nat} {front body octets : List U8} {padding : Nat}
    (extent : front.length = linkRoom isIp + head.len.val) (size : body.length = unit.len.val)
    (options : ∀ {lent out : Slice U8} {left}, prepared unit → lent.length = unit.len.val → writer lent = ok (left, out) →
      out.val.take unit.requested.options.len.val = octets.take unit.requested.options.len.val)
    (rest : body.drop unit.requested.options.len.val = octets.drop unit.requested.options.len.val)
    (frame : (deviceWrites device).map (fun frame =>
      (frame.1, frame.2.operation.len.val, frame.2.operation.emitted.val)) =
        [(now', len, front ++ body ++ List.replicate padding 0#u8)]) :
    (∃ call, ipCallsWriting calls = [call] ∧ call.op.frames = true ∧ ipCallUnit call = some (unit.requested, octets)) ∧
      tx.Stack.turns_back p.link.mem p.ip.mem s unit.requested.destination = ok false := by
  cases made with
  | unwritten unsent => exact (unsent rfl).elim
  | crossed => cases frame
  | @wrap write unit' head' lent given room written asked header' used length wrote sized one ran unitOf wrapped away =>
    obtain rfl := unique _ asked
    obtain ⟨same, -⟩ := Library.ok_pair_inj (header.symm.trans header')
    cases same
    have givenIs : given.val = room.val.drop head.len.val :=
      (Prod.mk.inj (Option.some.inj (unitOf.symm.trans (ipCallUnit_wrap header)))).2
    refine ⟨⟨_, one, rfl, unitOf.trans (congrArg (fun octets => some (unit'.requested, octets)) ?_)⟩, away⟩
    have writtenLen : written.val.length = head.len.val + body.length := by
      rw [size]; exact (IpLayerTop.wrap_length ran).trans sized
    obtain ⟨link, zeros, linkLen, whole⟩ := wrapped.parts
    have emitted := (Prod.mk.inj (Prod.mk.inj (List.cons.inj frame).1).2).2
    rw [publicWriteOf_operation, whole] at emitted
    have cut := stretch emitted.symm (by rw [extent, linkLen]) writtenLen
    rw [← List.take_append_drop unit'.requested.options.len.val given.val, options asked length wrote, givenIs, List.drop_drop,
      ← IpLayerTop.wrap_keeps_body header ran, ← List.drop_drop, ← cut, rest, List.take_append_drop]

theorem turn_unit_native {turn : layer.Turn} {isIp : Bool} {now : fictionet_core.Time} {before after : p.State}
    {went : iface.Went} (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) {entries : List (PublicDeviceEntry p.D)}
    (recorded : PublicTurnStep (p := p.recording) turn isIp (recordingDevice p.driver) now
      (PublicProfile.withEntries before []) (PublicProfile.withEntries after entries) went)
    {write : DeviceTransmitFrame p.D} {now' : fictionet_core.Time}
    (order : PublicStepOrder p.driver now isIp before.dev went entries [.wrote now' write] after.dev)
    {made : List (IpCallAt p.ip)} (listed : turnStepCalls p turn isIp now before = ok made)
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {head : layer.Header (fictionet_interface_packets.Frame U32)} {octets : List U8} (asks : TurnAsks p turn before unit octets)
    (header : (ipTakes p.ip).LayerInst.header before.ifaceState.stack.ip unit.requested =
      ok (.Now head, before.ifaceState.stack.ip))
    {front body : List U8} {padding : Nat} (extent : front.length = linkRoom isIp + head.len.val)
    (size : body.length = unit.len.val)
    (rest : body.drop unit.requested.options.len.val = octets.drop unit.requested.options.len.val)
    (frame : write.operation.emitted.val = front ++ body ++ List.replicate padding 0#u8) :
    (∃ call, ipCallsWriting made = [call] ∧ call.op.frames = true ∧ ipCallUnit call = some (unit.requested, octets)) ∧
      tx.Stack.turns_back p.link.mem p.ip.mem before.ifaceState.stack unit.requested.destination = ok false := by
  have sent : went = .Sent := by
    have copy := order
    generalize same : ([.wrote now' write] : List (PublicDeviceCall p.D)) = device at copy
    generalize after.dev = next at copy
    cases copy with | sent => rfl | _ => cases same
  subst sent
  have theirs := order.order.1.writes
  have written : entryWrites entries =
      [(now', write.operation.len.val, front ++ body ++ List.replicate padding 0#u8)] := by
    rw [← theirs, ← frame]; rfl
  cases turn with
  | First =>
    obtain ⟨entries', device, order', all, host, wrote⟩ := tcp_step_produced (fun _ => medium) step listed
    have same := Library.ok_inj ((all []).symm.trans recorded)
    have list : entries' = entries := congrArg (fun r => r.2.2.1.2) same
    subst list
    obtain ⟨host', asked, bare⟩ := asks
    exact produced_unit wrote (fun other prepared => by
        cases (Library.ok_pair_inj (prepared.symm.trans asked)).1; rfl) header extent size
      (fun _ _ _ => by simp [bare]) rest (order'.order.1.writes.trans written)
  | Second =>
    obtain ⟨entries', device, order', all, host, wrote⟩ := udp_step_produced (fun _ => medium) step listed
    have same := Library.ok_inj ((all []).symm.trans recorded)
    have list : entries' = entries := congrArg (fun r => r.2.2.1.2) same
    subst list
    obtain ⟨host', asked, alike⟩ := asks
    exact produced_unit wrote (fun other prepared => by
        cases (Library.ok_pair_inj (prepared.symm.trans asked)).1; rfl) header extent size
      (fun again length wrote => by
        obtain rfl := (Library.ok_pair_inj (again.symm.trans asked)).2
        rw [alike length wrote]) rest (order'.order.1.writes.trans written)

/-- A step that sent nothing gave IP no unit. -/
theorem turn_unsent_writes {turn : layer.Turn} {isIp : Bool} {now : fictionet_core.Time} {before after : p.State}
    {went : iface.Went} (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) {made : List (IpCallAt p.ip)}
    (listed : turnStepCalls p turn isIp now before = ok made) (unsent : went ≠ .Sent) : ipCallsWriting made = [] := by
  cases turn with
  | First =>
    obtain ⟨_, _, _, _, _, wrote⟩ := tcp_step_produced (fun _ => medium) step listed
    cases wrote with | unwritten _ none_ => exact none_ | wrap | crossed => exact (unsent rfl).elim
  | Second =>
    obtain ⟨_, _, _, _, _, wrote⟩ := udp_step_produced (fun _ => medium) step listed
    cases wrote with | unwritten _ none_ => exact none_ | wrap | crossed => exact (unsent rfl).elim

#print axioms turn_unit_native
#print axioms turn_unsent_writes

end StackGlue.Poll
