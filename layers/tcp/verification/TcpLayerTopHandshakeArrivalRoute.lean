import TcpLayerTopHandshakeArriveListenSyn
import TcpLayerTopHandshakeArriveDiscarded
import TcpLayerTopHandshakeArriveIcmpEnd
import TcpLayerTopHandshakeListenBackpressure

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpLayerTopHandshakeArrivalRoute

/-- The actual slot found by a decoded transport arrival in the handshake
phase. A closed port is represented by a failed lookup. -/
inductive TransportTarget {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) : Prop where
  | closedPort (find : Tcp.find_for mem host net sp dp = ok none)
  | listen (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .Listen)
  | synSent (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynSent)
  | synReceived (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynReceived)

/-- The native lookup of a decoded and admitted handshake segment can find a
listener or one of the two handshake states. The phase premise rules out the
actual selected slot being a data or closing row. -/
theorem phase_one_transport_target {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (syns : Syns)
    (rel : TcpTopRel mem laws config key host log events)
    (phase : IsPhase1Arrival mem host (.Upward (.Transport proto dg)))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (readSyns : syns_of dg = ok syns)
    (admitSyn : syn_ignored decoded.fields.flags syns net = ok false) :
    TransportTarget mem host net decoded.fields.source_port decoded.fields.destination_port := by
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, countRead, _⟩ := rows.count_ok
  obtain ⟨found, find, selected, _⟩ := find_for_spec laws.rows host count countRead
    net decoded.fields.source_port decoded.fields.destination_port
  cases found with
  | none => exact .closedPort find
  | some slot =>
    obtain ⟨row, atSlot, matching⟩ := selected slot rfl
    let fin := (decoded.fields.flags.val &&& arrive.FIN.val) != 0
    have target : TargetsRow mem host (.Upward (.Transport proto dg)) slot row fin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, syns, rfl, addresses, network, datagram,
        decode, readSyns, admitSyn, find, atSlot, rfl⟩
    have notData : ¬ IsOpenDataState row.state := by
      intro isData
      cases flag : fin <;> rw [flag] at target
      · exact phase.1 ⟨slot, row, target, isData⟩
      · exact phase.2 ⟨slot, row, true, target, Or.inr ⟨isData, rfl⟩⟩
    have notClosing : ¬ IsClosingState row.state := fun isClosing =>
      phase.2 ⟨slot, row, fin, target, Or.inl isClosing⟩
    cases state : row.state with
    | Closed =>
      rcases matching with connection | ⟨listener, _⟩
      · exact False.elim (by simpa [state, HasFourTuple] using connection.1)
      · exact False.elim (by simpa [state] using listener.1)
    | Listen => exact .listen slot row find atSlot state
    | SynSent => exact .synSent slot row find atSlot state
    | SynReceived => exact .synReceived slot row find atSlot state
    | Established | FinWait1 | FinWait2 | CloseWait =>
      exact False.elim (notData (by simp [state, IsOpenDataState]))
    | Closing | LastAck | TimeWait =>
      exact False.elim (notClosing (by simp [state, IsClosingState]))

#print axioms phase_one_transport_target

/-- Dispatch a decoded handshake arrival through the native selection.
The two connected handshake states are passed to their respective
continuations at the exact translated lookup. -/
theorem arrive_phase_one_transport_decoded {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (rel : TcpTopRel mem laws config key host log events)
    (phase : IsPhase1Arrival mem host (.Upward (.Transport proto dg)))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (recover : ∀ {s l h}, TcpTopRel mem laws config key s l h →
      (tcpHostForm config.receive_bytes key).Recoverable l ((tcpHostForm config.receive_bytes key).latest l))
    (prepare : 0 < host.owed_len.val → OwesPrepare (tcpTakes mem) host now)
    (synSent : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynSent →
      ArriveObl mem laws config key host log events now (.Upward (.Transport proto dg)))
    (synReceived : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynReceived →
      ArriveObl mem laws config key host log events now (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, sy, ce, input, addrRead, netRead, dataRead,
    synsRead, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, finish⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (TcpLayerArrive.ok_inj (netRead.symm.trans network))
  have bytesEq := TcpLayerArrive.ok_inj (dataRead.symm.trans datagram)
  subst actualNet actualBytes
  have finishUnicast (r : Arrived) (next : Tcp M Bf Rn Rw Ow) :=
    finish host next now r (broadcast.trans unicast)
  obtain ⟨seg, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes key).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨actualSy, actualSyns, synCheck⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg flags
  have synEq := TcpLayerArrive.ok_inj (actualSyns.symm.trans synsRead)
  subst actualSy
  obtain ⟨ignore, ignored⟩ : ∃ ignore : Bool,
      syn_ignored decoded.fields.flags sy net = ok ignore := ⟨_, synCheck⟩
  cases ignore
  · have target := phase_one_transport_target proto dg src dst net bytes decoded sy rel phase
      addresses network datagram decode synsRead ignored
    have cap := rel.clock_inv.owed_len_le
    cases target with
    | closedPort find =>
      by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
      · obtain ⟨next, events, arrived, _, related, atTime, onTime⟩ :=
          arrive_transport_closed now proto dg src dst net bytes sy ce input decoded seg rel recover
            hostTime network decode synsRead ignored find room receivedWire header inputBytes inputLocal
            (broadcast.trans unicast) broadcast sourceValid pairNet below finishUnicast
        exact ⟨.Done, next, arrived, trivial, .inl ⟨events, related, atTime, onTime,
          (fun held => by cases held), (fun _ up => by cases up)⟩⟩
      · have full : host.owed_len.val = ((owedLaw laws).view host.owed).length := by omega
        exact arrive_transport_untaken now proto dg src dst net bytes sy ce input decoded seg rel prepare
          network decode ignored full find receivedWire header inputBytes below finishUnicast
    | listen slot row find selected state =>
      let f := Flags.ofNat decoded.fields.flags.val
      by_cases pure : f.rst = false ∧ f.ack = false ∧ f.syn = true
      · exact TcpLayerTopHandshakeArriveListenSyn.arrive_transport_listen_syn_decoded now proto dg
          rel addresses network datagram synsRead decode ignored find selected state unicast pure.1 pure.2.1 pure.2.2
      · have nonSyn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
            seg.header.flags.syn = false := by
          rw [flags]
          change f.rst = true ∨ f.ack = true ∨ f.syn = false
          by_cases rst : f.rst = true
          · exact Or.inl rst
          · by_cases ack : f.ack = true
            · exact Or.inr (Or.inl ack)
            · exact Or.inr (Or.inr (Bool.eq_false_iff.mpr fun syn =>
                pure ⟨Bool.eq_false_iff.mpr rst, Bool.eq_false_iff.mpr ack, syn⟩))
        by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
        · exact arrive_transport_listen_non_syn now proto dg src dst net bytes sy ce input decoded seg
            slot row rel recover hostTime network decode synsRead ignored find selected state nonSyn
            (fun _ => room) receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
            below finishUnicast
        · by_cases reset : f.rst = false ∧ f.ack = true
          · have full : host.owed_len.val = ((owedLaw laws).view host.owed).length := by omega
            exact TcpLayerTopHandshakeListenBackpressure.arrive_listen_reset_full now proto dg
              src dst net bytes sy ce input decoded slot row rel prepare network decode ignored find
              selected state full reset.1 reset.2 inputBytes below finishUnicast
          · refine arrive_transport_listen_non_syn now proto dg src dst net bytes sy ce input decoded seg
              slot row rel recover hostTime network decode synsRead ignored find selected state nonSyn
              ?_ receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
              below finishUnicast
            rw [flags]
            exact fun flagsReset => False.elim (reset flagsReset)
    | synSent slot row find selected state => exact synSent sy slot row synsRead ignored find selected state
    | synReceived slot row find selected state => exact synReceived sy slot row synsRead ignored find selected state
  · exact arrive_transport_ignored now proto dg src dst net bytes sy ce input decoded seg rel
      hostTime decode synsRead ignored receivedWire header inputBytes inputLocal broadcast sourceValid
      pairNet below finishUnicast

#print axioms arrive_phase_one_transport_decoded

/-- Classify decoded group traffic before dispatching to rows. Invalid
segments retain the decoder's exact reason for either destination. -/
theorem arrive_transport_of_decoded {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (rel : TcpTopRel mem laws config key host log events)
    (decoded : ∀ (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (d : fictionet_proto_tcp.segment.Decoded),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      ArriveObl mem laws config key host log events now (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨src, dst, net, bytes, sy, ce, input, addresses, network, datagram,
    _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, finish⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨read, decode, decodedWire⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
  obtain ⟨eff, clock, effVal, _, _⟩ := step_clock_spec mem host now
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes key).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  cases read with
  | Ok d =>
    cases group : input.facts.broadcastDestination with
    | false => exact decoded src dst net bytes d addresses network datagram decode (broadcast.symm.trans group)
    | true =>
      obtain ⟨seg, received, _, _⟩ := decodedWire
      have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
        cases net <;> exact received
      exact arrive_transport_group now eff proto dg src dst net bytes input seg rel effVal
        hostTime (clockOnly host now eff group clock) group inputBytes inputLocal pairNet below wire
  | Err e =>
    have reason : TcpSegmentRfc.errOf e = decodeErrorOf e := by cases e <;> rfl
    have wire : Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf e)) := by
      rw [← reason]
      have checked := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Err e) decode
      cases net <;> exact checked
    cases group : input.facts.broadcastDestination with
    | false =>
      exact TcpLayerTopHandshakeArriveDiscarded.arrive_transport_discarded now proto dg src dst
        net bytes sy ce input e rel hostTime decode inputBytes inputLocal pairNet below wire
        (fun r s' => finish host s' now r group)
    | true =>
      exact arrive_transport_discarded_same now eff proto dg src dst net bytes input e rel effVal
        hostTime (clockOnly host now eff group clock) inputBytes inputLocal pairNet below wire

#print axioms arrive_transport_of_decoded

/-- A connected handshake arrival receives the original datagram and each
translated equation selecting its slot before any timer work. -/
def ConnectedHandshakeArrival {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize)
    (host : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) (events : List LayerEv)
    (now : U64) (state : conn.State) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem host slot row → row.state = state →
    ArriveObl mem laws config key host log events now (.Upward (.Transport proto dg))

/-- Dispatch the Phase 1 arrival obligation across all public input
constructors, with a continuation for each connected handshake state. -/
theorem arrive_phase_one {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (input : Bl)
    (rel : TcpTopRel mem laws config key host log events)
    (phase : IsPhase1Arrival mem host input)
    (recover : ∀ {s l h}, TcpTopRel mem laws config key s l h →
      (tcpHostForm config.receive_bytes key).Recoverable l ((tcpHostForm config.receive_bytes key).latest l))
    (prepare : 0 < host.owed_len.val → OwesPrepare (tcpTakes mem) host now)
    (synSent : ConnectedHandshakeArrival mem laws config key host log events now .SynSent)
    (synReceived : ConnectedHandshakeArrival mem laws config key host log events now .SynReceived) :
    ArriveObl mem laws config key host log events now input := by
  cases input with
  | ProbeDue protocol notice => exact arrive_probe_due now protocol notice rel
  | Upward up =>
    cases up with
    | Error protocol error =>
      exact TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_impl now protocol error rel
    | Transport protocol datagram =>
      refine arrive_transport_of_decoded now protocol datagram rel ?_
      intro src dst net bytes decoded addresses network data decode unicast
      exact arrive_phase_one_transport_decoded now protocol datagram src dst net bytes decoded
        rel phase addresses network data decode unicast recover prepare
        (synSent protocol datagram src dst net bytes decoded · · · addresses network data decode unicast)
        (synReceived protocol datagram src dst net bytes decoded · · · addresses network data decode unicast)

#print axioms arrive_phase_one

end TcpLayerTopHandshakeArrivalRoute
