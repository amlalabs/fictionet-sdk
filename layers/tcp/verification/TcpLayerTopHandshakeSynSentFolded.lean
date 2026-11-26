import TcpLayerTopDataPhase
import TcpLayerTopHandshakeSynSentDropStep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentFolded

/-- The outstanding RFC decision facts for a SYN-SENT arrival without a
control flag. The native route supplies the selected incarnation and clock. -/
structure DropDecision (config : memory.Config) (key : Array U8 32#usize)
    (cs : Nat → List (Inc Msg)) (log : List (CallsEv Msg)) (events : List LayerEv)
    (b : Bl) (time : Nat) (inc : Inc Msg) (x : Rx) (m : RecvMore) : Prop where
  drop : x.d.action = .dropSilent
  received : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg)
  echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
    else x.d.rstEcho = none
  timestamp : x.d.tsVal = none
  verdict : x.d.verdict = .outsideWindow
  invalidate : x.d.invalidate = false
  queued : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
  sample : x.d.rttSampleTicks = none
  action : ∀ net, network inc.pair = some net →
    if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
      x.d.action = .dropSilent
    else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x
  ce : x.d.ceHonored = false
  inWindow : x.d.inWindow = x.seg.isSyn
  time_eq : x.t = time
  reading : tcpReading.below (downs events) (.record b) =
    .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m))
  ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
    x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address
  returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood
  dispatch : Lookup.Dispatch (held cs (toHostLog log)) inc.pair x.arrival (.tcb inc.pair)

/-- The native SYN-SENT drop with no control bit works on the actual folded
receive base as well as the direct CE route. Its selected row has already
sent its SYN and has no due work at the arrival clock. -/
theorem arrive_synSent_no_controls {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (time : row.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (quiet : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (far : ¬ (row.now = seq.FAR ∧ row.reopen.tw_at_far = true))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg →
        ((sg.flags &&& arrive.RST) != 0#u8) = false ∧
        ((sg.flags &&& arrive.SYN) != 0#u8) = false ∧
        ((sg.flags &&& arrive.ACK) != 0#u8) = false))
    (decision : ∀ {base log cs inc}, TcpTopRel mem laws config key base log h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      ActiveRowInc mem laws base cs log at_ row inc →
      ∃ x m, DropDecision config key cs log h b ((tcpHostForm config.receive_bytes key).clock l now) inc x m) :
    ArriveObl mem laws config key s l h now b := by
  refine TcpLayerTopDataPhase.arrive_selected_of_general_step rel target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    synsRead _ _ baseRel clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data
  obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns
  obtain rfl := TcpLayerArrive.ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨cs, reads, rows, notBefore, due⟩ := baseRel.witness
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  have notClosed : row.state ≠ .Closed := by
    rw [state]
    intro closed
    cases closed
  obtain ⟨x, m, observe⟩ := decision baseRel reads ⟨slot, notClosed, last, matched⟩
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨noReset, noSyn, noAck⟩ := controls hb addresses netRead datagram decode sg segment
  have nativeFind : Tcp.find_for mem { base with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have nativeTime : row.now.val = max effective.val base.clock.val := by
    rw [baseRel.clock_inv.clock_eq]
    exact time.trans clock.symm
  obtain ⟨after, take, related, atTime, onTime⟩ :=
    TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_drop_step_rel
      baseRel reads rows notBefore due slot state sent list matched
      observe.drop observe.received observe.echo observe.timestamp observe.verdict observe.invalidate
      observe.queued observe.sample observe.action observe.ce observe.inWindow
      (observe.time_eq.trans clock.symm) observe.reading observe.ports observe.returnRoute
      observe.dispatch net bytes sy ce decode segment notIgnored nativeFind nativeTime quiet far
      noReset noSyn noAck
  rw [clock] at atTime onTime
  exact ⟨at_, after, _, take, related, atTime, onTime⟩

#print axioms arrive_synSent_no_controls

end TcpLayerTopHandshakeSynSentFolded
