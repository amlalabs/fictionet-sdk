import StackProofs.Top.Glue.SocketDispatch
import StackProofs.Top.Glue.SocketIcmp
import UdpLayer.Effect.Take

/-! The socket set's UDP handoff preserves the layer answer and records ICMP
errors in the entry for the socket the layer identified. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {TM UM TE UE B G C O U P D A : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O)
variable (udp : sockets.UdpMemory UM UE U P D A)

private abbrev udpTakes (udp : sockets.UdpMemory UM UE U P D A) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    udp.fictionet_layer_udpmemoryMemoryInst

private abbrev Above := Up (Datagram (Slice U8)) (Errored (Slice U8))

/-- Publish the transport answer at the socket boundary. The socket entry
gets the ICMP message, independently of the transport state's writeback. -/
def finishUdpArrival (s : sockets.SocketSet TM UM TE B G C O UE U P D A)
    (answer : UdpEffect.TakeArrival) (nextUdp : fictionet_layer_udp.Udp UM U P D A) :
    Result (Option (layer.PairRefusal Above (PortUnreachable (Datagram (Slice U8)))) ×
      sockets.SocketSet TM UM TE B G C O UE U P D A) :=
  let next := { s with udp := { s.udp with udp := nextUdp } }
  match answer with
  | .Done | .Held => ok (none, next)
  | .Refused why => ok (some (.Refused why), next)
  | .Up (.Icmp slot _ error) => do
    let noted ← sockets.udp.UdpSockets.note_error udp next.udp slot (.Icmp error.message)
    ok (none, { next with udp := noted, arrived_changed := true })
  | .Up _ => ok (none, { next with arrived_changed := true })

private theorem socket_arrive_udp_cold_eq
    (s : sockets.SocketSet TM UM TE B G C O UE U P D A)
    (now : U64) (record : Above) :
    sockets.upper.SocketSet.arrive_udp_cold tcp udp s now record = (do
      let (answer, nextUdp) ← (udpTakes udp).arrive s.udp.udp now record
      finishUdpArrival udp s answer nextUdp) := by
  unfold sockets.upper.SocketSet.arrive_udp_cold
  congr 1
  funext result
  obtain ⟨answer, next⟩ := result
  cases answer with
  | Done | Held | Refused => rfl
  | Up report => cases report <;> rfl

private theorem take_not_up (s : fictionet_layer_udp.Udp UM U P D A)
    (d : Datagram (Slice U8)) (report : _) (nextUdp : fictionet_layer_udp.Udp UM U P D A)
    (taken : fictionet_layer_udp.Udp.take udp.fictionet_layer_udpmemoryMemoryInst s d =
      ok (.Up report, nextUdp)) : False := by
  have run := UdpEffect.take_to_run taken
  cases run with
  | acquiring_branch _ acquisition => cases acquisition

/-- On a UDP record the typed set runs the same transport arrival and
publishes its answer. The datagram shortcut calls the same UDP take. -/
theorem socket_arrive_udp_eq
    (s : sockets.SocketSet TM UM TE B G C O UE U P D A)
    (now : U64) (record : Above) (answer : UdpEffect.TakeArrival)
    (nextUdp : fictionet_layer_udp.Udp UM U P D A)
    (routed : Up.Insts.Fictionet_coreLayerRouted.protocol record = ok fictionet_layer_udp.PROTOCOL)
    (arrived : (udpTakes udp).arrive s.udp.udp now record = ok (answer, nextUdp)) :
    sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp s now record =
      finishUdpArrival udp s answer nextUdp := by
  have cold := socket_arrive_udp_cold_eq tcp udp s now record
  rw [arrived, Std.bind_ok] at cold
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive
  simp only [routed, Std.bind_ok]
  have different : fictionet_layer_udp.PROTOCOL ≠ fictionet_layer_tcp.PROTOCOL := by
    simp only [fictionet_layer_udp.PROTOCOL, fictionet_layer_tcp.PROTOCOL]
    decide
  simp only [different, ↓reduceIte]
  cases record with
  | ProbeDue => exact cold
  | Upward record =>
    cases record with
    | Error => exact cold
    | Transport protocol d =>
      change fictionet_layer_udp.Udp.take udp.fictionet_layer_udpmemoryMemoryInst s.udp.udp d =
        ok (answer, nextUdp) at arrived
      obtain ⟨packet, endpoints, trafficClass, delivery, sourceClass, start, stop, specific,
        link, replyAllowed, broadcast, sourceBroadcast, outside, anycast⟩ := d
      cases specific
      all_goals
        first
        | simpa only [sockets.upper.SocketSet.arrive_udp, Std.bind_ok, uncurry_apply_pair,
            ↓reduceIte] using cold
        | simp only [sockets.upper.SocketSet.arrive_udp, Std.bind_ok, uncurry_apply_pair,
            Bool.false_eq_true, ite_false, arrived, finishUdpArrival]
          cases answer with
          | Done | Held | Refused => rfl
          | Up report => exact (take_not_up udp s.udp.udp _ report nextUdp arrived).elim

/-- Publishing UDP's answer retains the complete two transport states.
The ICMP entry writeback follows from lawful access to its storage. -/
theorem finishUdpArrival_transports
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (s : sockets.SocketSet TM UM TE B G C O UE U P D A) (answer : UdpEffect.TakeArrival)
    (nextUdp : fictionet_layer_udp.Udp UM U P D A) :
    ∃ next, finishUdpArrival udp s answer nextUdp = ok ((match answer with | .Refused why => some (.Refused why) | _ => none), next) ∧ socketTransports next = ⟨s.tcp.host, nextUdp⟩ := by
  cases answer with
  | Held | Done | Refused => exact ⟨_, rfl, rfl⟩
  | Up report =>
    cases report <;> try exact ⟨_, rfl, rfl⟩
    rename_i slot _ error
    obtain ⟨entries, back, _, noted, _⟩ :=
      socket_note_error_eq udp law { s.udp with udp := nextUdp } slot (.Icmp error.message)
    let written := entries.set_opt slot (entries[slot]?.map fun entry =>
      match entry.state with
      | .Named => { entry with error := some (.Icmp error.message) }
      | .Free | .Leaving => entry)
    let next := { s with udp := { s.udp with udp := nextUdp, entries := back written }, arrived_changed := true }
    refine ⟨next, ?_, rfl⟩
    unfold finishUdpArrival
    simp only [noted, Std.bind_ok, next, written]
    rfl

/-- Both callbacks bind the same UDP operation. Projection keeps the
refusal and both layer states, including on the datagram shortcut. -/
theorem socket_arrive_udp_pair_eq
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (s : sockets.SocketSet TM UM TE B G C O UE U P D A)
    (turn holder : layer.Turn) (now : U64) (record : Above)
    (routed : Up.Insts.Fictionet_coreLayerRouted.protocol record = ok fictionet_layer_udp.PROTOCOL) :
    (do
      let (refusal, next) ← sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp s now record
      ok (refusal, socketTransports next)) =
    (do
      let (answer, pair) ← (StackDriven.Prepare.transportsTakes
        tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst).arrive
        ⟨s.tcp.host, fictionet_layer_tcp.PROTOCOL, s.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩
        now record
      ok (arrivalRefusal answer, { tcp := pair.first, udp := pair.second })) := by
  rw [← transport_arrive_eq tcp.fictionet_layer_tcpmemoryMemoryInst
    udp.fictionet_layer_udpmemoryMemoryInst (socketTransports s) turn holder now record]
  have different : fictionet_layer_udp.PROTOCOL ≠ fictionet_layer_tcp.PROTOCOL := by
    simp only [fictionet_layer_udp.PROTOCOL, fictionet_layer_tcp.PROTOCOL]
    decide
  have cold : (do
      let (refusal, next) ← sockets.upper.SocketSet.arrive_udp_cold tcp udp s now record
      ok (refusal, socketTransports next)) =
      upper.Transports.Insts.Fictionet_stackUpper.arrive tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst (socketTransports s) now record := by
    rw [socket_arrive_udp_cold_eq]
    unfold upper.Transports.Insts.Fictionet_stackUpper.arrive
    simp only [routed, different, ↓reduceIte, Std.bind_ok, Std.bind_assoc]
    congr 1
    funext result
    obtain ⟨answer, nextUdp⟩ := result
    obtain ⟨next, written, hosts⟩ := finishUdpArrival_transports udp law s answer nextUdp
    simp only [uncurry_apply_pair, written, Std.bind_ok, hosts]
    cases answer <;> rfl
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive
  simp only [routed, different, ↓reduceIte, Std.bind_ok]
  cases record with
  | ProbeDue => exact cold
  | Upward record =>
    cases record with
    | Error => exact cold
    | Transport protocol d =>
      obtain ⟨packet, endpoints, trafficClass, delivery, sourceClass, start, stop, specific,
        link, replyAllowed, broadcast, sourceBroadcast, outside, anycast⟩ := d
      cases specific
      case Acquiring =>
        simp only [sockets.upper.SocketSet.arrive_udp, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
        exact cold
      all_goals
        unfold upper.Transports.Insts.Fictionet_stackUpper.arrive
        simp only [sockets.upper.SocketSet.arrive_udp, Std.bind_tc_eq, Std.bind_ok, uncurry_apply_pair,
          Bool.false_eq_true, routed, different, ↓reduceIte, Std.bind_assoc]
        congr 1
        funext result
        obtain ⟨answer, next⟩ := result
        cases answer <;> simp only [uncurry_apply_pair, Std.bind_ok, socketTransports]

#print axioms socket_arrive_udp_eq
#print axioms socket_arrive_udp_pair_eq
#print axioms finishUdpArrival_transports

end StackGlue
