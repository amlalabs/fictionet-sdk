import StackProofs.Top.Glue.NextOwedAt
import IpLayer.Top.HeaderDestination4
import IpLayer.Top.Runs.NotTcp
import LinkLayer.Top.Mtu.Ipv6Up
import LinkLayer.Top.PreparedFrame
import StackProofs.Top.Accept.StepsWrote
import StackProofs.Top.Accept.SynInFrame
import StackProofs.Top.Accept.WrotePacket
import StackProofs.Top.Glue.PollBareLowerLink
import StackProofs.Top.Glue.PollNativeOwedPreparedPlan
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepare
import StackProofs.Top.Glue.PollNetTraceLinkStage
import StackProofs.Top.Glue.PollNetTraceWriteProducerMedium
import StackProofs.Top.Glue.PollRankLowerIp
import TcpLayer.Top.Join.SegmentGiven

/-! # A SYN in a frame is one that TCP gave IP

A frame that a call writes is Link's own, a message of IP's own, or that of a unit of a transport. Link's own is of ARP
or of Neighbor Discovery (`emit_not_ipv4`, `emit_next6`), and there is none on bare IP. A message that IP owes is not
one of TCP (`ipNativeRoutedRuns_notTcp`). So the SYN is in a unit of TCP (`gave_syn`), and since IP has no header for a
destination in 0/8 or 127/8, the flow does not go to one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project IsRefused segmentsOf SynBetween TcpSettleEv)
open LinkLayerTop LinkEffect IpLayerWire
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- In these steps TCP gave IP a SYN of the flow with this sequence number and window. -/
def GaveSyn (steps : List TcpSettleEv) (flow : Flow) (seq window : Nat) : Prop :=
  ∃ e ∈ project steps, ¬ IsRefused e ∧ ∃ sent ∈ segmentsOf e.down, SynBetween flow.pair sent ∧
    (parseHeader sent.2.2).seq.toNat = seq ∧ (parseHeader sent.2.2).window.toNat = window

theorem GaveSyn.mono {steps steps' : List TcpSettleEv} {flow : Flow} {seq window : Nat}
    (gave : GaveSyn steps flow seq window) (more : steps ⊆ steps') : GaveSyn steps' flow seq window := by
  obtain ⟨e, inside, rest⟩ := gave
  obtain ⟨step, among, gives⟩ := List.mem_flatMap.mp inside
  exact ⟨e, List.mem_flatMap.mpr ⟨step, more among, gives⟩, rest⟩

/-- The flow goes neither to this network nor to a loopback address of IPv4 (RFC 1122 3.2.1.3 (a) and (g)). -/
def Flow.LeavesHost (flow : Flow) : Prop :=
  ∀ a, flow.remote.address = .V4 a →
    (core.num.U32.from_be_bytes a).val / 2 ^ 24 ≠ 0 ∧ (core.num.U32.from_be_bytes a).val / 2 ^ 24 ≠ 127

variable {p : PublicProfile} {flow : Flow} {seq : Nat}

/-- A SYN in the frame of a transport's step is in the unit that TCP gave IP in it. -/
private theorem gave_of_transport {row : PublicStepRow p} (stands : row.Stands) {during : List (PublicObservation p)}
    (follows : row.before.Follows during row.after) {turn : p.TransportTurn} (kind : row.step.kind.turn = some turn)
    {now : fictionet_core.Time} {call : IpCallAt p.ip} {write : DeviceTransmitFrame p.D}
    (wrote : WroteBy p now (row.step.kind, call) write) (among : call ∈ row.step.calls)
    (syn : CarriesSyn row.before.base.medium write.operation.emitted.val flow seq) :
    GaveSyn (PublicObservation.tcpSteps during) flow seq
      (windowIn row.before.base.medium write.operation.emitted.val flow) ∧ flow.LeavesHost := by
  obtain ⟨request, _, _, _, unit, udp, frame⟩ := stands.frame kind wrote
  obtain ⟨_, reached⟩ := stands.starts turn (IpStepKind.states_of_turn kind)
  obtain ⟨-, -, -, _, there⟩ := stands.transport turn kind
  rw [← reached.lower.medium] at syn ⊢
  obtain ⟨protocol, destination, between, number, window⟩ := (frame.framed.carries frame.header frame.holds).syn
    (fun tcp => udp.2.elim And.right fun other => by cases tcp.symm.trans other) syn
  refine ⟨?_, fun a ipv4 => IpLayerTop.header_for_destination4 frame.header (destination.trans ipv4)⟩
  cases is : row.step.kind with
  | tcp =>
    have after := there.crossed.tcp
    obtain ⟨_, gave, none_⟩ := stands.alone _ is _ (List.mem_filterMap.mpr ⟨_, among, unit⟩)
    rw [gave, none_ (List.ne_nil_of_mem (mem_ipCallsFraming among wrote.1)), follows.base, follows.tcpLog] at after
    obtain ⟨e, inside, whole, down⟩ := TcpLayerTopJoin.given_of_unit reached.crossed.tcp after
    exact ⟨e, inside, whole, _, down, between, number, window⟩
  | udp => cases protocol.symm.trans (udp.1 _ is)
  | _ => rw [is] at kind; cases kind

/-- No frame of a lower step carries a SYN. -/
private theorem lower_not_syn {turn : p.TransportTurn} {dev : p.D} {m : PublicModel p}
    (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ m) {now at_ : fictionet_core.Time}
    {calls : List (IpCallAt p.ip)} {went : iface.Went} {write : DeviceTransmitFrame p.D}
    (writes : ipCallsWriting calls ≠ [])
    (made : LowerProduced turn.iface.stack turn.nextIface.stack now calls went [.wrote at_ write]) :
    ¬ CarriesSyn turn.iface.stack.link.medium write.operation.emitted.val flow seq := by
  rintro ⟨names, -⟩
  cases made with
  | unwritten _ none_ => exact writes none_
  | link prepared _ _ _ emit _ is =>
    cases medium : turn.iface.stack.link.medium with
    | Ip => exact bare_prepare_lower (PublicLowerReached.bare_link reached.lower medium).quiet prepared
    | Ethernet =>
      rw [medium] at names
      cases prepare_lower_spec prepared with
      | link _ _ _ prep =>
        split_ifs at names
        · obtain ⟨typed, -, named, -⟩ := names
          rw [packetIn, octet_drop] at named
          rcases emit_next6 prep emit (is ▸ typed) with next | next <;> cases (is ▸ named).symm.trans next
        · exact emit_not_ipv4 prep emit (is ▸ names.1)
  | @ip write ready plan room written framed wire_ prepared _ used fits ran _ _ header carries _ is =>
    obtain ⟨_, planned, ip, clock, -⟩ := native_prepare_lower_owed_plan_with_entry prepared
    obtain ⟨_, _, ipRan, _, _, _, size⟩ := planned.headers
    rw [ip, clock] at ipRan
    obtain ⟨⟨_, _, _, _, _, _, atSt⟩, -⟩ := reached.ipRel
    obtain ⟨_, _, _, last, ipRan', atEnd, -⟩ := atSt.prepares (apart := True) _
    cases Library.ok_inj (ipRan'.symm.trans ipRan)
    have asked : room.length = plan.total.val - plan.link_len.val := by
      rw [Slice.length, used, List.length_drop, List.length_take, Nat.min_eq_left fits]
    obtain ⟨f, plain, -, bytes, -⟩ := atEnd.next_owed
      (fun f first => IpLayerTop.ipNativeRoutedRuns_notTcp atEnd.runsInit f (List.mem_of_mem_head? first))
      (fun call _ _ _ => (call.frameFrom_ofNeither _ _).notTcp) (.of_prepare ipRan) (asked.trans size) ran
    have room_ : linkHeader turn.iface.stack.link.medium = plan.link_len.val := by
      rw [header, prepare_lower_keeps_medium prepared]
      cases turn.iface.stack.link.medium <;> simp [linkHeader, linkRoom, isIpMediumBool, fictionet_layer_link.HEADER]
    have reads (i : Nat) : octet (packetIn turn.iface.stack.link.medium
        (DeviceTransmitFrame.throughLink write).operation.emitted.val) i = FictionetSpec.Ip.byteAt f.bytes i := by
      rw [show (DeviceTransmitFrame.throughLink write).operation.emitted = write.emitted from rfl,
        packetIn, octet_drop, is, octet_zeros, room_, ← octet_drop, carries, ← bytes]
      exact (byteAt_ipWire ..).symm
    simp only [reads] at names
    rcases plain with ⟨⟨-, version⟩, other⟩ | ⟨⟨-, version⟩, other⟩ <;> split_ifs at names <;>
      first | exact other names.2.2.1 | omega

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
  {step : Step} {frame : List U8}

/-- A SYN in a frame of a call is in the frame of a transport's step. -/
private theorem syn_of_transport {rows : List (PublicStepRow p)} (listed : call.IpSteps (rows.map (·.step)))
    (models : PublicStepRows p rows m seen next) (ran : RunStepOf call step) (wrote : frame ∈ step.wrote)
    (syn : CarriesSyn m.base.medium frame flow seq) :
    ∃ row ∈ rows, ∃ (turn : p.TransportTurn) (now : fictionet_core.Time) (by_ : IpCallAt p.ip) (write : DeviceTransmitFrame p.D),
      row.step.kind.turn = some turn ∧ WroteBy p now (row.step.kind, by_) write ∧ by_ ∈ row.step.calls ∧
        write.operation.emitted.val = frame := by
  obtain ⟨⟨_, _⟩, writing, _, _, by_, rfl⟩ := LinkMtu.forall₂_mem_left (steps_wrote listed ran).flip wrote
  obtain ⟨row, inside, rfl, among⟩ := row_of_writing writing
  rcases by_.lower_or_turn with ⟨turn, _, kind, made⟩ | ⟨turn, kind⟩
  · obtain ⟨stands, _, _, _, first, _⟩ := rows_stand models row inside
    obtain ⟨_, reached⟩ := stands.starts turn (by rw [kind]; rfl)
    rw [← first.base, ← reached.lower.medium] at syn
    exact (lower_not_syn reached (by simp [ipCallsWriting, IpOp.writes_of_frames by_.1]) made syn).elim
  · exact ⟨row, inside, turn, _, _, _, kind, by_, among, rfl⟩

/-- The row of a transport's step in which TCP gave IP the SYN of a frame. From any model of the call before that step, TCP
gave the SYN in the steps that follow. -/
theorem row_of_syn {rows : List (PublicStepRow p)} (listed : call.IpSteps (rows.map (·.step)))
    (models : PublicStepRows p rows m seen next) (ran : RunStepOf call step) (wrote : frame ∈ step.wrote)
    (syn : CarriesSyn m.base.medium frame flow seq) :
    ∃ row ∈ rows, (∃ turn, row.step.kind.turn = some turn) ∧
      ∀ during, row.before.Follows during row.after →
        GaveSyn (PublicObservation.tcpSteps during) flow seq (windowIn m.base.medium frame flow) ∧ flow.LeavesHost := by
  obtain ⟨row, inside, turn, _, _, _, kind, by_, among, rfl⟩ := syn_of_transport listed models ran wrote syn
  obtain ⟨stands, _, _, _, first, _⟩ := rows_stand models row inside
  rw [← first.base] at syn ⊢
  exact ⟨row, inside, ⟨turn, kind⟩, fun _ follows => gave_of_transport stands follows kind by_ among syn⟩

/-- **A SYN of a flow in a frame of a call** is one that TCP gave IP in the call, and the flow leaves the host. -/
theorem gave_syn (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step)
    (wrote : frame ∈ step.wrote) (syn : CarriesSyn m.base.medium frame flow seq) :
    GaveSyn (PublicObservation.tcpSteps seen) flow seq (windowIn m.base.medium frame flow) ∧ flow.LeavesHost := by
  obtain ⟨_, listed, steps⟩ := ordered.valid.ipSteps
  obtain ⟨row, inside, -, gave⟩ := row_of_syn listed steps.models ran wrote syn
  obtain ⟨-, _, _, within, -, follows⟩ := rows_stand steps.models row inside
  exact (gave _ follows).imp_left (·.mono (((List.sublist_append_right ..).trans within.sublist).filterMap _).subset)

/-- On Ethernet its source is the address that Link has in the call. -/
theorem syn_source (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step)
    (wrote : frame ∈ step.wrote) (syn : CarriesSyn m.base.medium frame flow seq) (ethernet : m.base.medium = .Ethernet) :
    ∃ part state model, part <+: seen ∧ m.Follows part model ∧ PublicReached p state model ∧
      (frame.drop 6).take 6 = state.ifaceState.stack.link.address.val := by
  obtain ⟨_, listed, steps⟩ := ordered.valid.ipSteps
  obtain ⟨row, inside, turn, _, _, write, kind, by_, -, rfl⟩ := syn_of_transport listed steps.models ran wrote syn
  obtain ⟨stands, _, _, within, first, follows⟩ := rows_stand steps.models row inside
  obtain ⟨_, _, _, _, -, -, frame⟩ := stands.frame kind by_
  obtain ⟨_, reached⟩ := stands.starts turn (IpStepKind.states_of_turn kind)
  obtain ⟨-, -, -, _, there⟩ := stands.transport turn kind
  refine ⟨_, _, _, within, first.trans follows, there, ?_⟩
  have framed := frame.framed
  rw [reached.lower.medium.trans (first.base ▸ ethernet)] at framed
  generalize write.operation.emitted.val = bytes at framed ⊢
  cases framed
  rw [Machines.Calls.pad, List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' (by simp),
    List.take_left' (by simp)]

end StackAccept
