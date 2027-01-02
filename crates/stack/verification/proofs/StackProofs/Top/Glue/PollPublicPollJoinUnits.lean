import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollNetTraceUdpSentIpPosition

/-! # The datagrams that ended as sent in one step of a poll

UDP gives IP one unit for each datagram that ends as sent. So where the transports gave IP no unit,
none ended so, and in a step of UDP that gave one, that unit is the datagram that did. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {a b : p.State} {m next : PublicModel p}

private theorem interleave_length {α : Type} {merged first second : List α} (run : Interleave merged first second) :
    merged.length = first.length + second.length := by
  induction run <;> simp_all <;> omega

/-- The units IP was given: TCP's, and one for each datagram that ended as sent. -/
private theorem units_count (crossed : PublicCrossed p m) : m.transportUnits.length =
    (writtenUnitsDown m.tcpEvents).length + (m.ended.filterMap fun e => e.2.wire?).length := by
  obtain ⟨items, _, crossing, read, linked, merged, -⟩ := crossed.upper
  have count := interleave_length (linked.written_transport_units merged)
  have wires : (m.ended.filterMap fun e => e.2.wire?).length = (writtenUnitsDown items).length := by
    rw [read.written]
    unfold writtenUnitsDown downs
    rw [List.filterMap_filterMap]
    clear crossing read linked merged count
    induction items with
    | nil => rfl
    | cons item rest ih =>
      cases item with
      | down item => cases item <;> simp [Ev.asDown, ih]
      | _ => simp [Ev.asDown, ih]
  rw [wires]; exact count

/-- What UDP accepted goes on from what it had accepted. -/
theorem PublicPollAt.accepted_grows {seen : List (PublicObservation p)} (at_ : PublicPollAt p a m)
    (there : PublicPollAt p b next) (follows : m.Follows seen next) :
    m.accepted.map (·.accepted) <+: next.accepted.map (·.accepted) := by
  obtain ⟨_, _, _, was⟩ := at_.udp.aligned
  obtain ⟨_, _, _, is_⟩ := there.udp.aligned
  rw [was.sends, is_.sends, follows.udpLog, PublicUdpLog.sends_append]
  exact List.prefix_append ..

/-- The datagrams that ended as sent in a step are as many as the units UDP gave IP in it. -/
private theorem sent_count {seen : List (PublicObservation p)} (at_ : PublicPollAt p a m) (there : PublicPollAt p b next)
    (follows : m.Follows seen next) : next.transportUnits.length = m.transportUnits.length +
      (writtenUnitsDown (PublicObservation.tcps seen)).length +
        ((PublicObservation.udpEnds seen).filterMap fun e => e.2.wire?).length := by
  have before := units_count at_.crossed
  have after := units_count there.crossed
  rw [follows.tcpEvents, follows.ended, writtenUnitsDown_append, List.filterMap_append, List.length_append,
    List.length_append] at after
  omega

/-- One that was sent since `m` is among the ends of these steps. -/
private theorem sent_of_seen {seen : List (PublicObservation p)} (follows : m.Follows seen next) {k id : Nat} {wire : List U8}
    (sent : PublicSentSince m next k id wire) :
    (PublicObservation.udpEnds seen)[k - m.ended.length]? = some (id, .sent wire) := by
  have here := sent.1
  rwa [follows.ended, List.getElem?_append_right sent.2] at here

/-- **Where the transports gave IP no unit, no datagram ended as sent.** -/
theorem PublicPollAt.none_sent {seen : List (PublicObservation p)} (at_ : PublicPollAt p a m) (there : PublicPollAt p b next)
    (follows : m.Follows seen next) (units : next.transportUnits = m.transportUnits) {k id : Nat} {wire : List U8} :
    ¬ PublicSentSince m next k id wire := by
  intro sent
  have count := sent_count at_ there follows
  rw [units] at count
  have empty : (PublicObservation.udpEnds seen).filterMap (fun e => e.2.wire?) = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have := List.filterMap_eq_nil_iff.mp empty _ (List.mem_of_getElem? (sent_of_seen follows sent))
  cases this

/-- Steps that cannot write, where the transports gave IP no unit that their calls do not show. -/
theorem PublicEndsMade.of_plain {seen : List (PublicObservation p)} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (at_ : PublicPollAt p a m) (there : PublicPollAt p b next) (follows : m.Follows seen next)
    (units : next.transportUnits = m.transportUnits ++ ipCallsUnits (ipCallsOf steps))
    (quiet : ∀ {k id wire}, ¬ PublicSentSince m next k id wire)
    (others : ∀ step ∈ steps, step.kind.plain = true) (sent : PublicSentBy m next steps)
    (still : ∀ call ∈ ipCallsOf steps, call.Still)
    (unread : PublicObservation.Unread seen)
    (placed : LinkPlaced m next.linkLog) (unasked : PublicUnasked m next) :
    ∃ rows : List (PublicStepRow p), rows.map (·.step) = steps ∧ PublicStepRows p rows m seen next ∧
      PublicEndsMade p rows m next := by
  have same : (steps.map fun step => (⟨step, next, next⟩ : PublicStepRow p)).map (·.step) = steps := by
    rw [List.map_map]; exact List.map_id _
  refine ⟨_, same, .plain follows others unread placed (sent.silent still) unasked still, .none (by rw [same]; exact units)
    (by rw [follows.ended]; exact List.prefix_append ..) (at_.accepted_grows there follows) quiet ?_⟩
  intro row here turn is_
  obtain ⟨step, listed, rfl⟩ := List.mem_map.mp here
  have := others step listed
  rw [show step.kind = _ from is_] at this
  cases this

/-- The request of a datagram that ended as sent in a step is the step's own unit, and the item of UDP's
history that finished at its place. -/
private theorem ended_in_turn {turn : layer.Turn} {went : iface.Went} {device : List (PublicDeviceCall p.D)}
    {unit : Option PublicTransportUnit} (at_ : PublicPollAt p a m) (made : PublicTurnUnit turn went device m next unit)
    {k id : Nat} {wire : List U8} (sent : PublicSentSince m next k id wire) :
    turn = .Second ∧ ∃ entry request, next.accepted[id]? = some entry ∧ unit = some (request, wire) ∧
      (UdpOutcome.sent wire).Shown entry.accepted (.written request wire) ∧
      ∃ crossed position, PublicUdpCrossing [] next.udp.log crossed ∧
        PublicUdpHistoryItem.FinishAt crossed k (.written request wire) position := by
  obtain ⟨here, past⟩ := sent
  obtain ⟨items, pair, crossing, read, linked, merged, -⟩ := at_.crossed.upper
  obtain ⟨more, _, upper, gave⟩ := made.udp ⟨crossing, read, linked, merged⟩
  obtain ⟨entry, finish, accepted, shown, position, placed, _⟩ := upper.read.at_crossing here
  obtain ⟨_, _, _, finished, _⟩ := upper.read.at_ here
  have same : m.ended.length = (items.filterMap PublicUdpHistoryItem.finish).length := List.Forall₂.length_eq read
  obtain ⟨item, found, mapped, rank⟩ := placed
  cases shown with
  | @sent request _ _ asked endpoints front octets =>
    obtain rfl := udp_finish_is_unit mapped
    have late : items.length ≤ position := by
      by_contra early
      have inside := not_le.mp early
      have cut : (((items ++ more).take position).filterMap PublicUdpHistoryItem.finish).length < m.ended.length := by
        rw [same]
        have whole : items = items.take position ++ items.drop position := (List.take_append_drop ..).symm
        rw [List.take_append_of_le_length inside.le]
        conv_rhs => rw [whole, List.filterMap_append, List.length_append]
        have first : (items.drop position)[0]? = some (.down (.unit request wire)) := by
          rw [List.getElem?_drop, Nat.add_zero, ← List.getElem?_append_left inside (l₂ := more)]; exact found
        have some_ : UdpFinish.written request wire ∈ (items.drop position).filterMap PublicUdpHistoryItem.finish :=
          List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? first, rfl⟩
        have := List.length_pos_of_mem some_
        omega
      omega
    have listed : (Ev.down (.unit request wire) : PublicUdpHistoryItem) ∈ more := by
      rw [List.getElem?_append_right late] at found
      exact List.mem_of_getElem? found
    have unitIn : (request, wire) ∈ writtenUnitsDown more :=
      List.mem_filterMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, listed, rfl⟩, rfl⟩
    rw [gave] at unitIn
    cases turn with
    | First => cases unitIn
    | Second =>
      exact ⟨rfl, entry, request, accepted, Option.mem_toList.mp unitIn,
        .sent asked endpoints front octets, _, position, upper.crossing,
        _, found, mapped, rank⟩

/-- What a step of TCP leaves: its units, no datagram that ended as sent, a unit first of what passed TCP and alone if it left
in a frame, and one that stayed inside the host in IP's history. -/
structure PublicTcpStepMade (p : PublicProfile) (turn : p.TransportTurn) (calls : List (IpCallAt p.ip)) (m next : PublicModel p) :
    Prop where
  units : next.transportUnits = m.transportUnits ++ ipCallsUnits calls
  unended : ∀ k id wire, ¬ PublicSentSince m next k id wire
  alone : ∀ unit ∈ ipCallsUnits calls, ∃ heard, next.tcpEvents = m.tcpEvents ++ .down (.unit unit.1 unit.2) :: heard ∧
    (ipCallsFraming calls ≠ [] → heard = [])
  inside : CrossedInside turn.iface.stack.last_now calls m next
  tcp : writtenUnitsDown next.tcpEvents = writtenUnitsDown m.tcpEvents ++ ipCallsUnits calls
  gave : ∀ unit ∈ ipCallsUnits calls, PublicTcpGave p turn.sockets.tcp.host turn.iface.stack m next unit

/-- What a step of UDP leaves: its unit, the one datagram that ended as sent by it, and one that stayed inside the host in IP's
history. -/
def PublicUdpStepMade (p : PublicProfile) (turn : p.TransportTurn) (calls : List (IpCallAt p.ip)) (m next : PublicModel p) :
    Prop :=
  next.transportUnits = m.transportUnits ++ ipCallsUnits calls ∧
    (∀ k id wire, PublicSentSince m next k id wire → PublicStepSent p ⟨⟨.udp turn, calls⟩, m, next⟩ k id wire) ∧
    writtenUnitsDown next.tcpEvents = writtenUnitsDown m.tcpEvents ∧
    (∀ unit ∈ ipCallsUnits calls, ∃ k id, PublicSentSince m next k id unit.2) ∧
      CrossedInside turn.iface.stack.last_now calls m next

theorem PublicTcpStepMade.of_turn {went : iface.Went} {now : fictionet_core.Time} {isIp : Bool}
    {device : List (PublicDeviceCall p.D)} {unit : Option PublicTransportUnit} {calls : List (IpCallAt p.ip)}
    (at_ : PublicPollAt p a m) (made : PublicTurnUnit .First went device m next unit)
    (native : PublicTurnNative p .First isIp now device a b m next unit)
    (listed : turnStepCalls p .First isIp now a = ok calls) :
    PublicTcpStepMade p ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩ calls m next := by
  obtain ⟨given, framed, inside⟩ := native.listed calls listed
  have handed {unit'} (among : unit' ∈ ipCallsUnits calls) : unit = some unit' := Option.mem_toList.mp (given ▸ among)
  exact {
    units := given ▸ made.units
    unended _ _ _ sent := nomatch (ended_in_turn at_ made sent).1
    alone _ among := have ⟨heard, passed, alone⟩ := made.alone rfl _ (handed among);
        ⟨heard, passed, fun wrote => alone (framed wrote)⟩
    inside
    tcp := given ▸ made.tcp
    gave _ among := ⟨native.syns rfl _ (handed among), (native.sent _ (handed among)).imp_right fun ⟨wrote, sent⟩ =>
      have ⟨_, passed, alone⟩ := made.alone rfl _ (handed among)
      ⟨alone wrote ▸ passed, sent⟩⟩ }

theorem PublicUdpStepMade.of_turn {went : iface.Went} {now : fictionet_core.Time} {isIp : Bool}
    {device : List (PublicDeviceCall p.D)} {unit : Option PublicTransportUnit} {calls : List (IpCallAt p.ip)}
    (at_ : PublicPollAt p a m) (made : PublicTurnUnit .Second went device m next unit)
    (native : PublicTurnNative p .Second isIp now device a b m next unit)
    (listed : turnStepCalls p .Second isIp now a = ok calls) :
    PublicUdpStepMade p ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩ calls m next := by
  obtain ⟨gave, framed, inside⟩ := native.listed calls listed
  refine ⟨by rw [← gave]; exact made.units, fun k id wire sent => ?_, made.tcp.trans (List.append_nil _), fun one here => ?_,
      inside⟩
  · obtain ⟨_, entry, request, accepted, given, shown, finish⟩ := ended_in_turn at_ made sent
    have single : ipCallsUnits calls = [(request, wire)] := by rw [← gave, given]; rfl
    obtain ⟨id', ended, permitted⟩ := native.permitted rfl _ given
    dsimp only at ended permitted
    have place : k = m.ended.length := by
      have inside := (List.getElem?_eq_some_iff.mp sent.1).1
      have past := sent.2
      rw [ended, List.length_append, List.length_singleton] at inside
      omega
    have here := sent.1
    rw [ended, place, List.getElem?_append_right le_rfl, Nat.sub_self] at here
    obtain rfl : id' = id := (Prod.mk.inj (Option.some.inj here)).1
    refine ⟨_, calls, entry.accepted, request, rfl, place, ended, single, by rw [← single, ← gave]; exact made.units,
      by rw [List.getElem?_map, accepted]; rfl, shown, finish, fun check => permitted ?_⟩
    cases shown with | sent asked => exact asked.permitted.mpr check
  · rw [← gave] at here
    obtain ⟨id, ended, _⟩ := native.permitted rfl _ (Option.mem_toList.mp here)
    exact ⟨m.ended.length, id, by rw [ended, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl, le_rfl⟩

/-- **A step of a transport has its row**, with the models of its own start and its own end. -/
theorem transport_row {seen : List (PublicObservation p)} {step : IpStepMade p.ip p.TransportTurn}
    (at_ : PublicPollAt p a m) (synced : PublicSynced p a m) {finds : Prop} (ready : PublicTurnReady p a m finds)
    (there : PublicPollAt p b next) (follows : m.Follows seen next)
    (kind : step.kind.turn = some ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩)
    (ends : PublicEndsMade p [⟨step, m, next⟩] m next)
    (alone : ∀ turn, step.kind = .tcp turn → ∀ unit ∈ ipCallsUnits step.calls, ∃ heard,
      next.tcpEvents = m.tcpEvents ++ .down (.unit unit.1 unit.2) :: heard ∧ (ipCallsFraming step.calls ≠ [] → heard = []))
    (inside : CrossedInside a.ifaceState.stack.last_now step.calls m next)
    (gave : ∀ turn, step.kind = .tcp turn → ∀ unit ∈ ipCallsUnits step.calls,
      PublicTcpGave p turn.sockets.tcp.host turn.iface.stack m next unit)
    (tcp : writtenUnitsDown next.tcpEvents = writtenUnitsDown m.tcpEvents ++
      match step.kind with | .tcp _ => ipCallsUnits step.calls | _ => []) (sent : PublicSentBy m next [step])
    (unread : PublicObservation.Unread seen) :
    ∃ rows : List (PublicStepRow p), rows.map (·.step) = [step] ∧ PublicStepRows p rows m seen next ∧
      PublicEndsMade p rows m next := by
  refine ⟨_, rfl, .one follows ⟨fun turn is_ => ?_, fun turn is_ => ?_, alone, fun turn is_ => ?_,
    gave, fun _ _ => tcp, fun _ is_ => (by rw [is_] at kind; cases kind), sent,
    fun _ _ is_ => (by rw [is_] at kind; cases kind),
    fun plain => (nomatch (IpStepKind.states_of_plain plain).symm.trans (IpStepKind.states_of_turn kind)),
    fun none_ => nomatch none_.symm.trans kind⟩ (.inl unread), ends⟩
  · cases (IpStepKind.states_of_turn kind).symm.trans is_
    exact ⟨a.dev, at_⟩
  · cases kind.symm.trans is_
    exact ⟨synced, ⟨ready.ip.settled, ready.ip.fresh⟩, ready.lower.link, b.dev, there⟩
  · cases kind.symm.trans is_
    exact inside

theorem PublicTcpStepMade.ends {seen : List (PublicObservation p)} {turn : p.TransportTurn} {calls : List (IpCallAt p.ip)}
    (at_ : PublicPollAt p a m) (there : PublicPollAt p b next) (follows : m.Follows seen next)
    (made : PublicTcpStepMade p turn calls m next) : PublicEndsMade p [⟨⟨.tcp turn, calls⟩, m, next⟩] m next :=
  .none (by change _ = _ ++ ipCallsUnits (ipCallsOf [_]); rw [ipCallsOf_one]; exact made.units)
    (by rw [follows.ended]; exact List.prefix_append ..) (at_.accepted_grows there follows) (made.unended _ _ _) (by simp)

theorem PublicUdpStepMade.ends {seen : List (PublicObservation p)} {turn : p.TransportTurn} {calls : List (IpCallAt p.ip)}
    (at_ : PublicPollAt p a m) (there : PublicPollAt p b next) (follows : m.Follows seen next)
    (made : PublicUdpStepMade p turn calls m next) : PublicEndsMade p [⟨⟨.udp turn, calls⟩, m, next⟩] m next := by
  obtain ⟨units, sent, -, all, -⟩ := made
  refine ⟨?_, ?_, at_.accepted_grows there follows, fun _ => 0, fun {k id wire} here => ?_, ?_, ?_⟩
  · change _ = _ ++ ipCallsUnits (ipCallsOf [_])
    rw [ipCallsOf_one]; exact units
  · rw [follows.ended]; exact List.prefix_append ..
  · exact ⟨_, rfl, sent k id wire here, List.prefix_rfl, List.prefix_rfl, (List.append_nil _).symm⟩
  · intro k k' id id' wire wire' here here' less
    obtain ⟨_, _, _, _, _, place, _⟩ := sent k id wire here
    obtain ⟨_, _, _, _, _, place', _⟩ := sent k' id' wire' here'
    exact (less.ne (place.trans place'.symm)).elim
  · intro index other turn calls' read is_ unit given
    cases index with
    | zero =>
      cases Option.some.inj read
      cases is_
      obtain ⟨k, id, here⟩ := all unit given
      exact ⟨k, id, here, rfl⟩
    | succ => cases read

#print axioms PublicEndsMade.of_plain
#print axioms PublicUdpStepMade.of_turn
#print axioms transport_row
#print axioms PublicTcpStepMade.ends
#print axioms PublicUdpStepMade.ends

end StackGlue.Poll
