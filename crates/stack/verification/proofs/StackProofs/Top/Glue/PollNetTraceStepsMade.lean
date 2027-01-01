import StackProofs.Top.Glue.InsideSettled
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollNativeUnifiedIpWrap
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceIpBook
import StackProofs.Top.Glue.PollNetTraceBootstrapHolding
import StackProofs.Top.Glue.PollNetTraceUdpFinishPosition
import StackProofs.Top.Glue.PollPublicPollJoinLinkPlaced
import StackProofs.Top.Glue.PollPublicSentBy
import StackProofs.Top.Glue.PollWentInside
import TcpLayer.Top.Calls.SynsPass

/-! # What the steps of a list did to the model

The steps of a public call that can call IP stand in one list. Along it the calls of IP ran,
each unit a transport gave to IP is the one a listed `wrap` was given, and each
datagram that was sent has its step. The model goes along the same list, with one row for each step:
a step of UDP has the models of its own native states, before it and after it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

namespace PublicObservation

variable {p : PublicProfile}

/-- Link read no frame in it, taken or not. -/
def Unread (l : List (PublicObservation p)) : Prop := arrivals (links l) = []

theorem Unread.append {a b : List (PublicObservation p)} (first : Unread a) (next : Unread b) : Unread (a ++ b) := by
  unfold Unread at *
  rw [links_append, arrivals_append, first, next, List.append_nil]

theorem Unread.right {a b : List (PublicObservation p)} (unread : Unread (a ++ b)) : Unread b := by
  unfold Unread at *
  rw [links_append, arrivals_append] at unread
  exact (List.append_eq_nil_iff.mp unread).2

theorem Unread.of_links {l : List (PublicObservation p)} (none_ : links l = []) : Unread l :=
  congrArg arrivals none_

theorem Unread.nil : Unread (p := p) [] := .of_links rfl

/-- What a step of the kind read: no frame, or the one that it took. -/
def ReadBy {T : Type} (kind : IpStepKind T) (l : List (PublicObservation p)) : Prop :=
  Unread l ∨ (∃ frame turn, kind = .frame frame turn) ∧ (arrivals (links l)).length ≤ 1

end PublicObservation

/-- One step of the list, with the model before it and the model after it. -/
structure PublicStepRow (p : PublicProfile) where
  step : IpStepMade p.ip p.TransportTurn
  before : PublicModel p
  after : PublicModel p

/-- Between `m` and `next`, at the time `clock`, each unit of `calls` that stayed inside the host is that very packet in IP's
history. -/
def CrossedInside {p : PublicProfile} (clock : U64) (calls : List (IpCallAt p.ip)) (m next : PublicModel p) : Prop :=
  ∀ call ∈ calls, ∀ {request room written octets}, call.op = .crosses request room written → ipCallUnit call = some (request, octets) →
    ∃ events, next.ipLog = m.ipLog ++ events ∧ WentInside events clock request octets written.val

/-- Calls whose packets all left in frames. -/
theorem CrossedInside.of_frames {p : PublicProfile} {clock : U64} {calls : List (IpCallAt p.ip)} {m next : PublicModel p}
    (frames : ∀ call ∈ ipCallsWriting calls, call.op.frames = true) : CrossedInside clock calls m next := by
  intro call among _ _ _ _ op
  have framed := frames call (List.mem_filter.mpr ⟨among, by rw [op]; rfl⟩)
  rw [op] at framed; cases framed

/-- `es` are the events of the send of `unit` from `start` in a frame, and Link took the packet at once. -/
def PublicIpSends {p : PublicProfile} (m : PublicModel p) (start : stackOn! p.link p.ip) (unit : PublicTransportUnit)
    (es : List IpLayerTop.IpNativeRoutedEv) : Prop :=
  (∃ written, NativeTransportEvents m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart start.ip m.ipLog m.ipEvents
      unit.1 unit.2 written es) ∧
    ∃ head taken link, fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem p.ip) start.ip.host unit.1 = ok (.Now head) ∧
      p.link.takes.LayerInst.header (unlimitedStack start).link head.requested = ok (.Now taken, link)

/-- What IP's record got in a step that gave IP `unit`, which left in a frame, where the layers below stood at `start`. -/
def PublicIpSent {p : PublicProfile} (start : stackOn! p.link p.ip) (m next : PublicModel p) (unit : PublicTransportUnit) : Prop :=
  ∃ es, next.ipLog = m.ipLog ++ es ∧ PublicIpSends m start unit es

/-- The request is for the host itself from `s`, and IP has a header for it. -/
def SentHome {p : PublicProfile} (s : stackOn! p.link p.ip) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop :=
  tx.Stack.turns_back p.link.mem p.ip.mem s rq.destination = ok true ∧
    ∃ head, fictionet_layer_ip.Ip.header_inside (StackEffect.Tx.ipMem p.ip) s.ip rq = ok (.Now head)

/-- What passed TCP in a step from the host `start` that gave IP `unit` where the layers below stood at `below`. What a SYN among
it passed in the queue of replies, `start` had put off. A unit that did not stay inside the host passed alone. -/
structure PublicTcpGave (p : PublicProfile) (start : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O)
    (below : stackOn! p.link p.ip) (m next : PublicModel p) (unit : PublicTransportUnit) : Prop where
  syns : ∃ es, next.tcpLog = m.tcpLog ++ es ∧
    TcpTop.SynsPass p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu start m.base.mtu) m.tcpLog es
  sent : SentHome below unit.1 ∨
    next.tcpEvents = m.tcpEvents ++ [.down (.unit unit.1 unit.2)] ∧ PublicIpSent below m next unit

/-- What the models of a step are of. -/
structure PublicStepRow.Stands {p : PublicProfile} (row : PublicStepRow p) : Prop where
  /-- The first model of a step that can write, and of a turn of the lookups, is that of the native state it started from. -/
  starts : ∀ turn, row.step.kind.states = some turn → ∃ dev, PublicReached p ⟨turn.iface, dev, turn.sockets⟩ row.before
  /-- At a transport's step TCP has the interface's MTU, and IP and Link are at the time of the poll. The second model
  is that of the state native code returned. -/
  transport : ∀ turn, row.step.kind.turn = some turn → turn.sockets.tcp.host.device_mtu = row.before.base.mtu ∧
    IpLast6FreshAtPollClock turn.iface.stack ∧
    row.before.base.link.Rel₁ (unlimitedStack turn.iface.stack).link row.before.linkLog row.before.linkEvents ∧
    ∃ dev, PublicReached p ⟨turn.nextIface, dev, turn.nextSockets⟩ row.after
  /-- Where a step of TCP gave IP a unit, that passed TCP first. Nothing else did when the unit left in a frame; one that
  stays inside the host may bring TCP something in the same step. -/
  alone : ∀ turn, row.step.kind = .tcp turn → ∀ unit ∈ ipCallsUnits row.step.calls, ∃ heard,
    row.after.tcpEvents = row.before.tcpEvents ++ .down (.unit unit.1 unit.2) :: heard ∧
      (ipCallsFraming row.step.calls ≠ [] → heard = [])
  inside : ∀ turn, row.step.kind.turn = some turn →
    CrossedInside turn.iface.stack.last_now row.step.calls row.before row.after
  /-- Where a step of TCP gave IP a unit. -/
  gave : ∀ turn, row.step.kind = .tcp turn → ∀ unit ∈ ipCallsUnits row.step.calls,
    PublicTcpGave p turn.sockets.tcp.host turn.iface.stack row.before row.after unit
  /-- TCP gave IP the units of its own steps, and none in another. -/
  tcp : ∀ turn, row.step.kind.turn = some turn → writtenUnitsDown row.after.tcpEvents =
    writtenUnitsDown row.before.tcpEvents ++ match row.step.kind with | .tcp _ => ipCallsUnits row.step.calls | _ => []
  /-- What a step of Link and IP sends, it sends with nothing owed to the host itself. -/
  settled : ∀ turn, row.step.kind = .lower turn → InsideSettled turn.iface.stack
  /-- The messages that IP's log sent in it are those of its calls. -/
  sent : PublicSentBy row.before row.after [row.step]
  /-- The models of a step that took a frame are those of its native states. Link gave a place away in it only for a
  neighbor heard of. -/
  took : ∀ frame turn, row.step.kind = .frame frame turn →
    (∃ dev, PublicReached p ⟨turn.iface, dev, turn.sockets⟩ row.before
    ∧ PublicSynced p ⟨turn.iface, dev, turn.sockets⟩ row.before) ∧
    (∃ dev, PublicReached p ⟨turn.nextIface, dev, turn.nextSockets⟩ row.after ∧
      PublicSynced p ⟨turn.nextIface, dev, turn.nextSockets⟩ row.after) ∧ LinkPlaced row.before row.after.linkLog
  /-- A plain step has one model. -/
  still : row.step.kind.plain = true → row.after = row.before
  /-- Only at its own step does a transport ask IP to send. -/
  unasked : row.step.kind.turn = Option.none → PublicUnasked row.before row.after

/-- The rows of a run, one for each step, in order. Each model goes on from the one before it by what
was seen between them, and all of this together, in order, is `seen`. Link read no frame but in a step that
took one. Between two rows it gave a place away only for a neighbor heard of, IP sent nothing it owed, and no transport asked it
to send. -/
inductive PublicStepRows (p : PublicProfile) : List (PublicStepRow p) → PublicModel p → List (PublicObservation p) →
    PublicModel p → Prop
  | done {m next : PublicModel p} {seen : List (PublicObservation p)} (follows : m.Follows seen next)
      (unread : PublicObservation.Unread seen) (placed : LinkPlaced m next.linkLog)
      (silent : PublicSentStill m next)
      (unasked : PublicUnasked m next) : PublicStepRows p [] m seen next
  | step {row : PublicStepRow p} {rows : List (PublicStepRow p)} {m next : PublicModel p}
      {until_ during later : List (PublicObservation p)} (follows : m.Follows until_ row.before)
      (made : row.before.Follows during row.after) (stands : row.Stands)
      (unread : PublicObservation.Unread until_) (read : PublicObservation.ReadBy row.step.kind during)
      (placed : LinkPlaced m row.before.linkLog) (silent : PublicSentStill m row.before) (unasked : PublicUnasked m row.before)
      (rest : PublicStepRows p rows row.after later next) :
      PublicStepRows p (row :: rows) m (until_ ++ (during ++ later)) next

/-- The step of `row` is the step of UDP that sent the datagram accepted under number `id`, which ended
as the `k`-th and went out as `wire`; no other ended in it. The step's one unit is this datagram's: its
request, with the accepted destination, source and ports, and these octets. It is the item of UDP's
history that finished as the `k`-th, and the next unit in IP's. If the datagram was accepted with the
permission to send from 0.0.0.0, it could go from the table the step started with. -/
def PublicStepSent (p : PublicProfile) (row : PublicStepRow p) (k id : Nat) (wire : List U8) : Prop :=
  ∃ (turn : p.TransportTurn) (calls : List (IpCallAt p.ip)) (send : PublicUdpSend)
    (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading),
    row.step = ⟨.udp turn, calls⟩ ∧ k = row.before.ended.length ∧ row.after.ended = row.before.ended ++ [(id, .sent wire)] ∧
      ipCallsUnits calls = [(request, wire)] ∧
      row.after.transportUnits = row.before.transportUnits ++ [(request, wire)] ∧
      (row.after.accepted.map (·.accepted))[id]? = some send ∧
      (UdpOutcome.sent wire).Shown send (.written request wire) ∧
      (∃ crossed position, PublicUdpCrossing [] row.after.udp.log crossed ∧
        PublicUdpHistoryItem.FinishAt crossed k (.written request wire) position) ∧
      (send.check = .Unspecified → UdpGoes p turn.sockets row.before.accepted id)

/-- The step at `index` sent the datagram that ended as the `k`-th. The ends and the acceptances after it
stand in those of `next`, and the units IP was given before it are those of the steps before. -/
def PublicSentAt (p : PublicProfile) (rows : List (PublicStepRow p)) (m next : PublicModel p) (index k id : Nat)
    (wire : List U8) : Prop :=
  ∃ row, rows[index]? = some row ∧ PublicStepSent p row k id wire ∧ row.after.ended <+: next.ended ∧
    row.after.accepted.map (·.accepted) <+: next.accepted.map (·.accepted) ∧
    row.before.transportUnits = m.transportUnits ++ ipCallsUnits (ipCallsOf ((rows.take index).map (·.step)))

/-- The datagram that ended as the `k`-th of `next` was sent, since `m`. -/
def PublicSentSince {p : PublicProfile} (m next : PublicModel p) (k id : Nat) (wire : List U8) : Prop :=
  next.ended[k]? = some (id, .sent wire) ∧ m.ended.length ≤ k

/-- The units and the ends that the steps left. -/
structure PublicEndsMade (p : PublicProfile) (rows : List (PublicStepRow p)) (m next : PublicModel p) : Prop where
  units : next.transportUnits = m.transportUnits ++ ipCallsUnits (ipCallsOf (rows.map (·.step)))
  ended : m.ended <+: next.ended
  accepted : m.accepted.map (·.accepted) <+: next.accepted.map (·.accepted)
  /-- `place k` is the step that sent the datagram which ended as the `k`-th: for each one that was sent in
  these steps, in the order they ended. And each unit of a step of UDP is such a datagram. -/
  sent : ∃ place : Nat → Nat,
    (∀ {k id wire}, PublicSentSince m next k id wire → PublicSentAt p rows m next (place k) k id wire) ∧
    (∀ {k k' id id' wire wire'}, PublicSentSince m next k id wire → PublicSentSince m next k' id' wire' → k < k' →
      place k < place k') ∧
    ∀ {index row turn calls}, rows[index]? = some row → row.step = ⟨.udp turn, calls⟩ → ∀ unit ∈ ipCallsUnits calls,
      ∃ k id, PublicSentSince m next k id unit.2 ∧ place k = index

/-- What the steps did, one row for each: the calls of IP, the models between them, the units and the ends. -/
structure PublicStepsMade (p : PublicProfile) (rows : List (PublicStepRow p)) (m : PublicModel p)
    (seen : List (PublicObservation p)) (next : PublicModel p) : Prop where
  ran : IpStepsRan (rows.map (·.step)) m.owed next.owed
  models : PublicStepRows p rows m seen next
  ends : PublicEndsMade p rows m next

variable {p : PublicProfile} {a b : List (PublicStepRow p)} {m mid next : PublicModel p}
  {seen more : List (PublicObservation p)}

private theorem prefix_get {α : Type} {x y : List α} (first : x <+: y) {k : Nat} {v : α} (here : x[k]? = some v) :
    y[k]? = some v := by
  obtain ⟨rest, rfl⟩ := first
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]; exact here

theorem PublicStepRows.trans (first : PublicStepRows p a m seen mid) (then_ : PublicStepRows p b mid more next) :
    PublicStepRows p (a ++ b) m (seen ++ more) next := by
  induction first with
  | done follows unread placed silent unasked =>
    cases then_ with
    | done then_ late placed' silent' unasked' =>
      exact .done (follows.trans then_) (unread.append late) (placed.trans follows.base placed') (silent.trans silent')
        (unasked.trans unasked')
    | step then_ made stands late read placed' silent' unasked' rest =>
      rw [← List.append_assoc]
      exact .step (follows.trans then_) made stands (unread.append late) read (placed.trans follows.base placed')
        (silent.trans silent') (unasked.trans unasked') rest
  | step follows made stands unread read placed silent unasked _ ih =>
    rw [List.append_assoc, List.append_assoc]
    exact .step follows made stands unread read placed silent unasked (ih then_)

/-- The row of one step. -/
theorem PublicStepRows.one {step : IpStepMade p.ip p.TransportTurn} (follows : m.Follows seen next)
    (stands : PublicStepRow.Stands ⟨step, m, next⟩) (read : PublicObservation.ReadBy step.kind seen) :
    PublicStepRows p [⟨step, m, next⟩] m seen next := by
  simpa only [List.nil_append, List.append_nil] using
    PublicStepRows.step (row := ⟨step, m, next⟩) (.refl m) follows stands .nil read (.same rfl) rfl (.same rfl)
      (.done (.refl next) .nil (.same rfl) rfl (.same rfl))

/-- Plain steps, with no model between them. Link read no frame in them. -/
theorem PublicStepRows.plain {steps : List (IpStepMade p.ip p.TransportTurn)} (follows : m.Follows seen next)
    (others : ∀ step ∈ steps, step.kind.plain = true) (unread : PublicObservation.Unread seen)
    (placed : LinkPlaced m next.linkLog) (silent : PublicSentStill m next) (unasked : PublicUnasked m next)
    (still : ∀ call ∈ ipCallsOf steps, call.Still) :
    PublicStepRows p (steps.map fun step => ⟨step, next, next⟩) m seen next := by
  induction steps generalizing m seen with
  | nil => exact .done follows unread placed silent unasked
  | cons step rest ih =>
    have ⟨here, later⟩ := List.forall_mem_append.mp still
    have plain := others step (List.mem_cons_self ..)
    have none_ := IpStepKind.states_of_plain plain
    rw [← List.append_nil seen]
    exact .step (during := []) (later := []) (row := ⟨step, next, next⟩) follows (.refl next)
      ⟨fun _ is_ => (nomatch none_.symm.trans is_),
        fun _ is_ => (nomatch none_.symm.trans (IpStepKind.states_of_turn is_)),
        fun _ is_ => (nomatch none_.symm.trans (congrArg IpStepKind.states is_)),
        fun _ is_ => (nomatch none_.symm.trans (IpStepKind.states_of_turn is_)),
        fun _ is_ => (nomatch none_.symm.trans (congrArg IpStepKind.states is_)),
        fun _ is_ => (nomatch none_.symm.trans (IpStepKind.states_of_turn is_)),
        fun _ is_ => (nomatch none_.symm.trans (congrArg IpStepKind.states is_)),
        PublicSentStill.by_ rfl (by rw [ipCallsOf_one]; exact here), fun _ _ is_ => (by rw [is_] at plain; cases plain), fun _ =>
          rfl,
        fun _ => .same rfl⟩
      unread (.inl .nil) placed silent unasked
      (ih (.refl next) (fun one here => others one (List.mem_cons_of_mem _ here)) .nil (.same rfl) rfl (.same rfl) later)

/-- No datagram was sent in steps that are not UDP's. -/
theorem PublicEndsMade.none (units : next.transportUnits = m.transportUnits ++ ipCallsUnits (ipCallsOf (a.map (·.step))))
    (ended : m.ended <+: next.ended) (accepted : m.accepted.map (·.accepted) <+: next.accepted.map (·.accepted))
    (quiet : ∀ {k id wire}, ¬ PublicSentSince m next k id wire)
    (others : ∀ row ∈ a, ∀ turn, row.step.kind ≠ .udp turn) : PublicEndsMade p a m next :=
  ⟨units, ended, accepted, id, fun sent => (quiet sent).elim, fun sent => (quiet sent).elim,
    fun here is_ => (others _ (List.mem_of_getElem? here) _ (congrArg (·.kind) is_)).elim⟩

theorem not_sent_of_ended (ended : next.ended = m.ended) {k id : Nat} {wire : List U8} : ¬ PublicSentSince m next k id wire := by
  rintro ⟨here, past⟩
  rw [ended, List.getElem?_eq_none past] at here; cases here

theorem PublicEndsMade.trans (first : PublicEndsMade p a m mid) (then_ : PublicEndsMade p b mid next) :
    PublicEndsMade p (a ++ b) m next := by
  obtain ⟨one, sentOne, orderOne, allOne⟩ := first.sent
  obtain ⟨two, sentTwo, orderTwo, allTwo⟩ := then_.sent
  have early {k id : Nat} {wire : List U8} (sent : PublicSentSince m next k id wire) (inside : k < mid.ended.length) :
      PublicSentSince m mid k id wire := by
    obtain ⟨v, read⟩ : ∃ v, mid.ended[k]? = some v := ⟨_, List.getElem?_eq_getElem inside⟩
    exact ⟨by rw [read, ← sent.1, prefix_get then_.ended read], sent.2⟩
  have late {k id : Nat} {wire : List U8} (sent : PublicSentSince m next k id wire) (inside : ¬ k < mid.ended.length) :
      PublicSentSince mid next k id wire := ⟨sent.1, not_lt.mp inside⟩
  have within {k id : Nat} {wire : List U8} (sent : PublicSentSince m mid k id wire) : one k < a.length := by
    obtain ⟨_, read, _⟩ := sentOne sent
    exact (List.getElem?_eq_some_iff.mp read).1
  refine ⟨?_, first.ended.trans then_.ended, first.accepted.trans then_.accepted,
    fun k => if k < mid.ended.length then one k else a.length + two k, fun {k id wire} sent => ?_, ?_, ?_⟩
  · rw [then_.units, first.units, List.map_append, ipCallsOf_append, ipCallsUnits_append, List.append_assoc]
  · dsimp only
    by_cases inside : k < mid.ended.length
    · rw [ite_eq_left inside]
      have place := within (early sent inside)
      obtain ⟨row, read, step, ended, accepted, units⟩ := sentOne (early sent inside)
      exact ⟨row, by rw [List.getElem?_append_left place]; exact read, step, ended.trans then_.ended,
        accepted.trans then_.accepted, by rw [List.take_append_of_le_length place.le]; exact units⟩
    · rw [ite_eq_right inside]
      obtain ⟨row, read, step, ended, accepted, units⟩ := sentTwo (late sent inside)
      refine ⟨row, ?_, step, ended, accepted, ?_⟩
      · rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]; exact read
      · rw [List.take_length_add_append, List.map_append, ipCallsOf_append, ipCallsUnits_append, units, first.units,
          List.append_assoc]
  · intro k k' id id' wire wire' sent sent' less
    dsimp only
    by_cases inside' : k' < mid.ended.length
    · rw [ite_eq_left (less.trans inside'), ite_eq_left inside']
      exact orderOne (early sent (less.trans inside')) (early sent' inside') less
    · rw [ite_eq_right inside']
      by_cases inside : k < mid.ended.length
      · rw [ite_eq_left inside]
        exact (within (early sent inside)).trans_le (Nat.le_add_right ..)
      · rw [ite_eq_right inside]
        exact Nat.add_lt_add_left (orderTwo (late sent inside) (late sent' inside') less) _
  · intro index row turn calls read is_ unit given
    dsimp only
    by_cases inside : index < a.length
    · rw [List.getElem?_append_left inside] at read
      obtain ⟨k, id, ⟨here, past⟩, place⟩ := allOne read is_ unit given
      exact ⟨k, id, ⟨prefix_get then_.ended here, past⟩,
        by rw [ite_eq_left (List.getElem?_eq_some_iff.mp here).1]; exact place⟩
    · rw [List.getElem?_append_right (not_lt.mp inside)] at read
      obtain ⟨k, id, ⟨here, past⟩, place⟩ := allTwo read is_ unit given
      exact ⟨k, id, ⟨here, first.ended.length_le.trans past⟩,
        by rw [ite_eq_right (not_lt.mpr past), place]; omega⟩

theorem PublicStepsMade.trans (first : PublicStepsMade p a m seen mid) (then_ : PublicStepsMade p b mid more next) :
    PublicStepsMade p (a ++ b) m (seen ++ more) next :=
  ⟨by rw [List.map_append]; exact first.ran.trans then_.ran, first.models.trans then_.models, first.ends.trans then_.ends⟩

/-- A call without a step. It gives IP no unit and ends no datagram, and leaves IP as it was. -/
theorem PublicStepsMade.none (follows : m.Follows seen next) (placed : LinkPlaced m next.linkLog) (owed : next.owed = m.owed)
    (unasked : PublicUnasked m next) (ended : next.ended = m.ended)
    (accepted : m.accepted.map (·.accepted) <+: next.accepted.map (·.accepted))
    (unlinked : PublicObservation.links seen = []) (silent : PublicSentStill m next := by exact rfl) :
    PublicStepsMade p [] m seen next :=
  ⟨by rw [owed]; exact .none _, .done follows (.of_links unlinked) placed silent unasked, .none
    (by rw [unasked.units]; exact (List.append_nil _).symm)
    (ended ▸ List.prefix_rfl) accepted (not_sent_of_ended ended) (by simp)⟩

private theorem own_row {call : IpCallAt p.ip} (follows : m.Follows seen next) (unread : PublicObservation.Unread seen)
    (placed : LinkPlaced m next.linkLog) (still : call.Still) (silent : PublicSentStill m next) (unasked : PublicUnasked m next) :
    PublicStepRows p [⟨⟨.own, [call]⟩, m, m⟩] m seen next := by
  have row := PublicStepRows.plain (steps := [⟨.own, [call]⟩]) (.refl m) (by simp) .nil (.same rfl) rfl (.same rfl)
    (by rw [ipCallsOf_one]; exact List.forall_mem_singleton.mpr still)
  exact row.trans (.done follows unread placed silent unasked)

/-- A public call that is one call of IP, which gives it no unit and sends nothing. -/
theorem PublicStepsMade.own {call : IpCallAt p.ip} (follows : m.Follows seen next) (placed : LinkPlaced m next.linkLog)
    (calls : IpCallsRan [call] m.owed.ip next.owed.ip) (given : ipCallUnit call = Option.none)
    (unasked : PublicUnasked m next) (ended : next.ended = m.ended)
    (accepted : m.accepted.map (·.accepted) <+: next.accepted.map (·.accepted))
    (unlinked : PublicObservation.links seen = []) (silent : PublicSentStill m next := by exact rfl)
    (still : call.Still := by exact nofun) : PublicStepsMade p [⟨⟨.own, [call]⟩, m, m⟩] m seen next :=
  ⟨.own calls, own_row follows (.of_links unlinked) placed still silent unasked, .none (by
    have quiet : ipCallsUnits (ipCallsOf [(⟨.own, [call]⟩ : IpStepMade p.ip p.TransportTurn)]) = [] := by
      rw [ipCallsOf_one]
      exact ipCallsUnits_none fun one here => by rw [List.mem_singleton.mp here]; exact given
    change _ = _ ++ ipCallsUnits (ipCallsOf [_])
    rw [unasked.units, quiet, List.append_nil]) (ended ▸ List.prefix_rfl) accepted (not_sent_of_ended ended) (by simp)⟩

#print axioms PublicStepsMade.trans
#print axioms PublicStepsMade.own

end StackGlue.Poll
