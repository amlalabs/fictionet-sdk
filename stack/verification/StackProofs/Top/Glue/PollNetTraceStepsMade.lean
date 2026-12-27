import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceIpBook
import StackProofs.Top.Glue.PollNetTraceBootstrapPermission
import StackProofs.Top.Glue.PollNetTraceUdpFinishPosition
import StackProofs.Top.Glue.PollPublicPollJoinLinkPlaced
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressPlain

/-! # What the steps of a list did to the model

The steps of a public call that can call IP stand in one list. Along it the calls of IP ran,
each unit a transport gave to IP is the one a listed `wrap` was given, and each
datagram that was sent has its step. The model goes along the same list, with one row for each step:
a step of UDP has the models of its own native states, before it and after it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- On the very table `table` at the clock `tick`, native `prepare` answered the SEND `asked` from 0.0.0.0.
It was first on the row `prepare` chose and had its permission there. `emit` on the state `prepare` left wrote
`octets` and left `sent`. In the histories of `m` it is the SEND accepted as number `id`, and `accepted`, the
list after the step, has it no longer queued. -/
def PublicPermittedSend (p : PublicProfile) (table sent : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (m : PublicModel p) (tick : U64) (accepted : List PublicUdpOrdinalEntry)
    (asked : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (octets : List U8) (id : Nat) : Prop :=
  ∃ (ready : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr) (lent wire : Slice U8) (t : BootstrapUdpTracked)
    (entry : PublicUdpOrdinalEntry) (addrs : Udp.IpAddrs),
    udpPrepare p.udp.fictionet_layer_udpmemoryMemoryInst table tick = ok (some asked, ready) ∧
    .bootstrap t ∈ m.udp.entries ∧
    BootstrapUdpPrepared p.udp.fictionet_layer_udpmemoryMemoryInst (publicBootstraps m.udp.entries) table ready asked
      t ∧
    PublicBootstrapSend m.accepted t id entry ∧ lent.length = asked.len.val ∧
    udpEmit p.udp.fictionet_layer_udpmemoryMemoryInst ready tick lent = ok (sent, wire) ∧ wire.val = octets ∧
    SameIp asked.requested.source asked.requested.destination addrs ∧
    UdpHeadEmitted p.udp.fictionet_layer_udpmemoryMemoryInst ready sent
      ⟨entry.accepted.srcPort.val, entry.accepted.to_.remote.port.val, octs entry.accepted.data⟩ addrs wire ∧
    accepted[id]? = some { entry with queued := none }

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

end PublicObservation

/-- One step of the list, with the model before it and the model after it. -/
structure PublicStepRow (p : PublicProfile) where
  step : IpStepMade p.R p.MB p.TransportTurn
  before : PublicModel p
  after : PublicModel p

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
  /-- Where a step of TCP gave IP a unit, nothing else passed TCP in it. -/
  alone : ∀ turn, row.step.kind = .tcp turn → ∀ unit ∈ ipCallsUnits row.step.calls,
    row.after.tcpEvents = row.before.tcpEvents ++ [.down (.unit unit.1 unit.2)]
  /-- A step with no native states has one model. -/
  still : row.step.kind.states = Option.none → row.after = row.before

/-- The rows of a run, one for each step, in order. Each model goes on from the one before it by what
was seen between them, and all of this together, in order, is `seen`. Link read no frame but in a step that
took one, and between two rows it gave a place away only for a neighbor heard of. -/
inductive PublicStepRows (p : PublicProfile) : List (PublicStepRow p) → PublicModel p → List (PublicObservation p) →
    PublicModel p → Prop
  | done {m next : PublicModel p} {seen : List (PublicObservation p)} (follows : m.Follows seen next)
      (unread : PublicObservation.Unread seen) (placed : LinkPlaced m next.linkLog) :
      PublicStepRows p [] m seen next
  | step {row : PublicStepRow p} {rows : List (PublicStepRow p)} {m next : PublicModel p}
      {until_ during later : List (PublicObservation p)} (follows : m.Follows until_ row.before)
      (made : row.before.Follows during row.after) (stands : row.Stands)
      (unread : (∃ frame, row.step.kind = .frame frame) ∨ PublicObservation.Unread (until_ ++ during))
      (placed : LinkPlaced m row.before.linkLog) (rest : PublicStepRows p rows row.after later next) :
      PublicStepRows p (row :: rows) m (until_ ++ (during ++ later)) next

/-- The step of `row` is the step of UDP that sent the datagram accepted under number `id`, which ended
as the `k`-th and went out as `wire`; no other ended in it. The step's one unit is this datagram's: its
request, with the accepted destination, source and ports, and these octets. It is the item of UDP's
history that finished as the `k`-th, and the next unit in IP's. If the datagram was accepted with the
permission to send from 0.0.0.0, native `prepare` answered it on the table the step started with, at
the clock it started at, with its permission, and `emit` wrote these octets and left the table the
step returned. -/
def PublicStepSent (p : PublicProfile) (row : PublicStepRow p) (k id : Nat) (wire : List U8) : Prop :=
  ∃ (turn : p.TransportTurn) (calls : List (IpCallAt p.R p.MB)) (send : PublicUdpSend)
    (request : fictionet_interface_datagrams.IpSend U32 Unit),
    row.step = ⟨.udp turn, calls⟩ ∧ k = row.before.ended.length ∧ row.after.ended = row.before.ended ++ [(id, .sent wire)] ∧
      ipCallsUnits calls = [(request, wire)] ∧
      row.after.transportUnits = row.before.transportUnits ++ [(request, wire)] ∧
      (row.after.accepted.map (·.accepted))[id]? = some send ∧
      (UdpOutcome.sent wire).Shown send (.written request wire) ∧
      (∃ crossed position, PublicUdpCrossing [] row.after.udp.log crossed ∧
        PublicUdpHistoryItem.FinishAt crossed k (.written request wire) position) ∧
      (send.check = .Unspecified → ∃ asked, request = asked.requested ∧
        PublicPermittedSend p turn.sockets.udp.udp turn.nextSockets.udp.udp row.before turn.iface.stack.last_now
          row.after.accepted asked wire id)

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
  | done follows unread placed =>
    cases then_ with
    | done then_ late placed' => exact .done (follows.trans then_) (unread.append late) (placed.trans follows.base placed')
    | step then_ made stands late placed' rest =>
      rw [← List.append_assoc]
      exact .step (follows.trans then_) made stands (late.imp_right fun late => by
        rw [List.append_assoc]; exact unread.append late) (placed.trans follows.base placed') rest
  | step follows made stands unread placed _ ih =>
    rw [List.append_assoc, List.append_assoc]
    exact .step follows made stands unread placed (ih then_)

/-- The row of one step. -/
theorem PublicStepRows.one {step : IpStepMade p.R p.MB p.TransportTurn} (follows : m.Follows seen next)
    (stands : PublicStepRow.Stands ⟨step, m, next⟩) (unread : PublicObservation.Unread seen) :
    PublicStepRows p [⟨step, m, next⟩] m seen next := by
  simpa only [List.nil_append, List.append_nil] using
    PublicStepRows.step (row := ⟨step, m, next⟩) (.refl m) follows stands (.inr unread) (.same rfl)
      (.done (.refl next) .nil (.same rfl))

/-- Steps with no native states of their own, with no model between them. Link read no frame in them, or the first took one. -/
theorem PublicStepRows.plain {steps : List (IpStepMade p.R p.MB p.TransportTurn)} (follows : m.Follows seen next)
    (others : ∀ step ∈ steps, step.kind.states = Option.none)
    (unread : (∃ step ∈ steps.head?, ∃ frame, step.kind = .frame frame) ∨ PublicObservation.Unread seen)
    (placed : LinkPlaced m next.linkLog) : PublicStepRows p (steps.map fun step => ⟨step, next, next⟩) m seen next := by
  induction steps generalizing m seen with
  | nil => exact .done follows (unread.resolve_left (by rintro ⟨_, first, _⟩; cases first)) placed
  | cons step rest ih =>
    have none_ := others step (List.mem_cons_self ..)
    rw [← List.append_nil seen]
    exact .step (during := []) (later := []) (row := ⟨step, next, next⟩) follows (.refl next)
      ⟨fun _ is_ => (nomatch none_.symm.trans is_),
        fun _ is_ => (nomatch none_.symm.trans (IpStepKind.states_of_turn is_)),
        fun _ is_ => (nomatch none_.symm.trans (congrArg IpStepKind.states is_)), fun _ => rfl⟩
      (unread.imp (fun ⟨_, first, took⟩ => Option.some.inj first ▸ took) (by rw [List.append_nil]; exact id)) placed
      (ih (.refl next) (fun one here => others one (List.mem_cons_of_mem _ here)) (.inr .nil) (.same rfl))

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
    (units : next.transportUnits = m.transportUnits) (ended : next.ended = m.ended)
    (accepted : m.accepted.map (·.accepted) <+: next.accepted.map (·.accepted))
    (unlinked : PublicObservation.links seen = []) : PublicStepsMade p [] m seen next :=
  ⟨by rw [owed]; exact .none _, .done follows (.of_links unlinked) placed, .none (by rw [units]; exact (List.append_nil _).symm)
    (ended ▸ List.prefix_rfl) accepted (not_sent_of_ended ended) (by simp)⟩

private theorem own_row {call : IpCallAt p.R p.MB} (follows : m.Follows seen next) (unread : PublicObservation.Unread seen)
    (placed : LinkPlaced m next.linkLog) : PublicStepRows p [⟨⟨.own, [call]⟩, m, m⟩] m seen next := by
  have row := PublicStepRows.plain (steps := [⟨.own, [call]⟩]) (.refl m) (by simp) (.inr .nil) (.same rfl)
  exact row.trans (.done follows unread placed)

/-- A public call that is one call of IP, which gives it no unit. -/
theorem PublicStepsMade.own {call : IpCallAt p.R p.MB} (follows : m.Follows seen next) (placed : LinkPlaced m next.linkLog)
    (calls : IpCallsRan [call] m.owed.ip next.owed.ip) (given : ipCallUnit call = Option.none)
    (units : next.transportUnits = m.transportUnits) (ended : next.ended = m.ended)
    (accepted : m.accepted.map (·.accepted) <+: next.accepted.map (·.accepted))
    (unlinked : PublicObservation.links seen = []) : PublicStepsMade p [⟨⟨.own, [call]⟩, m, m⟩] m seen next :=
  ⟨.own calls, own_row follows (.of_links unlinked) placed, .none (by
    have quiet : ipCallsUnits (ipCallsOf [(⟨.own, [call]⟩ : IpStepMade p.R p.MB p.TransportTurn)]) = [] := by
      rw [ipCallsOf_one]
      exact ipCallsUnits_none fun one here => by rw [List.mem_singleton.mp here]; exact given
    change _ = _ ++ ipCallsUnits (ipCallsOf [_])
    rw [units, quiet, List.append_nil]) (ended ▸ List.prefix_rfl) accepted (not_sent_of_ended ended) (by simp)⟩

#print axioms PublicStepsMade.trans
#print axioms PublicStepsMade.own

end StackGlue.Poll
