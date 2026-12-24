import StackProofs.Acceptance.Rules
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollNetTraceCrossing

/-! # The records of a model

`RecordsOf m r` says that `r`, the records the text of the whole-stack statement speaks of, are the histories the
model `m`
holds: nothing is chosen. Six of the nine are the model's own lists. The other three are the same events
in the text's types:

* Link's log: the model writes a setting as an event of its own (`LinkConfigEv`), the text as a
  `LinkEvent`. `linkEventOf` reads one as the other. The text's `.dropped` has no event in the model, so
  no record made here holds one.
* UDP's log: the model keeps one list of all UDP did (`PublicUdpLog`). `UdpItemsOf` reads it in order:
  an accepted send is the text's `.accepted`, an item of the ordinary run is `.ordinary`, and what
  passed UDP's sides for a datagram outside that run is `.apart`. It has one case for each case of
  `PublicUdpCrossing`, which is how the model itself says what crossed.
* The ends of the datagrams: the model's `UdpOutcome` is the text's `Outcome`, case for case.

A run through public calls cannot see the model's logs, so no run checks this map. The two readings that
are not the model's own lists rest on these:
* `datagramOf.permitted` (the source check `.Unspecified`): the model's own theorems say the same of an
  accepted send: `PublicSourceOccurrence.Sends.permitted` (`PollNetTraceUdpLedger.lean`,
  `occ.initializing = true ↔ send.check = .Unspecified`), `UdpOutcome.Shown.sent` (`PollNetTraceUdpEnds.lean`,
  `request.initializing = true ↔ send.check = .Unspecified`) and `BootstrapUdpOccurrence.Sends.check`.
* `linkEventOf`: by reading `LinkConfigStep` (LinkLayer.Top.Form.Rule) beside `LinkStep`
  (Acceptance/LinkRules.lean) case by case. No theorem relates the two rule objects (the table's L3).

AT THE START the whole Link log would not give the empty records of `Replay.nil`, so `RecordsOf` takes the
number `n` of the constructor's Link events and reads the log after them. That the Link rules say of the
log without those events what they say of it with them is a Link fact (L2, asked of LINK_PROOF); every
clause that reads `r.linkLog` waits for it. What the model holds at the start: the model of a made network has
on its Link log the clock events of the constructor's advance to the time it was made at
(`configuredLinkBundlePack_of_iface_new`, `linkConfigBundlePack_of_new`: `es_tick.map .normal`), and
`linkEventOf` reads each as a `.rule`. `InitialModel` says nothing of `linkLog`, `tcpLog` or
`udp.ordinary`.

NOT PROVED here: that `UdpItemsOf` gives one list only for a log (part 3 proves it of
`PublicUdpCrossing`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- Link's event as the text writes it. A call that gives or takes an address has a case of its own
in the text, also when the model logged it among Link's own events. -/
def linkEventOf : LinkConfigEv → LinkEvent
  | .normal (.address4 asked) => .address4 asked
  | .normal (.request t asked own reports) => .address6 t asked own reports
  | .normal e => .rule e
  | .directAddress4 asked => .address4 asked
  | .directSetIpv4Broadcasts all => .broadcasts all
  | .directRequest6 t asked own reports => .address6 t asked own reports
  | .directSetAddress address => .station ⟨address.hw, address.mac, address.individual⟩
  | .directLearn4 address mac _ => .neighbour (FictionetSpec.Ip.natBytes 4 address.val) (mac.val.map _root_.Link.ofWire)

/-- How a datagram ended. -/
def outcomeOf : UdpOutcome → Outcome
  | .sent wire => .sent wire
  | .reported why => .reported why
  | .refused why => .refused why

/-- The datagram of an accepted send. It goes from 0.0.0.0 by the permission when the source check it
was queued with says so. -/
def datagramOf (sent : PublicUdpSend) : Datagram where
  slot := sent.slot
  to_ := sent.to_
  srcPort := sent.srcPort
  data := sent.data
  hop := sent.hop
  df := sent.df
  source := sent.source
  permitted := match sent.check with
    | .Unspecified => true
    | _ => false

/-- The items of UDP's log, in order. Each case but `accepted` and `quiet` is the case of the same
name of `PublicUdpCrossing`, and adds what that one says crossed. -/
inductive UdpItemsOf : PublicUdpLog → List UdpItem → Prop where
  | nil : UdpItemsOf [] []
  | accepted {log : PublicUdpLog} {items : List UdpItem} (sent : PublicUdpSend) (before : UdpItemsOf log items) :
      UdpItemsOf (log ++ [.send sent]) (items ++ [.accepted (datagramOf sent)])
  | model {log : PublicUdpLog} {items : List UdpItem} (item : PublicUdpHistoryItem) (before : UdpItemsOf log items) :
      UdpItemsOf (log ++ [.model item]) (items ++ [.ordinary item])
  | wrote {log : PublicUdpLog} {items : List UdpItem} {event : PublicSourceEvent}
      {occ : PublicSourceOccurrence} {source : addresses.Address} {wire : List U8}
      {request : fictionet_interface_datagrams.IpSend U32 Unit}
      (reads : event.wrote = some (occ, source, wire)) (asks : occ.Asks source request)
      (length : wire.length = request.payload.val) (before : UdpItemsOf log items) :
      UdpItemsOf (log ++ [.source event]) (items ++ [.apart (.down (.unit request wire))])
  | refused {log : PublicUdpLog} {items : List UdpItem} {selected event : PublicSourceEvent}
      {occ : PublicSourceOccurrence} {source : addresses.Address} {why : fictionet_interface_datagrams.SendRefusal}
      {request : fictionet_interface_datagrams.IpSend U32 Unit}
      (selects : selected.selects = some (occ, source)) (reads : event.refusedBelow = some (occ, why))
      (asks : occ.Asks source request) (before : UdpItemsOf log items) :
      UdpItemsOf (log ++ [.source selected, .source event])
        (items ++ [.apart (.down (.request request)), .apart (.unsent why)])
  | later {log : PublicUdpLog} {items : List UdpItem} {occ : PublicSourceOccurrence}
      {source : addresses.Address} {clock : Nat} (before : UdpItemsOf log items) :
      UdpItemsOf (log ++ [.source (.deferred occ source clock)]) (items ++ [.apart (.deferred clock)])
  | waits {log : PublicUdpLog} {items : List UdpItem} {occ : PublicSourceOccurrence}
      {source : addresses.Address} {hop : U64} (before : UdpItemsOf log items) :
      UdpItemsOf (log ++ [.lookup (.waits occ source hop)]) (items ++ [.apart (.waiting hop.val)])
  | expired {log : PublicUdpLog} {items : List UdpItem} {event : PublicSourceEvent}
      {occ : PublicSourceOccurrence} {hop : U64}
      (reads : event.refusedBelow = some (occ, .AddressUnreachable6)) (before : UdpItemsOf log items) :
      UdpItemsOf (log ++ [.source event, .lookup (.refused occ hop)]) items
  | passedUp {log : PublicUdpLog} {items : List UdpItem} {event : PublicSourceEvent} {report}
      (reads : event.passedUp = some report) (before : UdpItemsOf log items) :
      UdpItemsOf (log ++ [.source event]) (items ++ [.apart (.up (.record report))])
  /-- What passed nothing and is no send: a check, a SEND selected for which the device had no
  room, and a lookup that failed. -/
  | quiet {log : PublicUdpLog} {items : List UdpItem} {event : PublicUdpEvent}
      (quiet : match event with
        | .send _ | .model _ | .lookup (.waits ..) | .lookup (.refused ..) | .source (.deferred ..) => False
        | .source e => e.wrote = none ∧ e.refusedBelow = none ∧ e.passedUp = none
        | _ => True)
      (before : UdpItemsOf log items) : UdpItemsOf (log ++ [event]) items

/-- `r` is what the model `m` holds, but for the first `n` events of its Link log: the clock events of
the constructor's advance, which the text's records do not have. `n` is fixed when the network is made. -/
structure RecordsOf {p : PublicProfile} (n : Nat) (m : PublicModel p) (r : Records) : Prop where
  started : n ≤ m.linkLog.length
  linkLog : r.linkLog = (m.linkLog.drop n).map linkEventOf
  linkEvents : r.linkEvents = m.linkEvents
  ipLog : r.ipLog = m.ipLog
  ipEvents : r.ipEvents = m.ipEvents
  tcpLog : r.tcpLog = m.tcpLog
  tcpEvents : r.tcpEvents = m.tcpEvents
  udpRun : r.udpRun = m.udp.ordinary
  udpLog : UdpItemsOf m.udp.log r.udpLog
  ended : r.ended = m.ended.map fun e => (e.1, outcomeOf e.2)

/-! ## What the items show -/

/-- What passed UDP's sides in the items is what the model says crossed, for a log whose ordinary run
holds no datagram IP gave and UDP left untaken (`PublicUdpCrossing.taken`: every log that crossed is
one). -/
theorem UdpItemsOf.crossing {log : PublicUdpLog} {items : List UdpItem} (reads : UdpItemsOf log items)
    (taken : ∀ b : UdpLayerSim.Bl, .offered b ∉ log.model) :
    PublicUdpCrossing log (passedIn items) := by
  induction reads with
  | nil => exact .nil
  | accepted sent _ ih =>
    have prior := fun b here => taken b (by rw [PublicUdpLog.model_append]; exact List.mem_append_left _ here)
    simpa [passedIn] using (ih prior).inside (event := .send sent) trivial
  | model item _ ih =>
    have prior := fun b here => taken b (by rw [PublicUdpLog.model_append]; exact List.mem_append_left _ here)
    simpa [passedIn] using (ih prior).model item fun b is => taken b (by subst is; simp [PublicUdpLog.model])
  | wrote reads asks length _ ih =>
    have prior := fun b here => taken b (by rw [PublicUdpLog.model_append]; exact List.mem_append_left _ here)
    simpa [passedIn] using (ih prior).wrote reads asks length
  | refused selects reads asks _ ih =>
    have prior := fun b here => taken b (by rw [PublicUdpLog.model_append]; exact List.mem_append_left _ here)
    simpa [passedIn] using (ih prior).refused selects reads asks
  | later _ ih =>
    have prior := fun b here => taken b (by rw [PublicUdpLog.model_append]; exact List.mem_append_left _ here)
    simpa [passedIn] using (ih prior).later
  | waits _ ih =>
    have prior := fun b here => taken b (by rw [PublicUdpLog.model_append]; exact List.mem_append_left _ here)
    simpa [passedIn] using (ih prior).waits
  | expired reads _ ih =>
    have prior := fun b here => taken b (by rw [PublicUdpLog.model_append]; exact List.mem_append_left _ here)
    exact (ih prior).expired reads
  | passedUp reads _ ih =>
    have prior := fun b here => taken b (by rw [PublicUdpLog.model_append]; exact List.mem_append_left _ here)
    simpa [passedIn] using (ih prior).passedUp reads
  | @quiet _ _ event quiet _ ih =>
    have prior := fun b here => taken b (by rw [PublicUdpLog.model_append]; exact List.mem_append_left _ here)
    refine (ih prior).inside (event := event) ?_
    cases event with
    | send _ => exact quiet.elim
    | model _ => exact quiet.elim
    | source e => cases e <;> first | exact quiet.elim | exact quiet
    | lookup e => cases e <;> first | exact quiet.elim | trivial

/-- The datagrams accepted in the items are the sends of the log, in order. -/
theorem UdpItemsOf.accepted_eq {log : PublicUdpLog} {items : List UdpItem} (reads : UdpItemsOf log items) :
    acceptedIn items = log.sends.map datagramOf := by
  induction reads with
  | nil => rfl
  | @quiet _ _ event quiet _ ih =>
    cases event with
    | send _ => exact quiet.elim
    | _ => simpa [PublicUdpLog.sends] using ih
  | _ => simp_all [acceptedIn, PublicUdpLog.sends]

/-- The ordinary items are the ones the model's reading reads. -/
theorem UdpItemsOf.ordinary_eq {log : PublicUdpLog} {items : List UdpItem} (reads : UdpItemsOf log items) :
    ordinaryIn items = log.model := by
  induction reads with
  | nil => rfl
  | @quiet _ _ event quiet _ ih =>
    cases event with
    | model _ => exact quiet.elim
    | _ => simpa [PublicUdpLog.model] using ih
  | _ => simp_all [ordinaryIn, PublicUdpLog.model]

/-- Every log has its items: the model's own account of what crossed gives them. -/
theorem UdpItemsOf.of_crossing {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing log crossed) : ∃ items, UdpItemsOf log items ∧ passedIn items = crossed := by
  induction crossing with
  | nil => exact ⟨[], .nil, rfl⟩
  | model item _ _ ih =>
    obtain ⟨items, before, rfl⟩ := ih
    exact ⟨_, before.model item, by simp [passedIn]⟩
  | wrote reads asks length _ ih =>
    obtain ⟨items, before, rfl⟩ := ih
    exact ⟨_, before.wrote reads asks length, by simp [passedIn]⟩
  | refused selects reads asks _ ih =>
    obtain ⟨items, before, rfl⟩ := ih
    exact ⟨_, before.refused selects reads asks, by simp [passedIn]⟩
  | later _ ih =>
    obtain ⟨items, before, rfl⟩ := ih
    exact ⟨_, before.later, by simp [passedIn]⟩
  | waits _ ih =>
    obtain ⟨items, before, rfl⟩ := ih
    exact ⟨_, before.waits, by simp [passedIn]⟩
  | expired reads _ ih =>
    obtain ⟨items, before, rfl⟩ := ih
    exact ⟨_, before.expired reads, rfl⟩
  | passedUp reads _ ih =>
    obtain ⟨items, before, rfl⟩ := ih
    exact ⟨_, before.passedUp reads, by simp [passedIn]⟩
  | @inside _ _ event quiet _ ih =>
    obtain ⟨items, before, rfl⟩ := ih
    cases event with
    | send sent => exact ⟨_, before.accepted sent, by simp [passedIn]⟩
    | model _ => exact quiet.elim
    | source e =>
      refine ⟨_, before.quiet (event := .source e) ?_, rfl⟩
      cases e <;> first | exact quiet.elim | exact quiet
    | lookup e =>
      refine ⟨_, before.quiet (event := .lookup e) ?_, rfl⟩
      cases e <;> first | exact quiet.elim | trivial

/-- The items of a log and then those of what was logged after it. -/
theorem UdpItemsOf.append {log added : PublicUdpLog} {items more : List UdpItem} (before : UdpItemsOf log items)
    (after : UdpItemsOf added more) : UdpItemsOf (log ++ added) (items ++ more) := by
  induction after with
  | nil => simpa using before
  | accepted sent _ ih => simpa [List.append_assoc] using ih.accepted sent
  | model item _ ih => simpa [List.append_assoc] using ih.model item
  | wrote reads asks length _ ih => simpa [List.append_assoc] using ih.wrote reads asks length
  | refused selects reads asks _ ih => simpa [List.append_assoc] using ih.refused selects reads asks
  | later _ ih => simpa [List.append_assoc] using ih.later
  | waits _ ih => simpa [List.append_assoc] using ih.waits
  | expired reads _ ih => simpa [List.append_assoc] using ih.expired reads
  | passedUp reads _ ih => simpa [List.append_assoc] using ih.passedUp reads
  | quiet quiet _ ih => simpa [List.append_assoc] using ih.quiet quiet

/-! ## The records of a call -/

/-- What a call added to the records: what was seen in it, with the items of what UDP logged. -/
def recordsSeen {p : PublicProfile} (seen : List (PublicObservation p)) (udpLog : List UdpItem) : Records where
  linkLog := (PublicObservation.linkSteps seen).map linkEventOf
  linkEvents := PublicObservation.links seen
  ipLog := PublicObservation.ipSteps seen
  ipEvents := PublicObservation.ips seen
  tcpLog := PublicObservation.tcpSteps seen
  tcpEvents := PublicObservation.tcps seen
  udpRun := PublicObservation.udpSteps seen
  udpLog := udpLog
  ended := (PublicObservation.udpEnds seen).map fun e => (e.1, outcomeOf e.2)

/-- The records of the model after a call are the records before it and what the call added. -/
theorem RecordsOf.and {p : PublicProfile} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {n : Nat} {r : Records} {more : List UdpItem} (before : RecordsOf n m r) (follows : m.Follows seen next)
    (items : UdpItemsOf (PublicObservation.udps seen) more) : RecordsOf n next (r.and (recordsSeen seen more)) where
  started := by rw [follows.linkLog, List.length_append]; exact Nat.le_add_right_of_le before.started
  linkLog := by
    rw [follows.linkLog, List.drop_append_of_le_length before.started]
    simp [Records.and, recordsSeen, before.linkLog]
  linkEvents := by simp [Records.and, recordsSeen, follows.linkEvents, before.linkEvents]
  ipLog := by simp [Records.and, recordsSeen, follows.ipLog, before.ipLog]
  ipEvents := by simp [Records.and, recordsSeen, follows.ipEvents, before.ipEvents]
  tcpLog := by simp [Records.and, recordsSeen, follows.tcpLog, before.tcpLog]
  tcpEvents := by simp [Records.and, recordsSeen, follows.tcpEvents, before.tcpEvents]
  udpRun := by simp [Records.and, recordsSeen, follows.udpRun, before.udpRun]
  udpLog := by
    rw [follows.udpLog]
    exact before.udpLog.append items
  ended := by simp [Records.and, recordsSeen, follows.ended, before.ended]

end StackAccept
