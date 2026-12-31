import StackProofs.Top.Glue.PollNetTraceUdpSendPush
import StackProofs.Top.Glue.PollNetTraceUdpRan
import StackProofs.Top.Glue.PollNetTraceCrossing
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept

/-! # A reached state after an accepted datagram

The UDP history goes on by the send, the ledger gets one row for it, queued, and the
other layers stay. No datagram that was accepted before changes its row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- What the call shows: the steps of the model and the events, no frame and no end. -/
def udpSendSeen (run : List RetainedUdpEvent) (added : PublicUdpLog) : List (PublicObservation p) :=
  run.map .udpStep ++ added.map .udp

section Seen

open PublicObservation

variable (run : List RetainedUdpEvent) (added : PublicUdpLog)

theorem udpSendSeen_udp : udpSteps (udpSendSeen (p := p) run added) = run ∧
    udps (udpSendSeen (p := p) run added) = added := by
  constructor <;> simp [udpSendSeen, udpSteps, udps, List.filterMap_map]

theorem udpSendSeen_others : linkSteps (udpSendSeen (p := p) run added) = [] ∧
    links (udpSendSeen (p := p) run added) = [] ∧ ipSteps (udpSendSeen (p := p) run added) = [] ∧
    ips (udpSendSeen (p := p) run added) = [] ∧ tcpSteps (udpSendSeen (p := p) run added) = [] ∧
    tcps (udpSendSeen (p := p) run added) = [] ∧ udpEnds (udpSendSeen (p := p) run added) = [] ∧
    deviceLinkFrames (udpSendSeen (p := p) run added) = [] ∧ device (udpSendSeen (p := p) run added) = [] ∧
    framesRead (udpSendSeen (p := p) run added) = [] ∧ framesOverLimit (udpSendSeen (p := p) run added) = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [udpSendSeen, linkSteps, links, ipSteps, ips, tcpSteps, tcps, udpEnds, deviceLinkFrames, device, framesRead,
      framesOverLimit]

end Seen

/-- A new row, queued, at the end of the ledger. -/
theorem UdpLedger.born {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    (ledger : UdpLedger accepted ended owing) (s : PublicUdpSend) (pos : Nat) (queue : PublicUdpOrdinalPosition)
    (holds : queue.Holds s) : UdpLedger (accepted ++ [publicUdpOrdinalBirth s pos queue]) ended owing := by
  have old : ∀ {id : Nat} {entry}, accepted[id]? = some entry →
      (accepted ++ [publicUdpOrdinalBirth s pos queue])[id]? = some entry := fun at_ => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_
  refine ⟨ledger.once, fun id outcome here => ?_, fun id here => ?_, fun id entry here => ?_, fun entry here => ?_,
    fun entry here => ?_⟩
  · obtain ⟨entry, at_, rest⟩ := ledger.ends id outcome here
    exact ⟨entry, old at_, rest⟩
  · obtain ⟨fresh, entry, at_, rest⟩ := ledger.owed id here
    exact ⟨fresh, entry, old at_, rest⟩
  · by_cases before : id < accepted.length
    · rw [List.getElem?_append_left before] at here
      exact ledger.stays id entry here
    · rw [List.getElem?_append_right (Nat.le_of_not_lt before)] at here
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? here)
      exact .inl ⟨rfl, rfl⟩
  · rcases List.mem_append.mp here with earlier | new
    · exact ledger.holds entry earlier
    · obtain rfl := List.mem_singleton.mp new
      rintro _ ⟨⟩
      exact holds
  · rcases List.mem_append.mp here with earlier | new
    · exact ledger.reports entry earlier
    · obtain rfl := List.mem_singleton.mp new
      intro _ owed; cases owed

/-- The report slot holds the same datagram's report. -/
theorem UdpOrdinaryOwing.born {UM U P Rows Addr : Type} {u : fictionet_layer_udp.Udp UM U P Rows Addr}
    {accepted : List PublicUdpOrdinalEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {owing : Option Nat}
    (owes : UdpOrdinaryOwing u accepted refusal owing) (new : PublicUdpOrdinalEntry) :
    UdpOrdinaryOwing u (accepted ++ [new]) refusal owing := by
  refine ⟨owes.slot, fun id here => ?_⟩
  obtain ⟨entry, at_, row⟩ := owes.row id here
  exact ⟨entry, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_, row⟩

/-- What the model sees of an accepted send crosses nothing below UDP. -/
private theorem send_items_lifted {items : List PublicUdpHistoryItem} {slot : Usize}
    {packet : Udp.Host.PendingSend} (which : items = [] ∨ items = publicUdpReadySendItems slot packet)
    {Ab' Rq' Ur' Rf' Q' A' : Type} (fa : _ → Ab') (fr : _ → Rq') (fu : _ → Ur') (ff : _ → Rf') (fq : _ → Q')
    (fx : _ → A') : came (items.map (Ev.lift fa fr fu ff fq fx)) = [] ∧ downs (items.map (Ev.lift fa fr fu ff fq fx)) = [] := by
  rcases which with rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem send_items_below {items : List PublicUdpHistoryItem} {slot : Usize}
    {packet : Udp.Host.PendingSend} (which : items = [] ∨ items = publicUdpReadySendItems slot packet) : arrivals items = [] ∧ faileds items = [] := by
  rcases which with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- It finishes no datagram. -/
private theorem send_items_finish {items : List PublicUdpHistoryItem} {slot : Usize}
    {packet : Udp.Host.PendingSend} (which : items = [] ∨ items = publicUdpReadySendItems slot packet) : ∀ item ∈ items, item.finish = none := by
  rcases which with rfl | rfl
  · intro _ here; cases here
  · intro item here
    simp only [publicUdpReadySendItems, List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl <;> rfl

/-- No SEND comes back in the call. -/
private theorem UdpTooLongTold.born {UM U P Rows Addr : Type} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {accepted : List PublicUdpOrdinalEntry} {log added : PublicUdpLog} {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    (told : UdpTooLongTold u accepted log ended owing) {s : PublicUdpSend} (events : UdpSendEvents s added)
    (slot : u'.send_error = u.send_error) (new : PublicUdpOrdinalEntry) :
    UdpTooLongTold u' (accepted ++ [new]) (log ++ added) ended owing := by
  simpa using told.goes (ends := []) (owing' := owing) events.crossed
    (fun why here => by rcases events.model with none_ | ready <;> simp_all [publicUdpReadySendItems])
    (List.map_append ..) rfl (by rw [slot]) fun _ id owed => owed.imp_right fun ⟨entry, read, some_⟩ =>
      ⟨entry, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1).trans read, some_⟩

/-- The model after the datagram `s` was queued, last on its row, at `pos`. -/
abbrev PublicModel.udpQueued (model : PublicModel p) (s : PublicUdpSend) (pos : Nat) (run : List RetainedUdpEvent)
    (added : PublicUdpLog) (queue : PublicUdpOrdinalPosition) : PublicModel p :=
  { model with
    udp := { model.udp with
      ordinary := model.udp.ordinary ++ run
      log := model.udp.log ++ added
      entries := model.udp.entries ++ queue.sourceEntry.toList }
    accepted := model.accepted ++ [publicUdpOrdinalBirth s pos queue] }

/-- A call on the UDP table that queued the datagram `s` last on its row, at `pos`. -/
theorem PublicReached.udpAccepted {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (table : UdpSocketOccupiedTable p.udp next model.udpRows) (rooms : UdpRoomsMade p.udp next)
    (slot : UdpCallKept before.sockets.udp next) (s : PublicUdpSend) (pos : Nat)
    (accepted : ∀ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.udpRows before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged
        model.udp.entries model.udp.refusal →
      ∃ run added queue, UdpSendAccepted p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.udpRows next.udp model.udp s pos tagged run added queue)
    (ip : call.IpSteps [] := by exact rfl) :
    ∃ run added queue, UdpSendEvents s added ∧ queue.Holds s ∧
      call.Valid p model (model.udpQueued s pos run added queue) (udpSendSeen run added) ∧
      PublicReached p (before.withUdp next) (model.udpQueued s pos run added queue) := by
  obtain ⟨⟨⟨logged, _⟩, _, _, _⟩, ⟨q, tagged, st, ordinals⟩, ledger, _⟩ := reached.udp
  obtain ⟨run, added, queue, events, row, fifo, last, holds, fresh, q', st'⟩ := accepted q tagged st
  have kept : UdpLedgerKept model.accepted (model.accepted ++ [publicUdpOrdinalBirth s pos queue]) :=
    .born _ s fifo (by rw [places_length, ordinals.sources, ordinals.ordinary, row, last])
  let history : PublicSourceHistory := { model.udp with
    ordinary := model.udp.ordinary ++ run, log := model.udp.log ++ added
    entries := model.udp.entries ++ queue.sourceEntry.toList }
  have log : history.log.model = model.udp.log.model ++ added.model := PublicUdpLog.model_append _ _
  have lookups : history.log.lookups = model.udp.log.lookups := by
    change PublicUdpLog.lookups (model.udp.log ++ added) = _
    rw [PublicUdpLog.lookups_append, events.lookups, List.append_nil]
  have sends : history.log.sends = model.udp.log.sends ++ [s] := by
    change PublicUdpLog.sends (model.udp.log ++ added) = _
    rw [PublicUdpLog.sends_append, events.sends]
  rw [← log] at st'
  have aligned := ordinals.born (after := history) s pos queue rfl rfl sends
  have rows : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.udpRows
      { before.sockets with udp := next } := by
    refine ⟨?_, _, _, st'⟩
    rw [lookups]
    intro e here hop some_
    rcases List.mem_append.mp here with old | new
    · exact logged e old hop some_
    · rw [fresh e (Option.mem_toList.mp new)] at some_; cases some_
  obtain ⟨linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, deviceFrames, none_, read, over⟩ :=
    udpSendSeen_others (p := p) run added
  refine ⟨run, added, queue, events, holds, .stepless ?_ (none_ ▸ device) ip rfl rfl rfl rfl
      (by rw [List.map_append]; exact List.prefix_append ..) links ?_ ?_ ?_ ?_,
    reached.of_same_link rfl rfl rfl { reached.lower with } reached.tcp
      ⟨rows.carrier table aligned.source_positions, ⟨q', _, st', aligned⟩,
        ledger.imp fun _ held => ⟨held.1.born s pos queue holds, (held.2.1.kept slot).born _, held.2.2.born events slot.1 _⟩, rooms,
        kept.order reached.udp.order⟩ ?_
      reached.synced⟩
  · obtain ⟨udpSteps, udps⟩ := udpSendSeen_udp (p := p) run added
    constructor <;> try exact kept
    all_goals simp only [linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, udpSteps, udps, List.append_nil]
    exact UdpRowsMade.same
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [udpSendSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · obtain ⟨lower, ip, tcp, _, stays, crossed, H, below, written, linked, merge, answered⟩ := reached.crossed
    refine ⟨lower, ip, tcp, st'.kept.toKept, stays, _, _, events.crossed below,
        (written.quiet (send_items_finish events.model)).born _, ?_,
      .second added.model merge
      (fun b here => by rw [(send_items_below events.model).1] at here; cases here) (send_items_below events.model).2,
      answered.on_second (send_items_lifted events.model _ _ _ _ _ _)⟩
    constructor
    · rw [linked.1, came_append, (send_items_lifted events.model _ _ _ _ _ _).1, List.append_nil]
    · rw [linked.2, downs_append, (send_items_lifted events.model _ _ _ _ _ _).2, List.append_nil]

end StackGlue.Poll
