import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull

/-! # What UDP passed to IP, with the datagrams outside the ordinary run

`PublicUdpLog.model` has the items of the ordinary run alone. A wildcard or a
datagram from a named source also goes down to IP, and IP takes it. So the list that
crossed the boundary has both: `PublicUdpCrossing` reads it off the one log. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- `request` is the SEND UDP makes of `occ` from `source`: every field of it. So there
is only one. -/
structure PublicSourceOccurrence.Asks (occ : PublicSourceOccurrence) (source : addresses.Address)
    (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop where
  source : request.source = source
  destination : request.destination = occ.remote
  protocol : request.protocol = fictionet_layer_udp.PROTOCOL
  tos : request.tos = 0#u8
  hop : request.hop_limit = occ.hop
  df : request.df_mode = occ.df
  options : request.options = occ.options
  payload : request.payload.val = 8 + occ.payload.length
  receiver : request.receiver_limit = none
  initializing : request.initializing = occ.initializing

theorem PublicSourceOccurrence.Asks.unique {occ : PublicSourceOccurrence} {source : addresses.Address}
    {a b : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} (left : occ.Asks source a) (right : occ.Asks source b) :
    a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := left
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := right
  cases a; cases b
  simp_all only [fictionet_interface_datagrams.IpSend.mk.injEq, true_and, and_true]
  exact UScalar.eq_of_val_eq (a8.trans b8.symm)

/-- `prepare` gave the SEND of the entry to IP, from this source. -/
def PublicSourceEvent.selects : PublicSourceEvent → Option (PublicSourceOccurrence × addresses.Address)
  | .wildcard (.prepareSelectSource occ source) => some (.wildcard occ, source)
  | .named (.select occ) => some (.named occ, occ.source)
  | .bootstrap (.select occ) => some (.bootstrap occ, bootstrapUdpZero)
  | _ => none

/-- UDP wrote the datagram. -/
def PublicSourceEvent.wrote : PublicSourceEvent → Option (PublicSourceOccurrence × addresses.Address × List U8)
  | .wildcard (.emitReachedSource occ source wire) => some (.wildcard occ, source, wire)
  | .named (.emit occ wire) => some (.named occ, occ.source, wire)
  | .bootstrap (.emit occ wire) => some (.bootstrap occ, bootstrapUdpZero, wire)
  | _ => none

/-- The entry left its queue for a refusal that is owed. -/
def PublicSourceEvent.refusedBelow :
    PublicSourceEvent → Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)
  | .wildcard (.unsentRefusal occ why) => some (.wildcard occ, why)
  | .named (.unsent occ why) => some (.named occ, why)
  | .bootstrap (.unsent occ why) => some (.bootstrap occ, why)
  | _ => none

/-- The report a source event passed from UDP to the socket set. -/
def PublicSourceEvent.passedUp : PublicSourceEvent → Option Ab
  | .wildcard (.drainUnsentRefusal _ _ report) => some report
  | .refuseWildcard occ _ why => some (.Unsent occ.slot why occ.remote)
  | .named (.refuse occ why) => some (.Unsent occ.slot why occ.remote)
  | .bootstrap (.refuse occ why) => some (.Unsent occ.slot why (.V4 occ.remote))
  | .named (.report occ why) => some (.IpResult (some occ.slot) (.Refused why))
  | .bootstrap (.report occ why) => some (.IpResult (some occ.slot) (.Refused why))
  | _ => none

/-- `request` is the SEND IP is asked for the accepted datagram `send`: every field of it. A source left to
the interface is one of the host's, never the unspecified address. -/
structure PublicUdpSend.Asked (send : PublicUdpSend) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) :
    Prop where
  destination : request.destination = send.to_.remote.address
  source : (toAddress send.source).zero = false → request.source = send.source
  permitted : request.initializing = true ↔ send.check = .Unspecified
  /-- Under the permission it goes from 0.0.0.0. -/
  acquiring : request.initializing = true → request.source = bootstrapUdpZero ∧ send.source = bootstrapUdpZero
  nonzero : request.initializing = false → (toAddress request.source).zero = false
  protocol : request.protocol = fictionet_layer_udp.PROTOCOL
  tos : request.tos = 0#u8
  hop : request.hop_limit = send.hop
  df : request.df_mode = send.df
  options : request.options = send.count
  payload : request.payload.val = 8 + send.payload.length
  receiver : request.receiver_limit = none

/-- What UDP passed when it was done with a datagram. -/
inductive UdpFinish where
  /-- The SEND it made of IP, and the octets. -/
  | written (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (wire : List U8)
  /-- IP's refusal, or a lookup that failed, handed up for the row `row`. -/
  | result (row : Usize) (why : fictionet_interface_datagrams.SendRefusal)
  /-- UDP's own refusal, handed up for the row `row`: the datagram was for `destination`. -/
  | refused (row : Usize) (why : fictionet_interface_datagrams_with_ports.SendRefusal)
      (destination : addresses.Address)

def udpReportFinish : Ab → Option UdpFinish
  | .IpResult (some row) (.Refused why) => some (.result row why)
  | .Unsent row why destination => some (.refused row why destination)
  | _ => none

/-- A report comes as a record when a poll pulls, and as an answer when the slow sync
does. -/
def PublicUdpHistoryItem.finish : PublicUdpHistoryItem → Option UdpFinish
  | .down (.unit request wire) => some (.written request wire)
  | .up (.record report) | .up (.answer (.inl (.inr (.pulled (.Up report))))) => udpReportFinish report
  | _ => none

/-- The ordinary run may pass the item after `crossed`: UDP leaves no datagram IP gives it untaken, and refuses only one that came.
-/
@[simp] def PublicUdpHistoryItem.CrossesAfter (crossed : List PublicUdpHistoryItem) : PublicUdpHistoryItem → Prop
  | .offered _ => False
  | .down (.refusal why) => ∃ b, .below b ∈ crossed ∧ TcpProtoSpec.HostCalls.tcpBack why b
  | _ => True

theorem PublicUdpHistoryItem.CrossesAfter.behind {crossed : List PublicUdpHistoryItem} {item : PublicUdpHistoryItem}
    (crosses : item.CrossesAfter crossed) (before : List PublicUdpHistoryItem) : item.CrossesAfter (before ++ crossed) := by
  unfold CrossesAfter at *
  split <;> simp_all
  exact crosses.imp fun _ came => ⟨.inr came.1, came.2⟩

/-- So for the items one after the other. -/
@[simp] def CrossAfter (crossed : List PublicUdpHistoryItem) : List PublicUdpHistoryItem → Prop
  | [] => True
  | item :: rest => item.CrossesAfter crossed ∧ CrossAfter (crossed ++ [item]) rest

/-- `crossed` is what passed between IP and UDP, and from UDP to the sockets, while UDP
logged `log`, in order. The items of the ordinary run are there as they are, each one that may
pass there (`CrossesAfter`). A datagram
outside that run passes a unit, a refused request, a "later" or a report, each tied to
the log events of the one native call that passed it. `old` are the datagrams accepted before the
log began: a request IP refused is that of one accepted before it. -/
inductive PublicUdpCrossing (old : List PublicUdpSend) : PublicUdpLog → List PublicUdpHistoryItem → Prop where
  | nil : PublicUdpCrossing old [] []
  | model {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} (item : PublicUdpHistoryItem)
      (crosses : item.CrossesAfter crossed) (before : PublicUdpCrossing old log crossed) :
      PublicUdpCrossing old (log ++ [.model item]) (crossed ++ [item])
  | wrote {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {event : PublicSourceEvent}
      {occ : PublicSourceOccurrence} {source : addresses.Address} {wire : List U8}
      {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
      (reads : event.wrote = some (occ, source, wire)) (asks : occ.Asks source request)
      (length : wire.length = request.payload.val) (before : PublicUdpCrossing old log crossed) :
      PublicUdpCrossing old (log ++ [.source event]) (crossed ++ [.down (.unit request wire)])
  /-- IP or Link refused the SEND this call selected. -/
  | refused {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {selected event : PublicSourceEvent}
      {occ : PublicSourceOccurrence} {source : addresses.Address} {why : fictionet_interface_datagrams.SendRefusal}
      {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
      (selects : selected.selects = some (occ, source)) (reads : event.refusedBelow = some (occ, why))
      (asks : occ.Asks source request) (sent : ∃ send ∈ old ++ log.sends, send.Asked request)
      (before : PublicUdpCrossing old log crossed) :
      PublicUdpCrossing old (log ++ [.source selected, .source event])
        (crossed ++ [.down (.request request), .unsent why])
  /-- IP or Link answered "later" to the SEND this call selected. -/
  | later {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {occ : PublicSourceOccurrence}
      {source : addresses.Address} {clock : Nat} (before : PublicUdpCrossing old log crossed) :
      PublicUdpCrossing old (log ++ [.source (.deferred occ source clock)]) (crossed ++ [.deferred clock])
  /-- The lookup that answer named. -/
  | waits {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {occ : PublicSourceOccurrence}
      {source : addresses.Address} {hop : U128} (before : PublicUdpCrossing old log crossed) :
      PublicUdpCrossing old (log ++ [.lookup (.waits occ source hop)]) (crossed ++ [.waiting hop.val])
  /-- The lookup it waited for had failed. IP was asked nothing. -/
  | expired {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {event : PublicSourceEvent}
      {occ : PublicSourceOccurrence} {hop : U128}
      (reads : event.refusedBelow = some (occ, .AddressUnreachable6)) (before : PublicUdpCrossing old log crossed) :
      PublicUdpCrossing old (log ++ [.source event, .lookup (.refused occ hop)]) crossed
  | passedUp {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {event : PublicSourceEvent} {report : Ab}
      (reads : event.passedUp = some report) (ends : (udpReportFinish report).isSome)
      (before : PublicUdpCrossing old log crossed) :
      PublicUdpCrossing old (log ++ [.source event]) (crossed ++ [.up (.record report)])
  /-- What passed nothing: a send the application made, a check, a SEND
  selected for which the device had no room, and a lookup that failed. -/
  | inside {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {event : PublicUdpEvent}
      (quiet : match event with
        | .model _ | .lookup (.waits ..) | .lookup (.refused ..) | .source (.deferred ..) => False
        | .source e => e.wrote = none ∧ e.refusedBelow = none ∧ e.passedUp = none
        | _ => True)
      (before : PublicUdpCrossing old log crossed) : PublicUdpCrossing old (log ++ [event]) crossed

/-- An item of the ordinary run is among what passed. -/
theorem PublicUdpCrossing.model_mem {old : List PublicUdpSend} {log : PublicUdpLog}
    {crossed : List PublicUdpHistoryItem} {item : PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing old log crossed) (here : .model item ∈ log) :
    item ∈ crossed := by
  induction crossing with
  | nil => cases here
  | _ => grind

/-- Items of the ordinary run cross as they are. -/
theorem PublicUdpCrossing.items {old : List PublicUdpSend} {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem}
    (before : PublicUdpCrossing old log crossed) (items : List PublicUdpHistoryItem)
    (cross : CrossAfter crossed items) :
    PublicUdpCrossing old (log ++ items.map .model) (crossed ++ items) := by
  induction items generalizing log crossed with
  | nil => simpa using before
  | cons item rest ih =>
    simpa [List.append_assoc] using ih (before.model item cross.1) cross.2

/-- What IP handed UDP, the ordinary run logged. -/
theorem PublicUdpCrossing.came {old : List PublicUdpSend} {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {b : Bl}
    (crossing : PublicUdpCrossing old log crossed) (here : .below b ∈ crossed) : .model (.below b) ∈ log := by
  induction crossing with
  | nil => cases here
  | _ => grind

/-- Items that may pass after `crossed` may pass after any list with what IP handed UDP in it. -/
theorem CrossAfter.mono {crossed other : List PublicUdpHistoryItem} (sub : ∀ b, .below b ∈ crossed → .below b ∈ other)
    {items : List PublicUdpHistoryItem} (cross : CrossAfter crossed items) : CrossAfter other items := by
  induction items generalizing crossed other with
  | nil => trivial
  | cons item rest ih =>
    refine ⟨?_, ih (fun b here => ?_) cross.2⟩
    · have crosses := cross.1
      unfold PublicUdpHistoryItem.CrossesAfter at *
      split <;> simp_all
      exact crosses.imp fun b came => ⟨sub b came.1, came.2⟩
    · exact List.mem_append.mpr ((List.mem_append.mp here).imp_left (sub b))

/-- UDP leaves no datagram IP gives it untaken. -/
theorem PublicUdpCrossing.taken {old : List PublicUdpSend} {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing old log crossed) (b : Bl) : .offered b ∉ log.model := by
  induction crossing with
  | nil => exact List.not_mem_nil
  | model item crosses _ ih =>
    rw [PublicUdpLog.model_append]
    exact fun here => (List.mem_append.mp here).elim ih fun new => by cases List.mem_singleton.mp new; exact crosses
  | inside quiet _ ih =>
    rename_i event _
    rw [PublicUdpLog.model_append]
    refine fun here => (List.mem_append.mp here).elim ih fun new => ?_
    cases event with
    | model _ => exact quiet
    | _ => cases new
  | _ =>
    rename_i ih
    rw [PublicUdpLog.model_append]
    exact fun here => (List.mem_append.mp here).elim ih fun new => nomatch new

/-- A datagram that UDP refused came to it. -/
theorem PublicUdpCrossing.refused_came {old : List PublicUdpSend} {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing old log crossed) {why} (refused : .down (.refusal why) ∈ crossed) :
    ∃ b, .below b ∈ crossed ∧ TcpProtoSpec.HostCalls.tcpBack why b := by
  induction crossing with
  | nil => cases refused
  | model item crosses _ ih =>
    rcases List.mem_append.mp refused with old | new
    · exact (ih old).imp fun _ came => ⟨List.mem_append_left _ came.1, came.2⟩
    · cases List.mem_singleton.mp new
      exact crosses.imp fun _ came => ⟨List.mem_append_left _ came.1, came.2⟩
  | expired _ _ ih | inside _ _ ih => exact ih refused
  | _ =>
    rename_i ih
    exact (ih (by simpa using refused)).imp fun _ came => ⟨List.mem_append_left _ came.1, came.2⟩

#print axioms PublicUdpCrossing.items
#print axioms PublicUdpCrossing.taken

end StackGlue.Poll
