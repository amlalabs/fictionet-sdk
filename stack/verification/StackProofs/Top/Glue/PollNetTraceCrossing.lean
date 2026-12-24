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
    (request : fictionet_interface_datagrams.IpSend U32 Unit) : Prop where
  source : request.source = source
  destination : request.destination = occ.remote
  protocol : request.protocol = fictionet_layer_udp.PROTOCOL
  tos : request.tos = 0#u8
  hop : request.hop_limit = occ.hop
  df : request.df_mode = occ.df
  payload : request.payload.val = 8 + occ.payload.length
  receiver : request.receiver_limit = none
  initializing : request.initializing = occ.initializing

theorem PublicSourceOccurrence.Asks.unique {occ : PublicSourceOccurrence} {source : addresses.Address}
    {a b : fictionet_interface_datagrams.IpSend U32 Unit} (left : occ.Asks source a) (right : occ.Asks source b) :
    a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := left
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := right
  cases a; cases b
  simp_all only [fictionet_interface_datagrams.IpSend.mk.injEq, true_and, and_true]
  exact UScalar.eq_of_val_eq (a7.trans b7.symm)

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
  | .refuseWildcard _ _ why | .named (.refuse _ why) | .bootstrap (.refuse _ why) => some (.Sent (.Refused why))
  | .wildcard (.syncDropUnfit ..) | .named (.unfit ..) | .bootstrap (.unfit ..) => some (.Sent (.Refused .DoesNotFit))
  | .named (.report occ why) => some (.IpResult (some occ.slot) (.Refused why))
  | .bootstrap (.report occ why) => some (.IpResult (some occ.slot) (.Refused why))
  | _ => none

/-- `crossed` is what passed between IP and UDP, and from UDP to the sockets, while UDP
logged `log`, in order. The items of the ordinary run are there as they are, and none of
them is a datagram IP gave and UDP left untaken. A datagram
outside that run passes a unit, a refused request, a "later" or a report, each tied to
the log events of the one native call that passed it. -/
inductive PublicUdpCrossing : PublicUdpLog → List PublicUdpHistoryItem → Prop where
  | nil : PublicUdpCrossing [] []
  | model {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} (item : PublicUdpHistoryItem)
      (taken : ∀ b, item ≠ .offered b) (before : PublicUdpCrossing log crossed) :
      PublicUdpCrossing (log ++ [.model item]) (crossed ++ [item])
  | wrote {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {event : PublicSourceEvent}
      {occ : PublicSourceOccurrence} {source : addresses.Address} {wire : List U8}
      {request : fictionet_interface_datagrams.IpSend U32 Unit}
      (reads : event.wrote = some (occ, source, wire)) (asks : occ.Asks source request)
      (length : wire.length = request.payload.val) (before : PublicUdpCrossing log crossed) :
      PublicUdpCrossing (log ++ [.source event]) (crossed ++ [.down (.unit request wire)])
  /-- IP or Link refused the SEND this call selected. -/
  | refused {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {selected event : PublicSourceEvent}
      {occ : PublicSourceOccurrence} {source : addresses.Address} {why : fictionet_interface_datagrams.SendRefusal}
      {request : fictionet_interface_datagrams.IpSend U32 Unit}
      (selects : selected.selects = some (occ, source)) (reads : event.refusedBelow = some (occ, why))
      (asks : occ.Asks source request) (before : PublicUdpCrossing log crossed) :
      PublicUdpCrossing (log ++ [.source selected, .source event])
        (crossed ++ [.down (.request request), .unsent why])
  /-- IP or Link answered "later" to the SEND this call selected. -/
  | later {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {occ : PublicSourceOccurrence}
      {source : addresses.Address} {clock : Nat} (before : PublicUdpCrossing log crossed) :
      PublicUdpCrossing (log ++ [.source (.deferred occ source clock)]) (crossed ++ [.deferred clock])
  /-- The lookup that answer named. -/
  | waits {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {occ : PublicSourceOccurrence}
      {source : addresses.Address} {hop : U64} (before : PublicUdpCrossing log crossed) :
      PublicUdpCrossing (log ++ [.lookup (.waits occ source hop)]) (crossed ++ [.waiting hop.val])
  /-- The lookup it waited for had failed. IP was asked nothing. -/
  | expired {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {event : PublicSourceEvent}
      {occ : PublicSourceOccurrence} {hop : U64}
      (reads : event.refusedBelow = some (occ, .AddressUnreachable6)) (before : PublicUdpCrossing log crossed) :
      PublicUdpCrossing (log ++ [.source event, .lookup (.refused occ hop)]) crossed
  | passedUp {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {event : PublicSourceEvent} {report : Ab}
      (reads : event.passedUp = some report) (before : PublicUdpCrossing log crossed) :
      PublicUdpCrossing (log ++ [.source event]) (crossed ++ [.up (.record report)])
  /-- What passed nothing: a send the application made, a check, a SEND
  selected for which the device had no room, and a lookup that failed. -/
  | inside {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem} {event : PublicUdpEvent}
      (quiet : match event with
        | .model _ | .lookup (.waits ..) | .lookup (.refused ..) | .source (.deferred ..) => False
        | .source e => e.wrote = none ∧ e.refusedBelow = none ∧ e.passedUp = none
        | _ => True)
      (before : PublicUdpCrossing log crossed) : PublicUdpCrossing (log ++ [event]) crossed

/-- An item of the ordinary run is among what passed. -/
theorem PublicUdpCrossing.model_mem {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem}
    {item : PublicUdpHistoryItem} (crossing : PublicUdpCrossing log crossed) (here : .model item ∈ log) :
    item ∈ crossed := by
  induction crossing with
  | nil => cases here
  | _ => grind

/-- Items of the ordinary run cross as they are. -/
theorem PublicUdpCrossing.items {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem}
    (before : PublicUdpCrossing log crossed) (items : List PublicUdpHistoryItem)
    (taken : ∀ b, .offered b ∉ items) :
    PublicUdpCrossing (log ++ items.map .model) (crossed ++ items) := by
  induction items generalizing log crossed with
  | nil => simpa using before
  | cons item rest ih =>
    simpa [List.append_assoc] using ih (before.model item fun b is => taken b (is ▸ List.mem_cons_self))
      fun b here => taken b (List.mem_cons_of_mem _ here)

/-- UDP leaves no datagram IP gives it untaken. -/
theorem PublicUdpCrossing.taken {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing log crossed) (b : Bl) : .offered b ∉ log.model := by
  induction crossing with
  | nil => exact List.not_mem_nil
  | model item taken _ ih =>
    rw [PublicUdpLog.model_append]
    exact fun here => (List.mem_append.mp here).elim ih fun new => taken b (List.mem_singleton.mp new).symm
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

#print axioms PublicUdpCrossing.items
#print axioms PublicUdpCrossing.taken

end StackGlue.Poll
