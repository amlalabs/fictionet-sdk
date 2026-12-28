import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressDeferred
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryRecord
import StackProofs.Top.Glue.PollUdpPublicEgressRetryCrossed
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendWaits
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendRefused

/-! # What one UDP egress step did to the history of every public SEND

`prepare` chose a row. Its first entry is one of `entries`, or an ordinary packet
of the run. Each result says which, what the SEND asked for, what native code did
to the rows, and the history at the returned sockets:
- `PublicSourceSent`: the datagram was written and its entry left;
- `publicSourceRetried`: IP or Link has to wait, and the same entry stays first
  on its row, with the lookup Link named if it named one; or it was refused, its
  entry left, and the report is owed. A later pull hands the report up;
- `PublicSourceUnsent`: `prepare` had nothing, or the device had no room.
Entries behind the one that left move up one place, on that row alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Items of the layer boundary in the one log. -/
def publicLayerLog (items : List UdpPullHistoryItem) : PublicUdpLog :=
  items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)

/-- The lookups after `answer` for the entry first on row `i`. -/
def ColdWildcardLookups.retried (lookups : ColdWildcardLookups) (i : Usize) :
    TransportRetryAnswer → ColdWildcardLookups
  | .later none => lookups
  | .later (some hop) => lookups.set i (.resolving hop)
  | .never _ => lookups.set i .none

/-- What is queued after `answer` for the first entry of row `i`. -/
def publicSourceRetried (entries : List PublicSourceEntry) (i : Usize) :
    TransportRetryAnswer → List PublicSourceEntry
  | .later _ => entries.map (·.settled)
  | .never _ => publicSourceLeft (entries.map (·.settled)) i

/-- The history after `e` went from `source` as the datagram `wire`. -/
def PublicSourceHistory.entrySent (history : PublicSourceHistory) (e : PublicSourceEntry)
    (source : addresses.Address) (wire : List U8) : PublicSourceHistory :=
  history.next [] [.source (e.selectEvent source), .source (e.emitEvent source wire)]
    (publicSourceLeft (history.entries.map (·.settled)) e.slot) none (history.lookups.set e.slot .none)

/-- The history after `answer`, at `now`, for the SEND of `e` from `source`. -/
def PublicSourceHistory.entryRetried (history : PublicSourceHistory) (now : U64) (e : PublicSourceEntry)
    (source : addresses.Address) (answer : TransportRetryAnswer) : PublicSourceHistory :=
  history.next []
    (.source (e.selectEvent source) :: match answer with
      | .later token => token.toList.map (fun hop => .lookup (.waits e.occ source hop)) ++
          [.source (.deferred e.occ source (callTime now))]
      | .never why => [.source (e.unsentEvent why)])
    (publicSourceRetried history.entries e.slot answer)
    (match answer with | .later _ => none | .never why => some (e.occ, why))
    (history.lookups.retried e.slot answer)

/-- The run's events after `answer` for `packet`, whose SEND the model calls `sent`. -/
def udpRetriedEvents (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend) (src : Udp.Host.Address)
    (sent : Udp.Host.IpSend) : TransportRetryAnswer → List RetainedUdpEvent
  | .later token => token.toList.map udpWaitingEvent
  | .never why => udpRefusedEvents c₀ q packet src sent why

/-- What the layer boundary saw of that answer to the SEND `unit`. -/
def udpRetriedItems (now : U64) (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) :
    TransportRetryAnswer → List UdpPullHistoryItem
  | .later token => token.toList.map (fun hop => .waiting hop.val) ++ [.deferred (callTime now)]
  | .never why => [.down (.request unit.requested), .unsent why]

/-- The history after `answer` for the ordinary `packet` first on row `i`. -/
def PublicSourceHistory.ordinaryRetried (history : PublicSourceHistory) (c₀ : Cfg) (q : RunWithConfig) (now : U64)
    (i : Usize) (packet : Udp.Host.PendingSend) (src : Udp.Host.Address) (sent : Udp.Host.IpSend)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (answer : TransportRetryAnswer) :
    PublicSourceHistory :=
  history.next (udpRetriedEvents c₀ q packet src sent answer) (publicLayerLog (udpRetriedItems now unit answer))
    (publicSourceRetried history.entries i answer) none history.lookups

end StackGlue.Poll
