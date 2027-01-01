import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryRecord
import StackProofs.Top.Glue.PollUdpPublicEgressRetryCrossed
import StackProofs.Top.Glue.PollUdpEgressRuns

/-! # What one UDP egress step did to the history of every public SEND

`prepare` chose a row. The datagram that row sends next is one of `entries`, or an ordinary packet
of the run. The history after the step:
- `PublicSourceHistory.entrySent`: the datagram was written and its entry left;
- `publicSourceRetried`: IP or Link has to wait, and the datagram keeps its place,
  with the lookup Link named if it named one; or it was refused, it
  left, and the report is owed. A later pull hands the report up.
Entries behind the one that left move up one place, on that row alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Items of the layer boundary in the one log. -/
def publicLayerLog (items : List UdpPullHistoryItem) : PublicUdpLog :=
  items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)

/-- What is queued after `answer` for the datagram at index `k` of row `i`. -/
def publicSourceRetried (entries : List PublicSourceEntry) (i : Usize) (k : Nat) :
    TransportRetryAnswer → List PublicSourceEntry
  | .later none => entries
  | .later (some hop) => publicSourceWaits entries i k (.resolving hop)
  | .never _ => publicSourceLeft entries i k

/-- The history after `e` went from `source` as the datagram `wire`. -/
def PublicSourceHistory.entrySent (history : PublicSourceHistory) (e : PublicSourceEntry)
    (source : addresses.Address) (wire : List U8) : PublicSourceHistory :=
  history.next [] [.source (e.selectEvent source), .source (e.emitEvent source wire)]
    (publicSourceLeft history.entries e.slot e.pos) none

/-- The history after `answer`, at `now`, for the SEND of `e` from `source`. -/
def PublicSourceHistory.entryRetried (history : PublicSourceHistory) (now : U64) (e : PublicSourceEntry)
    (source : addresses.Address) (answer : TransportRetryAnswer) : PublicSourceHistory :=
  history.next []
    (.source (e.selectEvent source) :: match answer with
      | .later token => token.toList.map (fun hop => .lookup (.waits e.occ source hop)) ++
          [.source (.deferred e.occ source (callTime now))]
      | .never why => [.source (e.unsentEvent why)])
    (publicSourceRetried history.entries e.slot e.pos answer)
    (match answer with | .later _ => none | .never why => some (e.occ, e.owes why))

/-- The run's events after `answer` for `packet`, whose SEND the model calls `sent`. -/
def udpRetriedEvents (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend) (src : Udp.Host.Address)
    (sent : Udp.Host.IpSend) : TransportRetryAnswer → List RetainedUdpEvent
  | .later token => token.toList.map udpWaitingEvent
  | .never why => udpRefusedEvents c₀ q packet src sent why

/-- What the layer boundary saw of that answer to the SEND `unit`. -/
def udpRetriedItems (now : U64) (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) :
    TransportRetryAnswer → List UdpPullHistoryItem
  | .later token => token.toList.map (fun hop => .waiting hop.val) ++ [.deferred (callTime now)]
  | .never why => [.down (.request unit.requested), .unsent why]

/-- The history after `answer` for the ordinary `packet` at index `k` of row `i`. -/
def PublicSourceHistory.ordinaryRetried (history : PublicSourceHistory) (c₀ : Cfg) (q : RunWithConfig) (now : U64)
    (i : Usize) (k : Nat) (packet : Udp.Host.PendingSend) (src : Udp.Host.Address) (sent : Udp.Host.IpSend)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (answer : TransportRetryAnswer) :
    PublicSourceHistory :=
  history.next (udpRetriedEvents c₀ q packet src sent answer) (publicLayerLog (udpRetriedItems now unit answer))
    (publicSourceRetried history.entries i k answer) none

end StackGlue.Poll
