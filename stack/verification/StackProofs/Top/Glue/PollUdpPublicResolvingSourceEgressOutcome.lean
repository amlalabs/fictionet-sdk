import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressDeferred
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryRecord
import StackProofs.Top.Glue.PollUdpPublicEgressRetrySockets
import StackProofs.Top.Glue.PollUdpPublicEgressSentSockets

/-! # What one UDP egress step did to the history of every public SEND

`prepare` chose a row. Its first entry is one of `entries`, or an ordinary packet
of the run. Each result says which, what the SEND asked for, what native code did
to the rows, and the history at the returned sockets:
- `PublicSourceSent`: the datagram was written and its entry left;
- `PublicSourceRetried`: IP or Link has to wait, and the same entry stays first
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

section Udp

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The rows after `answer` for the chosen row's first entry. -/
def UdpHeadRetried (mem : memory.Memory UM U P Rows Addr) (ready after : UdpState) :
    TransportRetryAnswer → Prop
  | .later token => UdpHeadDeferred mem ready after token
  | .never why => UdpHeadUnsent mem ready after why

/-- Native `prepare` at `now` on `u` took `e`, the first entry of its row, and
answered `unit`. It left `ready`. -/
structure PublicSourceEntryPrepared (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (n : Usize)
    (history : PublicSourceHistory) (u ready : UdpState) (now : U64)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (e : PublicSourceEntry) : Prop where
  queued : e ∈ history.entries
  head : e.pos = 0
  chosen : ready.chosen = e.slot
  native : ∃ s1, UdpPreparedHead mem n u s1 ready now unit
  asked : ∃ live, SimConfig mem (cfgWithLive c₀ live) u.source4 u.source6 u.size4_max u.size6_max u.addresses
    u.send_error u.send_error_at ∧ e.Asked (cfgWithLive c₀ live) u unit
  noRefusal : history.refusal = none

/-- The same when the first entry is the ordinary `packet` of the run `q`. -/
structure PublicSourceOrdinaryPrepared (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (history : PublicSourceHistory) (u ready : UdpState) (now : U64)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (q : RunWithConfig)
    (packet : Udp.Host.PendingSend) (src : Udp.Host.Address) (addrs : Udp.IpAddrs) (sent : Udp.Host.IpSend) :
    Prop where
  ordinary : publicSourceAt history.entries ready.chosen 0 = false
  native : ∃ s1, UdpPreparedHead mem n u s1 ready now unit
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) history.ordinary q
  selected : ∃ tagged earlier later,
    ColdWildcardOrdinarySelected mem c₀ ready q tagged earlier later packet src addrs sent unit
  /-- The DF mode the caller gave, `Want` included. -/
  df : packet.request.dfMode = Udp.Host.udpDfMode unit.requested.df_mode
  idle : history.lookups ready.chosen = .none
  noRefusal : history.refusal = none

end Udp

section Outcome

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- Sending `unit` as the datagram `wire`. `ready` is the state `prepare` left. -/
inductive PublicSourceSent (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (now : U64) (history : PublicSourceHistory) (set set' : Sockets) (ready : UdpState)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (wire : Slice U8) : Prop
  | entry {e : PublicSourceEntry} {addrs : Udp.IpAddrs}
      (taken : PublicSourceEntryPrepared (udpMemOf udp) c₀ n history set.udp.udp ready now unit e)
      (sameIp : SameIp unit.requested.source unit.requested.destination addrs)
      (emitted : UdpHeadEmitted (udpMemOf udp) ready set'.udp.udp e.datagram addrs wire)
      (at_ : (history.entrySent e (e.sendSource set.udp.udp) wire.val).OnRows udp c₀ facts₀ n set')
  | ordinary {q : RunWithConfig} {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs}
      {sent : Udp.Host.IpSend}
      (taken : PublicSourceOrdinaryPrepared (udpMemOf udp) c₀ facts₀ n history set.udp.udp ready now unit q packet
        src addrs sent)
      (emitted : UdpHeadEmitted (udpMemOf udp) ready set'.udp.udp (udpDatagramOf packet) addrs wire)
      (down : downRel (.unit unit.requested wire.val) (.send sent))
      (at_ : (history.next [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent]
        (publicLayerLog [.down (.unit unit.requested wire.val)])
        (publicSourceLeft (history.entries.map (·.settled)) ready.chosen) none history.lookups).OnRows
          udp c₀ facts₀ n set')

/-- `answer` for the SEND `unit`. `ready` is the state `prepare` left. -/
inductive PublicSourceRetried (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (now : U64) (history : PublicSourceHistory) (set set' : Sockets) (ready : UdpState)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (answer : TransportRetryAnswer) : Prop
  | entry {e : PublicSourceEntry}
      (taken : PublicSourceEntryPrepared (udpMemOf udp) c₀ n history set.udp.udp ready now unit e)
      (rows : UdpHeadRetried (udpMemOf udp) ready set'.udp.udp answer)
      (at_ : (history.entryRetried now e (e.sendSource set.udp.udp) answer).OnRows udp c₀ facts₀ n set')
  | ordinary {q : RunWithConfig} {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs}
      {sent : Udp.Host.IpSend}
      (taken : PublicSourceOrdinaryPrepared (udpMemOf udp) c₀ facts₀ n history set.udp.udp ready now unit q packet
        src addrs sent)
      (rows : UdpHeadRetried (udpMemOf udp) ready set'.udp.udp answer)
      (at_ : (history.ordinaryRetried c₀ q now ready.chosen packet src sent unit answer).OnRows udp c₀ facts₀ n
        set')

/-- A step that asked IP for nothing. -/
inductive PublicSourceUnsent (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (now : U64) (history : PublicSourceHistory) (set set' : Sockets) : iface.Went → Prop
  | quiet (prepare : udpPrepare (udpMemOf udp) set.udp.udp now = ok (none, set'.udp.udp))
      (at_ : (history.next [] [] (history.entries.map (·.settled)) history.refusal history.lookups).OnRows
        udp c₀ facts₀ n set') : PublicSourceUnsent udp c₀ facts₀ n now history set set' .Nothing
  | fullEntry {e : PublicSourceEntry} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (taken : PublicSourceEntryPrepared (udpMemOf udp) c₀ n history set.udp.udp set'.udp.udp now unit e)
      (at_ : (history.next [] [.source (e.selectEvent (e.sendSource set.udp.udp))]
        (history.entries.map (·.settled)) none history.lookups).OnRows udp c₀ facts₀ n set') :
      PublicSourceUnsent udp c₀ facts₀ n now history set set' .Full
  | fullOrdinary {q : RunWithConfig} {packet : Udp.Host.PendingSend} {src : Udp.Host.Address}
      {addrs : Udp.IpAddrs} {sent : Udp.Host.IpSend}
      {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (taken : PublicSourceOrdinaryPrepared (udpMemOf udp) c₀ facts₀ n history set.udp.udp set'.udp.udp now unit q
        packet src addrs sent)
      (at_ : (history.next [] [] (history.entries.map (·.settled)) none history.lookups).OnRows udp c₀ facts₀ n
        set') :
      PublicSourceUnsent udp c₀ facts₀ n now history set set' .Full

end Outcome

end StackGlue.Poll
