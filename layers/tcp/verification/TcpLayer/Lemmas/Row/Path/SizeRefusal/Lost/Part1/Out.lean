import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # What the first part of a lost size refusal gives

A size refusal taken as a lost segment whose limit lowers the path limit
first logs IP's refusal and the reduction (`sizeCalls … none`, one
`pathLimited … false` call), with the chosen row's path MSS written and the
row still chosen. `LostPart1Out` names what that leaves for the steps after
it: the reading `cs1` of the log with the reduction and the invariants
against it, the slot step, the row's match, and the connection's last log
`next` with its entries, its protocol events and its congestion record. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (RowsInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {M Bf Rn Rw Ow : Type}

/-- The facts the first part of a lost size refusal gives, from the host `s'`
read by `cs` against `L` to the host `s1` read by `cs1` against `L ++ es1`. -/
structure LostPart1Out (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (s' s1 : Tcp M Bf Rn Rw Ow) (cs cs1 : Nat → List (Inc Msg)) (L es1 : List (CallsEv Msg))
    (t limit : Nat) (at_ : Usize) (row row1 : conn.Conn Bf Rn) (init : List (Inc Msg))
    (inc next : Inc Msg) : Prop where
  reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (toHostLog (L ++ es1)) cs1 (tcpCookieTags cookieKey)
  rows : RowsInvPlus mem laws config key cookieKey deviceMtu s1 cs1 (L ++ es1)
  notBefore : NotBeforeInv deviceMtu mem laws s1 cs1 (L ++ es1)
  due : DueInv deviceMtu mem laws s1 cs1 (L ++ es1)
  clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s1 (L ++ es1)
  queue : HostQueueInv mem laws s1 (L ++ es1)
  step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s' s1 cs cs1 L es1 t at_ row row1 init inc next
  slot : SlotSome mem s1 at_ row1
  recordId : slotRecordId at_ row1 = slotRecordId at_ row
  cs_nm : cs1 (slotRecordId at_ row) = init ++ [next]
  matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (L ++ es1) (slotRecordId at_ row) row1 next
  live : row1.state ≠ .Closed
  log_entries : TcpProtoSpec.entries next.log =
    TcpProtoSpec.entries inc.log ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)]
  proto : next.proto = inc.proto ++ [.pathMtuReduced t limit]
  congestion : congestionNow (TcpProtoSpec.entries next.log) =
    congestionNow (TcpProtoSpec.entries inc.log)
  pending : NoPendingEndpointObligations tcpEndpointConfig next.agreed
    (TcpProtoSpec.entries next.log) next.start.isReopened (next.own.any Ev.isRebuilt)

end TcpLayerSizeRefusal
