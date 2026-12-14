import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SetPath

/-! # The host after a size refusal's path write, the segment still chosen

Owner ruling (a): a size refusal `TooLarge(L)` (RFC 9293 section 3.7.1:
IP's MMS_S) whose limit lowers the path limit but keeps the send MSS logs
IP's refusal, the reduction (RFC 1191 section 6.4, RFC 8201 section 5.4),
the congestion record where a congestion state is in force, and then the
segment as sent. Native `too_large_chosen` runs `limit_segment` (the path
MSS alone, `limit_segment_kept`) before `unsent_chosen`.

The lost-segment step is read in that order: first the path write on the
chosen row, the segment still chosen (`PathWritten`, piece A), then the
plain lost step from that host (piece B), composed into one step (piece C).

`pathWrittenCalls` logs the reduction's host events alone: they take
nothing from below and give nothing down, so the calls kept before the step
read the same layer events after it. Its host log is that of the reduction
`sizeCalls` (`pathWrittenCalls_hostLog`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrameHost (SlotStep)
open TcpLayerTopRowsInvPlus (RowsInvPlus TcpTopInvPlus)
open TcpLayerTopRowPath (RowPathCong)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

/-- The host events of a size refusal's path reduction on record `nm`: IP's
refusal, the reduction, then the congestion record when there is one. -/
def pathWrittenCalls (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat)
    (current : Option CongestionVars) : List (CallsEv Msg) :=
  (TcpLayerSizeRefusal.sizeReductionHostTags pair t L current).map (fun x => .host (.conn nm x))

section calls

variable (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat)
  (current : Option CongestionVars)

theorem pathWrittenCalls_hostLog :
    toHostLog (pathWrittenCalls nm pair t L current) =
      (TcpLayerSizeRefusal.sizeReductionHostTags pair t L current).map (HostEv.conn nm) := by
  cases current <;> rfl

theorem pathWrittenCalls_hostLog_sizeCalls (tx : Tx) (more : SendMore) :
    toHostLog (pathWrittenCalls nm pair t L current) =
      toHostLog (TcpLayerSizeRefusal.sizeCalls nm pair t L tx more current) := by
  cases current <;> rfl

theorem pathWrittenCalls_time : ∀ e ∈ pathWrittenCalls nm pair t L current, e.time = some t := by
  intro e member
  cases current <;>
    simp only [pathWrittenCalls, TcpLayerSizeRefusal.sizeReductionHostTags,
      TcpLayerSizeRefusal.sizeCongestionTail, Option.toList_none, Option.toList_some,
      List.map_nil, List.map_cons, List.mem_cons, List.not_mem_nil, or_false] at member
  · rcases member with rfl | rfl <;> rfl
  · rcases member with rfl | rfl | rfl <;> rfl

theorem pathWrittenCalls_below :
    (pathWrittenCalls nm pair t L current).flatMap CallsEv.below = [] := by
  cases current <;> rfl

theorem pathWrittenCalls_above :
    (pathWrittenCalls nm pair t L current).flatMap CallsEv.above = [] := by
  cases current <;> rfl

theorem pathWrittenCalls_up :
    (pathWrittenCalls nm pair t L current).flatMap CallsEv.up = [] := by
  cases current <;> rfl

theorem pathWrittenCalls_down :
    (pathWrittenCalls nm pair t L current).flatMap CallsEv.down = [] := by
  cases current <;> rfl

theorem pathWrittenCalls_quiet : ∀ x ∈ pathWrittenCalls nm pair t L current, x.sizeQuiet = true := by
  intro x member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  rfl

end calls

variable {M Bf Rn Rw Ow : Type}

/-- The host after the path write of a size refusal on the chosen row, the
segment still chosen: the row in slot `at_` is `row1` (the row with its path
MSS written), the log is `L ++ esA` (`pathWrittenCalls`), the layer events
are those before it, and `cs2` reads the record's last log as `next`. -/
structure PathWritten (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : Aeneas.Std.U32) (s' sA : Tcp M Bf Rn Rw Ow) (cs cs2 : Nat → List (Inc Msg))
    (L esA : List (CallsEv Msg)) (h : List LayerEv) (t : Nat) (at_ : Usize)
    (row row1 : conn.Conn Bf Rn) (init : List (Inc Msg)) (inc next : Inc Msg) : Prop where
  inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu sA (L ++ esA) h
  reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (toHostLog (L ++ esA)) cs2 (tcpCookieTags cookieKey)
  rows : RowsInvPlus mem laws config key cookieKey deviceMtu sA cs2 (L ++ esA)
  notBefore : NotBeforeInv deviceMtu mem laws sA cs2 (L ++ esA)
  due : DueInv deviceMtu mem laws sA cs2 (L ++ esA)
  step : SlotStep deviceMtu mem laws s' sA cs cs2 L esA t at_ row row1 init inc next
  matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (L ++ esA) (slotRecordId at_ row)
    row1 next
  path : RowPathCong deviceMtu row1 next

end TcpLayerTopAssemblyDischarges
