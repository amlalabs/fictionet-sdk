import TcpLayer.Lemmas.Row.Path.SizeRefusal.Host.Reads
import TcpLayer.Lemmas.Timers.Tick.Shared.IncReopensExtendLast
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Lists

/-! # A size refusal's path reduction keeps the record's reopenings

The incarnation gains `.pathMtuReduced t L`, a protocol event that is neither
a send nor a receive, then possibly a congestion record, which is no protocol
event. The record's reopening links hold as before, given that the extended
protocol log is still a valid trace on the connection's network.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerTopDataOnTime (extendOwn)

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem size_reduction_extendOwn (c : Inc Msg) (t limit : Nat) (current : Option CongestionVars) :
    extendOwn c ((sizeReductionHostTags c.pair t limit current).map Tagged.ev) =
      match current with
      | none => extendLast c (.entry (.wire (.pathMtuReduced t limit)))
      | some cv => extendLast (extendLast c (.entry (.wire (.pathMtuReduced t limit))))
          (.entry (.congestion t cv)) := by
  cases current <;>
    simp [TcpLayerTopDataOnTime.extendOwn, extendLast, sizeReductionHostTags,
      sizeCongestionTail, List.append_assoc]

theorem extendLast_wire_proto (c : Inc Msg) (ev : Event) :
    (extendLast c (.entry (.wire ev))).proto = c.proto ++ [ev] := by
  change proj (entries (c.carried ++ (c.own ++ [.entry (.wire ev)]))) =
    proj (entries (c.carried ++ c.own)) ++ [ev]
  rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append, TcpLayerTopDataRfc.proj_append]
  rfl

/-- `IncReopens` over a size refusal's path reduction of the current
incarnation `c`. -/
theorem size_reduction_reopens {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {pre : List (Inc Msg)} {c : Inc Msg}
    (t limit : Nat) (current : Option CongestionVars)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hlinked : Linked none ((pre ++ [c]).map Inc.toConn))
    (hpairs : PairsLinked (pre ++ [c]))
    (hvalid : ∀ net, network c.pair = some net →
      ValidTraceUntimed cfgOf secret net tolPpm c.agreed (c.proto ++ [.pathMtuReduced t limit])) :
    IncReopens cfgOf secret tolPpm
      (pre ++ [extendOwn c ((sizeReductionHostTags c.pair t limit current).map Tagged.ev)]) := by
  have reduced : IncReopens cfgOf secret tolPpm
      (pre ++ [extendLast c (.entry (.wire (.pathMtuReduced t limit)))]) := by
    apply TcpLayerTopTimersTickShared.incReopens_extendLast hre hlinked hpairs
    · intro ev read
      change some (Event.pathMtuReduced t limit) = some ev at read
      cases read
      constructor <;> intro _ incompatible <;> cases incompatible
    · intro time incompatible
      cases incompatible
    · intro net read
      rw [extendLast_wire_proto]
      exact hvalid net read
  rw [size_reduction_extendOwn]
  cases current with
  | none => exact reduced
  | some cv =>
    exact TcpLayerTopHandshakeArriveIcmpEnd.incReopens_append_quiet pre _ (.congestion t cv) rfl reduced

end TcpLayerSizeRefusal
