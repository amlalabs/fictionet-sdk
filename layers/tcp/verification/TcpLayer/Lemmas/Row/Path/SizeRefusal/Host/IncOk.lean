import TcpLayer.Lemmas.Row.Path.SizeRefusal.Host.Reopens
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty

/-! # The incarnation after a size refusal's path reduction is well-formed

`Inc.Ok` of the incarnation that gains IP's refusal `.sizeRefusal t L`,
`.pathMtuReduced t L` and possibly a congestion record, given the endpoint
trace over each extended log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerTopDataOnTime (extendOwn)

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem size_reduction_inc_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {offer : Nat → List (Option Bool)} {handed : Bool}
    (c : Inc Msg) (t limit : Nat) (current : Option CongestionVars)
    (hok : c.Ok cfgOf secret tolPpm cfg offer handed)
    (refused : ∀ net, network c.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed
        (entries (c.carried ++ c.own) ++ [.sizeRefusal t limit])
        c.start.isReopened offer handed (c.own.any Ev.isRebuilt))
    (reduced : ∀ net, network c.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed
        ((entries (c.carried ++ c.own) ++ [.sizeRefusal t limit]) ++
          [.wire (.pathMtuReduced t limit)])
        c.start.isReopened offer handed (c.own.any Ev.isRebuilt))
    (recorded : ∀ net, network c.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed
        ((entries (c.carried ++ c.own) ++ [.sizeRefusal t limit]) ++
          .wire (.pathMtuReduced t limit) :: sizeCongestionTail t current)
        c.start.isReopened offer handed (c.own.any Ev.isRebuilt)) :
    (extendOwn c ((sizeReductionHostTags c.pair t limit current).map Tagged.ev)).Ok
      cfgOf secret tolPpm cfg offer handed := by
  have single : ∀ e : Entry Msg, entries ([.entry e] : List (Ev Msg)) = [e] := fun _ => rfl
  have first : (extendLast c (.entry (.sizeRefusal t limit))).Ok
      cfgOf secret tolPpm cfg offer handed :=
    TcpLayerTopDataHostBurst.inc_ok_snoc_entry (e := .sizeRefusal t limit) hok
      (fun _ _ => by trivial) refused
  have rebuilt₁ : (c.own ++ [Ev.entry (Entry.sizeRefusal t limit)]).any Ev.isRebuilt =
      c.own.any Ev.isRebuilt := by
    simp [List.any_append, Ev.isRebuilt]
  have second : (extendLast (extendLast c (.entry (.sizeRefusal t limit)))
      (.entry (.wire (.pathMtuReduced t limit)))).Ok cfgOf secret tolPpm cfg offer handed := by
    apply TcpLayerTopDataHostBurst.inc_ok_snoc_entry (e := .wire (.pathMtuReduced t limit)) first
      (fun _ _ => by trivial)
    intro net read
    change EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed
      (entries (c.carried ++ (c.own ++ [.entry (.sizeRefusal t limit)])) ++
        [.wire (.pathMtuReduced t limit)])
      c.start.isReopened offer handed
      ((c.own ++ [Ev.entry (Entry.sizeRefusal t limit)]).any Ev.isRebuilt)
    rw [rebuilt₁, ← List.append_assoc, TcpLayerTopRecoverable.entries_append, single]
    exact reduced net read
  rw [size_reduction_extendOwn]
  cases current with
  | none => exact second
  | some cv =>
    apply TcpLayerTopDataHostBurst.inc_ok_snoc_entry (e := .congestion t cv) second
      (fun _ _ => by trivial)
    intro net read
    have rebuilt : ((c.own ++ [Ev.entry (Entry.sizeRefusal t limit)]) ++
        [Ev.entry (Entry.wire (.pathMtuReduced t limit))]).any Ev.isRebuilt =
        c.own.any Ev.isRebuilt := by
      simp [List.any_append, Ev.isRebuilt]
    change EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed
      (entries (c.carried ++ ((c.own ++ [.entry (.sizeRefusal t limit)]) ++
        [.entry (.wire (.pathMtuReduced t limit))])) ++ [.congestion t cv])
      c.start.isReopened offer handed
      (((c.own ++ [Ev.entry (Entry.sizeRefusal t limit)]) ++
        [Ev.entry (Entry.wire (.pathMtuReduced t limit))]).any Ev.isRebuilt)
    rw [rebuilt, ← List.append_assoc, ← List.append_assoc, TcpLayerTopRecoverable.entries_append,
      TcpLayerTopRecoverable.entries_append, single, single]
    simpa [sizeCongestionTail, List.append_assoc] using recorded net read

end TcpLayerSizeRefusal
