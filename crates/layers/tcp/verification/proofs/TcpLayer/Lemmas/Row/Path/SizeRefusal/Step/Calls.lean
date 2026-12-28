import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Lifecycle

/-! # What the calls of a lowering size refusal take and give

`pathLimited … (lost := false)` takes IP's size refusal from below and gives
the refused segment down; the congestion record after it takes and gives
nothing. Neither queues a reset or a report. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat) (tx : Tx)
  (more : SendMore) (current : Option CongestionVars)

theorem sizeCalls_below :
    (sizeCalls nm pair t L tx more current).flatMap CallsEv.below = [.sizeRefusal L] := by
  cases current <;> rfl

theorem sizeCalls_above :
    (sizeCalls nm pair t L tx more current).flatMap CallsEv.above = [] := by
  cases current <;> rfl

theorem sizeCalls_up :
    (sizeCalls nm pair t L tx more current).flatMap CallsEv.up = [] := by
  cases current <;> rfl

theorem sizeCalls_down :
    (sizeCalls nm pair t L tx more current).flatMap CallsEv.down =
      [.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)] := by
  cases current <;> rfl

theorem sizeCalls_owed (log : List (CallsEv Msg)) :
    owedState (log ++ sizeCalls nm pair t L tx more current) = owedState log := by
  unfold owedState
  rw [owedFrom_append]
  cases current <;> cases owedFrom OwedState.empty log <;> rfl

theorem sizeCalls_reports (log : List (CallsEv Msg)) :
    pendingReports (log ++ sizeCalls nm pair t L tx more current) = pendingReports log := by
  unfold pendingReports
  rw [pendingReportsFrom_append]
  cases current <;> cases pendingReportsFrom [] log <;> rfl

theorem sizeCalls_not_unmatched :
    ∀ x ∈ sizeCalls nm pair t L tx more current, ∀ t' e, x ≠ .unmatchedIcmp t' e := by
  intro x member t' e same
  subst same
  cases current <;> simp [sizeCalls, sizeCongestionTail] at member

theorem sizeCalls_none_unsent : ∀ nm' pair' tx' more' reason,
    CallsEv.unsentSeg nm' pair' tx' more' reason false ∉ sizeCalls nm pair t L tx more current := by
  cases current <;> simp [sizeCalls, sizeCongestionTail]

theorem sizeReductionTags_kept :
    sizeReductionTags pair t L false tx more current = sizeReductionHostTags pair t L current := by
  cases current <;> rfl

end TcpLayerSizeRefusal
