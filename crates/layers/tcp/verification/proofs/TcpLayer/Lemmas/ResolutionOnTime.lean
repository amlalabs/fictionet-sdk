import LayerRfc
import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Top.Join.ResolutionRecoverable

/-! # A resolution callback misses no deadline

A wait or a failure that the layer below tells has no time and no segment. A failure adds reports to pull,
and those can be pulled at any time: what could still be done in time before it can be done after it. -/

open Machines Machines.Calls
open TcpLayerTopInv (Msg)

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {settled : Nat → Nat → Prop}

theorem onTime_resolution {l : List (CallsEv Msg)} {e : ResolutionEvent} {t : Nat}
    (allowed : (formWithResolution Msg cfgOf secret tolPpm cfg cookies settled).Allowed (l ++ [.resolution e]))
    (passed : (formWithResolution Msg cfgOf secret tolPpm cfg cookies settled).latest l ≤ t) :
    OnTime (formWithResolution Msg cfgOf secret tolPpm cfg cookies settled) l [.resolution e] t t := by
  rintro ⟨suffix, own, later, finished, -⟩
  obtain ⟨base, _, trace⟩ := allowed
  refine recoverable_with_resolution trace (recoverable_of_report_queue base ?_ ?_ ?_
    (fun _ _ => List.mem_append_left _) (fun _ runs => runs.append) ⟨suffix, own, later, finished⟩)
  · rw [resolution_latest] at passed
    rw [latest_append]
    exact Nat.max_le.mpr ⟨passed, Nat.zero_le _⟩
  · rw [toHostLog_append]
    exact List.append_nil _
  · unfold owedState
    rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl

end TcpProtoSpec.HostCalls
