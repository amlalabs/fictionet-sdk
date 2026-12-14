import TcpLayer.Inv.TopInv.TcpTopRel

/-! # The host queue against another calls log

`HostQueueInv` reads the calls log through its owed state (`owedState`), its
pending reports (`pendingReports`) and its `deferred` calls. Two calls logs
that agree on the first two, where every `deferred` call of the first is one
of the second, carry the same host queue. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}

/-- `HostQueueInv` against `l'`, from `HostQueueInv` against `l` with the same
owed state and pending reports, every `deferred` call of `l` one of `l'`. -/
theorem HostQueueInv.of_log (q : HostQueueInv mem laws s l)
    (owed : owedState l' = owedState l) (reports : pendingReports l' = pendingReports l)
    (deferred : ∀ time n, CallsEv.deferred time n ∈ l → CallsEv.deferred time n ∈ l') :
    HostQueueInv mem laws s l' where
  owed_match := by
    obtain ⟨ost, read, rest⟩ := q.owed_match
    exact ⟨ost, owed.trans read, rest⟩
  deferred_rows_sync := q.deferred_rows_sync
  deferred_row_logged := fun i row slot live bit =>
    deferred _ _ (q.deferred_row_logged i row slot live bit)
  deferred_tw_live := q.deferred_tw_live
  deferred_owed_imp := q.deferred_owed_imp
  deferred_mask_bits := q.deferred_mask_bits
  deferred_at_far := q.deferred_at_far
  reports_owed_sound := q.reports_owed_sound
  advice_owed_sound := q.advice_owed_sound
  pending_reports_match := by
    obtain ⟨prs, read, rest⟩ := q.pending_reports_match
    exact ⟨prs, reports.trans read, rest⟩

end TcpLayerSizeRefusal
