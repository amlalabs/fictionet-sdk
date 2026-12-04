import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRst

theorem upsertReport_aborted (prs : List (Nat × Report)) (nm : Nat) :
    upsertReport prs nm .aborted = prs ++ [(nm, .aborted)] := by
  unfold upsertReport
  have hgo : ∀ l : List (Nat × Report), upsertReport.go nm .aborted l = (false, l) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨n, r'⟩
      unfold upsertReport.go
      have hsame : sameReportSlot r' .aborted = false := by cases r' <;> rfl
      simp [hsame, ih]
  rw [hgo prs]
  rfl

theorem rowPendingReports_aborted_not_mem {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (hcl : row.reports.close = .None) :
    Report.aborted ∉ rowPendingReports row := by
  unfold rowPendingReports
  rw [hcl]
  intro hm
  simp only [List.nil_append, List.mem_append] at hm
  rcases hm with (h1 | h2) | h3
  · split at h1 <;> simp at h1
  · split at h2 <;> simp at h2
  · split at h3 <;> simp at h3

end TcpLayerTopDataArriveRst
