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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopClosePull

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopClosePullStep

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Master `pull_core` theorem -/

/-- A pending row report makes the actual pull return an upward item. -/
theorem pull_up_of_pending_report
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn} (now : U64)
    (slot : TcpLayerTopInv.SlotSome mem s i row) (owed : s.reports_owed = true)
    (pending : row.reports.pending = true) (report : firstReport row.reports ≠ none) :
    ∃ item after, (TcpLayerTopInv.tcpTakes mem).pull s now = ok (.Up item, after) := by
  obtain ⟨count, counted, bound, observed⟩ := slot
  let clocked : Tcp M Bf Rn Rw Ow := if s.clock.val < (TcpLayerStepClock.clockAt now).val then { s with clock := TcpLayerStepClock.clockAt now } else s
  have table : clocked.rows = s.rows := by unfold clocked; split <;> rfl
  obtain ⟨result, updated, flag, pulled, outcome⟩ :=
    pull_report_spec mem rows clocked count (by rw [table]; exact counted)
  rcases outcome with ⟨_, _, skimmed⟩ |
    ⟨j, foundRow, _, _, _, _, _, _, _, _, _, _, _, _, _, translated, _, rfl⟩
  · obtain ⟨found, read, noReport, _⟩ := (skimmed.2 i).1 (Nat.zero_le _) bound
    rw [table, observed] at read
    exact (report (noReport row (TcpLayerScoreboard.ok_inj read).symm pending)).elim
  · refine ⟨.Report { «name» := { row := j, generation := foundRow.generation }, report := translated },
      { clocked with rows := updated, reports_owed := flag }, ?_⟩
    show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = _
    rw [takes_pull_spec, ite_eq_left owed]
    exact pulled

#print axioms pull_up_of_pending_report

end TcpLayerTopClosePullStep
