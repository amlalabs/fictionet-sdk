import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopTimersWake (far_val)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersProgress (offer_reset_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurst

section RowSums

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem sumRows_congr (t1 t2 : Rw) (f : conn.Conn Bf Rn → Nat)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t1 =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t2)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j) :
    sumRows mem t1 f = sumRows mem t2 f := by
  unfold sumRows
  have hrc : rowsCount mem t1 = rowsCount mem t2 := by unfold rowsCount; rw [hcnt]
  rw [hrc]
  exact list_range_sum_congr _ _ _ (fun k _ => rowVal_congr_at mem t1 t2 f k (fun u _ => hrow u))

end RowSums

section BurstDef

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem offer_reset_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize) (n : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (h : Tcp.offer_reset mem s at_ now = ok (o, s1)) :
    burst mem s1 ≤ burst mem s :=
  (offer_reset_burst_and_retry_le mem hRows s s1 at_ now o n hcnt hat h).1

theorem refusalPhase_timeout {B E : Type} {occ : Bool} {sent : conn.Conn B E}
    (h : refusalPhase occ sent = .Timeout) :
    occ = true ∧ sent.incarnation.congestion.recovery = .Timeout := by
  cases occ
  · exact absurd h (by simp [refusalPhase])
  · exact ⟨rfl, h⟩

#print axioms offer_reset_burst_le
end BurstDef
end TcpLayerTopTimersBurst
