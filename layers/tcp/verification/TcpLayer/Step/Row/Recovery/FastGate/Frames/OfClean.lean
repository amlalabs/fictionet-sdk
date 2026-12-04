import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- `cong_sync`: a row in fast recovery while established is in NewReno recovery or a loss
episode. -/
theorem not_fast_of_clean {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (clean : established inc.agreed inc.proto = true →
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none) :
    row.congestion.recovery = .Fast → established inc.agreed inc.proto = true → False := by
  intro hf he
  obtain ⟨-, -, -, -, -, hfi, -⟩ := hrm.cong_sync four he
  obtain ⟨hr, hl⟩ := clean he
  rcases hfi.mp hf with h1 | h1
  · rw [hr] at h1; cases h1
  · rw [hl] at h1; cases h1

/-- **The clean frame.** Every clause field kept, and the row is not in fast recovery while
established: the clauses outside the partial-ACK one are kept, and that one is vacuous. -/
theorem FastGate.of_clean {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (next : row'.send.next = row.send.next) (smax : row'.send.max = row.send.max)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (repair : row'.congestion.repair = row.congestion.repair)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (budget : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (epPartial : row'.send_cold.ep_partial = row.send_cold.ep_partial)
    (est : established inc'.agreed inc'.proto = true → established inc.agreed inc.proto = true)
    (noFast : row.congestion.recovery = .Fast → established inc.agreed inc.proto = true → False)
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    FastGate row' inc' :=
  h.of_same four state next smax recovery recover repair sackA resend credit budget sent epPartial
    (fun hfa _ he => (noFast hfa (est he)).elim) limited

#print axioms not_fast_of_clean
#print axioms FastGate.of_clean

end TcpLayerTopRowRecovery
