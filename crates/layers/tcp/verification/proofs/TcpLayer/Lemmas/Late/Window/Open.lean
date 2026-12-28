import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Lemmas.Row.Reads.ZeroWindow

/-! # The window of the log, in the row -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {P : Prop} {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {row : conn.Conn Bf Rn}

theorem regime (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws P row) (live : row.state ≠ .TimeWait)
    (acked : row.send.iss.val < row.send.una.val) :
    zeroWindowRegime inc.agreed (proj (entries inc.log)) = decide (row.send.window = 0#u64) :=
  TcpLayerTopDataArriveQuietResidual.zeroWindowRegime_of_row_snd_sync (deviceMtu := deviceMtu) (l := l) (nm := nm)
    (lwB := bufLaw laws) (lwE := runsLaw laws) matched.snd_sync four live acked (wf.una_le_next.trans wf.next_le_max)

theorem RestedWith.shut {a : Agreed} {log : List (Entry Msg)} (rested : RestedWith true a log) : Shut a log :=
  ⟨rested.2, by simp [earliestOutstanding, rested.1.2]⟩

theorem RestedWith.four {shut : Bool} (rested : RestedWith shut inc.agreed (entries inc.log))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) : HasFourTuple row.state := by
  have stands := matched.phase_eq.symm.trans (phase_synchronized_of_established rested.1.1)
  unfold rowPhase at stands
  cases state : row.state <;> rw [state] at stands <;> trivial

theorem RestedWith.window (rested : RestedWith false inc.agreed (entries inc.log))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws P row) (live : row.state ≠ .TimeWait) :
    row.send.window ≠ 0#u64 :=
  have acked := (TcpLayerNothingLeft.row_acked matched four wf (Bool.and_eq_true_iff.mp rested.1.1).2 rested.1.2).1
  of_decide_eq_false ((regime matched four wf live acked).symm.trans rested.2)

theorem RestedWith.zeroWindow (rested : RestedWith true inc.agreed (entries inc.log))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws P row) (live : row.state ≠ .TimeWait) :
    TcpLayerRetransmitTimeout.zeroWindow row = true := by
  have acked := (TcpLayerNothingLeft.row_acked matched four wf (Bool.and_eq_true_iff.mp rested.1.1).2 rested.1.2).1
  have started : row.incarnation.send.una ≠ row.incarnation.send.iss := fun same =>
    absurd (congrArg UScalar.val same) acked.ne'
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true started, (regime matched four wf live acked).symm.trans rested.2⟩

end TcpLayerTopInv
