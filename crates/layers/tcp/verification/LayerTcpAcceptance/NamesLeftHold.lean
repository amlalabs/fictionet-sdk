import LayerTcpAcceptance.InUseHold
import LayerTcpAcceptance.OpenAnswers
import LayerTcpAcceptance.StackCalls
import TcpLayer.Top.Calls.NamesLeft

/-! # `Tcp::names_left` answers as `NamesLeft` says -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- The clause of `ReadsOk` on `names_left`. -/
theorem SizedRel.namesLeft {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv}
    {h : List LayerEvSettle} (given : SizedRel mem laws c s l h) :
    ∃ said, stream.Tcp.names_left mem s = ok said ∧ (said = true ↔ NamesLeft l) := by
  obtain ⟨-, _, base, -⟩ := given.1.1
  obtain ⟨_, _, rows, -⟩ := base.witness
  obtain ⟨said, run, is⟩ := TcpTop.names_left_spec mem s
  exact ⟨said, run, is.trans (not_congr (lastName_iff rows.rows)).symm⟩

#print axioms SizedRel.namesLeft

end TcpLayerAcceptance
