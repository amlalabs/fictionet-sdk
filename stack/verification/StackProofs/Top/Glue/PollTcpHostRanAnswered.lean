import StackProofs.Top.Glue.PollTcpHostRan
import TcpLayer.Top.Calls.CallsAnswered

/-! # Each host call of a run has its answer right behind it -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

theorem TcpHostRan.answered {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {deviceMtu : U32} {opens : Usize → Prop} {timed : Bool} {now : U64}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last) :
    TcpTop.CallsAnswered (tcpHostEvents calls) := by
  induction ran with
  | nil => exact .nil
  | @call _ _ _ question _ _ _ _ ran _ ih =>
    rcases question with _ | _ | _
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj run).1
      exact .call ih
    all_goals exact .other nofun nofun (.other nofun nofun ih)
  | rows _ _ ih | room _ _ ih => exact ih
  | sent _ _ _ _ _ _ ih | received _ _ _ _ _ _ _ ih => exact .call ih

#print axioms TcpHostRan.answered

end StackGlue.Poll
