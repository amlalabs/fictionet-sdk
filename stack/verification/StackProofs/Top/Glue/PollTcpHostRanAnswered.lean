import StackProofs.Top.Glue.PollTcpHostRan
import TcpLayer.Top.Calls.CallsAnswered
import TcpLayer.Top.Calls.NamesBelow

/-! # Each host call of a run has its answer right behind it, and only an OPEN is answered with a name -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {deviceMtu : U32} {opens : Usize → Prop} {timed : Bool} {now : U64}
  {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}

theorem TcpHostRan.answered (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last) :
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

/-- Each answer with a name is that of an OPEN. -/
def NamedByOpens (calls : List (TcpSettleCall × TcpSettleAnswer)) : Prop :=
  ∀ question nm out, (question, .inl (.Named nm, out)) ∈ calls →
    ∃ call data, question = .inl (call, data) ∧ TcpLayerTopJoin.opensCall call = true

theorem TcpHostRan.named_by_opens (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last) :
    NamedByOpens calls := by
  intro question nm out named
  induction ran with
  | nil => cases named
  | call _ _ ran _ ih =>
    rcases List.mem_cons.mp named with is | later
    · cases is
      rcases question with ⟨call, data⟩ | _ | _
      · exact ⟨call, data, rfl, TcpTop.named_opens ran⟩
      all_goals
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv ran
        cases (Library.ok_pair_inj run).1
    · exact ih later
  | rows _ _ ih | room _ _ ih => exact ih named
  | sent _ _ _ _ _ _ ih | received _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp named with is | later
    · cases is
    · exact ih later

#print axioms TcpHostRan.answered
#print axioms TcpHostRan.named_by_opens

end StackGlue.Poll
