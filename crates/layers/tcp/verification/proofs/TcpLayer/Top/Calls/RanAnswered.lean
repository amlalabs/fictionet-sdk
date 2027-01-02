import TcpLayer.Top.Calls.CallsAnswered
import TcpLayer.Top.Calls.CallsRan
import TcpLayer.Top.Calls.NamesBelow

/-! # Each call of a run has its answer right behind it, and only an OPEN is answered with a name -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : Tcp M Bf Rn Rw Ow} {calls : Ran}

theorem CallsRan.answered (ran : CallsRan mem deviceMtu opens now host calls last) : CallsAnswered (callEvents calls) := by
  induction ran with
  | nil => exact .nil
  | @call _ _ _ _ question _ _ _ _ ran _ ih =>
    rcases question with _ | _ | _
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj run).1
      exact .call ih
    all_goals exact .other nofun nofun (.other nofun nofun ih)
  | unsent _ _ _ ih | unread _ _ _ ih | room _ _ _ ih | lent _ _ _ ih => exact ih
  | sent _ _ _ _ _ ih | received _ _ _ _ _ ih | closed _ _ _ ih | aborted _ _ _ ih => exact .call ih

/-- Each answer with a name is that of an OPEN. -/
def NamedByOpens (calls : Ran) : Prop :=
  ∀ question nm out, (question, .inl (.Named nm, out)) ∈ calls →
    ∃ call data, question = .inl (call, data) ∧ opensCall call = true

theorem CallsRan.named_by_opens (ran : CallsRan mem deviceMtu opens now host calls last) : NamedByOpens calls := by
  intro question nm out named
  induction ran with
  | nil => cases named
  | @call _ _ _ _ question _ _ _ _ ran _ ih =>
    rcases List.mem_cons.mp named with is | later
    · cases is
      rcases question with ⟨call, data⟩ | _ | _
      · exact ⟨call, data, rfl, named_opens ran⟩
      all_goals
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv ran
        cases (Library.ok_pair_inj run).1
    · exact ih later
  | unsent _ _ _ ih | unread _ _ _ ih | room _ _ _ ih | lent _ _ _ ih => exact ih named
  | sent _ _ _ _ _ ih | received _ _ _ _ _ ih => exact ih ((List.mem_cons.mp named).resolve_left nofun)
  | @closed _ _ _ _ said _ _ _ _ _ ih =>
    exact ih ((List.mem_cons.mp named).resolve_left (by rcases said with _ | _ | _ <;> nofun))
  | @aborted _ _ _ _ said _ _ _ _ _ ih =>
    exact ih ((List.mem_cons.mp named).resolve_left (by unfold TcpEffect.abortSaid; split <;> nofun))

#print axioms CallsRan.answered
#print axioms CallsRan.named_by_opens

end TcpTop
