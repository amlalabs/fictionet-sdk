import TcpLayer.Inv.TopInv.LogOwes
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ResetsLead

/-! # What is owed when a SYN leaves, and when a cookie comes to be owed

No reset of its pair waits outside the queue of replies. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- At each event of the record, with what was owed before it. -/
theorem TcpRel.at_event (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {done later : List TcpSettleEv}
    {e : CallsEv Msg} (split : log = done ++ .base e :: later) :
    SynLeads (project done) e ∧ AnswersLast (project done) e ∧
      ∃ owed next, owedState (project done) = some owed ∧ owedStep owed e = some next := by
  obtain ⟨-, _, base⟩ := rel
  have cut : project log = project done ++ e :: project later := by rw [split, project_append]; rfl
  refine ⟨base.leads.syns _ _ _ cut, base.1.clock_inv.log_owes.last _ _ _ cut, ?_⟩
  obtain ⟨_, owes, -⟩ := base.1.toRel.host_queue.owed_match
  rw [cut, owedState, owedFrom_append] at owes
  obtain ⟨owed, before, rest⟩ := Option.bind_eq_some_iff.mp owes
  cases step : owedStep owed e with
  | none => simp [owedFrom, step] at rest
  | some next => exact ⟨owed, next, before, step⟩

end TcpTop
