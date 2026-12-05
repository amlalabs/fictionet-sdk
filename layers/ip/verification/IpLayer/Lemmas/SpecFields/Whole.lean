import RfcFormIpHost

/-! # Named views of when a log of the whole host is finished

`(whole cfg ch).Finished log`: some state `q` the log runs to owes nothing, holds no reassembly and no
held slot, and the log kept its deadlines (`OnTimeLog`). The view is a structure with one named field per
conjunct of the definition, in its order and with its text, and the two theorems between them; proofs
read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- The facts of `(whole cfg ch).Finished log` about the state `q` the log runs to, by name. -/
structure WholeFinished (cfg : HostConfig) (ch : Choices) (log : List Ev) (q : State) : Prop where
  runs : Machines.Rfc.Runs State.Initial (Step cfg ch) log q
  owed_nil : q.owed = []
  reasm_nil : q.reasm = []
  held_none : q.held = none
  on_time : OnTimeLog cfg ch (whole cfg ch).time log

/-- `(whole cfg ch).Finished`, read by name. -/
theorem whole_finished_fields {cfg : HostConfig} {ch : Choices} {log : List Ev}
    (hview : (whole cfg ch).Finished log) : ∃ q, WholeFinished cfg ch log q := by
  obtain ⟨⟨q, x_runs, x_owed_nil, x_reasm_nil, x_held_none⟩, x_on_time⟩ := hview
  exact ⟨q, x_runs, x_owed_nil, x_reasm_nil, x_held_none, x_on_time⟩

/-- `(whole cfg ch).Finished`, from its named facts. -/
theorem WholeFinished.finished {cfg : HostConfig} {ch : Choices} {log : List Ev} {q : State}
    (hview : WholeFinished cfg ch log q) : (whole cfg ch).Finished log := by
  obtain ⟨x_runs, x_owed_nil, x_reasm_nil, x_held_none, x_on_time⟩ := hview
  exact ⟨⟨q, x_runs, x_owed_nil, x_reasm_nil, x_held_none⟩, x_on_time⟩

end FictionetSpec.Ip.Host.Whole
