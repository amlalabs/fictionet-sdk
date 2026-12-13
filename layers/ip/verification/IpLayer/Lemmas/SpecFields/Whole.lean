import RfcFormIpHost

/-! # Named views of when a log of the whole host is finished

`(whole H ch).Finished log`: some state `q` the log runs to owes nothing, holds no reassembly and no
held slot, and the log kept its deadlines (`OnTimeLog`). The view is a structure with one named field per
conjunct of the definition, in its order and with its text, and the two theorems between them; proofs
read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- The facts of `(whole H ch).Finished log` about the state `q` the log runs to, by name. -/
structure WholeFinished (H : Hosts) (ch : Choices) (log : List Ev) (q : State) : Prop where
  runs : Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ q₀.six = H.six₀) (HostStep H ch) log q
  owed_nil : q.owed = []
  reasm_nil : q.reasm = []
  held_none : q.held = none
  on_time : OnTimeLog H ch (whole H ch).time log

/-- `(whole H ch).Finished`, read by name. -/
theorem whole_finished_fields {H : Hosts} {ch : Choices} {log : List Ev}
    (hview : (whole H ch).Finished log) : ∃ q, WholeFinished H ch log q := by
  obtain ⟨⟨q, x_runs, x_owed_nil, x_reasm_nil, x_held_none⟩, x_on_time⟩ := hview
  exact ⟨q, x_runs, x_owed_nil, x_reasm_nil, x_held_none, x_on_time⟩

/-- `(whole H ch).Finished`, from its named facts. -/
theorem WholeFinished.finished {H : Hosts} {ch : Choices} {log : List Ev} {q : State}
    (hview : WholeFinished H ch log q) : (whole H ch).Finished log := by
  obtain ⟨x_runs, x_owed_nil, x_reasm_nil, x_held_none, x_on_time⟩ := hview
  exact ⟨⟨q, x_runs, x_owed_nil, x_reasm_nil, x_held_none⟩, x_on_time⟩

end FictionetSpec.Ip.Host.Whole
