import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Glue.PollNativeUnifiedIpWakeReassembly

/-! # At rest, no reassembly is late

The arm `Late.ip` of the whole-stack statement, in a stack that stood between two calls: IP's own wake is a time, at or
before the deadline of every reassembly of every state that IP's rules reach over the record, passed or not (RFC 1122
3.3.2, RFC 8200 4.5; `ipNativeUnifiedRel_wake_by_reassembly`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : Nat}

theorem ip_not_late_at_rest (stood : Stood o s n state m g r) (rest : AtRest state t)
    (late : IpNow s r fun st => st.q.Overdue (t + 1)) : False := by
  obtain ⟨st, control, k, open_, inside, -, over⟩ := late
  have runs := controlRun_runs control
  rw [stood.with_.holds.ip, stood.with_.records.ipLog] at runs
  obtain ⟨w, run, early⟩ := ipNativeUnifiedRel_wake_by_reassembly (reached_ip stood.with_.reached)
  obtain ⟨_, ip, -, -, ipRun, past⟩ := rest.lower_layers stood.with_.reached stood.with_.table.ready
  obtain rfl := Library.ok_inj (run.symm.trans ipRun)
  have bound := early st runs k open_ inside
  omega

end StackAccept
