import StackProofs.Top.Accept.IpRulesOfCode
import StackProofs.Top.Accept.IpTimes
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Control.PublicRecord

/-! # `RecordsHold.control` and `RecordsHold.ipLeft` at every reached state

Every event of IP's record is explained, and every packet IP left alone is one the text lets it leave. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {s : Settings} {n : Nat} {r : Records}

/-- `RecordsHold.control`, of the records `r`. -/
theorem ip_controlled (reached : PublicReached p state m) (records : RecordsOf n m r) (holds : HoldsSettings s m) :
    IpNow s r fun _ => True := by
  obtain ⟨st, run⟩ := reached.controlled
  exact ⟨st, records.ipLog ▸ holds.control run.control, trivial⟩

/-- `RecordsHold.ipLeft`, of the records `r`. -/
theorem ip_left (reached : PublicReached p state m) (records : RecordsOf n m r) (holds : HoldsSettings s m) {now : Nat}
    (times : IpTimes s r.ipLog now) :
    LeftOnly (ipRules s) RfcFormIpReading.ipReading (IpBusy s.ip (ipStart s)) r.ipLog r.ipEvents := by
  have rise := times.rise
  unfold ipStart
  rw [ipRules_code, holds.ip, records.ipLog] at rise
  rw [ipRules_code, holds.ip, records.ipLog, records.ipEvents]
  intro before b after same
  obtain ⟨done, later, log, kept, control, busy⟩ := reached.ip_left rise before b after same
  exact ⟨done, later, log, kept, control, busy.start_imp fun _ made => IpLayerTop.ipEvolvedStart_imp holds.messages made⟩

end StackAcceptJoin
