import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.LinkWakeLate

/-! # At rest, no ARP lookup is late

The arm `Late.lookup` of the whole-stack statement, in a stack that stood between two calls: Link asks to be woken when the
last request of an open lookup is a second old, to ask again or to tell the failure. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Rfc LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : Nat}

theorem lookup_not_late_at_rest (stood : Stood o s n state m g r) (rest : LowerAtRest state t) (ether : s.link.bareIp = false)
    (late : LinkNow s r fun q => ArpLate q.state t) : False := by
  obtain ⟨q, runs, addressed, hop, four, open_, over⟩ := late
  have reached := stood.with_.reached
  obtain ⟨same, allowed⟩ := link_log_read (n := n) reached
  rw [stood.with_.records.linkLog, same, stood.with_.holds.link] at runs
  rw [stood.with_.holds.link] at ether
  obtain ⟨_, ran, -⟩ := ticks_left_out stood.starts.ticks stood.starts.late allowed.choose_spec
  obtain ⟨_, rfl, back⟩ := runs_back ran runs
  have due := LookupDue.after_start ⟨ether, _, back, addressed, hop, four, open_, over⟩ stood.starts.ticks stood.starts.late allowed
  rw [List.take_append_drop] at due
  obtain ⟨w, run, early⟩ := reached.link_wake_by_lookup
  obtain ⟨_, _, linkRun, past, -⟩ := rest.layers reached
  obtain rfl := Library.ok_inj (run.symm.trans linkRun)
  have bound := early t due
  omega

end StackAccept
