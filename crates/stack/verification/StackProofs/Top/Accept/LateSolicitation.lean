import LinkLayer.Top.Called.NeverDeferred
import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.LinkWakeLate

/-! # At rest, the first Router Solicitation is not late

The arm `Late.solicitation` of the whole-stack statement, in a stack that stood between two calls. Until the first
solicitation goes, Link asks to be woken by the end of the longest delay before it (RFC 4861 6.3.7), also when it was
polled late or a router advertised itself first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Rfc LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : Nat}

theorem solicitation_not_late_at_rest (stood : Stood o s n state m g r) (rest : AtRest state t)
    (late : LinkNow s r fun q => SolicitationLate False q t) : False := by
  obtain ⟨q, runs, on, -, none_, ⟨e, enabled, over⟩, -⟩ := late
  have reached := stood.with_.reached
  obtain ⟨same, allowed⟩ := link_log_read (n := n) reached
  rw [stood.with_.records.linkLog, same, stood.with_.holds.link] at runs
  obtain ⟨_, ran, -⟩ := ticks_left_out stood.starts.ticks stood.starts.late allowed.choose_spec
  obtain ⟨_, rfl, back⟩ := runs_back ran runs
  have unsent := Unsolicited.after_start ⟨_, back, on, none_, e, enabled, Nat.le_of_lt over⟩ stood.starts.ticks
    stood.starts.late allowed
  rw [List.take_append_drop] at unsent
  obtain ⟨w, run, early⟩ := reached.link_wake_by_solicitation (by rw [stood.link.called.never_deferred]; rfl)
  obtain ⟨_, _, linkRun, past, -⟩ := rest.lower_layers reached stood.with_.table.ready
  obtain rfl := Library.ok_inj (run.symm.trans linkRun)
  have bound := early t unsent
  omega

end StackAccept
