import StackProofs.Top.Accept.StandsAt
import StackProofs.Top.Accept.ProgramOfFrame

/-! # A call that leaves the state as it was

The state stands again after a call that changed nothing: with nothing more on record, at the ledger
`Program.after` gives. The step is no poll, took no frame, and sets neither the receive limit nor
whether the host answers for every address; its clock and its addresses are those of the state.

Nothing here is a clause of the whole-stack statement: it is the last part of `CallReplays` for the calls that only
ask. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem Records.and_nothing (r : Records) : r.and {} = r := by
  cases r
  simp [Records.and]

variable {p : PublicProfile}

theorem StandsAt.same_state {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {g : Program} {r : Records}
    (stands : StandsAt o s n state g r) {step : Step}
    (clock : ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem state.ifaceState = ok clock ∧ step.now = clock.micros.val)
    (addressing : iface.InterfaceOf.addressing p.link.mem p.ip.mem state.ifaceState = ok step.addressing)
    (noPoll : step.noPoll) (read : step.read = [])
    (limit : ∀ asked, step.call ≠ .receiveLimit asked) (anyIp : ∀ on, step.call ≠ .anyIp on)
    (nothing : step.givesNothing) :
    StandsAt o s n state (g.after o s step (r.and {}) {} g.tcpNow) (r.and {}) := by
  obtain ⟨m, reached, records, program, table⟩ := stands
  rw [Records.and_nothing]
  refine ⟨m, reached, records, ?_, table⟩
  refine program.frame rfl (Program.after_sockets o s g step r {} g.tcpNow noPoll read rfl rfl) ?_ ?_ clock
    ⟨_, addressing, rfl⟩ (program.given.after o s step r {} g.tcpNow nothing) program.tcpNow ?_
  · rw [← program.limit]
    simp only [Program.after]
  · rw [← program.anyIp]
    simp only [Program.after]
  · intro polled last
    refine program.settled polled ?_
    unfold Step.noPoll at noPoll
    simp only [Program.after] at last
    cases call : step.call <;> simp_all

end StackAccept
