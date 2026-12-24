import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNetTraceStartReceivePolicy
import StackProofs.Effect.Now

/-! # The clock of a fresh network

The settings give the time the interface was made at (`MadeAsAsked.started`). The interface of a fresh
network holds that time, and the call `now` answers it. Nothing is assumed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

/-- The interface of a fresh network holds the time the settings say it started at. -/
theorem MadeAsAsked.clock {o : Offsets} {start : PublicNetStart p state} {s : Settings} (asked : MadeAsAsked o start s) :
    state.ifaceState.now.micros.val = s.started := by
  obtain ⟨_, _, _, facts⟩ := new_iface_with_receive_policy start.ifaceNew start.limited
  have held : state.ifaceState.now = start.fresh.now := by
    have read := congrArg iface.InterfaceOf.now start.iface
    exact read
  rw [asked.started, held, facts.nowEq]

/-- The call `now` on a fresh network answers the time the settings say it started at: the clock part of
`ProgramOf` at the start. -/
theorem MadeAsAsked.now_at_start {o : Offsets} {start : PublicNetStart p state} {s : Settings}
    (asked : MadeAsAsked o start s) :
    ∃ clock, iface.InterfaceOf.impl.now state.ifaceState = ok clock ∧ (s.started : Int) = clock.micros.val :=
  ⟨_, StackEffect.interface_now_eq _, asked.clock.symm⟩

#print axioms MadeAsAsked.clock
#print axioms MadeAsAsked.now_at_start

end StackAccept
