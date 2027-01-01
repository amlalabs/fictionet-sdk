import StackProofs.Top.Accept.UdpNamesHeld
import StackProofs.Top.Accept.UdpUnboundIdleCall

/-! # A UDP socket without a port has nothing queued, after every public call

A send that is taken told a port the program knew before, and the row has it (`UdpNamesHeld`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {g told : Program}
  {r r' more : Records} {step : Step}

theorem UdpNamesHeld.handleBound (names : UdpNamesHeld before g) (program : ProgramOf o s before g r)
    {h : sockets.UdpHandle} (minted : h.tag ≠ 0#u64) (port : (g.port h).isSome) :
    UdpHandleBound p.udp before.sockets.udp h := by
  intro slot row found rowAt free
  obtain ⟨⟨_, q⟩, known⟩ := Option.isSome_iff_exists.mp port
  have known_ := names.selected program minted found
  simp only [udpNames, udpNameAt, rowAt, Std.bind_ok, Option.elim_some, known, ok.injEq, Prod.mk.injEq] at known_
  exact names.nonzero _ _ _ known (known_.2.symm.trans free)

theorem udpUnboundIdle_step {m : PublicModel p} {call : PublicCall p before after}
    (idle : UdpUnboundIdle p.udp before.sockets.udp) (reached : PublicReached p before m)
    (program : ProgramOf o s before g r) (names : UdpNamesHeld before g) (shown : StepOf call step)
    (tells : TellsOne o s r' more g told step) : UdpUnboundIdle p.udp after.sockets.udp := by
  refine call.udp_unbound_idle reached idle ?_
  have udp := tells.2.1
  rw [shown.said] at udp
  cases call with
  | udpSendSlice _ minted _ _ answer =>
    cases answer with
    | Err _ => trivial
    | Ok _ =>
      obtain ⟨-, -, _, -, queued⟩ := udp
      exact names.handleBound program minted (by simp [queued.port])
  | udpSendRoom _ minted _ _ answer =>
    cases answer with
    | Err _ => trivial
    | Ok _ => exact names.handleBound program minted udp.2.2.2.1
  | udpSendWritten _ minted answer =>
    cases answer with
    | Err _ => trivial
    | Ok _ =>
      obtain ⟨-, -, _, _, _, _, -, -, queued⟩ := udp
      exact names.handleBound program minted (by simp [queued.port])
  | _ => trivial

#print axioms udpUnboundIdle_step

end StackAccept
