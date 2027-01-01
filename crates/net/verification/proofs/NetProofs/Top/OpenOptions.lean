import NetProofs.Acceptance.OpenCalls
import NetProofs.Top.Calls.Connect

/-! # Buffers that no socket can have and a hop limit of 0 are refused by name

The clause `connectRefuses` of `OpensMeet`, with the clause's own text, for the call that runs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (TcpMisfit)
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p}

theorem connect_refuses {T S : Type} {toRemote : core.convert.Into T RemoteEnd} {toLocal : core.convert.Into S LocalEnd}
    {to_ : T} {from_ : S} {buffers : TcpBuffers} {options : TcpOptions} {e : ConnectError} (reached : Reached n)
    (ran : nativeOpens.connect p toRemote toLocal n to_ from_ buffers options = ok (.Err e, left)) :
    e = .InvalidOption ↔ TcpMisfit buffers ∨ NoHops options := by
  obtain ⟨dev, _⟩ := reached
  obtain ⟨_, _, -, -, calls, made⟩ := connect (dev := dev) ran
  generalize stateOf left dev = last at calls made
  generalize took : (.Err e : SocketAnswer TcpStream ConnectError) = answer at made
  cases made with
  | invalid why => cases took; exact iff_of_true rfl why
  | noPort _ valid | full _ _ _ _ valid => cases took; exact iff_of_false nofun valid
  | refused _ _ _ _ _ _ _ _ why _ _ _ _ _ _ valid => cases why <;> cases took <;> exact iff_of_false nofun valid
  | taken => cases took

end NetAccept
