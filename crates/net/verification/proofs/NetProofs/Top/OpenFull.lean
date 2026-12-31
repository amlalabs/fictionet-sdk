import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.TcpNoRoom
import NetProofs.Top.Calls.Connect

/-! # When `connect` answers `Full`

"`Full` when no row is free": the last part of the clause `connect` of `RefusalsMeet`, with the clause's own text, for the call
that runs. What another refusal leaves is in `TcpFreed.lean`, and of `listen` in `ListenRefused.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p} {buffers : TcpBuffers}

/-- "`Full` when no row is free." -/
theorem connect_full {T S : Type} {toRemote : core.convert.Into T RemoteEnd} {toLocal : core.convert.Into S LocalEnd}
    {to_ : T} {from_ : S} {e : ConnectError} {options : TcpOptions} (reached : Reached n)
    (ran : nativeOpens.connect p toRemote toLocal n to_ from_ buffers options = ok (.Err e, left)) :
    e = .Full → ¬ TcpRoom n buffers 1 := by
  rintro full ⟨rows, -, length, suits⟩
  obtain ⟨dev, _, stands⟩ := reached.between
  obtain ⟨_, _, -, -, made⟩ := connect (dev := dev) ran
  split at made
  · cases made.1; cases full
  obtain ⟨calls, made⟩ := made
  generalize stateOf left dev = last at calls made
  generalize took : (.Err e : SocketAnswer TcpStream ConnectError) = answer at made
  cases made with
  | full next added =>
    obtain ⟨row, rfl⟩ := List.length_eq_one_iff.mp length
    exact stands.no_room added _ (suits row (List.mem_singleton.mpr rfl))
  | refusedOptions | noPort => cases took; cases full
  | refused _ _ _ _ _ _ _ _ why => cases why <;> cases took <;> cases full
  | taken => cases took

end NetAccept
