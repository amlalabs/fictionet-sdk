import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.Live
import NetProofs.Top.Calls.Connect
import StackProofs.Effect.SetTcpOptions
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore

/-! # A hop limit of 0 is refused by name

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
    (e = .InvalidOption → NoHops options ∨ TcpMisfit buffers) ∧ (NoHops options → e = .Full ∨ e = .InvalidOption) ∧
      (TcpMisfit buffers → e = .InvalidOption) := by
  obtain ⟨dev, _⟩ := reached
  obtain ⟨_, _, -, -, made⟩ := connect (dev := dev) ran
  split at made
  next misfit => cases made.1; exact ⟨fun _ => .inr misfit, fun _ => .inr rfl, fun _ => rfl⟩
  next fits =>
  refine and_assoc.mp ⟨?_, fun misfit => (fits misfit).elim⟩
  obtain ⟨calls, made⟩ := made
  generalize stateOf left dev = last at calls made
  generalize took : (.Err e : SocketAnswer TcpStream ConnectError) = answer at made
  cases made with
  | full => cases took; exact ⟨nofun, fun _ => .inl rfl⟩
  | refusedOptions h minted next added why kept changed =>
    obtain ⟨-, _, _, left, now⟩ := StackEffect.add_tcp_named p.storage.tcpEntries added
    rcases tcpSockets_set_options_err_spec (StackEffect.tcp_view_set_options _ ▸ changed) with ⟨_, missed⟩ | ⟨rfl, zero⟩
    · cases Library.ok_inj (missed.symm.trans (tcpSockets_row_of_ok_iff.2 ⟨_, _, left, rfl, now, rfl⟩))
    · cases took; exact ⟨fun _ => .inl zero, fun _ => .inr rfl⟩
  | noPort _ _ _ _ _ changed =>
    cases took
    exact ⟨nofun, fun zero => absurd zero (StackEffect.tcp_set_options_hops (StackEffect.tcp_view_set_options _ ▸ changed))⟩
  | refused _ _ _ _ _ changed _ _ why =>
    have hops := StackEffect.tcp_set_options_hops (StackEffect.tcp_view_set_options _ ▸ changed)
    cases why <;> cases took <;> exact ⟨nofun, fun zero => absurd zero hops⟩
  | taken => cases took

end NetAccept
