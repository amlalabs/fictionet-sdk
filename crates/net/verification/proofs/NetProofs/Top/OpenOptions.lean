import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.UdpRowFound
import NetProofs.Top.Calls.BindUdp
import NetProofs.Top.Calls.Connect
import StackProofs.Effect.SetTcpOptions
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # A hop limit of 0 is refused by name

The clauses `connectRefuses` and `bindRefuses` of `OpensMeet`, with the clauses' own text, for the calls that run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p}

theorem connect_with_refuses {T S : Type} {toRemote : core.convert.Into T RemoteEnd} {toLocal : core.convert.Into S LocalEnd}
    {to_ : T} {from_ : S} {options : TcpOptions} {e : ConnectError} (reached : Reached n)
    (ran : nativeOpens.connectWith p toRemote toLocal n to_ from_ options = ok (.Err e, left)) :
    (e = .InvalidOption → NoHops options) ∧ (NoHops options → e = .Full ∨ e = .InvalidOption) := by
  obtain ⟨dev, _⟩ := reached
  obtain ⟨_, _, _, _, _, _, calls, made⟩ := connect_with (dev := dev) ran
  generalize stateOf left dev = last at calls made
  generalize took : (.Err e : SocketAnswer TcpStream ConnectError) = answer at made
  cases made with
  | full => cases took; exact ⟨nofun, fun _ => .inl rfl⟩
  | refusedOptions h minted next added why kept changed =>
    obtain ⟨_, _, _, _, row⟩ := StackEffect.add_tcp_taken p.storage.tcpEntries added
    rcases tcpSockets_set_options_err_spec (StackEffect.tcp_view_set_options _ ▸ changed) with ⟨_, missed⟩ | ⟨rfl, zero⟩
    · cases Library.ok_inj (missed.symm.trans (tcpSockets_row_of_ok_iff.2 ⟨_, _, row.left, rfl, row.now, rfl⟩))
    · cases took; exact ⟨fun _ => zero, fun _ => .inr rfl⟩
  | noPort _ _ _ _ _ changed =>
    cases took
    exact ⟨nofun, fun zero => absurd zero (StackEffect.tcp_set_options_hops (StackEffect.tcp_view_set_options _ ▸ changed))⟩
  | refused _ _ _ _ _ changed _ _ why =>
    have hops := StackEffect.tcp_set_options_hops (StackEffect.tcp_view_set_options _ ▸ changed)
    cases why <;> cases took <;> exact ⟨nofun, fun zero => absurd zero hops⟩
  | taken => cases took

theorem bind_udp_with_refuses_option {T : Type} {into : core.convert.Into T LocalEnd} {at_ : T} {options : UdpOptions} {e : BindError}
    (reached : Reached n) (ran : nativeOpens.bindUdpWith p into n at_ options = ok (.Err e, left)) :
    (e = .InvalidOption → options.hop_limit = some 0#u8) ∧
      (options.hop_limit = some 0#u8 → e = .Full ∨ e = .InvalidOption) := by
  obtain ⟨dev, _, first, _⟩ := reached.live
  obtain ⟨_, _, calls, made⟩ := bind_udp_with (dev := dev) ran
  generalize stateOf left dev = last at calls made
  generalize took : (.Err e : SocketAnswer BoundSocket BindError) = answer at made
  cases made with
  | full => cases took; exact ⟨nofun, fun _ => .inl rfl⟩
  | refusedOptions h minted next added why kept changed =>
    obtain ⟨_, _, _, _, held⟩ := udp_row_held (udp_table_of first) added
    cases (udp_set_options_of_run p.storage.udpEntries (StackEffect.udp_view_set_options _ ▸ changed)).1 with
    | stale missed => cases Library.ok_inj (missed.symm.trans (held.names minted).found)
    | zeroHop _ _ zero => cases took; exact ⟨fun _ => zero, fun _ => .inr rfl⟩
  | noPort _ _ _ _ _ changed =>
    cases (udp_set_options_of_run p.storage.udpEntries (StackEffect.udp_view_set_options _ ▸ changed)).1 with
    | set _ _ _ hops => cases took; exact ⟨nofun, fun zero => absurd zero hops⟩
  | refused _ _ _ _ _ changed _ _ why =>
    cases (udp_set_options_of_run p.storage.udpEntries (StackEffect.udp_view_set_options _ ▸ changed)).1 with
    | set _ _ _ hops => cases why <;> cases took <;> exact ⟨nofun, fun zero => absurd zero hops⟩
  | taken => cases took

#print axioms connect_with_refuses
#print axioms bind_udp_with_refuses_option

end NetAccept
