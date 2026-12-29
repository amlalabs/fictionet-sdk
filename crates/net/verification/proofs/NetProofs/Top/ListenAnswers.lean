import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.NoTcp
import NetProofs.Top.Calls.OpenNames
import NetProofs.Top.OpenCalls
import StackProofs.Effect.AddTcp
import StackProofs.Effect.SetTcpOptions
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicTcpListenStatus
import StackProofs.Top.Glue.PollTcpFreshListens

/-! # What `listen` answers on a network a program reached

The clauses `listens` and `listenRefuses` of `OpensMeet`, each with the clause's own text, for the call that runs: the
socket a taken `listen` gives is new and in LISTEN on the endpoint the program named, and a refusal has a reason the
clause names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- "Passive open": the handle is new, and it names a socket in LISTEN on the endpoint the program named. -/
theorem listen_with_listens {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T}
    {named : ListenEnd} {listener : TcpListener} {options : TcpOptions} (reached : Reached n)
    (converted : into.into at_ = ok named)
    (ran : nativeOpens.listenWith p into n at_ options = ok (.Ok listener, left)) :
    named.port ≠ 0#u16 ∧ ¬ NoHops options ∧ listener.listening.local = named ∧
      listener.listening.options = options ∧
      ∃ h, listener.listening.row = some h ∧ NoTcp n h ∧
        TcpIs left h fun s => s.state = .Listen ∧ s.listen = named := by
  obtain ⟨dev, m, first, kept⟩ := reached.live
  obtain ⟨h, row, opened⟩ := listen_with_names dev ran
  have fresh : NoTcp n h := no_tcp kept.tcp.ready.entries opened
  obtain ⟨_, again, calls, made⟩ := listen_with (dev := dev) ran
  cases Library.ok_inj (again.symm.trans converted)
  have found := opened.names.found
  generalize after : stateOf left dev = last at calls made
  generalize took : (core.result.Result.Ok listener : core.result.Result _ _) = answer at made
  have sockets_eq : left.sockets = last.sockets := by rw [← after]; rfl
  unfold TcpIs
  rw [sockets_eq] at found ⊢
  cases made with
  | taken h' minted next added kept changed last asked =>
    cases took
    cases row
    obtain ⟨_, _, _, r1⟩ := public_call_steps (.addTcp _ next added) first
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.setTcpOptions h minted options _ kept changed) r1
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.listen h minted _ _ last asked) r2
    obtain ⟨nonzero, status, told, state, listen⟩ := tcp_listen_status r3.tcpLive
      (StackEffect.tcp_view_listen _ ▸ asked) found
    exact ⟨nonzero, StackEffect.tcp_set_options_hops
      (StackEffect.tcp_view_set_options _ ▸ changed), rfl, rfl, h, rfl, fresh, status, told, state, listen⟩
  | _ => cases took

/-- A listen is refused for want of a row, for a hop limit of 0, for port 0 or for want of a name. -/
theorem listen_with_refuses {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T}
    {options : TcpOptions} {named : ListenEnd} {e : ListenError} (reached : Reached n) (converted : into.into at_ = ok named)
    (ran : nativeOpens.listenWith p into n at_ options = ok (.Err e, left)) :
    e = .Full ∨ (e = .InvalidOption ∧ NoHops options) ∨ (e = .Unaddressable ∧ (named.port = 0#u16 ∨ NoNames n)) := by
  obtain ⟨dev, m, first, kept⟩ := reached.live
  obtain ⟨_, again, calls, made⟩ := listen_with (dev := dev) ran
  cases Library.ok_inj (again.symm.trans converted)
  generalize stateOf left dev = last at calls made
  generalize took : (.Err e : SocketAnswer TcpListener ListenError) = answer at made
  cases made with
  | full => cases took; exact .inl rfl
  | refusedOptions h minted next added why kept' changed =>
    obtain ⟨_, _, _, _, row⟩ := StackEffect.add_tcp_taken p.storage.tcpEntries added
    rcases tcpSockets_set_options_err_spec (StackEffect.tcp_view_set_options _ ▸ changed) with ⟨_, missed⟩ | ⟨rfl, zero⟩
    · cases Library.ok_inj (missed.symm.trans (tcpSockets_row_of_ok_iff.2 ⟨_, _, row.left, rfl, row.now, rfl⟩))
    · cases took; exact .inr (.inl ⟨rfl, zero⟩)
  | refused h minted next added kept' changed why tried asked =>
    cases took
    refine .inr (.inr ⟨rfl, or_iff_not_imp_left.mpr fun port => ?_⟩)
    obtain ⟨names, counted, -⟩ :=
      TcpTop.names_left_spec p.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host
    cases names with
    | false => exact counted
    | true =>
      cases (first.tcpLive.fresh_listens (listener := { row := none, «local» := named, options }) kept.tcp.toTcpRowsNumbered
        ⟨port, StackEffect.tcp_set_options_hops (StackEffect.tcp_view_set_options _ ▸ changed)⟩ counted added
        (StackEffect.tcp_view_set_options _ ▸ changed) (StackEffect.tcp_view_listen _ ▸ asked)).2
  | taken => cases took

#print axioms listen_with_listens
#print axioms listen_with_refuses

end NetAccept
