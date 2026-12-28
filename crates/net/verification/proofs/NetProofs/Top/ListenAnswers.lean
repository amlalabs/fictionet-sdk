import NetProofs.Lemmas.Calls.Live
import NetProofs.Top.Calls.OpenNames
import NetProofs.Top.OpenCalls
import StackProofs.Effect.SetTcpOptions
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicTcpListenStatus
import StackProofs.Top.Glue.PollReturnsTcpHost

/-! # What `listen` answers on a network a program reached

The clause `listens` of `OpensMeet`, with the clause's own text, for the call that runs: the socket a taken
`listen` gives is new and in LISTEN on the endpoint the program named. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- A handle whose row was free named no socket: such a row has the tag 0. -/
private theorem no_tcp {p : PublicProfile} {n left : NetOf p} {h : sockets.TcpHandle}
    (counted : TcpEntriesCounted p.tcp n.sockets.tcp) (opened : TcpOpened n.sockets.tcp left.sockets.tcp h) :
    NoTcp n h := by
  obtain ⟨entries, old, read, was, free⟩ := opened.free
  obtain ⟨held, readHeld, _, blank⟩ := counted.read
  cases Library.ok_inj (readHeld.symm.trans read)
  have zero : old.tag = 0#u64 := blank _ old was (by rw [free]; exact fun h => nomatch h)
  refine tcpSockets_status_err_of_row_of_err (tcpSockets_row_of_err_of_ne read fun e there tag => ?_)
  cases there.symm.trans was
  exact opened.names.tag (tag.symm.trans zero)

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

#print axioms listen_with_listens

end NetAccept
