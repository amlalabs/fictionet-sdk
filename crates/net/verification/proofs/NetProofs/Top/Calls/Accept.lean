import NetProofs.Lemmas.Calls.Between
import StackProofs.Top.Glue.ListenerListed
import StackProofs.Top.Glue.ListenerMinted

/-! # `Net::accept` is the stack's `accept` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

/-- `Net::accept` runs the stack's `accept` on the listener and nothing else. -/
theorem accept_eq {p : PublicProfile} (n : NetOf p) (listener : fictionet_net.net.handles.TcpListener) :
    fictionet_net.net.Net.accept p.tcp p.udp p.link.mem p.ip.mem n listener = (do
      let r ← sockets.listener.SocketSet.accept p.tcp p.udp n.sockets listener.listening
      ok (told (Option.map fun h => { h }) r.1, { n with sockets := r.2.1 }, { listening := r.2.2 })) := by
  simp only [fictionet_net.net.Net.accept]
  congr 1
  funext ⟨a, ss, kept⟩
  cases a with
  | Ok taken =>
    cases taken <;> simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map, told,
      fictionet_net.net.Net.accept.closure.Insts.CoreOpsFunctionFnOnceTupleTcpHandleTcpStream.call_once]
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, told,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- So it is one public `accept`, whose answer the user gets, and the listener is
the one the stack left. -/
theorem accept {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {listener kept : fictionet_net.net.handles.TcpListener}
    {answer} (minted : ListenerMinted listener.listening)
    (ran : fictionet_net.net.Net.accept p.tcp p.udp p.link.mem p.ip.mem n listener = ok (answer, n', kept)) :
    ∃ given next below, answer = told (Option.map fun h => { h }) given ∧
      Leaves (before := stateOf n dev) (one (.accept listener.listening minted given next kept.listening below))
        (stateOf n' dev) := by
  rw [accept_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl, rfl⟩ := rest
  exact ⟨r.1, r.2.1, run, rfl, rfl⟩

/-- A stream that `Net::accept` gives is one of the sockets of the listener, so its tag is not 0. -/
theorem accept_stream {p : PublicProfile} {n n' : NetOf p} {listener kept : fictionet_net.net.handles.TcpListener}
    {stream : fictionet_net.net.handles.TcpStream} (reached : Reached n)
    (minted : ∀ h, listener.listening.first = some h → h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.accept p.tcp p.udp p.link.mem p.ip.mem n listener = ok (.Ok (some stream), n', kept)) :
    Listed p.tcp n.sockets.tcp listener.listening.first listener.listening.held.val stream.h ∧ stream.h.tag ≠ 0#u64 := by
  obtain ⟨_, _, stands⟩ := reached.between
  rw [accept_eq] at ran
  obtain ⟨⟨given, _, _⟩, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨given_eq, -, -⟩ := rest
  cases accept_run run with
  | client made =>
    cases given_eq
    have listed := made.listed p.storage.tcpEntries
    exact ⟨listed, listed.tagged stands.table.tagged minted⟩
  | _ => cases given_eq

/-- The listener that `Net::accept` leaves keeps all but its list of sockets, and it can be given to the next call. -/
theorem accept_listener {p : PublicProfile} {n n' : NetOf p} {listener kept : fictionet_net.net.handles.TcpListener}
    {answer} (reached : Reached n) (minted : ListenerMinted listener.listening)
    (ran : fictionet_net.net.Net.accept p.tcp p.udp p.link.mem p.ip.mem n listener = ok (answer, n', kept)) :
    kept.listening = { listener.listening with
      first := kept.listening.first, last := kept.listening.last, held := kept.listening.held } ∧
      ListenerMinted kept.listening := by
  obtain ⟨_, _, stands⟩ := reached.between
  rw [accept_eq] at ran
  obtain ⟨⟨_, _, _⟩, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨-, -, rfl⟩ := rest
  exact ⟨(accept_run run).keeps, (tcpNamedTagged_names p.storage.tcpEntries p.storage.tcpLayer
    p.storage.tcpMemory).accept_minted (accept_run run) stands.table.tagged minted⟩

end NetCalls
