import StackProofs.Top.Accept.RunStands
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleReached
import StackProofs.Top.Glue.PollPublicTcpListenStatus

/-! # A read told that the state is wrong

`ReceiveRefused` allows `InvalidState` to a socket without a connection, to one that listens, and after an end that no other
answer names (`state_wrong_cases`). `listens_run` is a run after which a socket listens, `established_run` one after which a
socket has a connection and does not listen. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

/-- The reasons for `InvalidState`, whatever is on record. No want of memory is one, nor an end with an answer of its own. -/
theorem state_wrong_cases {o : Offsets} {s : Settings} {r : Records} {g : Program} {h : sockets.TcpHandle} {count : Option Usize}
    (refused : ReceiveRefused o s r g h count .InvalidState) :
    g.nm h = none ∨ TcpStateNow o s r g h .Listen ∨ ∃ nm n why, g.nm h = some nm ∧ Answers o s r nm n (.Refused why) [] ∧
      why ≠ .InsufficientResources ∧ why ≠ .ConnectionClosing ∧ why ≠ .ConnectionReset ∧ why ≠ .ConnectionRefused ∧
      why ≠ .ConnectionTimedOut := by
  cases refused with
  | never no => exact .inl no
  | listens waits => exact .inr (.inl waits)
  | over _ nm why has _ gives reads =>
    obtain ⟨n, -, gives⟩ := gives
    exact .inr (.inr ⟨nm, n, why, has, gives, reads⟩)

variable (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey)

include sources ports ipv4Ids

/-- A program adds two sockets and listens with the first. -/
theorem listens_run : ∃ (initial final : Net.State) (start : PublicNetStart Net initial) (calls : PublicTrace Net initial final)
    (s : Settings) (steps : List Step) (g : Program) (now : Records) (h : sockets.TcpHandle),
    MadeAsAsked codeOffsets start s ∧ StepsOf (fun _ _ => StepOf) calls steps ∧ Replay codeOffsets s steps g now ∧
    TcpStateNow codeOffsets s now g h .Listen := by
  obtain ⟨iface0, ss, start, o, -⟩ := full_echoed sources ports ipv4Ids 0#u32 (Array.repeat 32#usize 0#u8)
    80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  let added : PublicTrace Net (rest iface0 ss) (rest o.iface1 o.added₂) :=
    .cons (.setIpAddrs bareIpLoopbackCidrs true o.iface1 o.told o.setIpAddrs) <|
    .cons (.addTcp loopbackTcpBuffers (.Ok o.server) o.added₁ o.addServer) <|
    .cons (.addTcp loopbackTcpBuffers (.Ok o.client) o.added₂ o.addClient) <| .nil _
  let calls := join added <| .cons (.listen o.server o.mintedServer ⟨none, 80#u16⟩ (.Ok ()) o.listening
    (StackEffect.tcp_view_listen _ ▸ o.listen)) <| .nil _
  obtain ⟨s, _, steps, g, r, asked, listed, replay, _, _, stood⟩ := replay_of start calls
  refine ⟨_, _, start, calls, s, steps, g, r, o.server, asked, listed, replay, ?_⟩
  obtain ⟨_, _, rfl, -, last⟩ := steps_join _ _ listed
  obtain ⟨listen, _, rfl, shown, last⟩ := steps_cons last
  obtain rfl := steps_nil last
  obtain ⟨_, _, _, told, _, -, -, rfl, -, -, tells, -⟩ := Replay.last replay
  have tcp := tells.1.1
  rw [shown.said] at tcp
  obtain ⟨held, _, _, -, -, rfl, -⟩ := tcp
  obtain ⟨found, row⟩ := tcp_row_of_returns o.listening o.server
  cases found with
  | Err _ => exact (stood.with_.program.tcp_not_refused held row).elim
  | Ok slot =>
    obtain ⟨-, listens, -⟩ := tcp_listen_status stood.with_.reached.tcpLive o.listen row
    exact (stood.with_.state_now o.mintedServer ⟨row, listens⟩).2

/-- Four polls carry the handshake of a client to the listening socket. -/
theorem established_run : ∃ (initial final : Net.State) (start : PublicNetStart Net initial)
    (calls : PublicTrace Net initial final) (s : Settings) (steps : List Step) (g : Program) (now : Records)
    (h : sockets.TcpHandle), MadeAsAsked codeOffsets start s ∧ StepsOf (fun _ _ => StepOf) calls steps ∧
    Replay codeOffsets s steps g now ∧ TcpStateNow codeOffsets s now g h .Established ∧
    ¬ TcpStateNow codeOffsets s now g h .Listen := by
  obtain ⟨_, _, start, o, _, _, _, _, -, facts, -⟩ := full_echoed sources ports ipv4Ids 0#u32 (Array.repeat 32#usize 0#u8)
    80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  obtain ⟨s, _, steps, g, r, asked, listed, replay, _, _, stood⟩ := replay_of start o.calls
  obtain ⟨-, -, not_⟩ := stood.with_.established o.mintedServer o.status facts.accepted
  obtain ⟨_, row, -⟩ := tcpSockets_status_ok_spec o.status
  exact ⟨_, _, start, o.calls, s, steps, g, r, o.server, asked, listed, replay,
    facts.accepted ▸ (stood.with_.state_now o.mintedServer ⟨row, tcp_status_state row o.status⟩).2, not_⟩

end StackAccept

#print axioms StackAccept.state_wrong_cases
#print axioms StackAccept.listens_run
#print axioms StackAccept.established_run
