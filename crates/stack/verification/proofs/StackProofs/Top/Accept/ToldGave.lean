import StackProofs.Top.Accept.SentOn

/-! # What a call told the program about its connections and the octets it gave

`Tells.toldGave`: whatever call it was, `Tells` moves the names (`Program.nm`) and the octets given
(`Program.gave`) in one of four ways, and it moves `Program.got` in none (`Tells.got`).

The `accept` that listens again on the row its listener holds does not say in `Tells` that the program
has that socket. The caller gives it (`known`): `accept` refuses a handle it does not know.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The four ways a call moves the names and the octets given. `calls` are the user's calls on TCP's
record in it. -/
inductive ToldGave (calls : List UserCall) (g told : Program) : Prop where
  | quiet (quiet : ∀ c ∈ calls, c.Quiet) (nm : told.nm = g.nm) (gave : told.gave = g.gave)
      (tcps : ∀ h ∈ g.tcps, h ∈ told.tcps)
  | opened (h : sockets.TcpHandle) (call : TcpHostCall) (n : TcpName) (opens : OpensOnce calls (g.nm h) call n)
      (nm : told.nm = put g.nm h (some n)) (gave : told.gave = put g.gave h []) (has : h ∈ told.tcps)
      (tcps : ∀ h ∈ g.tcps, h ∈ told.tcps)
  | gone (h : sockets.TcpHandle) (quiet : ∀ c ∈ calls, c.Quiet) (nm : told.nm = put g.nm h none)
      (gave : told.gave = put g.gave h []) (tcps : ∀ k ∈ g.tcps, k ≠ h → k ∈ told.tcps)
  | sent (h : sockets.TcpHandle) (n : TcpName) (octets : List U8) (named : g.nm h = some n)
      (sends : SendsOf calls n octets) (nm : told.nm = g.nm) (gave : told.gave = put g.gave h (g.gave h ++ octets))
      (tcps : ∀ h ∈ g.tcps, h ∈ told.tcps)

/-- TCP answered each of these calls. -/
theorem ToldGave.answered {calls : List UserCall} {g told : Program} (moves : ToldGave calls g told) (q : TcpHostCall) :
    UserCall.unanswered q ∉ calls := by
  cases moves with
  | quiet quiet | gone _ quiet => exact quiet _
  | opened _ _ _ opens => exact opens.answered q
  | sent _ _ _ _ sends => exact sends.answered q

/-- An `accept` that keeps the row its listener holds was for a socket the program has. -/
def AcceptKnown (g : Program) (call : ProgramCall) : Prop :=
  ∀ listener kept h, call = .tcpAccept listener (.Ok none) kept → listener.row = some h → h ∈ g.tcps

variable {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}

private theorem quiet_of_nil {calls : List UserCall} (none_ : calls = []) : ∀ c ∈ calls, c.Quiet := by
  rw [none_]; intro c mem; cases mem

private theorem toldGave_same {calls : List UserCall} (quiet : ∀ c ∈ calls, c.Quiet) (nm : told.nm = g.nm)
    (gave : told.gave = g.gave) (tcps : told.tcps = g.tcps) : ToldGave calls g told :=
  .quiet quiet nm gave fun _ has => by rw [tcps]; exact has

private theorem toldGave_nextRow {calls : List UserCall} {listener kept : sockets.listener.Listening}
    (next : NextRow calls g told s r listener kept) : ToldGave calls g told ∧ told.got = g.got := by
  rcases next with ⟨_, refused, rfl, _⟩ | ⟨row, _, _, _, call, nm, opens, _, rfl, _⟩
  · exact ⟨toldGave_same refused.quiet rfl rfl rfl, rfl⟩
  · exact ⟨.opened row call nm opens rfl rfl List.mem_cons_self fun _ has => List.mem_cons_of_mem _ has, rfl⟩

private theorem toldGave_without {calls : List UserCall} (h : sockets.TcpHandle) (quiet : ∀ c ∈ calls, c.Quiet) :
    ToldGave calls g (g.withoutTcp h) :=
  .gone h quiet rfl rfl fun _ has ne => by simp [Program.withoutTcp, has, ne]

/-- The call is on TCP's sockets. -/
def onTcp : ProgramCall → Bool
  | .tcpAdd .. | .tcpListen .. | .tcpConnect .. | .tcpAccept .. | .tcpClose .. | .tcpAbort .. | .tcpRelease ..
  | .tcpRemove .. | .tcpOptions .. | .tcpSend .. | .tcpRoom .. | .tcpWritten .. | .tcpShown .. | .tcpTaken ..
  | .tcpConsume .. | .tcpError .. | .tcpAbandoned .. => true
  | _ => false

/-- A call on a TCP socket. -/
private theorem toldGave_tcp {calls : List UserCall} (known : AcceptKnown g step.call) (call : ProgramCall)
    (is_ : step.call = call) (tells : TellsTcp o s r step calls g told call) :
    (ToldGave calls g told ∧ told.got = g.got) ∨ calls = [] ∧ onTcp call = false := by
  unfold TellsTcp at tells
  split at tells
  -- add
  · obtain ⟨none_, _, _, _, rfl⟩ := tells
    exact .inl ⟨.gone _ (quiet_of_nil none_) rfl rfl fun _ has _ => List.mem_cons_of_mem _ has, rfl⟩
  · obtain ⟨none_, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  -- listen
  · obtain ⟨has, call, nm, opens, _, rfl, _⟩ := tells
    exact .inl ⟨.opened _ call nm opens rfl rfl has fun _ has => has, rfl⟩
  · obtain ⟨around, _, rfl⟩ := tells
    exact .inl ⟨toldGave_same (fun c mem => (around c mem).quiet) rfl rfl rfl, rfl⟩
  -- connect
  · obtain ⟨has, call, nm, _, _, opens, _, _, _, rfl, _⟩ := tells
    exact .inl ⟨.opened _ call nm opens rfl rfl has fun _ has => has, rfl⟩
  · obtain ⟨around, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same (fun c mem => (around c mem).quiet) rfl rfl rfl, rfl⟩
  -- accept
  · exact .inl (toldGave_nextRow tells.2.2.2.1)
  · obtain ⟨_, _, rest⟩ := tells
    split at rest
    · exact .inl (toldGave_nextRow rest)
    · rename_i h row
      obtain ⟨_, ⟨none_, rfl, _⟩ | ⟨call, nm, opens, _, rfl, _⟩⟩ := rest
      · exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
      · exact .inl ⟨.opened h call nm opens rfl rfl (known _ _ h is_ row) fun _ has => has, rfl⟩
  · obtain ⟨around, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same (fun c mem => (around c mem).quiet) rfl rfl rfl, rfl⟩
  -- close
  · obtain ⟨_, rfl, _, _, n, _, rfl | ⟨refused, _⟩⟩ := tells
    · exact .inl ⟨toldGave_same (by simp [UserCall.Quiet]) rfl rfl rfl, rfl⟩
    · exact .inl ⟨toldGave_same refused.quiet rfl rfl rfl, rfl⟩
  · obtain ⟨refused, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same refused.quiet rfl rfl rfl, rfl⟩
  -- abort, release, remove
  · obtain ⟨_, ends, rfl⟩ := tells
    exact .inl ⟨toldGave_same (ends.quiet fun _ => trivial) rfl rfl rfl, rfl⟩
  · obtain ⟨_, rfl, rest⟩ := tells
    refine .inl ⟨toldGave_without _ ?_, rfl⟩
    split at rest
    · exact rest.quiet
    · rcases rest with rfl | ⟨why, others, rfl, ends⟩
      · simp [UserCall.Quiet]
      · intro c mem
        rcases List.mem_cons.mp mem with rfl | mem
        · trivial
        · exact ends.quiet (fun _ => trivial) c mem
  · obtain ⟨_, ends, rfl⟩ := tells
    exact .inl ⟨toldGave_without _ (ends.quiet fun _ => trivial), rfl⟩
  · obtain ⟨_, none_, rfl⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  · obtain ⟨_, none_, rfl⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  · obtain ⟨_, none_, rfl⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  -- options
  · obtain ⟨_, rfl, _, sets, _⟩ := tells
    refine .inl ⟨toldGave_same (fun c mem => ?_) rfl rfl rfl, rfl⟩
    rcases sets c mem with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> trivial
  · obtain ⟨none_, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  -- send, room, written
  · obtain ⟨_, _, rfl, _, nm, named, sends⟩ := tells
    exact .inl ⟨.sent _ nm _ named sends rfl rfl fun _ has => has, rfl⟩
  · obtain ⟨refused, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same refused.quiet rfl rfl rfl, rfl⟩
  · obtain ⟨none_, _, _, _, rfl⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  · obtain ⟨none_, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  · obtain ⟨_, _, rfl, ⟨zero, none_⟩ | ⟨_, nm, named, sends⟩⟩ := tells
    · refine .inl ⟨toldGave_same (quiet_of_nil none_) rfl ?_ rfl, rfl⟩
      funext k
      simp only [put, zero, List.take_zero, List.append_nil]
      split <;> simp_all
    · exact .inl ⟨.sent _ nm _ named sends rfl rfl fun _ has => has, rfl⟩
  · obtain ⟨refused, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same refused.quiet rfl rfl rfl, rfl⟩
  -- shown, taken, consume
  · obtain ⟨none_, _, _, _, _, _, rfl⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  · obtain ⟨_, _, _, _, receives, _, rfl⟩ := tells
    exact .inl ⟨toldGave_same receives.quiet rfl rfl rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, receives, rfl⟩ := tells
    exact .inl ⟨toldGave_same receives.quiet rfl rfl rfl, rfl⟩
  · obtain ⟨refused, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same refused.quiet rfl rfl rfl, rfl⟩
  · obtain ⟨refused, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same refused.quiet rfl rfl rfl, rfl⟩
  · obtain ⟨refused, rfl, _⟩ := tells
    exact .inl ⟨toldGave_same refused.quiet rfl rfl rfl, rfl⟩
  -- errors
  · obtain ⟨none_, _, _, rfl⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  · obtain ⟨none_, _, _, rfl⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  · obtain ⟨none_, _, rfl⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  · obtain ⟨none_, _, rfl⟩ := tells
    exact .inl ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
  · refine .inr ⟨tells, ?_⟩
    cases call <;> first | rfl | (casesm* core.result.Result _ _, Option _, Closing <;> grind)

/-- A call on a UDP socket. -/
private theorem same_udp {sends : List Datagram} {calls : List UdpCall} {addressing : iface.Addressing} {clock : Nat}
    (call : ProgramCall) (udp : onTcp call = false) (own : onInterface call = false)
    (tells : TellsUdp s r addressing clock sends calls g told call) :
    told.nm = g.nm ∧ told.gave = g.gave ∧ told.tcps = g.tcps ∧ told.got = g.got := by
  unfold TellsUdp at tells
  split at tells
  all_goals first
    | grind [Program.withoutUdp]
    | (cases call <;> first
      | (simp [onTcp] at udp; done)
      | (simp [onInterface] at own; done)
      | (casesm* core.result.Result _ _, _ × _, Bool <;> grind))

/-- **What a call told of the connections and of the octets given.** -/
theorem Tells.toldGave (tells : Tells o s r more g told step) (known : AcceptKnown g step.call) :
    ToldGave (userCalls more.tcpEvents) g told ∧ told.got = g.got := by
  obtain ⟨tcp, udp, own⟩ := tells
  rcases toldGave_tcp known step.call rfl tcp with done | ⟨none_, noTcp⟩
  · exact done
  · cases on : onInterface step.call with
    | true =>
      obtain rfl := own on
      exact ⟨toldGave_same (quiet_of_nil none_) rfl rfl rfl, rfl⟩
    | false =>
      obtain ⟨nm, gave, tcps, got⟩ := same_udp step.call noTcp on udp
      exact ⟨toldGave_same (quiet_of_nil none_) nm gave tcps, got⟩

#print axioms Tells.toldGave

end StackAccept
