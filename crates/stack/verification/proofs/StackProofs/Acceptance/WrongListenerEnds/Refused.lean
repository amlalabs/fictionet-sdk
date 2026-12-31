import StackProofs.Acceptance.WrongListenerEnds.Untouched

/-! # A host that ends a quiet listener is refused

A program adds a TCP socket, listens on it and closes it. The CLOSE is answered with "connection does not exist": the host had ended
the listener by itself. No frame came, no clock moved, and the program had ended nothing. No record of these steps is right, whatever
the host writes into it: the answer needs a connection that is over, and `RecordsHold.listens` has none here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project project_append subLog_hostLog_append)

set_option autoImplicit false

namespace StackAccept.ListenerEnds

variable {o : Offsets} {s : Settings}

/-- The step of a call while no frame moves and the interface has no address. -/
abbrev still (s : Settings) (call : ProgramCall) : Step where
  call := call
  now := s.started
  read := []
  wrote := []
  refused := []
  addressing := {
    v4 := Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4
    n4 := 0#usize
    v6 := Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6
    n6 := 0#usize
    routing := fictionet_layer_ip.given.Routing.NONE }

def handle : sockets.TcpHandle := ⟨1#u64, 0#u32⟩
def anywhere : sockets.ListenEndpoint := ⟨none, 80#u16⟩

/-- A socket, a LISTEN on it, and a CLOSE that finds no connection. -/
def steps (s : Settings) (buffers : sockets.layout.TcpBuffers) : List Step :=
  [still s (.tcpAdd buffers (.Ok handle)), still s (.tcpListen handle anywhere (.Ok ())), still s (.tcpClose handle .noConnection)]

/-- A step that leaves TCP its clock and whose calls are calm keeps the record untouched. -/
theorem Replay.stays {steps : List Step} {g : Program} {r more : Records} {step : Step} {told : Program} {tcpNow : Nat}
    (before : Replay o s steps g r) (hold : RecordsHold o s (r.and more)) (shown : CallShows o s g told r more step tcpNow)
    (tells : Tells o s r more g told step) (leaves : setsTcpClock step.call = false)
    (calm : ∀ c ∈ userCalls more.tcpEvents, Calm c) {nm : fictionet_interface_streams.tcp.TcpName}
    (was : ∀ x ∈ subLog (tcpNameId nm) (toHostLog (project r.tcpLog)), Untouched x) :
    ∀ x ∈ subLog (tcpNameId nm) (toHostLog (project (r.and more).tcpLog)), Untouched x := by
  intro x inside
  rw [show (r.and more).tcpLog = r.tcpLog ++ more.tcpLog from rfl, project_append, subLog_hostLog_append] at inside
  exact (List.mem_append.mp inside).elim (was x) (Replay.untouched before hold (shown.calls leaves) tells calm)

variable {g : Program} {r : Records} {buffers : sockets.layout.TcpBuffers} {before : List Step}

/-- A record that nothing touched, whatever name one asks for. -/
def AllUntouched (r : Records) : Prop :=
  ∀ nm : fictionet_interface_streams.tcp.TcpName, ∀ x ∈ subLog (tcpNameId nm) (toHostLog (project r.tcpLog)), Untouched x

theorem after_add (replay : Replay o s [still s (.tcpAdd buffers (.Ok handle))] g r) : AllUntouched r ∧ g.nm handle = none := by
  obtain ⟨_, _, _, told, _, none_, rfl, rfl, hold, shown, tells, -⟩ := Replay.last (steps := []) replay
  obtain ⟨rfl, rfl⟩ := replay_nil none_
  obtain ⟨no, -, -, -, _, -, is⟩ := tells.1.1
  refine ⟨fun nm => Replay.stays none_ hold shown tells rfl (by rw [no]; exact List.forall_mem_nil _) (List.forall_mem_nil _), ?_⟩
  show told.nm handle = none
  rw [is]
  exact ite_eq_left rfl

theorem after_listen (replay : Replay o s (before ++ [still s (.tcpListen handle anywhere (.Ok ()))]) g r)
    (was : ∀ g r, Replay o s before g r → AllUntouched r ∧ g.nm handle = none) : AllUntouched r ∧ ∃ nm, g.nm handle = some nm := by
  obtain ⟨_, _, _, told, _, added, rfl, rfl, hold, shown, tells, -⟩ := replay.last
  obtain ⟨was, unnamed⟩ := was _ _ added
  obtain ⟨-, call, nm, ⟨_, _, calls, around⟩, ⟨-, _, _, rfl, -⟩, is, -⟩ := tells.1.1
  refine ⟨fun who => Replay.stays added hold shown tells rfl (fun c there => ?_) (was who), nm, ?_⟩
  · rw [calls] at there
    rw [unnamed] at around
    rcases List.mem_append.mp there with there | there
    · have := around c (List.mem_append_left _ there)
      cases c <;> trivial
    · rcases List.mem_cons.mp there with rfl | there
      · trivial
      · have := around c (List.mem_append_right _ there)
        cases c <;> trivial
  · show told.nm handle = _
    rw [is]
    exact ite_eq_left rfl

/-- **The steps are refused, whatever the host writes on its record**: a listener that its program did not end is still there. -/
theorem listenerEnds_refuted (buffers : sockets.layout.TcpBuffers) : ¬ Allowed o s (steps s buffers) := by
  rintro ⟨_, _, replay⟩
  obtain ⟨_, _, _, _, _, listened, rfl, -, hold, shown, tells, -⟩ := Replay.last (steps := [_, _]) replay
  obtain ⟨was, nm, named⟩ := after_listen (before := [_]) listened fun _ _ => after_add
  obtain ⟨refused, -, -, over⟩ := tells.1.1
  have still := listening (o := o) (s := s) (Replay.stays listened hold shown tells rfl
    (fun c there => by obtain ⟨_, _, rfl⟩ := refused c there; trivial) (was nm))
  obtain ⟨cs, c, log, on, reads, now, took, over⟩ := over nm named
  refine hold.listens nm ⟨cs, c, log, on, reads, now, took, over, ?_, ?_⟩ <;>
    refine Bool.eq_false_of_not_eq_true fun moved => still ⟨cs, c, log, on, reads, now, took, ?_⟩
  exacts [.inl moved, .inr moved]

/-- **A record on which a resource manager ends a connection is refused**, a listener or an open connection behind a closed window. -/
theorem reclaimed_refuted {r : Records} {nm t : Nat} {x : Tagged fictionet_interface_datagrams.IcmpMessage}
    (entry : .conn nm x ∈ toHostLog (project r.tcpLog)) (is : x.ev = .entry (.reclaimed t)) : ¬ RecordsHold o s r :=
  fun hold => hold.unreclaimed nm x t entry is

#print axioms listenerEnds_refuted

end StackAccept.ListenerEnds
