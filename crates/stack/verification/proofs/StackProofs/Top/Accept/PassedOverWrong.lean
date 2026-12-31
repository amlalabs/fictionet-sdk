import StackProofs.Top.Accept.NamesOnRecord

/-! # Listeners that pass a client over, or leave a closed socket

Refused are

* a stack whose `accept` passes over a client that waits and hands over a later one (`later_first_refuted`);
* a stack whose `accept` leaves a closed socket of the listener as it is and says that there is no client (`left_closed_refuted`).

Both speak of a listener after calls of a program, `Replay`. That there are such calls is in `PassedOverRuns.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r now : Records} {step : Step} {calls : List UserCall} {g g' : Program}
  {listener kept : sockets.listener.Listening}

/-- `h` listens, or has a connection whose handshake is not done, on the records `now`. -/
def Young (o : Offsets) (s : Settings) (now : Records) (g : Program) (h : sockets.TcpHandle) : Prop :=
  ∃ nm, g.nm h = some nm ∧ ConnectionNow o s now nm fun c log =>
    handshakeDone c.agreed log = false ∧ ended (proj (entries log)) = false

variable {first later : sockets.TcpHandle} {rest : List sockets.TcpHandle} {steps : List Step}

/-- After the calls `steps`, `first` has an open connection whose handshake is done, and `accept` hands over `later`. -/
theorem later_first_refuted (run : Replay o s steps g now) (other : first ≠ later) (waits : g.socketsOf listener = first :: rest)
    (done : ¬ Young o s now g first) (open_ : ¬ TcpStateNow o s now g first .Closed) :
    ¬ Accepts o s r step now calls g g' listener kept (.Ok (some later)) := by
  rintro ⟨_, _, _, _, _, _, split, -, passes, is, -⟩
  rw [waits] at split
  cases passes with
  | none => exact other (Option.some.inj (congrArg List.head? split |>.trans is))
  | waits _ young =>
    obtain ⟨rfl, -⟩ := List.cons.inj split
    obtain ⟨_, is, young⟩ := young
    exact done ⟨_, is, young.resolve_left (run.not_opened_since is)⟩
  | again closed =>
    obtain ⟨rfl, -⟩ := List.cons.inj split
    exact open_ closed

/-- After the calls `steps`, `first` is closed, no OPEN is on record in the call, and `accept` says that there is no client. -/
theorem left_closed_refuted (run : Replay o s steps g now) (waits : g.socketsOf listener = first :: rest) (closed : ¬ Young o s now g first)
    (none_ : ∀ c ∈ calls, c.gotName = false) :
    ¬ Accepts o s r step now calls g g' listener kept (.Ok none) := by
  rintro ⟨_, _, _, _, _, _, split, rfl, passes, rfl, ready, -⟩
  rw [waits, List.append_nil] at split
  cases passes with
  | none => cases split
  | waits _ young =>
    obtain ⟨rfl, -⟩ := List.cons.inj split
    obtain ⟨_, is, young⟩ := young
    exact closed ⟨_, is, young.resolve_left (run.not_opened_since is)⟩
  | again _ _ listen =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ready
    obtain ⟨rfl, -⟩ := ready
    obtain ⟨-, _, _, ⟨_, _, rfl, -⟩, -⟩ := listen
    exact Bool.false_ne_true (none_ _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))).symm

end StackAccept
