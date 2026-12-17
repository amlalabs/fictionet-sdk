import RfcFormTcpCalls
import RfcFormTcpR3FourTuple

/-! # Witnesses for a RECEIVE the host refuses by itself

`hostRefused` records an answer no connection record gave. Two records are
open (`r3c9PosLog`), the names 1 and 2 of one row, so 2 is the one its
application holds.

* A host that answers "connection does not exist" for 2 would hide what the
  record holds: refused (`held_name_rejected`).
* The same answer for 1, whose row was opened again, and for a name that
  never was: allowed. So is one for a row that was settled.
* Once its application releases 2, the host holds no such name: allowed, also
  after the connection ended. -/

namespace TcpProtoSpec
namespace ReceiveRefusedWitness

open HostForm HostCalls R3Witnesses

private def opened : List (CallsEv Unit) := r3c9PosLog.map .host

private def refusedReceive (nm : Nat) (why : CallError) : List (CallsEv Unit) :=
  opened ++ [.hostRefused 3 (.call nm .receive) why]

private def Accepted (log : List (CallsEv Unit)) (settled : Nat → Nat → Prop := fun _ _ => False) :
    Prop :=
  HostReceiveRefusedOk log settled

theorem held_name_rejected : ¬ Accepted (refusedReceive 2 .connectionDoesNotExist) := by
  intro ok
  obtain ⟨-, never | given⟩ := ok 4 3 2 _ rfl
  · exact never
  · rcases given (by decide) with ⟨before, x, after, split, ⟨e, read, gone⟩, -⟩ | ⟨nm', member, -, later⟩
    · have none_ : ∀ y ∈ subLog 2 (toHostLog opened), ∀ e, y.ev = .entry e → e.discards = false := by
        intro y member e read
        simp only [opened, r3c9PosLog, toHostLog, subLog, List.map_cons, List.map_nil] at member
        fin_cases member <;> cases read <;> rfl
      have kept := none_ x (by rw [show subLog 2 (toHostLog opened) = _ from split]; simp) e read
      rw [kept] at gone
      cases gone
    · have bound : ∀ n ∈ [1, 1, 2, 2], ¬ 2 < n := by decide
      exact bound nm' member later

/-- Entry 4 is the only refusal. -/
private theorem accepted_of {nm : Nat} {settled : Nat → Nat → Prop}
    (given : settled 4 nm ∨ NameGivenUp opened nm) :
    Accepted (refusedReceive nm .connectionDoesNotExist) settled := by
  intro i t nm' why found
  match i with
  | 0 | 1 | 2 | 3 => cases found
  | 4 => cases found; exact ⟨rfl, given⟩
  | i + 5 => cases found

theorem reopened_row_accepted : Accepted (refusedReceive 1 .connectionDoesNotExist) :=
  accepted_of (.inr fun _ => .inr ⟨2, by decide, rfl, by decide⟩)

theorem unknown_name_accepted : Accepted (refusedReceive 7 .connectionDoesNotExist) :=
  accepted_of (.inr fun member => absurd member (by decide))

theorem settled_row_accepted :
    Accepted (refusedReceive 2 .connectionDoesNotExist) (fun i nm => i = 4 ∧ nm = 2) :=
  accepted_of (.inl ⟨rfl, rfl⟩)

/-- The application releases 2, and its row closes after that. -/
private def released : List (CallsEv Unit) :=
  opened ++ [.release 3 2 true, .host (.conn 2 ⟨none, none, .entry (.wire (.closed 3 .userClose))⟩)]

theorem released_name_accepted :
    Accepted (released ++ [.hostRefused 4 (.call 2 .receive) .connectionDoesNotExist]) := by
  intro i t nm why found
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => cases found
  | 6 =>
    cases found
    refine ⟨rfl, .inr fun _ => .inl ⟨[evOpenActive p2 2, evSyn2], ⟨none, none, .entry (.user 3 .release)⟩,
      [⟨none, none, .entry (.user 3 .close)⟩, ⟨none, none, .entry (.wire (.closed 3 .userClose))⟩],
      rfl, ⟨_, rfl, rfl⟩, fun y member => ?_⟩⟩
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · obtain rfl := List.mem_singleton.mp member
      rfl
  | i + 7 => cases found

/-- A name no record holds gets that answer and no other. -/
theorem other_answer_rejected : ¬ Accepted (refusedReceive 7 .connectionClosing) := by
  intro ok
  cases (ok 4 3 7 _ rfl).1

end ReceiveRefusedWitness
end TcpProtoSpec
