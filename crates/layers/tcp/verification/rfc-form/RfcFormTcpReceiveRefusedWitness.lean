import RfcFormTcpCalls
import RfcFormTcpR3FourTuple
import RfcFormTcpUniqOwnExt
import RfcFormTcpHeldEveryReading
import RfcFormTcpHost.Facts1

/-! # Witnesses for a RECEIVE the host refuses by itself

`hostRefused` records an answer no connection record gave. Two records are
open (`r3c9PosLog`), the names 1 and 2 of one row, so 2 is the one its
application holds.

* A host that answers "connection does not exist" for 2 would hide what the
  record holds: refused (`held_name_rejected`), also after an event of the host's own on a
  later name of the row that no OPEN returned, on a live record and on an ended one
  (`held_name_rejected_past_unopened`, `ended_name_rejected_past_unopened`, and for every
  log `held_name_rejected_after`).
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
  · rcases given (by decide) with
      ⟨before, x, after, split, ⟨e, read, gone⟩, -⟩ | ⟨nm', ⟨y, inside, _⟩, -, later⟩
    · have none_ : ∀ y ∈ subLog 2 (toHostLog opened), ∀ e, y.ev = .entry e → e.discards = false := by
        intro y member e read
        simp only [opened, r3c9PosLog, toHostLog, subLog, List.map_cons, List.map_nil] at member
        fin_cases member <;> cases read <;> rfl
      have kept := none_ x (by rw [show subLog 2 (toHostLog opened) = _ from split]; simp) e read
      rw [kept] at gone
      cases gone
    · have bound : ∀ n ∈ [1, 1, 2, 2], ¬ 2 < n := by decide
      exact bound nm' (mem_names_of_conn_mem (Uniq.mem_subLog inside)) later

/-- A name with a record that nothing gave up stays the application's past any events in
which no OPEN returns a name and nothing gives up this one: the host may not refuse it a
RECEIVE, whatever it logs on other names. -/
theorem held_name_rejected_after {Message : Type} {l es : List (CallsEv Message)} {nm t : Nat} {why : CallError}
    (held : ¬ NameGivenUp l nm) (unopened : ∀ n, ¬ NameGiven es n)
    (kept : ∀ x ∈ subLog nm (toHostLog es), ∀ e, x.ev = .entry e → e.discards = false) :
    ¬ HostReceiveRefusedOk (l ++ es ++ [.hostRefused t (.call nm .receive) why]) (fun _ _ => False) := by
  intro ok
  have split : ∀ n, subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) ++ subLog n (toHostLog es) := by
    intro n; rw [toHostLog_append, Uniq.subLog_append]
  have old : ∀ n, NameGiven (l ++ es) n → NameGiven l n := by
    rintro n ⟨x, inside, opens⟩
    rw [split] at inside
    rcases List.mem_append.mp inside with was | new
    · exact ⟨x, was, opens⟩
    · exact (unopened n ⟨x, new, opens⟩).elim
  obtain ⟨-, never | gone⟩ := ok (l ++ es).length t nm why (by simp)
  · exact never
  rw [List.take_left] at gone
  refine held fun given => ?_
  rcases gone (by rw [toHostLog_append, Uniq.names_append]; exact List.mem_append_left _ given) with
    ⟨before, y, after, cut, ⟨e, is, discards⟩, closed⟩ | ⟨later, given', row, above⟩
  · rw [split] at cut
    have notNew : y ∉ subLog nm (toHostLog es) := fun new => by
      rw [kept y new e is] at discards; cases discards
    rcases List.append_eq_append_iff.mp cut with ⟨mid, rfl, rest⟩ | ⟨mid, was, rest⟩
    · exact (notNew (by rw [rest]; simp)).elim
    · cases mid with
      | nil =>
        have same : y :: after = subLog nm (toHostLog es) := by simpa using rest
        exact (notNew (same ▸ List.mem_cons_self)).elim
      | cons z more =>
        obtain ⟨rfl, tail⟩ := List.cons.inj rest
        exact .inl ⟨before, y, more, was, ⟨e, is, discards⟩, fun w at_ => closed w (by rw [tail]; simp [at_])⟩
  · exact .inr ⟨later, old _ given', row, above⟩

/-- The host's own event on the name 3 of the same row, which no OPEN returned. -/
private def unopenedLater : List (CallsEv Unit) := [.host (.conn 3 ⟨none, none, .entry (.timerExpired 3)⟩)]

private theorem unopenedLater_quiet (n : Nat) : ¬ NameGiven unopenedLater n := by
  rintro ⟨x, inside, opens⟩
  simp only [unopenedLater, toHostLog, subLog] at inside
  split at inside
  · obtain rfl := List.mem_singleton.mp inside; cases opens
  · cases inside

private theorem held_two {l : List (CallsEv Unit)} (names_ : ∀ n ∈ names (toHostLog l), n ≤ 2)
    (given : 2 ∈ names (toHostLog l)) (kept : ∀ x ∈ subLog 2 (toHostLog l), ∀ e, x.ev = .entry e → e.discards = false) :
    ¬ NameGivenUp l 2 := by
  intro gone
  rcases gone given with ⟨before, x, after, split, ⟨e, is, discards⟩, -⟩ | ⟨later, ⟨y, inside, _⟩, -, above⟩
  · rw [kept x (by rw [split]; simp) e is] at discards; cases discards
  · have := names_ later (mem_names_of_conn_mem (Uniq.mem_subLog inside)); omega

/-- On a live record: `opened` is live under every reading that opens it (`r3c9Pos_reads`). -/
theorem held_name_rejected_past_unopened :
    ¬ Accepted (opened ++ unopenedLater ++ [.hostRefused 3 (.call 2 .receive) .connectionDoesNotExist]) :=
  held_name_rejected_after
    (held_two (by decide) (by decide) (by
      intro x inside e read
      simp only [opened, r3c9PosLog, toHostLog, subLog, List.map_cons, List.map_nil] at inside
      fin_cases inside <;> cases read <;> rfl))
    unopenedLater_quiet fun x inside => by simp [unopenedLater, toHostLog, subLog] at inside

/-- The connection of 2 ended by the user timeout; its application gave nothing up. -/
private def ended : List (CallsEv Unit) :=
  opened ++ [.host (.conn 2 ⟨none, none, .entry (.wire (.closed 3 .timeout))⟩)]

theorem ended_name_rejected_past_unopened :
    ¬ Accepted (ended ++ unopenedLater ++ [.hostRefused 3 (.call 2 .receive) .connectionDoesNotExist]) :=
  held_name_rejected_after
    (held_two (by decide) (by decide) (by
      intro x inside e read
      simp only [ended, opened, r3c9PosLog, toHostLog, subLog, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append] at inside
      fin_cases inside <;> cases read <;> rfl))
    unopenedLater_quiet fun x inside => by simp [unopenedLater, toHostLog, subLog] at inside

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
  accepted_of (.inr fun _ => .inr ⟨2, ⟨evOpenActive p2 2, by simp [opened, r3c9PosLog, toHostLog, subLog], rfl⟩, rfl, by decide⟩)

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
