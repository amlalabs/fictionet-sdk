import StackProofs.Acceptance.Late
import StackProofs.Acceptance.Written.Echo
import StackProofs.Acceptance.Written.Record

/-! # Text held back too long

Two wrong hosts that `TcpLate.override` refuses, by their record alone: one that keeps back text longer than the RFC lets
it ("The override timeout should be in the range 0.1 - 1.0 seconds", RFC 9293 3.8.6.2.1), and one that never sends it.
The program slept before its SEND, so the record has the SEND at the time of a poll long past, and the timeout runs from
the first poll that finds the text. No theorem carries this to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.R3Witnesses (sendMore1 recvMore1)

set_option autoImplicit false

namespace StackAccept

open Written
open HeldBack (agreed)

/-- An open connection with nothing in flight; the peer's window goes to 300 at 1000. -/
def quietSteps : List Move := opening ++ [.comes 1000 5001 1001 16 (window := 300)]

/-- Then the program gives 400 octets. The last poll was at 1000, so that is their time. -/
def heldSteps : List Move := quietSteps ++ [.gives 1000 (List.replicate 400 0)]

/-- TCP's rules allow the log: it can stand in a record (`Stands.now`). -/
theorem held_stands : Stands heldSteps := by stands

def quietEntries : TcpEntries := logOf quietSteps
def held : TcpEntries := logOf heldSteps

theorem held_waits : Waits agreed held ∧ 0 < queued agreed held ∧ zeroWindowRegime agreed (proj held) = false := by
  unfold Waits; decide +kernel

theorem quiet_waits_not : ¬ 0 < queued agreed quietEntries := by decide +kernel

/-- The polls that send: at 1000, before the SEND, and at `first`, the first after it. -/
def pollsAt (first : Nat) (t : Nat) (past : TcpEntries) : Prop := (t = 1000 ∧ past = quietEntries) ∨ (t = first ∧ past = held)

variable (c : Inc fictionet_interface_datagrams.IcmpMessage) (first now : Nat)

/-- A host that still holds the text 1002 ms after the first poll that found it is late. -/
theorem held_late (is : c.agreed = agreed) (over : first + 1002 ≤ now) : TcpLate (pollsAt first) c held now := by
  refine .override first 8 (by decide) ?_ (.inl (.inr ⟨rfl, rfl⟩)) (by omega) (by rw [is]; exact not_held (by decide +kernel))
  intro j low high
  obtain rfl : j = 8 := by change j ≤ 8 at high; omega
  rw [is]; exact held_waits

/-- Before that it is not, however long the program slept. -/
theorem held_in_time (is : c.agreed = agreed) (soon : now < first + 1002) : ¬ TcpLate (pollsAt first) c held now := by
  have none_ : earliestRtoPosition agreed held = none := by decide +kernel
  intro late
  cases late with
  | ack i x m came owes over none_ =>
    rw [is] at owes none_
    have at_ : i = 2 ∨ i = 6 := by
      have short : i < 8 := (List.getElem?_eq_some_iff.mp came).1
      interval_cases i <;> first | exact .inl rfl | exact .inr rfl | cases came
    rcases at_ with rfl | rfl
    · cases came
      exact absurd (none_ 5 (goesTx 11 1001 5001 16 [] false 65535) sendMore1 (by decide) rfl) (by decide +kernel)
    · cases came
      revert owes; decide +kernel
  | again y waits => rw [is, none_] at waits; cases waits
  | expired _ y waits => rw [is, none_] at waits; cases waits
  | probe since stood =>
    obtain ⟨k, some_, stood, _⟩ := stood
    have shut := (stood 8 some_ (by decide)).2
    rw [is] at shut
    exact absurd (shut.symm.trans held_waits.2.2) (by decide)
  | override since k some_ stood from_ over free =>
    have last : k = 8 := by
      by_contra no
      have early : k ≤ 7 := by change k ≤ 8 at some_; omega
      have waits := (stood 7 early (by decide)).2.1
      rw [is] at waits
      exact quiet_waits_not waits
    subst last
    rcases from_ with (⟨-, no⟩ | ⟨rfl, -⟩) | ⟨x, m, -, no, -⟩
    · exact absurd (congrArg List.length no) (by decide)
    · omega
    · have user : held[7]? = some (.user 1000 (.send (List.replicate 400 0) false true)) := rfl
      rw [show 8 - 1 = 7 from rfl, user] at no
      cases no
  | keepAlive on up idle =>
    have none_ := idle.2
    rw [is] at none_
    exact absurd held_waits.2.1 (by omega)

/-- The record, at a poll at `now`, of a host that sends the text `wait` ms after the first poll that found it. -/
def keeps (wait : Nat) : TcpEntries :=
  if now < first + wait then held
  else held ++ logOf [.goes (first + wait) 1001 5001 16 (List.replicate 300 0)]

/-- TCP's rules allow the log in which the text went too, here 1,100 ms after a poll at 2000. -/
theorem keeps_stands : ∃ steps, keeps 2000 3100 1100 = logOf steps ∧ Stands steps :=
  ⟨heldSteps ++ [.goes 3100 1001 5001 16 (List.replicate 300 0)], rfl, by stands⟩

/-- **A host that keeps the text longer is refused**: a poll 1,002 ms after the one that found it finds it late. -/
theorem keepsLong_refuted (is : c.agreed = agreed) (wait : Nat) (long : 1002 < wait) :
    TcpLate (pollsAt first) c (keeps first (first + 1002) wait) (first + 1002) :=
  ⟨first + 1002, by unfold keeps; rw [ite_eq_left (by omega)]; exact held_late c first _ is (by omega)⟩

/-- **A host that never sends it is refused** at every poll from then on. -/
theorem neverOverrides_refuted (is : c.agreed = agreed) (over : first + 1002 ≤ now) :
    TcpLate (pollsAt first) c held now := held_late c first now is over

end StackAccept
