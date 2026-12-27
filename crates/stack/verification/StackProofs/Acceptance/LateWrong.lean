import StackProofs.Acceptance.Late
import TcpProtoSpec.TcpAuditR3Witnesses.Core

/-! # Text held back too long

Two wrong hosts that `TcpLate.override` refuses, by their record alone: one that keeps back text longer than the RFC lets
it ("The override timeout should be in the range 0.1 - 1.0 seconds", RFC 9293 3.8.6.2.1), and one that never sends it.
The program slept before its SEND, so the record has the SEND at the time of a poll long past, and the timeout runs from
the first poll that finds the text. No theorem carries this to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.TcpAuditR3Witnesses

set_option autoImplicit false

namespace StackAccept

/-- An open connection with nothing in flight; the peer's window goes to 300 at 1000. -/
def quietEntries : TcpEntries :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
    .received (mkRx 1000 5001 1001 fAck 5001 (window := 300)) rMore]

/-- Then the program gives 400 octets. The last poll was at 1000, so that is their time. -/
def held : TcpEntries := quietEntries ++ [.user 1000 (.send (List.replicate 400 0) false true)]

theorem held_waits : Waits agreed held ∧ 0 < queued agreed held ∧ zeroWindowRegime agreed (proj held) = false := by
  unfold Waits; decide +kernel

theorem quiet_waits_not : ¬ 0 < queued agreed quietEntries := by decide +kernel

theorem held_free (now : Nat) : ¬ EcnHeld agreed held now := by
  rintro ⟨i, x, m, at_, ⟨⟨-, ece, -⟩, -⟩, -⟩
  have all : ∀ e ∈ held, ∀ x m, e = .received x m → x.seg.header.flags.ece = false := by
    intro e mem x m is; subst is
    simp only [held, quietEntries, List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or, Entry.received.injEq] at mem
    rcases mem with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide +kernel
  rw [all _ (List.mem_of_getElem? at_) x m rfl] at ece
  cases ece

/-- The polls that send: at 1000, before the SEND, and at `first`, the first after it. -/
def pollsAt (first : Nat) (t : Nat) (past : TcpEntries) : Prop := (t = 1000 ∧ past = quietEntries) ∨ (t = first ∧ past = held)

variable (c : Inc fictionet_interface_datagrams.IcmpMessage) (first now : Nat)

/-- A host that still holds the text 1002 ms after the first poll that found it is late. -/
theorem held_late (is : c.agreed = agreed) (over : first + 1002 ≤ now) : TcpLate (pollsAt first) c held now := by
  refine .override first 5 (by decide) ?_ (.inl (.inr ⟨rfl, rfl⟩)) (by omega) (by rw [is]; exact held_free now)
  intro j low high
  obtain rfl : j = 5 := by change j ≤ 5 at high; omega
  rw [is]; exact held_waits

/-- Before that it is not, however long the program slept. -/
theorem held_in_time (is : c.agreed = agreed) (soon : now < first + 1002) : ¬ TcpLate (pollsAt first) c held now := by
  have none_ : earliestRtoPosition agreed held = none := by decide +kernel
  intro late
  cases late with
  | ack i x m came owes over none_ =>
    rw [is] at owes none_
    have at_ : i = 1 ∨ i = 3 := by
      have short : i < 5 := (List.getElem?_eq_some_iff.mp came).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · cases came
      · exact .inl rfl
      · cases came
      · exact .inr rfl
      · cases came
    rcases at_ with rfl | rfl
    · cases came
      exact absurd (none_ 2 synAckAck sMore (by decide) rfl) (by decide +kernel)
    · cases came
      revert owes; decide +kernel
  | again y waits => rw [is, none_] at waits; cases waits
  | expired _ y waits => rw [is, none_] at waits; cases waits
  | probe since stood =>
    obtain ⟨k, some_, stood, _⟩ := stood
    have shut := (stood 5 some_ (by decide)).2
    rw [is] at shut
    exact absurd (shut.symm.trans held_waits.2.2) (by decide)
  | override since k some_ stood from_ over free =>
    have last : k = 5 := by
      by_contra no
      have early : k ≤ 4 := by change k ≤ 5 at some_; omega
      have waits := (stood 4 early (by decide)).2.1
      rw [is] at waits
      exact quiet_waits_not waits
    subst last
    rcases from_ with (⟨-, no⟩ | ⟨rfl, -⟩) | ⟨x, m, -, no, -⟩
    · exact absurd (congrArg List.length no) (by decide)
    · omega
    · have user : held[4]? = some (.user 1000 (.send (List.replicate 400 0) false true)) := rfl
      rw [show 5 - 1 = 4 from rfl, user] at no
      cases no
  | keepAlive on up idle =>
    have none_ := idle.2
    rw [is] at none_
    exact absurd held_waits.2.1 (by omega)

/-- The record, at a poll at `now`, of a host that sends the text `wait` ms after the first poll that found it. -/
def keeps (wait : Nat) : TcpEntries :=
  if now < first + wait then held
  else held ++ [.sent (mkTx (first + wait) 1001 5001 fAck (data := List.replicate 300 0)) sMore]

/-- **A host that keeps the text longer is refused**: some poll finds it late. -/
theorem keepsLong_refuted (is : c.agreed = agreed) (wait : Nat) (long : 1002 < wait) :
    ∃ now, TcpLate (pollsAt first) c (keeps first now wait) now :=
  ⟨first + 1002, by unfold keeps; rw [ite_eq_left (by omega)]; exact held_late c first _ is (by omega)⟩

/-- **A host that never sends it is refused** at every poll from then on. -/
theorem neverOverrides_refuted (is : c.agreed = agreed) (over : first + 1002 ≤ now) :
    TcpLate (pollsAt first) c held now := held_late c first now is over

end StackAccept
