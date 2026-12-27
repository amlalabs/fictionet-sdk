import RfcFormTcpCalls
import RfcFormTcpHost.PawsUnused

/-! # The answer to a segment PAWS refused, while the connection runs

RFC 7323 5.3 R1: "Send an acknowledgment in reply". A fact of this TCP that every step keeps. It says no
time. -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

open TcpProtoSpec TcpProtoSpec.HostForm

variable {Message : Type}

/-- The segment that came at `i` got an ACK of all octets received in order, or the connection ended. -/
def AckedOrEnded (tr : List Event) (i : Nat) (x : Rx) : Prop :=
  (∃ k t, i < k ∧ tr[k]? = some (.sent t) ∧ t.seg.header.flags.ack = true ∧
    t.seg.header.flags.rst = false ∧ le32 x.d.rcvNxt t.seg.header.ack = true) ∨
  ∃ k, i ≤ k ∧ k < tr.length ∧ ended (tr.take (k + 1)) = true

/-- Kept by every step: a segment PAWS refused and TCP answers got its answer, or it is still owed. -/
def RefusalKept (a : Agreed) (tr : List Event) : Prop :=
  ∀ i x, tr[i]? = some (.received x) → x.d.verdict = .rejectSendAck → x.d.action = .replyAck →
    AckedOrEnded tr i x ∨ Reply.ack x.d.rcvNxt ∈ owedReplies a tr

/-- Once nothing is owed, every such segment was answered. -/
theorem RefusalKept.answered {a : Agreed} {tr : List Event} (kept : RefusalKept a tr)
    (none_ : owedReplies a tr = []) {i : Nat} {x : Rx} (found : tr[i]? = some (.received x))
    (refused : x.d.verdict = .rejectSendAck) (replies : x.d.action = .replyAck) : AckedOrEnded tr i x := by
  rcases kept i x found refused replies with answered | owed
  · exact answered
  · rw [none_] at owed; cases owed

/-! ## Logs that pass and logs that are refused -/

section Logs

open PawsUnused

private theorem one_refused {tr : List Event} (same : tr.take 4 = (segments true).take 4)
    (few : tr.length ≤ 5) (last : ∀ x, tr[4]? ≠ some (.received x)) {i : Nat} {x : Rx}
    (found : tr[i]? = some (.received x)) (refused : x.d.verdict = .rejectSendAck) :
    i = 3 ∧ x = old true := by
  have small : i < 5 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).1 few
  by_cases four : i = 4
  · subst four; exact absurd found (last x)
  · have at_ : (segments true)[i]? = some (.received x) := by
      rw [← List.getElem?_take_of_lt (show i < 4 by omega), ← same,
        List.getElem?_take_of_lt (show i < 4 by omega)]
      exact found
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · cases at_
    · cases at_; cases refused
    · cases at_
    · cases at_; exact ⟨rfl, rfl⟩

/-- Before the answer it is owed, and after it nothing is. -/
theorem kept_owed_then_answered :
    RefusalKept (agreedStamps true) ((segments true).take 4) ∧
      RefusalKept (agreedStamps true) (segments true) := by
  constructor
  · intro i x found refused _
    obtain ⟨rfl, rfl⟩ := one_refused (by rfl) (by decide) (fun _ h => by cases h) found refused
    exact .inr (by decide +kernel)
  · intro i x found refused _
    obtain ⟨rfl, rfl⟩ := one_refused (by rfl) (by decide) (fun _ h => by cases h) found refused
    exact .inl (.inl ⟨4, answer, by decide, rfl, rfl, rfl, by decide +kernel⟩)

/-- The next segment, without an ACK. -/
def noAck : Tx :=
  { answer with seg := { answer.seg with header := { answer.seg.header with
      flags := { answer.seg.header.flags with ack := false } } } }

/-- A segment without an ACK is no answer. -/
theorem no_ack_refused :
    ¬ RefusalKept (agreedStamps true) ((segments true).take 4 ++ [.sent noAck]) := by
  intro kept
  rcases kept 3 (old true) rfl rfl rfl with (⟨k, t, past, found, ack, _⟩ | ⟨k, past, few, over⟩) | owed
  · have few : k < 5 := (List.getElem?_eq_some_iff.mp found).1
    obtain rfl : k = 4 := by omega
    cases found
    cases ack
  · have few : k < 5 := few
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> exact absurd over (by decide +kernel)
  · exact absurd owed (by decide +kernel)

end Logs

end TcpProtoSpec.HostCalls
