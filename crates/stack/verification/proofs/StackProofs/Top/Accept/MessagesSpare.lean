import StackProofs.Top.Accept.MessagesHop

/-! # The answers to plain packets leave octets for one more

An answer to a plain packet is a whole message of at most 576 octets (`Leaves.short`). While IP owes less than four of them, it has
the octets of one more, and may not ask its memory for any (`Spare.asks`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host.Whole
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

variable {im : IpMemory} {owed owed' : List StackBoundary.Frame} {p : List U8}

/-- `a` is a whole message that every host takes (RFC 791 3.1). -/
def ShortMessage (a : StackBoundary.Frame) : Prop := wholeMessage a = true ∧ a.bytes.length ≤ 576

/-- IP owes less than four messages, each of them short. -/
def Spare (owed : List StackBoundary.Frame) : Prop := owed.length < 4 ∧ ∀ a ∈ owed, ShortMessage a

theorem Spare.asks {q : State} (spare : Spare q.owed) {n : Nat} (short : n ≤ 576) : ¬ q.Asks n := by
  rintro (⟨a, member, part⟩ | more)
  · rw [(spare.2 a member).1] at part; cases part
  · have most := List.sum_le_length_nsmul (q.owed.map (·.bytes.length)) 576 (by simpa using fun a member => (spare.2 a member).2)
    have := spare.1
    simp only [List.length_map, smul_eq_mul] at most
    omega

/-- The answer to a plain packet is short. -/
theorem short_answer {a : StackBoundary.Frame} (echo : octet p 9 = 1 → p.length ≤ 576)
    (answers : ∀ b, a.bytes = ipWire b → Answers4 p b) : ShortMessage a := by
  obtain ⟨b, bytes⟩ : ∃ b, a.bytes = ipWire b := ⟨toWire a.bytes, (ipWire_toWire _).symm⟩
  have answer := answers b bytes
  obtain ⟨returns, least⟩ : Returns4 p b ∧ b.length ≤ 576 := by
    unfold Answers4 at answer
    split at answer
    · exact ⟨answer.1, answer.2.2.1.trans_le (echo ‹_›)⟩
    · exact ⟨answer.1, answer.2.2.2.2.2.1⟩
  have four : byteAt a.bytes 0 / 16 = 4 := by rw [bytes, byteAt_ipWire, returns.1]
  have whole := whole_ipWire returns.2.2.1
  rw [← bytes] at whole
  exact ⟨by simp [wholeMessage, endsMessage, laterFragment, frameKey, key4, four, whole.1, whole.2], by simpa [bytes] using least⟩

/-- So is each that IP owes once such a packet was read. -/
theorem Leaves.short {host : StackDifftest.StackHost im} (leaves : Leaves host p (Answers4 p) owed owed')
    (echo : octet p 9 = 1 → p.length ≤ 576) (short : ∀ a ∈ owed, ShortMessage a) : ∀ a ∈ owed', ShortMessage a := by
  rcases leaves with ⟨f, rfl, answers, -⟩ | ⟨rfl, -⟩
  · intro a member
    rcases List.mem_append.mp member with old | new
    · exact short a old
    · cases List.mem_singleton.mp new
      exact short_answer echo answers
  · exact short

end StackAccept
