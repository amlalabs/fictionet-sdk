import TcpEngineSpec

/-!
# TCP reassembly before it used the shared first-copy-wins retain

`retainByte` keeps the first byte at a sequence position with the shared
`ByteStream.Held.retain` (core/verification/byte-stream-spec,
`ByteStream.Held`). Its definition before is kept here, unchanged, under
`TcpSpec.Before`, with a proof that it equals its replacement on every input
(`retainByte_eq`). Nothing else imports this file.

`drain` stays TCP's own: it also hands the bytes over and removes them from
reassembly. The position it stops at is the shared contiguous-run scan
`ByteStream.Held.advance` from RCV.NXT (`drain_frontier`).

What stays TCP's own (RFC 9293 section 3.10.7.4): which bytes are admitted at
all (inside the honored window, within the reassembly capacity, and not at or
past a FIN already held), sequence positions lifted from modulo-2^32 sequence
numbers, the SYN and FIN each occupying one sequence number, and the limit on
how far `drain` may run before a held FIN.
-/

namespace TcpSpec.Before

open TcpSpec

/-- `retainByte` as it was. -/
def retainByte (next : Int) (window capacity : Nat) (held : List (Int × UInt8))
    (position : Int) (byte : UInt8) : List (Int × UInt8) :=
  if inWindow next window position ∧ held.length < capacity ∧
      ¬held.any (fun e => e.1 == position) then held ++ [(position, byte)] else held

end TcpSpec.Before

namespace TcpSpec.HeldEquivalence

open TcpSpec ByteStream

theorem retainByte_eq : Before.retainByte = retainByte := by
  funext next window capacity held position byte
  unfold Before.retainByte retainByte Held.retain Held.Has
  by_cases admitted : inWindow next window position ∧ held.length < capacity
  · rw [ite_eq_left admitted]
    by_cases present : held.any (fun e => e.1 == position) = true
    · rw [ite_eq_right (fun h => h.2.2 present)]
      exact (ite_eq_left present).symm
    · rw [ite_eq_left ⟨admitted.1, admitted.2, present⟩]
      exact (ite_eq_right present).symm
  · rw [ite_eq_right admitted, ite_eq_right (fun h => admitted ⟨h.1, h.2.1⟩)]

/-- RFC 9293 section 3.10.7.4, seventh step: `drain` stops where the shared
scan of held positions from RCV.NXT stops. -/
theorem drain_frontier (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    (drain fuel next held).2.1 = Held.advance Prod.fst (· + 1) fuel held next := by
  induction fuel generalizing next held with
  | zero => rfl
  | succ fuel ih =>
    simp only [drain, Held.advance]
    split
    · rename_i none
      have absent : Held.Has Prod.fst held next = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨e, mem, key⟩ := (Held.has_iff Prod.fst held next).mp h
        have := List.find?_eq_none.mp none e mem
        simp [key] at this
      rw [absent]
      rfl
    · rename_i entry found
      have present : Held.Has Prod.fst held next = true :=
        (Held.has_iff Prod.fst held next).mpr
          ⟨entry, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
      rw [present, ite_eq_left rfl, ← Held.advance_congr Prod.fst (· + 1) fuel
        (held.filter (fun e => e.1 != next)) held (next + 1) (fun i _ => by
          apply Held.has_filter_ne
          rw [Held.iter_succ_int]
          omega)]
      exact ih (next + 1) _

#print axioms retainByte_eq
#print axioms drain_frontier

end TcpSpec.HeldEquivalence
