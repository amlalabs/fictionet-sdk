import MptcpEngineSpec

/-!
# MPTCP data-level reassembly before it used the shared held list

`retain` (keep the first byte at a data sequence number, RFC 8684 section
3.3.1) and `advance` (the contiguous cumulative DATA_ACK, section 3.3.2) are
now the shared `ByteStream.Held.retain` and `ByteStream.Held.advance`
(core/verification/byte-stream-spec, `ByteStream.Held`), keyed by DSN. TCP's
`retainByte` and the stop of its `drain` use the same two
(`TcpHeldEquivalence`). The definitions they had before are kept here,
unchanged, under `MptcpEngine.Before`, with a proof that each equals its
replacement on every input. Nothing else imports this file.

What stays MPTCP's own: each held octet also records whether its DSN came
from a 64-bit mapping and which subflow bytes it came from; which bytes are
admitted (mapped, inside the receive window, before a DATA_FIN); the
DATA_FIN's place in data sequence space; and the per-subflow held copies
(RFC 8684 sections 3.3.1 to 3.3.4 and 3.7).
-/

namespace MptcpEngine.Before

open MptcpEngine

/-- `advance` as it was. -/
def advance (fuel : Nat) (held : List Octet) (start : Nat) : Nat :=
  match fuel with
  | 0 => start
  | n + 1 => if held.any (·.offset == start) then advance n held (start + 1) else start

/-- `retain` as it was. -/
def retain (held : List Octet) (o : Octet) : List Octet :=
  if held.any (·.offset == o.offset) then held else held ++ [o]

end MptcpEngine.Before

namespace MptcpEngine.HeldEquivalence

open MptcpEngine

theorem advance_eq : Before.advance = advance := by
  funext fuel held start
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    simp only [Before.advance, advance, ByteStream.Held.advance, ByteStream.Held.Has]
    by_cases h : (held.any fun x => x.offset == start) = true
    · simp only [h, ↓reduceIte]
      exact ih (start + 1)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem retain_eq : Before.retain = retain := rfl

#print axioms advance_eq
#print axioms retain_eq

end MptcpEngine.HeldEquivalence
