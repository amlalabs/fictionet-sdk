module

public import Std

@[expose] public section

/-!
# Shared serial arithmetic

## MUST table

| Source | Rule in this package | Definition |
|---|---|---|
| RFC 1982 sections 2, 3.1 | Fixed power-of-two space; addition wraps; increments at least half a cycle are undefined | `Valid`, `wrapAdd`, `add` |
| RFC 1982 section 3.2 | Equality is numeric equality; order is partial at half a cycle; either ordering result or an error is allowed there | `classify`, `ComparisonAllowed` |
| RFC 1982 section 7 | DNS SOA uses 32 bits and maximum defined increment 2147483647 | `dnsBits`, `add` |
| RFC 9293 sections 3.4, 3.10.7 | Sequence arithmetic uses modulo 2^32, including addition, subtraction and window offsets | `tcpBits`, `wrapAdd`, `distance`, `inWindow` |
| RFC 8684 section 3.3.1 | Maintain a full 64-bit data sequence space | `mptcpBits`, `wrapAdd`, `distance` |
| RFC 9000 section 12.3 | Packet numbers are bounded, start at zero, increase without reuse, and never wrap; exhaustion closes without another packet | `quicLimit`, `FreshSend`, `ExhaustionAllowed` |
| RFC 9000 section 12.3 | Newly unprotected packets can be processed only when certainly new in that space; suppress duplicates after packet protection removal | `ReceiveAllowed` |
| RFC 9000 section 17.1 | Encode in one to four octets, retain low bits, send the full value before any ACK; afterwards cover more than twice the unacknowledged difference | `EncodingAllowed`, `truncate` |
| RFC 9000 section 17.1 | Recover using the highest successfully authenticated packet in the same space, plus one | `expected`, `decode`, `Closest` |

RFC 1982 does not use the capitalized MUST vocabulary; its defining rules
are included above. Distances are derived modular offsets, not another
RFC 1982 ordering operation. In particular a distance is not a count of
elapsed cycles. TCP and MPTCP modular addition accepts arbitrary increments;
the half-cycle limit is specific to RFC 1982's defined addition operation.

Scope is the arithmetic of one serial space or one QUIC packet number space.
Connection state, MPTCP short-DSN promotion and its wrap sanity check, rate
dependent full-width sending, acknowledgments, authentication, nonce use,
packet protection, Retry, and packet-number-space routing remain obligations
of the importing protocol or engine. The three QUIC spaces and the sharing
of the application space by 0-RTT and 1-RTT are not collapsed into one space.
`ReceiveAllowed` and `ExhaustionAllowed` are boundary predicates for those
engines, not claims that an arithmetic helper performs their state changes.
RFC 9000 section 10.2.1 permits retransmitting an already protected closing
packet; `FreshSend` applies to fresh packets, not that exception.

## INTERFACE

Import `SerialArithmetic`; no Rust translation or other package is imported.
All arguments are mathematical natural numbers. Width zero and out-of-range
serial representations are rejected. Positive widths are unbounded in the
mathematical spec; a machine implementation instantiates `Implementation`
for each width it supports, including 32 and 64. Its `wordBits` specifies
the machine argument representation. No invalid-input hypothesis
is needed. `none` reports an invalid argument or undefined addition.
Comparison has a separate `undefined` result for valid antipodal operands.
`ComparisonAllowed` retains RFC 1982's freedom at that boundary; consumers
must not infer an ordering from that case. No global linear order exists.

`wrapAdd` is unrestricted modular addition. `add` is RFC 1982 addition.
`distance bits a b` is the forward modular offset from a to b; it can exceed
half a cycle. `signedDistance` returns the unique displacement of magnitude
less than half a cycle, or `none` at the ambiguous boundary. `inWindow`
uses a half-open forward interval and never treats a zero window as nonempty.

QUIC packet numbers are ordinary integers bounded by `quicLimit`, not serial
numbers. `decode` takes the largest successfully authenticated packet number
(none before any such packet), a field length in octets, and unprotected low
bits. It selects the Appendix A.3 algorithm, including its higher tie choice,
and checks the resulting full number's range. `Closest` separately states
the section 17.1 nearest-value rule, allowing either equally close value.
The Appendix is sample pseudocode, not a requirement to use its algorithm.
An out-of-range result is rejected, never reduced modulo the packet limit.
The caller updates its largest value only after authentication succeeds.
`EncodingAllowed` permits every sufficient field length, not just the shortest.
`DecodingAllowed` permits any closest reconstruction, including either tie.
Rejection on otherwise valid arguments is allowed only when the sample's
candidate exceeds the full-number bound, as the checked sample decoder does.

Sources: https://www.rfc-editor.org/rfc/rfc1982#section-3,
https://www.rfc-editor.org/rfc/rfc9293#section-3.4,
https://www.rfc-editor.org/rfc/rfc8684#section-3.3.1,
https://www.rfc-editor.org/rfc/rfc9000#section-12.3,
https://www.rfc-editor.org/rfc/rfc9000#section-17.1,
https://www.rfc-editor.org/rfc/rfc9000#appendix-A.3.
-/

namespace SerialArithmetic

/-- RFC 1982 section 2: the size of the representation space. -/
def modulus (bits : Nat) : Nat := 2 ^ bits

/-- RFC 1982 sections 3.1 and 3.2: the ambiguous half-cycle boundary. -/
def half (bits : Nat) : Nat := modulus bits / 2

/-- RFC 1982 section 2: a positive width and a value in its representation space. -/
def Valid (bits value : Nat) : Prop := 0 < bits ∧ value < modulus bits

instance (bits value : Nat) : Decidable (Valid bits value) :=
  inferInstanceAs (Decidable (0 < bits ∧ value < modulus bits))

/-- RFC 1982 section 7: DNS SOA serial width. -/
def dnsBits : Nat := 32

/-- RFC 9293 section 3.4: TCP sequence width. -/
def tcpBits : Nat := 32

/-- RFC 8684 section 3.3.1: full MPTCP data sequence width. -/
def mptcpBits : Nat := 64

/-- RFC 9293 section 3.4 and RFC 8684 section 3.3.1: unrestricted modular sum.
RFC 1982 section 3.1 supplies the same sum only for its restricted increments. -/
def wrapAdd (bits value increment : Nat) : Option Nat :=
  if Valid bits value then some ((value + increment) % modulus bits) else none

/-- RFC 1982 section 3.1: undefined increments and invalid representations reject. -/
def add (bits value increment : Nat) : Option Nat :=
  if increment < half bits then wrapAdd bits value increment else none

/-- RFC 9293 section 3.4; RFC 1982 section 3.2: derived forward modular offset. -/
def distance (bits first last : Nat) : Option Nat :=
  if Valid bits first ∧ Valid bits last then
    some ((last + modulus bits - first) % modulus bits)
  else none

/-- RFC 1982 section 3.2: undefined order is distinct from equality and invalid input. -/
inductive Comparison where
  | less | equal | greater | undefined
  deriving DecidableEq, Repr

/-- RFC 1982 section 3.2: the mathematical classification, with an explicit antipode.
The two strict branches follow the RFC's numeric inequalities directly. -/
def classify (bits first last : Nat) : Option Comparison :=
  if Valid bits first ∧ Valid bits last then
    if first = last then some .equal
    else if (first < last ∧ last - first < half bits) ∨
        (last < first ∧ half bits < first - last) then some .less
    else if (first < last ∧ half bits < last - first) ∨
        (last < first ∧ first - last < half bits) then some .greater
    else some .undefined
  else none

/-- RFC 1982 section 3.2: implementations may report either ordering or an error
for antipodal values. Equality remains numeric equality even in that case. -/
def ComparisonAllowed (bits first last : Nat) (result : Option Comparison) : Prop :=
  match classify bits first last with
  | some .undefined => result = some .less ∨ result = some .greater ∨
      result = some .undefined
  | canonical => result = canonical

instance (bits first last : Nat) (result : Option Comparison) :
    Decidable (ComparisonAllowed bits first last result) := by
  unfold ComparisonAllowed
  cases classify bits first last with
  | none => infer_instance
  | some c => cases c <;> infer_instance

/-- RFC 1982 section 3.2: derived unambiguous signed displacement, not a total order. -/
def signedDistance (bits first last : Nat) : Option Int :=
  match distance bits first last with
  | none => none
  | some d =>
      if d < half bits then some (Int.ofNat d)
      else if half bits < d then some (Int.ofNat d - Int.ofNat (modulus bits))
      else none

/-- RFC 9293 sections 3.4 and 3.10.7; RFC 8684 section 3.3.4:
a half-open forward window, with length at most one representation space. -/
def inWindow (bits start length value : Nat) : Bool :=
  match distance bits start value with
  | none => false
  | some d => decide (length ≤ modulus bits ∧ d < length)

namespace Quic

/-- RFC 9000 section 12.3: an exclusive bound, never a wrapping modulus. -/
def quicLimit : Nat := 2 ^ 62

/-- RFC 9000 section 17.1: packet number field lengths are one to four octets. -/
def FieldLength (octets : Nat) : Prop := 1 ≤ octets ∧ octets ≤ 4

instance (octets : Nat) : Decidable (FieldLength octets) :=
  inferInstanceAs (Decidable (1 ≤ octets ∧ octets ≤ 4))

/-- RFC 9000 section 17.1: the low-bit field's representation space. -/
def window (octets : Nat) : Nat := 2 ^ (8 * octets)

/-- RFC 9000 section 17.1: only authenticated, successfully processed numbers
contribute to the next expected number; no previous packet means zero. -/
def expected (largest : Option Nat) : Nat :=
  match largest with
  | none => 0
  | some n => n + 1

/-- RFC 9000 sections 12.3 and 17.1: validate retained receive history. -/
def LargestValid (largest : Option Nat) : Prop :=
  match largest with
  | none => True
  | some n => n < quicLimit

instance (largest : Option Nat) : Decidable (LargestValid largest) := by
  cases largest <;> unfold LargestValid <;> infer_instance

/-- RFC 9000 section 17.1: the numeric low bits before header protection. -/
def truncate (number octets : Nat) : Option Nat :=
  if number < quicLimit ∧ FieldLength octets then some (number % window octets)
  else none

/-- RFC 9000 section 17.1: longer sufficient encodings remain choices.
An acknowledged number must precede a newly sent number. -/
def EncodingAllowed (largestAcked : Option Nat) (number octets : Nat) : Prop :=
  number < quicLimit ∧ FieldLength octets ∧
  match largestAcked with
  | none => number < window octets
  | some n => n < number ∧ 2 * (number - n) < window octets

instance (largestAcked : Option Nat) (number octets : Nat) :
    Decidable (EncodingAllowed largestAcked number octets) := by
  cases largestAcked <;> unfold EncodingAllowed <;> infer_instance

/-- RFC 9000 Appendix A.3: sample reconstruction. Rearranged natural-number
inequalities avoid interpreting a negative lower edge as saturating subtraction. -/
def appendixCandidate (next octets truncated : Nat) : Nat :=
  let win := window octets
  let candidate := next / win * win + truncated
  if candidate + win / 2 ≤ next ∧ candidate + win < quicLimit then candidate + win
  else if next + win / 2 < candidate ∧ win ≤ candidate then candidate - win
  else candidate

/-- RFC 9000 sections 12.3, 17.1 and Appendix A.3: checked sample decoder.
Invalid widths, fields, histories and out-of-range full values reject. -/
def decode (largest : Option Nat) (octets truncated : Nat) : Option Nat :=
  if LargestValid largest ∧ FieldLength octets ∧ truncated < window octets then
    let candidate := appendixCandidate (expected largest) octets truncated
    if candidate < quicLimit then some candidate else none
  else none

/-- RFC 9000 section 17.1: ordinary absolute integer distance, without wrapping. -/
def separation (a b : Nat) : Nat := (a - b) + (b - a)

/-- RFC 9000 section 17.1: the closest in-range value with the received low bits.
Either value is permitted at an exact tie; Appendix A.3 chooses the higher one. -/
def Closest (largest : Option Nat) (octets truncated full : Nat) : Prop :=
  LargestValid largest ∧ FieldLength octets ∧ truncated < window octets ∧
  full < quicLimit ∧ full % window octets = truncated ∧
  ∀ other, other < quicLimit → other % window octets = truncated →
    separation full (expected largest) ≤ separation other (expected largest)

/-- RFC 9000 sections 12.3 and 17.1, with Appendix A.3 as an allowed method:
preserve nearest-candidate choices rather than requiring the sample's tie rule.
The checked SDK boundary rejects invalid representations and permits rejection
of an out-of-range Appendix candidate. It cannot reject any other valid input. -/
def DecodingAllowed (largest : Option Nat) (octets truncated : Nat) (result : Option Nat) : Prop :=
  if LargestValid largest ∧ FieldLength octets ∧ truncated < window octets then
    match result with
    | some full => Closest largest octets truncated full
    | none => quicLimit ≤ appendixCandidate (expected largest) octets truncated
  else result = none

/-- RFC 9000 section 12.3: a fresh transmission in one space. Gaps are allowed;
the first is zero. At the terminal counter the sender closes without a packet. -/
def FreshSend (previous : Option Nat) (number : Nat) : Prop :=
  number + 1 < quicLimit ∧
  match previous with
  | none => number = 0
  | some n => n < number

instance (previous : Option Nat) (number : Nat) : Decidable (FreshSend previous number) := by
  cases previous <;> unfold FreshSend <;> infer_instance

/-- RFC 9000 section 12.3: exhaustion permits silence or a Stateless Reset in
response to further input, but no protected packet, including CONNECTION_CLOSE. -/
def ExhaustionAllowed (next : Nat) (closed protectedPacket statelessReset input : Bool) : Prop :=
  quicLimit - 1 ≤ next → closed = true ∧ protectedPacket = false ∧
    (statelessReset = true → input = true)

instance (next : Nat) (closed packet reset input : Bool) :
    Decidable (ExhaustionAllowed next closed packet reset input) :=
  inferInstanceAs (Decidable (quicLimit - 1 ≤ next → closed = true ∧ packet = false ∧
    (reset = true → input = true)))

/-- RFC 9000 section 12.3: duplicate suppression follows removal of packet
protection. False certainty forces discard; certainty does not require acceptance.
Inputs describe one connection, sender and packet number space. -/
def ReceiveAllowed (packetProtectionRemoved certainlyNew processed duplicateSuppressed : Bool) : Prop :=
  (processed = true → packetProtectionRemoved = true ∧ certainlyNew = true) ∧
  (duplicateSuppressed = true → packetProtectionRemoved = true ∧ processed = false)

instance (removed new processed suppressed : Bool) :
    Decidable (ReceiveAllowed removed new processed suppressed) :=
  inferInstanceAs (Decidable ((processed = true → removed = true ∧ new = true) ∧
    (suppressed = true → removed = true ∧ processed = false)))

end Quic

/-! ## RFC examples and rejected inputs -/

/-- RFC 1982 section 5.1: the complete two-bit addition cycle and antipodes. -/
theorem twoBitExample :
    add 2 0 1 = some 1 ∧ add 2 1 1 = some 2 ∧
    add 2 2 1 = some 3 ∧ add 2 3 1 = some 0 ∧
    classify 2 0 1 = some .less ∧ classify 2 1 2 = some .less ∧
    classify 2 2 3 = some .less ∧ classify 2 3 0 = some .less ∧
    classify 2 0 2 = some .undefined ∧ classify 2 2 0 = some .undefined ∧
    classify 2 1 3 = some .undefined ∧ classify 2 3 1 = some .undefined := by decide

set_option maxRecDepth 8192 in
/-- RFC 1982 section 5.2: eight-bit additions, wrap ordering and nontransitivity. -/
theorem eightBitExample :
    add 8 255 1 = some 0 ∧ add 8 100 100 = some 200 ∧ add 8 200 100 = some 44 ∧
    classify 8 0 1 = some .less ∧ classify 8 0 44 = some .less ∧
    classify 8 0 100 = some .less ∧ classify 8 44 100 = some .less ∧
    classify 8 100 200 = some .less ∧ classify 8 200 255 = some .less ∧
    classify 8 255 0 = some .less ∧ classify 8 255 100 = some .less ∧
    classify 8 200 0 = some .less ∧ classify 8 200 44 = some .less ∧
    classify 8 100 44 = some .greater ∧
    (∀ n ∈ List.range 128, classify 8 n (n + 128) = some .undefined) := by decide

/-- RFC 1982 sections 3.1, 3.2 and 7: undefined addition is not modular addition;
undefined comparison allows choices, but cannot establish equality. -/
theorem dnsBoundaries :
    add dnsBits 0xffffffff 1 = some 0 ∧ add dnsBits 0 0x7fffffff = some 0x7fffffff ∧
    add dnsBits 0 0x80000000 = none ∧
    wrapAdd dnsBits 0 0x80000000 = some 0x80000000 ∧
    classify dnsBits 0 0x80000000 = some .undefined ∧
    ComparisonAllowed dnsBits 0 0x80000000 (some .less) ∧
    ComparisonAllowed dnsBits 0 0x80000000 (some .greater) ∧
    ComparisonAllowed dnsBits 0 0x80000000 (some .undefined) ∧
    ¬ ComparisonAllowed dnsBits 0 0x80000000 (some .equal) := by decide

/-- RFC 9293 section 3.4 and RFC 8684 section 3.3.1: wrap and directional distance. -/
theorem transportBoundaries :
    wrapAdd tcpBits 0xffffffff 2 = some 1 ∧
    wrapAdd mptcpBits 0xffffffffffffffff 1 = some 0 ∧
    distance tcpBits 0xffffffff 1 = some 2 ∧
    distance tcpBits 1 0xffffffff = some 0xfffffffe ∧
    signedDistance tcpBits 1 0xffffffff = some (-2) ∧
    signedDistance tcpBits 0 0x80000000 = none ∧
    inWindow tcpBits 0xffffffff 3 1 = true ∧
    inWindow tcpBits 0xffffffff 2 1 = false ∧ inWindow tcpBits 0 0 0 = false := by decide

/-- RFC 1982 section 2: representations outside the specified space reject. -/
theorem invalidSerialInputs :
    wrapAdd 0 0 0 = none ∧ wrapAdd 8 256 0 = none ∧
    add 8 0 128 = none ∧ distance 8 256 0 = none ∧
    classify 8 0 256 = none ∧ signedDistance 8 0 256 = none ∧
    inWindow 8 0 257 0 = false := by decide

/-- RFC 9000 Appendices A.2 and A.3: published encoding and decoding examples. -/
theorem quicExamples :
    Quic.EncodingAllowed (some 0xabe8b3) 0xac5c02 2 ∧
    ¬ Quic.EncodingAllowed (some 0xabe8b3) 0xac5c02 1 ∧
    Quic.EncodingAllowed (some 0xabe8b3) 0xace8fe 3 ∧
    ¬ Quic.EncodingAllowed (some 0xabe8b3) 0xace8fe 2 ∧
    Quic.decode (some 0xa82f30ea) 2 0x9b32 = some 0xa82f9b32 := by decide

/-- RFC 9000 Appendix A.3: both window adjustments, high tie choice, bounded
edges and invalid inputs. The last history demonstrates why no modulo is used. -/
theorem quicBoundaries :
    Quic.decode none 1 0 = some 0 ∧ Quic.decode none 1 255 = some 255 ∧
    Quic.decode (some 255) 1 255 = some 255 ∧
    Quic.decode (some 255) 1 0 = some 256 ∧
    Quic.decode (some 127) 1 0 = some 256 ∧
    Quic.decode (some 255) 1 128 = some 384 ∧
    Quic.decode (some (Quic.quicLimit - 2)) 1 0 = some (Quic.quicLimit - 256) ∧
    Quic.decode (some (Quic.quicLimit - 1)) 1 0 = none ∧
    Quic.decode none 0 0 = none ∧ Quic.decode none 5 0 = none ∧
    Quic.decode none 1 256 = none ∧ Quic.decode (some Quic.quicLimit) 1 0 = none ∧
    ¬ Quic.EncodingAllowed none 256 1 ∧ ¬ Quic.EncodingAllowed (some 0) 128 1 ∧
    Quic.EncodingAllowed (some 0) 127 1 ∧ Quic.EncodingAllowed (some 0) 127 4 ∧
    ¬ Quic.FreshSend (some 7) 7 ∧ ¬ Quic.FreshSend none 1 ∧
    ¬ Quic.FreshSend (some (Quic.quicLimit - 2)) (Quic.quicLimit - 1) ∧
    Quic.ExhaustionAllowed (Quic.quicLimit - 1) true false false false ∧
    Quic.ExhaustionAllowed (Quic.quicLimit - 1) true false true true ∧
    ¬ Quic.ExhaustionAllowed (Quic.quicLimit - 1) true true false true ∧
    ¬ Quic.ExhaustionAllowed (Quic.quicLimit - 1) false false false false ∧
    ¬ Quic.ExhaustionAllowed (Quic.quicLimit - 1) true false true false ∧
    ¬ Quic.ReceiveAllowed false true true false ∧
    ¬ Quic.ReceiveAllowed true false true false ∧
    ¬ Quic.ReceiveAllowed false false false true ∧
    Quic.ReceiveAllowed true false false true := by decide

/-- RFC 9000 section 17.1: both equidistant reconstructions are permitted;
the sample's higher tie is a choice rather than an extra protocol requirement. -/
theorem quicTieChoices :
    Quic.Closest (some 127) 1 0 0 ∧ Quic.Closest (some 127) 1 0 256 := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro other bound residue
    simp only [Quic.window, Nat.reduceMul, Nat.reducePow] at residue
    simp only [Quic.separation, Quic.expected]
    omega
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro other bound residue
    simp only [Quic.window, Nat.reduceMul, Nat.reducePow] at residue
    simp only [Quic.separation, Quic.expected]
    omega

/-- RFC 1982 section 3.2: canonical classification always chooses an allowed result. -/
theorem canonicalAllowed (bits first last : Nat) :
    ComparisonAllowed bits first last (classify bits first last) := by
  unfold ComparisonAllowed
  cases classify bits first last with
  | none => rfl
  | some c => cases c <;> simp

/-- RFC 9000 section 17.1: the sample algorithm implements the nearest-value
rule whenever its checked result is a legal packet number. -/
theorem appendixClosest (next octets truncated : Nat)
    (hlen : Quic.FieldLength octets) (htruncated : truncated < Quic.window octets)
    (hnext : next ≤ Quic.quicLimit)
    (hbound : Quic.appendixCandidate next octets truncated < Quic.quicLimit) :
    Quic.appendixCandidate next octets truncated % Quic.window octets = truncated ∧
    ∀ other, other < Quic.quicLimit → other % Quic.window octets = truncated →
      Quic.separation (Quic.appendixCandidate next octets truncated) next ≤
        Quic.separation other next := by
  have lengths : octets = 1 ∨ octets = 2 ∨ octets = 3 ∨ octets = 4 := by
    unfold Quic.FieldLength at hlen
    omega
  rcases lengths with rfl | rfl | rfl | rfl
  all_goals
    unfold Quic.appendixCandidate at hbound ⊢
    dsimp only at hbound ⊢
    split at hbound
    · rename_i up
      simp only [ite_eq_left up]
      constructor
      · simp only [Quic.window, Quic.quicLimit,
          Nat.reduceMul, Nat.reducePow, Nat.reduceDiv] at *
        omega
      · intro other ho hm
        simp only [Quic.window, Quic.quicLimit, Quic.separation,
          Nat.reduceMul, Nat.reducePow, Nat.reduceDiv] at *
        omega
    · rename_i up
      simp only [ite_eq_right up]
      split at hbound
      · rename_i down
        simp only [ite_eq_left down]
        constructor
        · simp only [Quic.window, Quic.quicLimit,
            Nat.reduceMul, Nat.reducePow, Nat.reduceDiv] at *
          omega
        · intro other ho hm
          simp only [Quic.window, Quic.quicLimit, Quic.separation,
            Nat.reduceMul, Nat.reducePow, Nat.reduceDiv] at *
          omega
      · rename_i down
        simp only [ite_eq_right down]
        constructor
        · simp only [Quic.window, Quic.quicLimit,
            Nat.reduceMul, Nat.reducePow, Nat.reduceDiv] at *
          omega
        · intro other ho hm
          simp only [Quic.window, Quic.quicLimit, Quic.separation,
            Nat.reduceMul, Nat.reducePow, Nat.reduceDiv] at *
          omega

/-- RFC 9000 section 17.1: every returned full number satisfies the independent
nearest-value relation, for every decoder input. -/
theorem decodedClosest (largest : Option Nat) (octets truncated number : Nat)
    (h : Quic.decode largest octets truncated = some number) :
    Quic.Closest largest octets truncated number := by
  unfold Quic.decode at h
  split at h
  · rename_i inputs
    dsimp only at h
    split at h
    · rename_i bound
      cases h
      obtain ⟨history, length, field⟩ := inputs
      have nextBound : Quic.expected largest ≤ Quic.quicLimit := by
        cases largest with
        | none => simp [Quic.expected]
        | some n =>
            unfold Quic.LargestValid at history
            simp only [Quic.expected]
            omega
      exact ⟨history, length, field, bound,
        appendixClosest _ _ _ length field nextBound bound⟩
    · cases h
  · cases h

/-- RFC 9000 section 17.1 and Appendix A.3: the checked sample meets the
relational decoder contract on every input, without fixing other implementations' ties. -/
theorem sampleDecodingAllowed (largest : Option Nat) (octets truncated : Nat) :
    Quic.DecodingAllowed largest octets truncated (Quic.decode largest octets truncated) := by
  unfold Quic.DecodingAllowed
  split
  · rename_i inputs
    cases h : Quic.decode largest octets truncated with
    | some number => exact decodedClosest _ _ _ _ h
    | none =>
        unfold Quic.decode at h
        simp only [ite_eq_left inputs] at h
        split at h
        · cases h
        · omega
  · rename_i invalid
    simp [Quic.decode, invalid]

#print axioms twoBitExample
#print axioms eightBitExample
#print axioms dnsBoundaries
#print axioms transportBoundaries
#print axioms invalidSerialInputs
#print axioms quicExamples
#print axioms quicBoundaries
#print axioms quicTieChoices
#print axioms canonicalAllowed
#print axioms appendixClosest
#print axioms decodedClosest
#print axioms sampleDecodingAllowed

/-- INTERFACE: observations of actual operations after conversion of scalar
arguments and results. An adapter must contain no arithmetic or protocol logic.
The structure is a signature, not a second implementation. -/
inductive Execution (α : Type) where
  | failed
  | returned (value : α)

/-- Actual calls must distinguish an execution failure from a returned rejection.
In particular a panic cannot be converted to `none` and satisfy the contract. -/
structure Operations (wordBits : Nat) where
  wrapAdd : Fin (2 ^ wordBits) → Fin (2 ^ wordBits) → Execution (Option Nat)
  add : Fin (2 ^ wordBits) → Fin (2 ^ wordBits) → Execution (Option Nat)
  distance : Fin (2 ^ wordBits) → Fin (2 ^ wordBits) → Execution (Option Nat)
  compare : Fin (2 ^ wordBits) → Fin (2 ^ wordBits) → Execution (Option Comparison)
  signedDistance : Fin (2 ^ wordBits) → Fin (2 ^ wordBits) → Execution (Option Int)
  inWindow : Fin (2 ^ wordBits) → Fin (2 ^ wordBits) → Fin (2 ^ wordBits) → Execution Bool
  quicTruncate : Fin (2 ^ wordBits) → Fin (2 ^ wordBits) → Execution (Option Nat)
  quicDecode : Option (Fin (2 ^ wordBits)) → Fin (2 ^ wordBits) → Fin (2 ^ wordBits) →
    Execution (Option Nat)

/-- Obligations for an implementation at a supported positive width. Every
operation covers all inputs, including invalid representations and undefined
arithmetic. QUIC operations are independent of the serial width. Prove these
fields over translated calls, with total success as well as the stated result;
never assume a field in the theorem that supplies it. Engine state obligations
are the importing engine's responsibility, not discharged by this structure. -/
structure Implementation (bits wordBits : Nat) (ops : Operations wordBits) : Prop where
  positiveWidth : 0 < bits
  widthFits : bits ≤ wordBits
  modularAddition : ∀ value increment,
    ops.wrapAdd value increment = .returned (wrapAdd bits value increment)
  serialAddition : ∀ value increment,
    ops.add value increment = .returned (add bits value increment)
  forwardDistance : ∀ first last,
    ops.distance first last = .returned (distance bits first last)
  comparison : ∀ first last, ∃ result,
    ops.compare first last = .returned result ∧ ComparisonAllowed bits first last result
  signedDisplacement : ∀ first last,
    ops.signedDistance first last = .returned (signedDistance bits first last)
  windowMembership : ∀ start length value,
    ops.inWindow start length value = .returned (inWindow bits start length value)
  packetTruncation : ∀ number octets,
    ops.quicTruncate number octets = .returned (Quic.truncate number octets)
  packetDecoding : ∀ largest octets truncated, ∃ result,
    ops.quicDecode largest octets truncated = .returned result ∧
      Quic.DecodingAllowed largest octets truncated result

end SerialArithmetic
