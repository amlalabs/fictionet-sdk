module

public import ByteStream.ReceiveBuffer
public import ByteStream.Credit

@[expose] public section

/-!
# Examples and inputs to refuse

The RFC examples first, then runs of the buffer that show each rule, then
runs the spec must refuse. RFC 9293, RFC 9000 and RFC 8684 give no worked
reassembly example; the runs below are built to show their rules, each named.
All are checked by the kernel (`decide`).
-/

namespace ByteStream.Examples

open ReceiveBuffer Credit

/-! ## RFC examples -/

/-- RFC 9113 section 6.9.2: "if the client sends 60 KB immediately on
connection establishment and the server sets the initial window size to be
16 KB, the client will recalculate the available flow-control window to be
-44 KB". The initial window is 65,535 octets (section 6.9.2). -/
example : (((⟨65535, 0⟩ : Credit).charge (60 * 1024)).shift 65535 (16 * 1024) (2 ^ 31 - 1)).map
    Credit.available = some (-(44 * 1024)) := by decide

/-- The client's stream account after the SETTINGS frame of that example. -/
def minus44 : Credit := ⟨16 * 1024, 60 * 1024⟩

/-- RFC 9113 section 6.9.2, the same example: the client "retains a negative
flow-control window until WINDOW_UPDATE frames restore the window to being
positive". The window is held back and nothing fits. The empty DATA frame
with END_STREAM may be sent under the section 6.9.1 reading and not under the
section 6.9.2 one. -/
example : awaitsPositive false false minus44 = true := by decide
example : ¬ minus44.Allows 1 := by decide
example : minus44.MaySend .allowed true 0 true := by decide
example : ¬ minus44.MaySend .blocked true 0 true := by decide
example : ¬ minus44.MaySend .allowed true 0 false := by decide

/-- A WINDOW_UPDATE of exactly 44 KB brings the window back to zero, not
positive: it is still held back, so no frame under either reading but the
empty END_STREAM one under section 6.9.1. One more octet makes it positive and
releases it. -/
example : (minus44.grant (44 * 1024) (2 ^ 31 - 1)).map (awaitsPositive true true) = some true := by decide
example : (minus44.grant (44 * 1024) (2 ^ 31 - 1)).map
    (fun v => decide (v.MaySend .allowed true 0 false)) = some false := by decide
example : (minus44.grant (44 * 1024) (2 ^ 31 - 1)).map
    (fun v => decide (v.MaySend .allowed true 0 true)) = some true := by decide
example : (minus44.grant (44 * 1024) (2 ^ 31 - 1)).map
    (fun v => decide (v.MaySend .blocked true 0 true)) = some false := by decide
example : (minus44.grant (44 * 1024 + 1) (2 ^ 31 - 1)).map (awaitsPositive true true) = some false := by decide
example : (minus44.grant (44 * 1024 + 1) (2 ^ 31 - 1)).map
    (fun v => decide (v.MaySend .blocked false 1 false)) = some true := by decide

/-- RFC 9113 section 6.9.1: a window that is zero and was never negative,
here one that a sender used up, holds no space, and a frame of length 0 does
not exceed it. A zero-length DATA frame may be sent, with or without
END_STREAM, under either reading; one octet may not. -/
example : awaitsPositive false false ((⟨100, 0⟩ : Credit).charge 100) = false := by decide
example : (⟨0, 0⟩ : Credit).MaySend .blocked false 0 false := by decide
example : (⟨0, 0⟩ : Credit).MaySend .blocked false 0 true := by decide
example : ¬ (⟨0, 0⟩ : Credit).MaySend .allowed false 1 false := by decide

/-- The receiver's check: a zero-length frame in a zero window is fine, one
octet more than the window is not, and the empty END_STREAM frame is fine in a
negative window (RFC 9113 section 6.9.1); a zero-length frame without
END_STREAM in a negative window breaks section 6.9.2. -/
example : ¬ (⟨0, 0⟩ : Credit).ExceededBy 0 false := by decide
example : (⟨0, 0⟩ : Credit).ExceededBy 1 false := by decide
example : ¬ minus44.ExceededBy 0 true := by decide
example : minus44.ExceededBy 0 false := by decide

/-- RFC 9113 section 6.9.1: a window may not pass 2^31-1. -/
example : (⟨2 ^ 31 - 1, 0⟩ : Credit).grant 1 (2 ^ 31 - 1) = none := by decide
example : (⟨2 ^ 31 - 2, 0⟩ : Credit).grant 1 (2 ^ 31 - 1) = some ⟨2 ^ 31 - 1, 0⟩ := by decide

/-- RFC 9113 section 6.9.2: a SETTINGS change that takes a window past
2^31-1 is refused. -/
example : (⟨65535, 0⟩ : Credit).shift 65535 (2 ^ 31) (2 ^ 31 - 1) = none := by decide

/-- A larger SETTINGS window makes credit positive but does not release a
sender waiting for WINDOW_UPDATE (RFC 9113 section 6.9.2). -/
example : (minus44.shift (16 * 1024) (64 * 1024) (2 ^ 31 - 1)).map
    (awaitsPositive true false) = some true := by decide
example : (minus44.shift (16 * 1024) (64 * 1024) (2 ^ 31 - 1)).map
    Credit.available = some (4 * 1024) := by decide
example : ¬ (⟨64 * 1024, 60 * 1024⟩ : Credit).MaySend .blocked true 1 false := by decide
example : ¬ (⟨64 * 1024, 60 * 1024⟩ : Credit).MaySend .allowed true 0 true := by decide
example : ¬ (⟨64 * 1024, 60 * 1024⟩ : Credit).MaySend .blocked true 0 true := by decide
example : ((⟨64 * 1024, 60 * 1024⟩ : Credit).grant 1 (2 ^ 31 - 1)).map
    (awaitsPositive true true) = some false := by decide
example : ((⟨64 * 1024, 60 * 1024⟩ : Credit).grant 1 (2 ^ 31 - 1)).map
    (fun v => decide (v.MaySend .allowed (awaitsPositive true true v) 0 true)) = some true := by decide

/-- RFC 9000 section 4.1: a MAX_DATA that does not increase the limit is
ignored; one that does, counts. -/
example : (⟨1000, 0⟩ : Credit).raise 500 = ⟨1000, 0⟩ := by decide
example : (⟨1000, 0⟩ : Credit).raise 1500 = ⟨1500, 0⟩ := by decide

/-- RFC 9000 section 19.10: a stream counts its largest offset, so data sent
again counts nothing; RFC 9000 section 4.1: data past the limit is
FLOW_CONTROL_ERROR. -/
example : ((⟨1000, 0⟩ : Credit).chargeTo 600).chargeTo 400 = ⟨1000, 600⟩ := by decide
example : ¬ ((⟨1000, 0⟩ : Credit).chargeTo 1000).Violated := by decide
example : ((⟨1000, 0⟩ : Credit).chargeTo 1001).Violated := by decide

/-- RFC 9000 sections 4.1 and 19.9: the connection counts the sum of the
largest offsets of all streams, not the largest of any one. Stream A reaches
600, stream B reaches 300, stream A's 0 to 400 arrives again: the connection
has counted 900. -/
example :
    (let (c1, a) := chargeStream ⟨1000, 0⟩ ⟨1000, 0⟩ 600
     let c2 := (chargeStream c1 ⟨1000, 0⟩ 300).1
     (chargeStream c2 a 400).1) = ⟨1000, 900⟩ := by decide

/-- The same streams with B's data reaching 500 pass the connection limit of
1000 though neither stream passes its own: FLOW_CONTROL_ERROR. -/
example : (chargeStream (chargeStream ⟨1000, 0⟩ ⟨1000, 0⟩ 600).1 ⟨1000, 0⟩ 500).1.Violated := by decide

/-- RFC 9000 section 4.5: a stream whose largest offset seen is 300 ends with
final size 700 (FIN or RESET_STREAM); the connection counts the 400 it had not
seen. -/
example : chargeStream ⟨1000, 300⟩ ⟨1000, 300⟩ 700 = (⟨1000, 700⟩, ⟨1000, 700⟩) := by decide

/-- RFC 9293 section 3.8.6: the right edge may shrink under the sender
(MUST-34); the usable window is then negative and the sender sends nothing
new (SHLD-15). -/
example : ((⟨5000, 4000⟩ : Credit).setLimit 3000).available = -1000 := by decide
example : ((⟨5000, 4000⟩ : Credit).setLimit 3000).usable = 0 := by decide

/-- RFC 9000 section 7.5: at least 4096 bytes of out-of-order CRYPTO data.
A buffer of `cryptoMinimum + 1` slots holds a byte at offset 4096 above a gap and
refuses a lone byte at offset 4097, which only the count reading requires (see
"Choices the RFCs leave open" in `ByteStream`). -/
theorem crypto_fits : ¬ (empty (cryptoMinimum + 1) 0 : ReceiveBuffer UInt8).Overflows ⟨4096, [1]⟩ := by
  rw [ReceiveBuffer.Overflows, rightEdge_empty, cryptoMinimum]; decide
theorem crypto_overflows : (empty (cryptoMinimum + 1) 0 : ReceiveBuffer UInt8).Overflows ⟨4097, [1]⟩ := by
  rw [ReceiveBuffer.Overflows, rightEdge_empty, cryptoMinimum]; decide

/-- The whole 4096-byte CRYPTO frame above a one-byte gap fits. -/
example : CryptoReading.Requires .span (empty (cryptoMinimum + 1) 0 : ReceiveBuffer UInt8)
    ⟨1, List.replicate 4096 0⟩ := by
  simp only [CryptoReading.Requires, OffsetData.stop, List.length_replicate, frontier_empty]
  decide

example : ¬ (empty (cryptoMinimum + 1) 0 : ReceiveBuffer UInt8).Overflows ⟨1, List.replicate 4096 0⟩ :=
  not_overflows_of_caught_up _ _ (cryptoMinimum + 1) (by rw [frontier_empty]; rfl)
    (by rw [capacity_empty]; exact Nat.le_refl _)
    (by unfold OffsetData.stop; rw [List.length_replicate]; decide)

/-- The span reading requires the byte at offset 4096 and not the one at
4097; the count reading requires both, since each is one byte held. -/
example : CryptoReading.Requires .span (empty (cryptoMinimum + 1) 0 : ReceiveBuffer UInt8) ⟨4096, [1]⟩ := by
  show 4096 + 1 ≤ (empty (cryptoMinimum + 1) 0 : ReceiveBuffer UInt8).frontier + 1 + cryptoMinimum
  rw [frontier_empty]; decide
example : ¬ CryptoReading.Requires .span (empty (cryptoMinimum + 1) 0 : ReceiveBuffer UInt8) ⟨4097, [1]⟩ := by
  show ¬ 4097 + 1 ≤ (empty (cryptoMinimum + 1) 0 : ReceiveBuffer UInt8).frontier + 1 + cryptoMinimum
  rw [frontier_empty]; decide

/-- Under the count reading a lone byte just past the right edge of a small
buffer is required, and the buffer cannot hold it: `not_meetsCrypto_count`. -/
example : CryptoReading.Requires .count (empty 8 0 : ReceiveBuffer UInt8) ⟨8, [1]⟩ := by decide
example : (empty 8 0 : ReceiveBuffer UInt8).Overflows ⟨8, [1]⟩ := by decide

/-- A buffer of `cryptoMinimum + 1` slots meets the span reading; one slot fewer
does not. -/
example : MeetsCrypto UInt8 .span (cryptoMinimum + 1) := meetsCrypto_span _ (Nat.le_refl _)
example : ¬ MeetsCrypto UInt8 .span cryptoMinimum := fun h =>
  absurd (le_of_meetsCrypto_span _ h) (by decide)

/-- The refusal of an insert, if any. -/
def refusal {β : Type} : Except Refusal β → Option Refusal
  | .error r => some r
  | .ok _ => none

example : refusal ((empty (cryptoMinimum + 1) 0 : ReceiveBuffer UInt8).insert ⟨.keepFirst, .refuse⟩ ⟨4097, [1]⟩) =
    some .overflow := by
  unfold ReceiveBuffer.insert
  rw [ite_eq_left ⟨rfl, crypto_overflows⟩]
  rfl

/-! ## Runs of the buffer -/

/-- Keep the first copy; keep what fits. -/
def lenient : Choice := ⟨.keepFirst, .trim⟩

/-- Refuse changed data and segments that do not fit. -/
def strict : Choice := ⟨.refuse, .refuse⟩

/-- Eight slots, reader at offset 0. -/
def start : ReceiveBuffer UInt8 := empty 8 0

/-- Bytes 3 and 4 arrive first, above a gap: held, not readable
(RFC 9293 section 3.10.7.4, SHLD-31). -/
def afterHigh : ReceiveBuffer UInt8 := start.store ⟨3, [13, 14]⟩

example : afterHigh.frontier = 0 := by decide
example : afterHigh.get 3 = some 13 := by decide
example : afterHigh.readable = [] := by decide

/-- Bytes 0 to 2 fill the gap: everything up to 5 is readable, in order. -/
def afterFill : ReceiveBuffer UInt8 := afterHigh.store ⟨0, [10, 11, 12]⟩

/-- The count reading measures after filling the gap: the incoming three
bytes and the two bytes they release are all in order. A duplicate does not
increase the count, and a remaining gap still keeps its higher bytes counted. -/
example : afterHigh.outOfOrderWith ⟨0, [10, 11, 12]⟩ = 0 := by decide
example : afterHigh.outOfOrderWith ⟨3, [13, 14]⟩ = 2 := by decide
example : afterHigh.outOfOrderWith ⟨0, [10]⟩ = 2 := by decide
example : (empty 0 0 : ReceiveBuffer UInt8).outOfOrderWith ⟨0, [10, 11, 12]⟩ = 0 := by decide

/-- Filling the first byte releases all 4096 buffered out-of-order bytes.
The count reading excludes the entire resulting contiguous run. -/
private theorem count_filled (n : Nat) :
    (⟨0, none :: List.replicate n (some 1)⟩ : ReceiveBuffer UInt8).outOfOrderWith
    ⟨0, [0]⟩ = 0 := by
  apply outOfOrderWith_of_covered
  intro p _ hi
  have hp : p < n + 1 := by simpa [rightEdge, capacity, OffsetData.stop] using hi
  cases p with
  | zero => rfl
  | succ p =>
    have lt : p < n := by omega
    simp [ReceiveBuffer.get, lt]

example : (⟨0, none :: List.replicate 4096 (some 1)⟩ : ReceiveBuffer UInt8).outOfOrderWith
    ⟨0, [0]⟩ = 0 := count_filled 4096

/-- In-order incoming bytes are not out-of-order storage, even beyond the
minimum and beyond the slots of the old buffer. -/
private theorem count_in_order (n : Nat) : (empty 0 0 : ReceiveBuffer UInt8).outOfOrderWith
    ⟨0, List.replicate n 0⟩ = 0 := by
  apply outOfOrderWith_of_covered
  intro p _ hi
  have hp : p < n := by simpa [rightEdge_empty, OffsetData.stop] using hi
  simp [get_empty, OffsetData.get, hp]

example : (empty 0 0 : ReceiveBuffer UInt8).outOfOrderWith
    ⟨0, List.replicate 4097 0⟩ = 0 := count_in_order 4097

example : afterFill.frontier = 5 := by decide
example : afterFill.readable = [10, 11, 12, 13, 14] := by decide
example : afterFill.window = 3 := by decide

/-- The reader takes four: bytes 0 to 3, base moves to 4, the right edge
moves to 12, and the frontier stays at 5. -/
example : (afterFill.take 4).1 = [10, 11, 12, 13] := by decide
example : (afterFill.take 4).2.base = 4 := by decide
example : (afterFill.take 4).2.rightEdge = 12 := by decide
example : (afterFill.take 4).2.frontier = 5 := by decide

/-- RFC 9293 section 3.10.7.4: a segment that straddles old and new data has
only its new part processed. With bytes 0 to 3 taken, a segment carrying 2 to
6 adds 5 and 6; 4 is already held. -/
example : (((afterFill.take 4).2.store ⟨2, [12, 13, 14, 15, 16]⟩).take 8).1 = [14, 15, 16] := by
  decide

/-- RFC 9000 section 2.2: a duplicate with the same bytes is harmless under
either choice. -/
example : (afterFill.insert strict ⟨1, [11, 12]⟩).toOption = some afterFill := by decide

/-- RFC 9293 section 3.10.7.4: trimming to the window keeps what fits. -/
example : (start.insert lenient ⟨6, [16, 17, 18, 19]⟩).toOption.map (·.slots) =
    some [none, none, none, none, none, none, some 16, some 17] := by decide

/-- `OffsetData.trim` is the same trim done by the caller, here to the window
`[0, 8)`. -/
example : (OffsetData.trim (⟨6, [16, 17, 18, 19]⟩ : OffsetData UInt8) 0 8) = ⟨6, [16, 17]⟩ := by decide
example : (OffsetData.trim (⟨0, [10, 11, 12, 13]⟩ : OffsetData UInt8) 2 8) = ⟨2, [12, 13]⟩ := by decide

/-! ## Inputs the spec must refuse -/

/-- RFC 9000 section 2.2: different data at an offset already held is a
PROTOCOL_VIOLATION under `refuse`; the buffer is unchanged. Under
`keepFirst` the first copy stays. -/
example : refusal (afterFill.insert strict ⟨2, [99]⟩) = some .conflict := by decide
example : (afterFill.insert lenient ⟨2, [99]⟩).toOption.map (·.get 2) = some (some 12) := by decide

/-- RFC 9000 section 7.5: a CRYPTO frame that does not fit is refused whole
under `refuse`. -/
example : refusal (start.insert strict ⟨6, [16, 17, 18]⟩) = some .overflow := by decide

/-- The overflow check comes before the conflict check. -/
example : refusal (afterFill.insert strict ⟨2, [99, 0, 0, 0, 0, 0, 0]⟩) = some .overflow := by decide

/-- Taking more than is readable takes only what is readable: nothing
above a gap. -/
example : (afterHigh.take 8).1 = [] := by decide

#print axioms crypto_fits
#print axioms crypto_overflows
#print axioms count_filled
#print axioms count_in_order

end ByteStream.Examples
