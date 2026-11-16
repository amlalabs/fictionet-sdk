import ByteStream.ReceiveBuffer
import ByteStream.Credit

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

/-- RFC 9113 section 6.9.2, the same example: the client "retains a negative
flow-control window until WINDOW_UPDATE frames restore the window to being
positive". Nothing fits until then. -/
example : ¬ (⟨16 * 1024, 60 * 1024⟩ : Credit).Allows 1 := by decide
example : (⟨16 * 1024, 60 * 1024⟩ : Credit).MaySend 0 true := by decide
example : ¬ (⟨16 * 1024, 60 * 1024⟩ : Credit).MaySend 0 false := by decide
example : (((⟨16 * 1024, 60 * 1024⟩ : Credit).grant (44 * 1024 + 1) (2 ^ 31 - 1)).map
    (fun v => decide (v.Allows 1))) = some true := by decide

/-- RFC 9113 section 6.9.1: a window may not pass 2^31-1. -/
example : (⟨2 ^ 31 - 1, 0⟩ : Credit).grant 1 (2 ^ 31 - 1) = none := by decide
example : (⟨2 ^ 31 - 2, 0⟩ : Credit).grant 1 (2 ^ 31 - 1) = some ⟨2 ^ 31 - 1, 0⟩ := by decide

/-- RFC 9113 section 6.9.2: a SETTINGS change that takes a window past
2^31-1 is refused. -/
example : (⟨65535, 0⟩ : Credit).shift 65535 (2 ^ 31) (2 ^ 31 - 1) = none := by decide

/-- RFC 9000 section 4.1: a MAX_DATA that does not increase the limit is
ignored; one that does, counts. -/
example : (⟨1000, 0⟩ : Credit).raise 500 = ⟨1000, 0⟩ := by decide
example : (⟨1000, 0⟩ : Credit).raise 1500 = ⟨1500, 0⟩ := by decide

/-- RFC 9000 sections 4.1 and 19.9: the highest offset counts, so data sent
again counts nothing; data past the limit is FLOW_CONTROL_ERROR. -/
example : ((⟨1000, 0⟩ : Credit).chargeTo 600).chargeTo 400 = ⟨1000, 600⟩ := by decide
example : ¬ ((⟨1000, 0⟩ : Credit).chargeTo 1000).Violated := by decide
example : ((⟨1000, 0⟩ : Credit).chargeTo 1001).Violated := by decide

/-- RFC 9293 section 3.8.6: the right edge may shrink under the sender
(MUST-34); the usable window is then negative and the sender sends nothing
new (SHLD-15). -/
example : ((⟨5000, 4000⟩ : Credit).setLimit 3000).available = -1000 := by decide
example : ((⟨5000, 4000⟩ : Credit).setLimit 3000).usable = 0 := by decide

/-- RFC 9000 section 7.5: at least 4096 bytes of out-of-order CRYPTO data.
A buffer of 4096 slots holds a byte at offset 4095 above a gap, and not one
at offset 4096. -/
theorem crypto_fits : ¬ (empty 4096 0 : ReceiveBuffer UInt8).Overflows ⟨4095, [1]⟩ := by
  rw [ReceiveBuffer.Overflows, rightEdge_empty]; decide
theorem crypto_overflows : (empty 4096 0 : ReceiveBuffer UInt8).Overflows ⟨4096, [1]⟩ := by
  rw [ReceiveBuffer.Overflows, rightEdge_empty]; decide

/-- The refusal of an insert, if any. -/
def refusal {β : Type} : Except Refusal β → Option Refusal
  | .error r => some r
  | .ok _ => none

example : refusal ((empty 4096 0 : ReceiveBuffer UInt8).insert ⟨.keepFirst, .refuse⟩ ⟨4096, [1]⟩) =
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

end ByteStream.Examples
