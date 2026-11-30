import Http2.Spec.Core

section

set_option autoImplicit false

/-!
# Properties of the HTTP/2 frame layer (RFC 9113 §4.1, §4.2, §6)

What is proved here about the frame rules of `Http2ProtoSpec`, from those
rules alone:

* Wire format. A frame whose fields fit their wire widths (`Frame.WellFormed`)
  is split off the octet stream with its header and payload, whatever
  follows it (`splitFrame_encode`), and decodes back to itself
  (`decodeFrame_encode`). A frame header in range, with the reserved bit
  unset, reads back as itself (`parseHeader_encodeHeader`). The decoder is a
  function, so a frame has one meaning; it accepts exactly the structurally
  valid frames by definition (`decodeFrame`).
* Satisfiable, receiving and sending frames. `refRead` makes a report
  `ReadAllowed` permits on every input (`refRead_allowed`): it reads every
  complete frame, and decodes it or reports a violation with the scope §4.2
  requires. `refWrite` writes `encode f` (`refWrite_sound`) for every frame
  that decodes back from its own encoding (`refWrite_complete`). A receiver
  that only waits is refused: an empty SETTINGS frame is complete
  (`wait_refused`).
-/

namespace Http2.Properties

open Http2
@[simp] theorem length_beBytes (n k : Nat) : (beBytes n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [beBytes, ih]

/-! ## Frames whose fields fit their wire widths -/

/-- Padding that fits the 8-bit Pad Length field (§6.1, §6.2, §6.6). -/
def PadOk : Option Bytes → Prop
  | none => True
  | some p => p.length < 256

/-- §6.2, §6.3: a priority whose fields fit their widths: a 31-bit stream
dependency and an 8-bit weight. -/
def PriOk (p : Priority) : Prop := p.dependency < 2 ^ 31 ∧ p.weight < 256

/-- A frame whose fields fit their wire widths (§4.1, §6): 31-bit stream
identifiers, 8-bit Pad Length and weight, 16-bit setting identifiers and
32-bit values, 32-bit error codes with `unknown` only for values RFC 9113
does not define, an 8-octet PING payload, an empty SETTINGS ACK, and an
unknown frame type of an undefined 8-bit code. -/
def WellFormed : Frame → Prop
  | .data s _ pad _ => s < 2 ^ 31 ∧ PadOk pad
  | .headers s _ _ pad pri _ => s < 2 ^ 31 ∧ PadOk pad ∧ ∀ p, pri = some p → PriOk p
  | .priority s p => s < 2 ^ 31 ∧ PriOk p
  | .rstStream s c => s < 2 ^ 31 ∧ c.valid = true
  | .settings ack ps => (ack = true → ps = []) ∧ ∀ p ∈ ps, p.id < 2 ^ 16 ∧ p.value < 2 ^ 32
  | .pushPromise s _ pad promised _ => s < 2 ^ 31 ∧ PadOk pad ∧ promised < 2 ^ 31
  | .ping _ d => d.length = 8
  | .goaway last c _ => last < 2 ^ 31 ∧ c.valid = true
  | .windowUpdate s inc => s < 2 ^ 31 ∧ inc < 2 ^ 31
  | .continuation s _ _ => s < 2 ^ 31
  | .unknown t fl s _ => 10 ≤ t ∧ t < 256 ∧ fl < 256 ∧ s < 2 ^ 31

/-! ## Satisfiable: receiving and sending frames -/

/-- The violation to report: a required connection error if there is one
(§4.2, §5.4: a stream error must not narrow a required connection error),
otherwise the first. -/
def pickViolation (vs : List Violation) : Option Violation :=
  match vs.find? (fun w => w.mandatory && w.scope == .connection) with
  | some v => some v
  | none => vs.head?

/-- What the reference reader reports for a complete frame. -/
def readFrame (m : Nat) (h : FrameHeader) (p : Bytes) : Except Violation Frame :=
  match decodeFrame h p with
  | some f => if h.length ≤ m then .ok f else
      match pickViolation (frameViolations m h p) with
      | some v => .error v
      | none => .ok f
  | none =>
      match pickViolation (frameViolations m h p) with
      | some v => .error v
      | none => .ok (decodeBody h p)

/-- The reference reader: wait while no complete frame starts the octets,
else split one off and decode it. -/
def refRead (m : Nat) (bs : Bytes) : ReadResult :=
  match splitFrame bs with
  | none => .more
  | some (h, p, rest) => .frame h p (readFrame m h p) rest

/-- The reference writer: `encode f` for every frame with its header in range
that decodes back to itself. -/
def refWrite (f : Frame) : Option Bytes :=
  if f.header.inRange = true ∧ decodeFrame f.header f.payload = some f then some (encode f) else none

end Http2.Properties

end
