import HpackProtoSpec
import HpackReference
import Http2.Facts.Wire
import Http2.Witnesses.Fixtures

section

namespace Http2
open Violation
/-- §6.3: a PRIORITY frame of four octets on stream 3 has exactly one violation,
the stream error FRAME_SIZE_ERROR. -/
example : frameViolations minMaxFrameSize ⟨4, 2, 0, false, 3⟩ [0, 0, 0, 0] =
    [⟨.priorityLength, .stream 3, .frameSizeError, true⟩] := by decide +kernel

/-- §4.1, §6.5: an empty SETTINGS frame is a complete frame, so the only
report allowed on its octets is that frame, with nothing left. -/
example (r : ReadResult) (h : ReadAllowed minMaxFrameSize (encode (.settings false [])) r) :
    r = .frame ⟨0, 4, 0, false, 0⟩ [] (.ok (.settings false [])) [] := by
  have hs : splitFrame (encode (.settings false [])) = some (⟨0, 4, 0, false, 0⟩, [], []) := by
    decide +kernel
  have hd : decodeFrame ⟨0, 4, 0, false, 0⟩ [] = some (.settings false []) := by decide +kernel
  have hv : frameViolations minMaxFrameSize ⟨0, 4, 0, false, 0⟩ [] = [] := by decide +kernel
  cases r with
  | more => simp [ReadAllowed, hs] at h
  | frame h' p d rest =>
    obtain ⟨hsplit, hdec⟩ := h
    rw [hs] at hsplit
    simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
    obtain ⟨rfl, rfl, rfl⟩ := hsplit
    cases d with
    | ok f =>
      obtain ⟨-, hf⟩ := hdec
      rw [hd] at hf
      cases hf
      rfl
    | error v =>
      obtain ⟨hmem, -⟩ := hdec
      rw [hv] at hmem
      cases hmem
  | early h' v =>
    obtain ⟨⟨rest, hp⟩, hmem, -⟩ := h
    have hh : parseHeader (encode (.settings false [])) = some (⟨0, 4, 0, false, 0⟩, []) := by
      decide +kernel
    have he : headerViolations minMaxFrameSize ⟨0, 4, 0, false, 0⟩ = [] := by decide +kernel
    rw [hh] at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    rw [he] at hmem
    cases hmem

/-- §4.2, §6.3: the 9-octet header of a PRIORITY frame on stream 3 declaring
four octets may be rejected with the stream FRAME_SIZE_ERROR before any of its
payload arrives. -/
example : ReadAllowed minMaxFrameSize (encodeHeader ⟨4, 2, 0, false, 3⟩)
    (.early ⟨4, 2, 0, false, 3⟩ ⟨.priorityLength, .stream 3, .frameSizeError, true⟩) :=
  ⟨⟨[], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- §4.2: the header of a HEADERS frame on stream 1 declaring 2^14 + 1 octets,
over the default SETTINGS_MAX_FRAME_SIZE, may be rejected with the connection
FRAME_SIZE_ERROR before any of its payload arrives. -/
example : ReadAllowed minMaxFrameSize (encodeHeader ⟨2 ^ 14 + 1, 1, 0, false, 1⟩)
    (.early ⟨2 ^ 14 + 1, 1, 0, false, 1⟩
      ⟨.exceedsMaxFrameSize, .connection, .frameSizeError, true⟩) :=
  ⟨⟨[], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

end Http2

end

section

namespace Http2
open Violation
/-- A PING carrying 1..8 decodes to its meaning. -/
example :
    decodeFrame { length := 8, type := 6, flags := 0, reserved := false, streamId := 0 }
      [1, 2, 3, 4, 5, 6, 7, 8] = some (.ping false [1, 2, 3, 4, 5, 6, 7, 8]) := by decide

/-- A padded DATA frame whose Pad Length equals the payload length is
rejected. -/
example :
    structurallyValid { length := 3, type := 0, flags := 8, reserved := false, streamId := 1 }
      [3, 0, 0] = false := by decide

/-- The encoding of an empty SETTINGS ACK. -/
example : encode (.settings true []) = [0, 0, 0, 4, 1, 0, 0, 0, 0] := by decide

/-- §6.5: truncation is identifiable both in the SETTINGS header and body;
a complete empty SETTINGS frame is not truncated. -/
example :
    incompleteSettings [0, 0, 6, 4] = true ∧
    incompleteSettings [0, 0, 6, 4, 0, 0, 0, 0, 0, 0] = true ∧
    incompleteSettings (encode (.settings false [])) = false := by decide

namespace Examples
/-- RFC 9113 section 3.4: the literal client preface octets. -/
example : clientMagic = [0x50, 0x52, 0x49, 0x20, 0x2a, 0x20, 0x48, 0x54, 0x54,
    0x50, 0x2f, 0x32, 0x2e, 0x30, 0x0d, 0x0a, 0x0d, 0x0a, 0x53, 0x4d,
    0x0d, 0x0a, 0x0d, 0x0a] := by decide

end Examples
end Http2

end

section

set_option autoImplicit false
namespace Http2.Properties
open Http2
/-- The witness does real work: a PING with data 1..8 is written, and read
back as that PING with nothing left over. -/
example : splitFrame (encode (.ping false [1, 2, 3, 4, 5, 6, 7, 8])) =
      some (⟨8, 6, 0, false, 0⟩, [1, 2, 3, 4, 5, 6, 7, 8], []) ∧
    readFrame minMaxFrameSize ⟨8, 6, 0, false, 0⟩ [1, 2, 3, 4, 5, 6, 7, 8] =
      .ok (.ping false [1, 2, 3, 4, 5, 6, 7, 8]) := ⟨by decide +kernel, rfl⟩

end Http2.Properties

end
