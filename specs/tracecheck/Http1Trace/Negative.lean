import Http1Trace.Traces.ExampleCom
import Http1Trace.Traces.Httpbin

/-! Corrupted copies of captured HTTP/1.1 exchanges: each is rejected where
the corruption is. -/

namespace Http1Trace.Negative
open Http1Spec Http1Trace.Traces.ExampleCom Http1Trace.Traces.Httpbin

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def responseFailed (i j : Nat) : Option Failure → Bool
  | some (.response a b _ _) => a == i && b == j
  | _ => false

def requestFailed (i : Nat) : Option Failure → Bool
  | some (.request a _ _) => a == i
  | _ => false

/-- The last octet of the chunked 404 is missing (RFC 9112 7.1, 8). -/
def truncated : Exchange := { exampleComKeep with server := exampleComKeep.server.dropLast }

theorem truncated_rejected : ¬ Conforms truncated := by decide +kernel
theorem truncated_clause : responseFailed 1 0 (failure truncated) = true := by decide +kernel

/-- The status-line does not start with HTTP-version (RFC 9112 4). -/
def badStatusLine : Exchange := { exampleComKeep with server := exampleComKeep.server.set 0 0x58 }

theorem bad_status_line_rejected : ¬ Conforms badStatusLine := by decide +kernel
theorem bad_status_line_clause : responseFailed 0 0 (failure badStatusLine) = true := by
  decide +kernel

/-- Whitespace before the request-line (RFC 9112 2.2, 3). -/
def spaceBeforeRequest : Exchange := { exampleComKeep with client := 0x20 :: exampleComKeep.client }

theorem space_before_request_rejected : ¬ Conforms spaceBeforeRequest := by decide +kernel
theorem space_before_request_clause : requestFailed 0 (failure spaceBeforeRequest) = true := by
  decide +kernel

/-- The final response to the expectation is missing: only the 100 (Continue)
interim response arrived, and the server closed. -/
def onlyContinue : Exchange := { httpbinExpect with server := httpbinExpect.server.take 25 }

theorem only_continue_rejected : ¬ Conforms onlyContinue := by decide +kernel
theorem only_continue_clause : responseFailed 0 1 (failure onlyContinue) = true := by
  decide +kernel

end Http1Trace.Negative
