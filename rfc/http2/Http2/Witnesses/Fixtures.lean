import HpackReference
import Http2.Facts.Connection

section

namespace Http2
open Violation
/-! ## Sanity checks of the definitions on concrete frames -/

/-- HPACK limits for the examples: values up to 2^20 and integers of up to
eight octets, for every use. -/
def exampleLimits : Hpack.Limits := ⟨fun _ => 1 <<< 20, fun _ => 8⟩

namespace Examples
/-- A named valid trace begins with the server receiving the exact client magic. -/
def serverStart : Conn := Conn.init .server exampleLimits
def serverAfterMagic : Conn := { serverStart with magicReceived := true }
def validPreface : Event := .magic clientMagic []
def environment : Env := ⟨false, false, fun _ => false⟩

/-- A continuing client run sends its actual SETTINGS preface and remains
    quiescent while no peer frame arrives. -/
def startupRun : Conn.Run where
  role := .client
  limits := exampleLimits
  state := fun n => match n with
    | 0 => Conn.init .client exampleLimits
    | _ + 1 => (Conn.init .client exampleLimits).afterSend (.settings false [])
  event := fun n => match n with
    | 0 => .send (.settings false [])
    | _ + 1 => .peerSaw 1
  env := fun _ => environment
  start := rfl
  step := by
    intro n
    cases n with
    | zero => exact .send ⟨by decide, trivial⟩
    | succ n => exact .peerSaw 1 rfl

end Examples
end Http2

end
