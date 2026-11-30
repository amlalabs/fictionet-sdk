import Http2.Facts.Run
import Http2.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Http2.Properties.RunWitness
open Http2
/-- The run does real work: it accepts the server's SETTINGS, a PING, and the
acknowledgement of its own SETTINGS, and sends its SETTINGS, a SETTINGS ACK
and the PING reply. -/
example : (run.event 1).accepted = some fSettings ∧ (run.event 3).accepted = some fPing ∧
    (run.event 5).accepted = some fAck ∧ (run.event 4).sentFrames = [fPong] ∧
    (run.event 2).sentFrames = [fAck] := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Http2.Properties.RunWitness

end
