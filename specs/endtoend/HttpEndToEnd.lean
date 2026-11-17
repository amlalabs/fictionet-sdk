import HttpControlProof
import HttpRelease
import HttpHostile

namespace EndToEnd.Http
open HttpSpec.Interface (demoCfg demoFacts)

/-- Bind the actual finite driver schedule to the independently verified
GET, rejected request and repeated GET execution. -/
theorem http1_end_to_end (d : Driver S) (outside : Nat → Prop)
    (layers : DriverLayers d ipCfg Transport.iss (fun _ => demoCfg) (fun _ => demoFacts))
    (edge : CanCapture d) (clock : ClockContract d) (recorder : RecorderContract d)
    (wire : Wiring layers Control.decoder) (scheduled : RunsControl d Control.history) :
    HttpEndToEnd d.executes outside ipCfg Transport.iss (fun _ => demoCfg) (fun _ => demoFacts) Control.decoder :=
  http_end_to_end d outside layers edge clock recorder wire scheduled Control.controls

#print axioms http1_end_to_end
end EndToEnd.Http
