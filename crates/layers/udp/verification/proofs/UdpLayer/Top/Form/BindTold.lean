import UdpLayer.Inv.Sim
import UdpLayer.Top.LayerFacts

/-! # The event of a bind, as `rfc/udp` names it

`bindTold`: a BIND of a request with its answer, in the settings of the layer. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls
open fictionet_interface_datagrams_with_ports (BindRequest)

set_option autoImplicit false

namespace UdpLayerTop

/-- The BIND of `req`, as `rfc/udp` reads it in the run `q`. -/
noncomputable abbrev bindEvent (c : Cfg) (q : Udp.Host.Run) (req : BindRequest) : Udp.Host.Event Msg :=
  .bind (hostAddressesOf c) ephemeralFacts (ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req))
    (bindOf req) (some q.sockets.places)

/-- That BIND with its answer. One that succeeds names the socket it binds. -/
noncomputable def bindTold (c : Cfg) (q : Udp.Host.Run) (req : BindRequest) (slot : Nat) : Udp.Host.BindOutcome → Udp.Host.Ev Msg
  | .bound port => .bound (hostAddressesOf c) ephemeralFacts
      (ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)) (bindOf req) (some q.sockets.places) port slot
  | .refused why => .step (bindEvent c q req) (.bind (.refused why))

end UdpLayerTop
