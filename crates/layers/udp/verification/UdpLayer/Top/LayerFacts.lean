import RfcFormUdp
import UdpLayer.Top.Settings

/-! # The facts `rfc/udp` reads of the layer

`LayerFactsOf` says each fact of `Udp.Host.Facts` as the configuration gives it, the port draw
(`ephemeralDrawOf`) included. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

/-- The RFC 6056 Algorithm 1 ephemeral-port configuration used by `Udp::bind`. -/
def ephemeralFacts : Udp.Ephemeral.Facts :=
  { range := Udp.Ephemeral.Range.whole, algorithm := .simple }

/-- Environment draw corresponding to `ephemeral_draw key (k % 2^64)`. -/
noncomputable def ephemeralDrawOf (key : Std.Array U8 32#usize) (k : Nat) (_ : List Udp.Host.ReceivePort)
    (_ : Udp.Host.BindRequest) : Udp.Ephemeral.Draw := by
  classical
  let step : U64 := UScalar.ofNatCore (k % 2 ^ 64) (Nat.mod_lt k (by decide))
  exact if h : ∃ r, ephemeral_draw key step = ok r then
    { rand := (Classical.choose h).val }
  else { rand := 0 }

end UdpLayerSim

namespace UdpLayerTop

open UdpLayerSim

/-- The facts `facts` of the layer, read through its configuration `c`. -/
structure LayerFactsOf (c : Cfg) (facts : Udp.Host.Facts) : Prop where
  /-- The receive buffer is the configured capacity. -/
  settings : facts.settings = { receiveBuffer := some c.cap }
  /-- So is the send buffer. -/
  send_buffer : facts.sendBuffer = some c.cap
  /-- No IP options on a send. -/
  max_send_options : facts.maxSendOptions = some 0
  /-- As many ports as rows. -/
  max_ports : facts.maxPorts = some c.slotCount
  /-- The host's addresses are the configuration's. -/
  host_addresses : facts.hostAddresses = hostAddressesOf c
  /-- No zero-checksum tunnel port. -/
  send_tunnel_ports : facts.sendTunnelPorts = Udp.noTunnelPorts
  /-- No local fragmentation. -/
  local_fragmentation : facts.localFragmentation = false
  /-- The send facts are the configuration's. -/
  send_facts : facts.sendFacts = sendFactsOf c
  /-- So is the host's view. -/
  host : facts.host = hostViewOf c
  /-- The ephemeral-port facts are the layer's. -/
  ephemeral : facts.ephemeral = ephemeralFacts
  /-- So is the ephemeral-port draw, from the configured key. -/
  ephemeral_draw : facts.ephemeralDraw = ephemeralDrawOf c.ephemeralKey

end UdpLayerTop
