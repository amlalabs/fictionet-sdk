import TcpLayer.Lemmas.Handshake.Cookie.Seated.Accepted
import TcpLayer.Lemmas.Cookie.Advertised

/-!
# The seated row's receive MSS fits MMS_R

`seated_receiveMss_le`: the receive MSS of the row a cookie seats is the
device MSS (`accept_syn_with_mtu` at the device MTU), and with the 20-octet
TCP header it fits what the device carries.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises

set_option autoImplicit false

namespace TcpLayerCookieValid

/-- The seated row's receive MSS fits MMS_R: it is the device MSS, at most
what the device carries (`accept_syn_with_mtu` at the device MTU). -/
theorem seated_receiveMss_le {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg}
    {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool}
    {seatedRow : conn.Conn Bf Rn} {sent : U64}
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val + 20 ≤
      tcpDeviceMms .v4 deviceMtu.val := by
  obtain ⟨start, -, -, heq⟩ := run.closed
  rw [heq]
  show accepted.agreed.receive_mss.val + 20 ≤ tcpDeviceMms .v4 deviceMtu.val
  rw [run.acceptedFacts.receiveMss]
  exact TcpLayerCookieAdvertised.deviceMss_add_twenty_le _ _ run.range

#print axioms seated_receiveMss_le

end TcpLayerCookieValid
