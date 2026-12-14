import TcpLayer.Step.Handshake.Arrive.Cookie.ListenKeyless
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Seat

/-!
# A non-SYN segment to a LISTEN row, at any cookie key

The split (`arrive_transport_listen_non_syn_of_seat`) with the seated step
proved (`TcpLayerCookieCompose.cookieSeatStep`): a confirming <ACK> is seated
and taken (RFC 4987 §3.6), any other non-SYN segment is handled as before.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieListenSplit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- **A non-SYN segment to a LISTEN row meets the step's obligation at any
cookie key.** -/
theorem arrive_transport_listen_non_syn_keyed
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    (F : ListenFront mem laws config key cookieKey deviceMtu s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  arrive_transport_listen_non_syn_of_seat (v6ev := v6ev) TcpLayerCookieCompose.cookieSeatStep F

#print axioms arrive_transport_listen_non_syn_keyed

end TcpLayerCookieListenSplit
