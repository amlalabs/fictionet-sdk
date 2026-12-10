import TcpLayer.Step.Handshake.Arrive.Cookie.ListenSplit
import TcpLayer.Step.Handshake.Arrive.Cookie.ListenQuiet

/-!
# The split without a key

Without a cookie key no confirmation is seated (`cookieSeatStep_none`), so
the split (`arrive_transport_listen_non_syn_split`) and the step for the
confirm hook that leaves the host (`listen_quiet_step`) give the obligation
`TcpLayerTopHandshakeArriveDispatch.arrive_transport_listen_non_syn` proves
today, from the split alone.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type}

/-- A non-SYN segment to a LISTEN row meets the step's obligation at any key,
given the seated step: the split, its other case `listen_quiet_step`. -/
theorem arrive_transport_listen_non_syn_of_seat (seat : CookieSeatStep cookieKey)
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    (F : ListenFront mem laws config key cookieKey s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) :=
  arrive_transport_listen_non_syn_split seat listen_quiet_step F

/-- A non-SYN segment to a LISTEN row meets the step's obligation without a
key: the split with no seated case. -/
theorem arrive_transport_listen_non_syn_keyless [NoCookieKey cookieKey]
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    (F : ListenFront mem laws config key cookieKey s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) :=
  arrive_transport_listen_non_syn_split cookieSeatStep_of_noKey listen_quiet_step F

end TcpLayerCookieListenSplit
