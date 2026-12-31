import TcpLayer.Lemmas.Handshake.Cookie.Path2.Front
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Seat
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch

/-!
# A seated confirmation after the lookup and the tick, as the step's obligation

On a LISTEN row the lookup named after the tick (the first lookup, or the
second after the first row closed in its tick), the confirm hook seats the
connection the cookie stood for (RFC 4987 §3.6) and the same call takes the
segment. From the relation at the host the tick left with the tick's events,
the arrival meets the step's obligation (`ArriveObl`), at any key.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- **A seated confirmation after the lookup and the tick meets the step's
obligation**, from what the step reads of the datagram. -/
theorem arriveObl_of_seated_after_tick {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s start clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now startNow clock : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {traffic : U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {at_ : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (slot : SlotSome mem after at_ row) (listens : row.state = .Listen)
    (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem after row net decoded.fields.source_port
      decoded.fields.destination_port)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      clock.val clock.val)
    (publicRun : ∀ r final,
      TcpEffect.takeGeneral mem start net bytes sy traffic startNow deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (seated : SeatedRun mem after at_ net decoded sg sy clock deviceMtu)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem start clock (.Upward (.Transport proto dg)) := by assumption) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := prior.witness
  obtain ⟨r, final, suffix, run, related, atSuffix, onSuffix, -⟩ :=
    seatOut_of_datagram (v6ev := v6ev) (traffic := traffic) TcpLayerCookieCompose.cookieSeatStep addresses network data syns
      decode segment admitted unicast advance lookup slot listens takes clockAfter prior reads rows
      notBefore due seated
  exact TcpLayerTopCloseArriveTwListener.finish_after_listener now clock _ clockBefore priorAt
    priorOnTime (publicRun r final run) related atSuffix onSuffix

end TcpLayerCookieListenSplit
