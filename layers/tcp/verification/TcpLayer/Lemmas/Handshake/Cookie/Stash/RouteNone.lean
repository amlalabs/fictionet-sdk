import TcpLayer.Lemmas.Handshake.Cookie.Stash.Route

/-! # A segment the first lookup finds no row for: the arrival at the device MTU

`take_with_mtu_route` with the lookup's `none`: no row is found, so none is
ESTABLISHED and none has an ACK timer to read. The arrival at the device MTU
is the general path at that MTU on a host whose rows read as the clocked
host's.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type}

/-- **The arrival at the device MTU of a segment no row takes is the general
path at that MTU** on a host `s0` whose rows read as the clocked host's. -/
theorem take_with_mtu_route_none {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val }) :
    ∃ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes syns ce eff deviceMtu = ok (r, final) →
        Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, final) :=
  take_with_mtu_route now net bytes syns ce decoded seg hRel hdec
    (fun _ _ found _ => by rw [hfind] at found; cases Library.ok_inj found)
    (TcpLayerTopHandshakeArriveDispatch.dueAck_of_none hfind) hrec_raw hseg_hdr

end TcpLayerCookieStash
