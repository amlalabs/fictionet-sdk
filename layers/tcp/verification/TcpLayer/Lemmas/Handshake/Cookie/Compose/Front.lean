import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Calls.TakeSegSpec

/-!
# What the seated step reads of the datagram and the listener

The seated cookie step starts from `SeatFront` (the host the lookup and the
tick left, the LISTEN row, the datagram) and `SeatedRun` (the confirm hook's
run). Small facts it reads there:

* `accept_now`: `accept_syn_with_mtu` sets the row's clock, so it does not
  read the clock it is given (the moved lookup's listener was not ticked);
* `segIn_meta`: the segment the layer below handed carries no IP options, no
  return route, and its unspecified-source flag is the source address's;
* `seat_ends`: the confirmation's ends (`ends_of`) are the pair the lookup
  named, over the swapped network;
* `seat_tag`: the host's codec is the relation's key, so the host form's tag
  is the codec's;
* `ack_segment`: the octets decode to a segment the native `Seg` reads
  (`SegRel`), with the decoded header.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRxBridge TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieCompose

/-- `accept_syn_with_mtu` sets the row's clock to `now` before reading it. -/
theorem accept_now {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (x : U64) (mss : Option U16) (ws : Option U8)
    (sp : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (mtu : U32) :
    user.Conn.accept_syn_with_mtu bR bM eR eM { c with now := x } mss ws sp seg ends now mtu =
      user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sp seg ends now mtu := by
  unfold user.Conn.accept_syn_with_mtu
  rfl

/-- What the layer below handed with the segment: no IP options, no return
route, the unspecified-source flag of the source address. -/
theorem segIn_meta {h : List LayerEv} {proto : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address} {segIn : SegmentIn}
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn)) :
    segIn.ip.ipOptions = [] ∧ segIn.facts.returnRoute = none ∧
      segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA) := by
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ received) => received.ip.ipOptions = [] ∧
        received.facts.returnRoute = none ∧ received.facts.sourceUnspecified = unspecifiedSource source
    | _ => True
  have fields : metadata (.host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn)) := by
    rw [← below]
    exact ⟨rfl, rfl, rfl⟩
  exact fields

/-- The confirmation's ends are the pair the lookup named, over the swapped
network. -/
theorem seat_ends {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {ends : conn.Ends}
    (hnet : network_of srcA dstA = ok (some net)) (he : ends_of net sp dp = ok ends) :
    endsToPair ends = ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩ ∧
      TcpSegmentRfc.netOf ends.network = netSwap (netOf net) ∧
      ends.local_port = dp ∧ ends.remote_port = sp := by
  rw [TcpEffect.ends_of_eq] at he
  cases srcA with
  | V4 a =>
    cases dstA with
    | V6 _ => simp [TcpEffect.network_of_eq] at hnet
    | V4 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
      subst hnet
      obtain rfl := Result.ok_injective he
      refine ⟨?_, ?_, rfl, rfl⟩ <;> rfl
  | V6 a =>
    cases dstA with
    | V4 _ => simp [TcpEffect.network_of_eq] at hnet
    | V6 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
      subst hnet
      obtain rfl := Result.ok_injective he
      refine ⟨?_, ?_, rfl, rfl⟩ <;> rfl

/-- The host's codec is the relation's key: the host form's tag is the
codec's. -/
theorem seat_tag {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {codec : cookie.CookieCodec}
    (sync : some codec = tcpCodecs cookieKey) :
    tcpCookieTags cookieKey = some (TcpLayerCookieTag.tcpCookieTag codec.key) := by
  cases cookieKey with
  | none => cases sync
  | some k =>
    obtain rfl := Option.some.inj sync
    rfl

/-- The <ACK>'s octets decode to a segment the native `Seg` reads, with the
decoded header. -/
theorem ack_segment {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg) :
    ∃ x : Segment, Received (netOf net) (tcpOcts bytes.val) (.accept x) ∧
      x.header =
        { srcPort := UInt16.ofNat decoded.fields.source_port.val
          dstPort := UInt16.ofNat decoded.fields.destination_port.val
          seq := UInt32.ofNat decoded.fields.sequence.val
          ack := UInt32.ofNat decoded.fields.acknowledgment.val
          dataOffset := decoded.fields.data_offset.val
          reserved := decoded.fields.reserved.val
          flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
          window := UInt16.ofNat decoded.fields.window.val
          checksum := UInt16.ofNat decoded.fields.checksum.val
          urgent := UInt16.ofNat decoded.fields.urgent.val } ∧
      SegRel sg x ∧ sg.at.val + sg.text.val ≤ bytes.length ∧
      (∀ i, i < sg.text.val → x.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val) := by
  obtain ⟨x, received, header, rep⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) dec
  have received' : Received (netOf net) (tcpOcts bytes.val) (.accept x) := by
    cases net <;> exact received
  obtain ⟨rel, fit, data, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take dec seg received rep
  exact ⟨x, received', header, rel, fit, data⟩

end TcpLayerCookieCompose
