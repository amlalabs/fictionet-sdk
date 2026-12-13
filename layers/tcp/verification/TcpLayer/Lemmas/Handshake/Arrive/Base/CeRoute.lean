import TcpLayer.Lemmas.Handshake.Arrive.Base.SynSlotRoute
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynWake
import TcpLayer.Lemmas.Assembly.Phase3Close

/-! # Arrivals the device MTU does not change

`CeRoute mem s now b`: whatever `take_with_ce` answers for the unicast
transport datagram `b`, `take_with_mtu` answers at the host's device MTU. The
glue that turns a `take_with_ce` run into the layer's arrival takes it as a
premise. `ceRoute_of_row`: a segment to a found row that reads no MTU
(neither LISTEN, TIME-WAIT nor CLOSED, quiet at the call's clock, no closing
timer) is one when it carries SYN or its flags are not ACK without RST.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false

namespace TcpLayerArriveSynMtu

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- Whatever `take_with_ce` answers for the transport datagram `b`,
`take_with_mtu` answers at the host's device MTU. -/
def CeRoute (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) (b : Bl) :
    Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
    b = .Upward (.Transport proto dg) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    Tcp.take_with_ce mem s net bytes sy ce now = ok (r, s') →
    Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu = ok (r, s')

/-- **A segment to a found row that reads no MTU arrives as `take_with_ce`
answers, at the device MTU**, when it carries SYN (the general path then
reads no MTU, `SynQuiet`) or its flags are not ACK without RST (no cookie
confirmation, `take_with_mtu_cookie_not_ack`). -/
theorem ceRoute_of_row {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b i row hasFin)
    (notListen : row.incarnation.state ≠ .Listen) (notTw : row.incarnation.state ≠ .TimeWait)
    (notClosed : row.incarnation.state ≠ .Closed)
    (quiet : ¬ (row.timers.wake.val ≤
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (inactive : ClosingTimerInactive row)
    (flagsOk : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∨
        (decoded.fields.flags &&& (arrive.ACK ||| arrive.RST)) ≠ arrive.ACK) :
    CeRoute mem s now b := by
  intro proto dg src dst net bytes sy ce r s' input addresses network datagram take
  obtain ⟨p, packet, source, destination, net0, bytes0, decoded, sy0, input0, addresses0,
    network0, datagram0, decode, -, -, find, selected, -⟩ := target
  have sameDatagram : packet = dg := by
    have equal := input0.symm.trans input
    cases equal
    rfl
  subst packet
  rw [addresses] at addresses0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj addresses0)
  rw [network] at network0
  obtain rfl := Option.some.inj (Library.ok_inj network0)
  rw [datagram] at datagram0
  obtain rfl := Library.ok_inj datagram0
  obtain ⟨_, _, _, notBefore, _⟩ := rel.witness
  by_cases syn : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true
  · exact take_with_mtu_of_take_with_ce_syn laws s.device_mtu
      (TcpLayerTimeWaitRoute.flags_octet decode) (by simpa using syn)
      (synQuiet_of_slot decode syn find selected notListen notTw notClosed (wake_of_quiet rel quiet)
        (notBefore.time_wait_only i row selected inactive).2)
      take
  · have notAck := (flagsOk input addresses network datagram decode).resolve_left syn
    have noSyn : decoded.fields.flags &&& arrive.SYN = 0#u8 :=
      Classical.byContradiction fun ne => syn (bne_iff_ne.mpr ne)
    obtain ⟨long, -, -, -, -⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
    rw [TcpEffect.Tcp.take_with_mtu_cookie_not_ack mem s net bytes sy ce now s.device_mtu
      (by
        show (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val
        simp only [fictionet_proto_tcp.segment.FIXED_LEN, Slice.len_val]
        simpa [Slice.length] using long)
      (TcpLayerTimeWaitRoute.flags_octet decode) noSyn notAck]
    exact take

/-- The layer's arrival of a unicast transport datagram with `CeRoute`
answers what `take_with_ce` answers. -/
theorem takes_arrive_of_ceRoute {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {r : Arrived}
    (route : CeRoute mem s now (.Upward (.Transport proto dg)))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : TcpEffect.dgCe dg = ce)
    (ht : Tcp.take_with_ce mem s net bytes sy ce now = ok (r, s'))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false) :
    (TcpLayerTopInv.tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') :=
  TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem s s' now proto dg haddr hnet hbytes
    hsy hce (route proto dg src dst net bytes sy ce r s' rfl haddr hnet hbytes ht) unicast

end TcpLayerArriveSynMtu
