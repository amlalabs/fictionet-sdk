import TcpLayer.Lemmas.Handshake.Arrive.Base.SynSlotRoute
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynWake
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakeStash
import TcpLayer.Lemmas.Handshake.Cookie.TakeCookieAck
import TcpSegmentRfc.Constants

/-! # Arrivals the device MTU does not change

`CeRoute mem s now b`: whatever `take_with_ce` answers for the unicast
transport datagram `b`, `take_with_mtu` answers at the host's device MTU. The
glue that turns a `take_with_ce` run into the layer's arrival takes it as a
premise. `ceRoute_of_row`: a segment to a found row that reads no MTU
(neither LISTEN, TIME-WAIT nor CLOSED, quiet at the call's clock, no closing
timer) is one, whatever its flags.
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
answers, at the device MTU**, whatever its flags: a SYN takes the general path,
which reads no MTU there (`SynQuiet`); a segment without SYN goes through
`take_with_ce`, or, as an ACK without RST on a host that sent a cookie
SYN,ACK, marked CE through the general path at the device MTU
(`run_row_quiet`) and unmarked through `take` with the device MTU in the
stash (`take_stash_of_rowQuiet`). -/
theorem ceRoute_of_slot {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {now : U64} {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (ackZero : s.cookie_ack_mtu = 0#u32)
    (target : TargetsRow mem s b i row hasFin)
    (one : ∀ net sp dp, TcpLayerFlow.OneConnection mem s.rows net sp dp)
    (notListen : row.incarnation.state ≠ .Listen) (notTw : row.incarnation.state ≠ .TimeWait)
    (notClosed : row.incarnation.state ≠ .Closed)
    (wake : ∀ eff s1, Tcp.step_clock mem s now = ok (eff, s1) →
      ¬ (row.incarnation.timers.wake.val ≤ eff.val ∧
        row.incarnation.timers.wake.val < seq.FAR.val))
    (far : ∀ eff s1, Tcp.step_clock mem s now = ok (eff, s1) →
      ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)) :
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
  have rowQuiet := rowQuiet_of_slot decode find selected notListen notTw notClosed wake far
  by_cases syn : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true
  · refine take_with_mtu_of_take_with_ce_syn laws s.device_mtu
      (TcpLayerTimeWaitRoute.flags_octet decode) (by simpa using syn)
      (fun eff s1 decoded' sg clock decode' seg => ⟨?_, rowQuiet eff s1 decoded' sg clock decode' seg⟩)
      take
    have same : decoded' = decoded := by
      cases Result.ok_injective (decode'.symm.trans decode); rfl
    subst same
    obtain ⟨-, -, -, dataFits, -⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded' decode
    obtain ⟨sg', segRead, -, -, flagsEq, -⟩ :=
      TcpLayerTopCloseArriveUntaken.seg_of_spec decoded' bytes dataFits
    obtain rfl := Library.ok_inj (seg.symm.trans segRead)
    rw [flagsEq]; simpa using syn
  have noSyn : decoded.fields.flags &&& arrive.SYN = 0#u8 :=
    Classical.byContradiction fun ne => syn (bne_iff_ne.mpr ne)
  obtain ⟨long, -, -, -, -⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  have fixed : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    show (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val
    simp only [fictionet_proto_tcp.segment.FIXED_LEN_eq, Slice.len_val]
    simpa [Slice.length] using long
  have octet := TcpLayerTimeWaitRoute.flags_octet decode
  by_cases cookie : s.cookie_sent_at = none
  · rw [TcpEffect.Tcp.take_with_mtu_no_cookie mem s net bytes sy ce now s.device_mtu fixed octet
      noSyn cookie]
    exact take
  by_cases ack : (decoded.fields.flags &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK
  swap
  · rw [TcpEffect.Tcp.take_with_mtu_cookie_not_ack mem s net bytes sy ce now s.device_mtu fixed octet
      noSyn ack]
    exact take
  have sent : s.cookie_sent_at.isSome := Option.ne_none_iff_isSome.mp cookie
  by_cases zero : s.device_mtu = 0#u32
  · rw [zero, TcpEffect.Tcp.take_with_mtu_zero]; exact take
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at take
  cases ce with
  | true =>
    rw [TcpLayerCookieTakeAck.take_with_mtu_cookie_ack_ce s net bytes sy now _ zero fixed octet noSyn
      ack sent]
    exact TcpLayerTakeGeneral.of_run_with_mtu mem
      (run_row_quiet laws rowQuiet (TcpLayerTakeGeneral.to_run mem take))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at take
    obtain ⟨n, counted, -, -⟩ := selected
    obtain ⟨stashed, keep⟩ := take_stash_of_rowQuiet laws s.device_mtu ⟨n, counted⟩ (one net)
      rowQuiet take
    have keepZero : s'.cookie_ack_mtu = 0#u32 := keep.trans ackZero
    rw [TcpLayerCookieTakeAck.take_with_mtu_cookie_ack s net bytes sy now _ zero fixed octet noSyn
      ack sent, stashed, bind_ok]
    simp only [uncurry_apply_pair]
    rw [← keepZero]

/-- `ceRoute_of_slot` for a row quiet at the call's host-form clock with no
closing timer: no timer is due at the stepped clock (`wake_of_quiet`), and a
row with no closing timer has no TIME-WAIT deadline. -/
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
    (inactive : ClosingTimerInactive row) :
    CeRoute mem s now b := by
  obtain ⟨_, _, _, notBefore, _⟩ := rel.witness
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, selected, -⟩ := id target
  have twFar := (notBefore.time_wait_only i row selected inactive).2
  exact ceRoute_of_slot laws rel.clock_inv.cookie_ack_mtu_zero target
    (TcpLayerFlow.oneConnection_of_topRel rel) notListen notTw notClosed
    (wake_of_quiet rel quiet) (fun _ _ _ ⟨_, far⟩ => Bool.false_ne_true (twFar ▸ far))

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
