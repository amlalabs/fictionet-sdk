import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTakeUnicastInv
import TcpLayer.Lemmas.Handshake.Cookie.Stash.TakeAck
import TcpLayer.Lemmas.Close.Arrive.Common.RunMtuFree
import TcpLayer.Lemmas.Close.Arrive.Common.FlagsOctet
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpSegmentRfc.Constants

/-! # A unicast arrival on a row that is not ESTABLISHED, read back at the device MTU

`arrive_take_unicast_inv_mtu`: the layer's arrival of a decoded unicast
segment for a row that is not ESTABLISHED answers `Done`, and
`take_general_with_mtu` at the device MTU, from a host that reads as the one
the arrival started from, answers the same arrival with a host that reads as
the arrival's. `Takes::arrive` reads `take_with_mtu` at the host's device MTU
(`lib.rs`); every route of it is that general path:

* MTU 0: `take_with_ce` (`arrive_take_unicast_inv`), the general path at MTU 0.
* a SYN, or a segment shorter than the fixed header, at a nonzero MTU:
  `take_general_with_mtu` on the host itself.
* a segment without SYN on a host that sent no cookie SYN,ACK, or with flags
  other than ACK without RST: `take_with_ce`, whose general path reads no MTU
  (`run_mtu_free`).
* an ACK without SYN and RST once a cookie SYN,ACK was sent: marked CE,
  `take_general_with_mtu` on the host itself; unmarked, `take_cookie_ack`
  (`take_cookie_ack_general`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpRowsEquiv_refl)

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveBase

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Invert `(tcpTakes mem).arrive` on a decoded unicast transport segment
targeting a row that is not ESTABLISHED: `a = .Done` and the general path at
the device MTU from a host that reads as `after` answers it. -/
theorem arrive_take_unicast_inv_mtu
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {after final_after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h : List LayerEv}
    {eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn} {a : fictionet_core.layer.Arrival
      (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu after l' h)
    (hclk : after.clock = eff)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy) (hce : TcpEffect.dgCe dg = ce)
    (hfind : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem after slot current) (hnotEst : current.state ≠ .Established)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (harr : (tcpTakes mem).arrive after eff (.Upward (.Transport proto dg)) = ok (a, final_after)) :
    a = .Done ∧ ∃ res after0 sg, TcpRowsEquiv mem after0 after ∧
      Tcp.take_general_with_mtu mem after0 net bytes sy ce eff deviceMtu = ok (res, sg) ∧
      TcpRowsEquiv mem sg final_after := by
  have devEq : after.device_mtu = deviceMtu := hRel.clock_inv.device_mtu_eq
  have ackZero : after.cookie_ack_mtu = 0#u32 := hRel.clock_inv.cookie_ack_mtu_zero
  -- The `take_with_ce` routes: the general path at MTU 0 on a host that reads as `after`.
  have viaCe := fun (route : Tcp.take_with_mtu mem after net bytes sy ce eff after.device_mtu =
      Tcp.take_with_ce mem after net bytes sy ce eff) =>
    arrive_take_unicast_inv hRel hclk haddr hnet hunicast hbytes hsy hce hfind hslot hnotEst hdec
      harr route
  have htake : a = .Done ∧ ∃ res,
      Tcp.take_with_mtu mem after net bytes sy ce eff after.device_mtu = ok (res, final_after) := by
    rw [TcpLayerTopCloseArriveUntaken.arrive_unicast_mtu_eq mem after eff proto dg haddr hnet hbytes
      hsy hce hunicast] at harr
    obtain ⟨⟨r, s'⟩, htk, hok⟩ := bind_ok_inv harr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hok)
    exact ⟨rfl, r, htk⟩
  obtain ⟨hdone, res, htk⟩ := htake
  refine ⟨hdone, ?_⟩
  by_cases zero : deviceMtu = 0#u32
  · subst zero
    obtain ⟨-, res', after0, sg, e0, run, e1⟩ :=
      viaCe (by rw [devEq]; exact TcpEffect.Tcp.take_with_mtu_zero mem after net bytes sy ce eff)
    exact ⟨res', after0, sg, e0, run, e1⟩
  rw [devEq] at htk
  have octet := TcpLayerTimeWaitRoute.flags_octet hdec
  by_cases synClear : decoded.fields.flags &&& arrive.SYN = 0#u8
  swap
  · rw [TcpEffect.Tcp.take_with_mtu_general mem after net bytes sy ce eff deviceMtu zero
      (Or.inr ⟨_, octet, synClear⟩)] at htk
    exact ⟨res, after, final_after, tcpRowsEquiv_refl mem after, htk,
      tcpRowsEquiv_refl mem final_after⟩
  obtain ⟨h20, _, _, headerSize, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨seg, segRead, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes headerSize
  have segFlags : seg.flags = decoded.fields.flags :=
    (TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segRead).2.2.1
  have segOf : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg' = seg := by
    intro decoded' sg' decode' seg'
    rw [hdec] at decode'
    injection (Result.ok_injective decode') with same
    subst same
    rw [segRead] at seg'
    exact (Result.ok_injective seg').symm
  have noSyn : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg'.flags &&& arrive.SYN = 0#u8 := by
    intro decoded' sg' decode' seg'
    rw [segOf decoded' sg' decode' seg', segFlags]; exact synClear
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    have fixed : (fictionet_proto_tcp.segment.FIXED_LEN).val = 20 := by
      simp [fictionet_proto_tcp.segment.FIXED_LEN_eq]
    show (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val
    rw [fixed, Slice.len_val]; exact h20
  -- A `take_with_ce` route for a segment that confirms no cookie: its MTU 0 run is the run at
  -- the device MTU.
  have freeCe (route : Tcp.take_with_mtu mem after net bytes sy ce eff after.device_mtu =
        Tcp.take_with_ce mem after net bytes sy ce eff)
      (free : TcpLayerTimeWaitRoute.ConfirmsNone after seg) :
      ∃ res after0 sg, TcpRowsEquiv mem after0 after ∧
        Tcp.take_general_with_mtu mem after0 net bytes sy ce eff deviceMtu = ok (res, sg) ∧
        TcpRowsEquiv mem sg final_after := by
    obtain ⟨-, res', after0, sg, e0, run, e1⟩ := viaCe route
    have sentEq : after0.cookie_sent_at = after.cookie_sent_at := e0.cookieSentAt
    refine ⟨res', after0, sg, e0, TcpLayerTakeGeneral.of_run_with_mtu mem
      (TcpLayerTimeWaitRoute.run_mtu_free mem noSyn ?_ (TcpLayerTakeGeneral.to_run mem run)), e1⟩
    intro decoded' sg' decode' seg'
    rw [segOf decoded' sg' decode' seg']
    unfold TcpLayerTimeWaitRoute.ConfirmsNone; rw [sentEq]; exact free
  by_cases cookie : after.cookie_sent_at = none
  · exact freeCe (TcpEffect.Tcp.take_with_mtu_no_cookie mem after net bytes sy ce eff _ long octet
      synClear cookie) (.inl cookie)
  have sent : after.cookie_sent_at.isSome := Option.ne_none_iff_isSome.mp cookie
  by_cases ack : (decoded.fields.flags &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK
  swap
  · exact freeCe (TcpEffect.Tcp.take_with_mtu_cookie_not_ack mem after net bytes sy ce eff _ long
      octet synClear ack) (.inr fun bits => ack (by
        rw [← segFlags]; exact TcpLayerTimeWaitRoute.ack_only_of_confirmBits bits))
  cases ce with
  | true =>
    rw [TcpLayerCookieTakeAck.take_with_mtu_cookie_ack_ce after net bytes sy eff deviceMtu zero
      long octet synClear ack sent] at htk
    exact ⟨res, after, final_after, tcpRowsEquiv_refl mem after, htk,
      tcpRowsEquiv_refl mem final_after⟩
  | false =>
    obtain ⟨cs, -, hrows, hnb, -⟩ := hRel.witness
    have hne : ∀ j rj, Tcp.find_for mem after net decoded.fields.source_port
        decoded.fields.destination_port = ok (some j) → SlotSome mem after j rj →
        rj.state ≠ .Established := by
      intro j rj hfj hsj
      rw [hfind] at hfj
      obtain rfl := Option.some.inj (ok_inj hfj)
      obtain ⟨-, -, -, hr1⟩ := hsj
      obtain ⟨-, -, -, hr2⟩ := hslot
      rw [hr2] at hr1
      obtain rfl := Option.some.inj (ok_inj hr1)
      exact hnotEst
    obtain ⟨s0, t0, obs0, run, obs1⟩ := TcpLayerCookieStash.take_cookie_ack_general hrows hnb
      hRel.host_queue ackZero zero long octet synClear ack sent decoded hdec
      (fun sg' seg' => noSyn decoded sg' hdec seg') hne htk
    have stepSelf : Tcp.step_clock mem after eff = ok (eff, after) :=
      TcpLayerStepClock.step_clock_at_clock mem hclk
    obtain ⟨effEq, steppedEq⟩ := Prod.mk.inj (ok_inj
      ((TcpLayerStepClock.step_clock_eq (mem := mem) after eff).symm.trans stepSelf))
    rw [steppedEq] at obs0
    rw [effEq] at run
    exact ⟨res, s0, t0, rowsEquiv_of_obsEq' obs0, run,
      rowsEquiv_symm' (TcpLayerTopCloseArriveUntaken.rowsEquiv_of_obsEq_flows obs1)⟩

#print axioms arrive_take_unicast_inv_mtu

end TcpLayerTopHandshakeArriveBase
