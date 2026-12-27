import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCeRoute
import TcpLayer.Lemmas.Data.Take.PredictedRev
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.SynsOf
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # A unicast arrival on a row that is not ESTABLISHED, read back to `take_general`

`arrive_take_unicast_inv`: the layer's arrival of a decoded unicast segment
for a row that is not ESTABLISHED answers `Done`, and `take_general` from a
host that reads as the one the arrival started from answers the same
arrival, with a host that reads as the arrival's (`take_route_rev`): equal
up to the flow table, which `take` files and `take_general` does not, and
the row table's representation.

`rowsEquiv_trans'`, `rowsEquiv_symm'`: `TcpRowsEquiv` is an equivalence.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpRowsEquiv_refl)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeArriveBase

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem rowsEquiv_symm' {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem a b) : TcpRowsEquiv mem b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm,
    h11.symm, h12.symm, h13.symm, fun j => (h14 j).symm, h15.symm, h16.symm, h17.symm, h18.symm, h19.symm, h20.symm⟩

theorem rowsEquiv_trans' {mem : memory.Memory M Bf Rn Rw Ow} {a b c : Tcp M Bf Rn Rw Ow}
    (h : TcpRowsEquiv mem a b) (h' : TcpRowsEquiv mem b c) : TcpRowsEquiv mem a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20⟩ := h'
  exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6, h7.trans g7,
    h8.trans g8, h9.trans g9, h10.trans g10, h11.trans g11, h12.trans g12, h13.trans g13,
    fun j => (h14 j).trans (g14 j), h15.trans g15, h16.trans g16, h17.trans g17, h18.trans g18, h19.trans g19,
      h20.trans g20⟩

theorem rowsEquiv_of_obsEq' {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (h : TcpLayerTopDataGeneralDefs.TcpObsEq mem a b) : TcpRowsEquiv mem a b := by
  obtain ⟨h1, hc, hr⟩ := h
  have e : ∀ {β : Type} (f : Tcp M Bf Rn Rw Ow → β), f { a with rows := b.rows } = f b :=
    fun f => congrArg f h1
  exact ⟨e Tcp.owed, e Tcp.owed_start, e Tcp.owed_len, e Tcp.key, e Tcp.turn, e Tcp.prepared,
    e Tcp.built, e Tcp.reports_owed, e Tcp.advice_owed, e Tcp.deferred_mask, e Tcp.deferred_at,
    e Tcp.clock, hc, hr, e Tcp.generation, e Tcp.cookies, e Tcp.cookie_sent_at, e Tcp.cookie_ack_mtu, e Tcp.device_mtu,
      e Tcp.micros⟩

/-- Invert `(tcpTakes mem).arrive` on a decoded unicast transport segment
targeting a non-`Established` row to recover `a = .Done` and a
`Tcp.take_general` run answering a host that reads as the arrival's. -/
theorem arrive_take_unicast_inv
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
    (harr : (tcpTakes mem).arrive after eff (.Upward (.Transport proto dg)) = ok (a, final_after))
    (route : Tcp.take_with_mtu mem after net bytes sy ce eff after.device_mtu =
      Tcp.take_with_ce mem after net bytes sy ce eff := by take_route) :
    a = .Done ∧ ∃ res after0 sg, TcpRowsEquiv mem after0 after ∧
      Tcp.take_general mem after0 net bytes sy ce eff = ok (res, sg) ∧ TcpRowsEquiv mem sg final_after := by
  have htake_eq :
      (tcpTakes mem).arrive after eff (.Upward (.Transport proto dg)) =
        ((if ce then Tcp.take_with_ce mem after net bytes sy true eff
          else Tcp.take mem after net bytes sy eff) >>= fun p => ok (.Done, p.2)) := by
    rw [TcpLayerTopCloseArriveUntaken.arrive_unicast_mtu_eq mem after eff proto dg haddr hnet hbytes
      hsy hce hunicast, route]
    cases ce <;> simp only [↓reduceIte, Bool.false_eq_true, TcpLayerTakeWithCe.take_with_ce_eq]
  have htake : a = .Done ∧ ∃ res,
      (if ce then Tcp.take_with_ce mem after net bytes sy true eff
       else Tcp.take mem after net bytes sy eff) = ok (res, final_after) := by
    rw [htake_eq] at harr
    obtain ⟨⟨r, s'⟩, htk, hok⟩ := bind_ok_inv harr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hok)
    exact ⟨rfl, r, htk⟩
  obtain ⟨ha, res, htk⟩ := htake
  refine ⟨ha, ?_⟩
  have hstep_self : Tcp.step_clock mem after eff = ok (eff, after) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk
  have hst := TcpLayerStepClock.step_clock_eq (mem := mem) after eff
  rw [hstep_self] at hst
  obtain ⟨heff, hstepped⟩ := Prod.mk.inj (ok_inj hst)
  cases ce with
  | true =>
    simp only [↓reduceIte, TcpLayerTakeWithCe.take_with_ce_eq] at htk
    refine ⟨res, after, final_after, tcpRowsEquiv_refl mem after, htk, tcpRowsEquiv_refl mem final_after⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at htk
    obtain ⟨cs_w, -, hrows, hnb, -⟩ := hRel.witness
    have hne : ∀ j rj, Tcp.find_for mem after net decoded.fields.source_port
        decoded.fields.destination_port = ok (some j) → SlotSome mem after j rj → rj.state ≠ .Established := by
      intro j rj hfj hsj
      rw [hfind] at hfj
      obtain rfl := Option.some.inj (ok_inj hfj)
      obtain ⟨-, -, -, hr1⟩ := hsj
      obtain ⟨-, -, -, hr2⟩ := hslot
      rw [hr2] at hr1
      obtain rfl := Option.some.inj (ok_inj hr1)
      exact hnotEst
    obtain ⟨s0, sg, hobs, htg, hfl⟩ := TcpLayerTopDataTakePredicted.take_route_rev hrows hnb hRel.host_queue net
      bytes sy eff decoded hdec hne res final_after htk
    have hs1 : (if TcpLayerStepClock.clockAt eff > after.clock then
        { after with clock := TcpLayerStepClock.clockAt eff } else after) = after := hstepped.symm
    have hn1 : (if TcpLayerStepClock.clockAt eff > after.clock then
        TcpLayerStepClock.clockAt eff else after.clock) = eff := heff.symm
    rw [hs1] at hobs
    rw [hn1] at htg
    exact ⟨res, s0, sg, rowsEquiv_of_obsEq' hobs, htg,
      rowsEquiv_symm' (TcpLayerTopCloseArriveUntaken.rowsEquiv_of_obsEq_flows hfl)⟩

#print axioms arrive_take_unicast_inv

end TcpLayerTopHandshakeArriveBase
