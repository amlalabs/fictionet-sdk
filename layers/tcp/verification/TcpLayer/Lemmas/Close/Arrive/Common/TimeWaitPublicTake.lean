import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveDue

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A TIME-WAIT row bypasses prediction. The ordinary take may borrow the row
before entering the general path, so the proof follows the returned storage. -/
theorem time_wait_public_take_general
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b i row hasFin) (state : row.state = .TimeWait)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key cookieKey deviceMtu start l h ∧
      SameRows mem start.rows s.rows ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ TcpEffect.dgCe dg = ce) ∧
      TargetsRow mem start b i row hasFin ∧
      ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
        (tcpTakes mem).arrive s now b = ok (.Done, after) := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  have readCe : TcpEffect.dgCe dg = ce :=
    TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit addresses network
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    .inl (by rw [state]; trivial)
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now decode find slot fin closing
      (fun h _ => by rcases h with h | h <;> rw [state] at h <;> cases h)
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have started : TcpTopRel mem laws config key cookieKey deviceMtu start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv (s0 := start) (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl, rfl, rfl, rfl, rfl⟩ rel
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, inside, readRow⟩ := slot
    exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
  refine ⟨net, bytes, sy, ce, rows, started, same,
    ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
      keep, found, startSlot, readCe⟩,
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
      decode, syns, keep, found, startSlot, fin⟩, ?_⟩
  intro r after run
  have rerun : Tcp.take_general mem { s with clock := effNow s now, rows := rows } net bytes sy ce
      (effNow s now) = Tcp.take_general mem start net bytes sy ce now := by
    exact (TcpLayerTakeGeneral.take_general_step mem start net bytes sy ce now).symm
  rw [input]
  exact takes_arrive_of_take_with_ce mem s after now proto dg addresses network datagram syns readCe
    (raw.trans (rerun.trans run)) (unicast _ _ _ _ _ input addresses network)
    -- NOT PROVED at a nonzero device MTU: `Takes::arrive` reads `take_with_mtu` there. A SYN
    -- to a TIME-WAIT row goes through `take_general_with_mtu` (the listener handoff at the
    -- device MSS), and an ACK without RST on a host that sent a cookie SYN,ACK goes through
    -- `take_cookie_ack` (`take` with `cookie_ack_mtu` set): when the tick closes the TIME-WAIT
    -- row and the second lookup finds a listener, the cookie is seated at the device MSS, not
    -- the MSS `take_general` at 0 gives. The statement must be restated over the route taken.
    (route := sorry)

end TcpLayerTopCloseArriveDue
