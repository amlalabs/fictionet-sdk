import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinDue

variable {cookieKey : Option TcpCookieKey}

/-! # Phase 3 (close): a peer `<FIN>` arrival on an open data row with a timer due

RFC 9293 3.10.7.4, eighth step: a segment carrying `<FIN>` for a row in
ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 or CLOSE-WAIT. This module covers the
arrival whose row has its wake timer due at the arrival clock (the `peerFinDue`
input of `TcpLayerTopAssemblyDischarges.closeInputs_live`).

`Tcp.take_general` ticks the selected row first (`Tcp.tick_row_for_take`),
then handles the segment on the ticked row. The tick and its records come from
`TcpLayerTopTimersTickRtoOk.arrival_due_tick_records` (with the Phase 4
`TickRecordInputs` and `TickDeferredReceipt`). Then:

* the tick closed the row: the second lookup and the closed-port or listener
  arms, `TcpLayerTopCloseArriveOpenDueClose.arrive_open_tick_closed`;
* the tick kept the row in its state: the peer-`<FIN>` arrival on the ticked
  row (`PeerFinKeptArm`).
-/

variable {M Bf Rn Rw Ow : Type}

/-- A segment carrying `<FIN>` for an open data row bypasses header prediction
(`take_with_ce` enters `take_general` after releasing the row borrow), as a
`CLOSING` or `LAST-ACK` row does (`closing_public_take_general`). -/
theorem peerFin_public_take_general
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (target : TargetsRow mem s b i row true)
    (openRow : IsOpenDataState row.state)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key cookieKey start l h ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ ce_of net dg = ok ce) ∧
      TargetsRow mem start b i row true ∧
      ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
        (tcpTakes mem).arrive s now b = ok (.Done, after) := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  have readCe : ce_of net dg = ok ce :=
    TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit addresses network
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ true = true) :=
    .inr ⟨openRow, rfl⟩
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now decode find slot fin closing
      (fun h _ => by rcases h with h | h <;> simp [h, IsOpenDataState] at openRow)
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have started : TcpTopRel mem laws config key cookieKey start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv (s0 := start) (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl, rfl, rfl, rfl⟩ rel
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, inside, readRow⟩ := slot
    exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
  refine ⟨net, bytes, sy, ce, rows, started,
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

#print axioms peerFin_public_take_general
end TcpLayerTopCloseArrivePeerFinDue
