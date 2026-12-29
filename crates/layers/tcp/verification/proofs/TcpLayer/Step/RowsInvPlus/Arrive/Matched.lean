import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Discarded
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEventWith
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.LastRecordsAcceptSyn
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Listen.UndecodedRoute
import TcpLayer.Lemmas.Flow.OneConnection

/-! # Carried matched arrivals

The arrivals that `TcpLayerTopAssemblyDischarges.ArriveMatchedLeaves` names,
over the carried relation `TcpTopInvPlus`, each with exactly the type of its field there:

* `arrive_transport_discarded_unicast_plus` (`discardedUnicast`): a unicast segment that does
  not decode. `Tcp.take` drops it and either keeps the row table or has copied the payload
  into one established row's free receive space (`take_decode_error_shape`).

Each `_records` form is the arrival's obligation at a named witness (`ArriveOblRecords`);
each `_plus` form is the obligation over the carried relation (`ArriveOblPlus`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeDiscardedHelpers
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver
open TcpLayerTopRowsInvPlusArrive TcpLayerTopJoin

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveMatched

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## A unicast segment that does not decode -/

/-- A unicast segment that does not decode, at a named witness: the host records the discard,
and `Tcp.take` either keeps the row table or has copied the payload into one row's free
receive space, which keeps that row's records. -/
theorem arrive_transport_discarded_unicast_records {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hostTime : ∀ event ∈ toHostLog l, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr))
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
      some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)))
    (finish : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes sy now = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l) :
    TakenOver mem config key cookieKey deviceMtu
      (fun next after crossed =>
        (TcpTopRel mem laws config key cookieKey deviceMtu next after crossed ∧
          RecordsStep mem laws config key cookieKey deviceMtu s cs next after) ∧
        RetiresWaits mem s next (after.drop l.length)) s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, clock, effVal, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let he : HostEv Msg := .discarded t (tcpToAddr src) (tcpToAddr dst) input (decodeErrorOf decErr)
  have swapped := received_swap (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) wire
  obtain ⟨rel1, atNow, onTime, reads1, rows1, notBefore1, due1⟩ := step_host_non_conn_event_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done) now eff he rel effVal hostTime
    (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun _ _ _ => ⟨localAddress, netSwap (netOf net), pairNet _ _, by rwa [inputBytes]⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer]) reads rows notBefore due
  obtain ⟨s_out, took, same | ⟨at_, row, r_buf, back, slot, early0, bufLen, bufStart, bufLive,
      bufBytes, rowMut, out⟩⟩ :=
    TcpLayerTopHandshakeArriveDiscarded.take_decode_error_shape now eff net bytes sy decErr rows
      decode clock
  · obtain ⟨rel', rows', notBefore', due'⟩ :=
      tcpTopRel_of_rowsEquiv_with same rel1 rows1 notBefore1 due1
    have count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_out.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := same.2.2.2.2.2.2.2.2.2.2.2.2.1
    have rowsEq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_out.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := same.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨s_out, [.host he], finish .Dropped s_out took,
      ⟨⟨rel', recordsStep_of_rowsSame count rowsEq reads1 rows' notBefore' due'⟩,
        RetiresWaits.of_stable (.of_reads (fun _ _ => rfl) count (fun i => .inl (rowsEq i)))⟩,
      atNow, onTime⟩
  · subst out
    let row2 : conn.Conn Bf Rn := { row with recv_buffer := r_buf }
    obtain ⟨count2, rows2⟩ := laws.rows.2.1 s.rows at_ row back rowMut row2
    have other : ∀ j, j ≠ at_ →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row2)) j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
      intro j hne
      rw [rows2 j]
      simp [hne]
    have atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row2)) at_ =
        ok (some row2) := by
      rw [rows2 at_]
      simp
    obtain ⟨rel', rows', notBefore', due'⟩ := tcpTopRel_replace_recv_buf_free_with
      (s_a := { s1 with rows := back (some row2) }) (s_b := s1)
      at_ row r_buf early0 bufLen bufStart bufLive bufBytes
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl count2 other atRow slot rel1 reads1 rows1
      notBefore1 due1
    have stable :
        RowsRel mem (fun _ old next => next.incarnation.wait_v6 = old.incarnation.wait_v6)
          s { s1 with rows := back (some row2) } := by
      refine RowsRel.of_reads (fun _ _ => rfl) count2 fun i => ?_
      by_cases selected : i = at_
      · subst i
        obtain ⟨_, _, _, read⟩ := slot
        exact .inr ⟨row, row2, read, atRow, rfl⟩
      · exact .inl (other i selected)
    exact ⟨{ s1 with rows := back (some row2) }, [.host he], finish .Dropped _ took,
      ⟨⟨rel', ⟨cs, reads1, rows', notBefore', due',
        fun hold => recordsInv_replace_recv_buf hold count2 other slot atRow bufLive
          (fun k lt => by
            unfold ringByteAt
            dsimp only
            rw [bufStart, bufLen, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              bufBytes k lt])⟩⟩, (ClearsWaits.of_stable stable).toRetiresWaits⟩,
      atNow, onTime⟩

/-- **A unicast segment that does not decode, carried.** The type of
`ArriveMatchedLeaves.discardedUnicast`. At every device MTU `take_with_mtu` answers what
`take_with_ce` answers (`take_with_mtu_of_take_with_ce_undecoded`). With the CE mark,
`Tcp.take_with_ce` only steps the clock (`arrive_transport_discarded_same_plus`); without it, see
`arrive_transport_discarded_unicast_records`. -/
theorem arrive_transport_discarded_unicast_plus {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hostTime : ∀ event ∈ toHostLog l, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr))
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
      some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)))
    (finish : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    TakenWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  -- The segment does not decode, so every route of `take_with_mtu` answers what
  -- `take_with_ce` answers (`take_with_mtu_of_take_with_ce_undecoded`).
  have finishCe : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_ce mem s net bytes sy ce now = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s') :=
    fun r s' took => finish r s'
      (TcpLayerArriveSynMtu.take_with_mtu_of_take_with_ce_undecoded laws s.device_mtu
        H.toRel.clock_inv.cookie_ack_mtu_zero
        (by obtain ⟨_, _, rows, _, _⟩ := H.toRel.witness; obtain ⟨n, counted, -⟩ := rows.count_ok
            exact ⟨n, counted⟩)
        (TcpLayerFlow.oneConnection_of_topRel H.toRel net) decode took)
  cases ce with
  | true =>
    obtain ⟨eff, clock, effVal, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
    have took : Tcp.take_with_ce mem s net bytes sy true now = ok (.Dropped, { s with clock := eff }) := by
      rw [TcpLayerTakeWithCe.take_with_ce_eq]
      simp only [↓reduceIte]
      exact TcpLayerTakeGeneral.of_run mem (.dropped clock decode)
    have arrived := finishCe .Dropped { s with clock := eff } took
    obtain ⟨final, events, run, kept, atTime, onTime⟩ :=
      arrive_transport_discarded_same_plus now eff proto dg src dst net bytes input decErr H
        effVal hostTime arrived inputBytes localAddress pairNet below wire
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (run.symm.trans arrived))
    exact ⟨_, events, arrived,
      ⟨kept, RetiresWaits.of_stable (.of_rows (fun _ _ => rfl) rfl)⟩, atTime, onTime⟩
  | false =>
    obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
    refine (arrive_transport_discarded_unicast_records now proto dg src dst net bytes sy input decErr
      H.toRel hostTime decode inputBytes localAddress pairNet below wire
      (fun r s' took => finishCe r s' (by rw [TcpLayerTakeWithCe.take_with_ce_eq]; simpa using took))
      reads rows notBefore due).mono ?_
    exact fun _ _ _ kept => ⟨TcpTopInvPlus.of_step kept.1.1 kept.1.2 records, kept.2⟩

end

#print axioms arrive_transport_discarded_unicast_records
#print axioms arrive_transport_discarded_unicast_plus

end TcpLayerTopRowsInvPlusArriveMatched
