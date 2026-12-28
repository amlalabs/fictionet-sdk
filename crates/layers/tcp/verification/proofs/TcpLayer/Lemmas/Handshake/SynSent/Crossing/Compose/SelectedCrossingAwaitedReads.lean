import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Arm.SynRecvCrossingProcRowOkOfArm
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.CrossingShiftNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingHrow
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingSyncNative
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Owed
import TcpLayer.Lemmas.Row.Reads.Awaited.AwaitedOpenOfCrossing
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentCrossingArrive (SynSentCrossingGuard crossingRx crossingAgreed
  CrossingRowOk)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingCompose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- What the crossing branch leaves of the agreement and of the receive side,
against the SYN-SENT row (RFC 9293 section 3.7.1: our MSS for the network
and Eff.snd.MSS; RFC 7323 sections 2.2 and 3.2: scaling on exactly when the
SYN carries Window Scale, Timestamps on when both sides offer them; RFC 3168
section 6.1.1: ECN on only for an ECN-setup SYN on a row that wants ECN). -/
theorem crossing_more_native {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    after.incarnation.agreed.receive_mss = row.incarnation.agreed.receive_mss ∧
    (after.incarnation.agreed.scaling = .On ↔ ws.isSome = true) ∧
    after.incarnation.agreed.send_mss.val =
      min (min (TcpLayerTier1.peerSendMss row.incarnation.ends.network mss)
        row.incarnation.agreed.receive_mss.val)
        row.incarnation.send_cold.path_mss.val -
      (if TcpLayerUser.connSynTimestampOffer row && seg.stamps.isSome then 12 else 0) ∧
    after.incarnation.agreed.stamps =
      (if (TcpLayerUser.connSynTimestampOffer row && seg.stamps.isSome) then .On else .Off) ∧
    after.incarnation.recv.unacknowledged = row.incarnation.recv.unacknowledged ∧
    after.incarnation.recv_cold.urgent_signaled = row.incarnation.recv_cold.urgent_signaled ∧
    after.incarnation.recv_cold.early_fin = row.incarnation.recv_cold.early_fin ∧
    (after.incarnation.agreed.ecn = .On → row.incarnation.agreed.ecn = .On ∨
      (((seg.flags &&& arrive.ECE) != 0#u8) = true ∧ ((seg.flags &&& arrive.CWR) != 0#u8) = true)) ∧
    after.incarnation.agreed.sack = TcpLayerTopHandshakeSynSentEstFacts.sackOf sack_perm := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive hshift harr)
  obtain ⟨_, _, _, harr'⟩ := harr'
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at harr'
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  obtain ⟨c2', ha, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrcv2, -, -, -, -, -, hrmss, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  obtain ⟨-, -, furg, -, ffin, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRowOk.agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ hagree
  obtain ⟨c1', hh, h1st, h1ends, -, -, -, -, -, h1rcv, h1agr, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hh
  obtain rfl := ok_inj hh
  have hoffer : TcpLayerUser.connSynTimestampOffer c1 = TcpLayerUser.connSynTimestampOffer row := by
    obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
    rw [hheard] at hd
    obtain rfl := ok_inj hd
    cases hid : row.incarnation.idle
    · rw [hoff hid]; rfl
    · obtain ⟨tm, heq, -⟩ := hon hid
      rw [heq]; rfl
  have hcold : c1.incarnation.recv_cold.urgent_signaled = row.incarnation.recv_cold.urgent_signaled ∧
      c1.incarnation.recv_cold.early_fin = row.incarnation.recv_cold.early_fin ∧
      c1.incarnation.send_cold = row.incarnation.send_cold := by
    obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
    rw [hheard] at hd
    obtain rfl := ok_inj hd
    cases hid : row.incarnation.idle
    · rw [hoff hid]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨tm, heq, -⟩ := hon hid
      rw [heq]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ours, smss, cg, mask', -, hsmss, -, hc2, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM _ mss ws seg.stamps sack_perm
      shift _ _ (by show c1.incarnation.state = _; rw [h1st]; exact hst) rfl hagree
  have hv := TcpLayerTier1.send_mss_for_val bR bM eR eM _ mss _ smss hsmss
  have hagr : ∀ (p : Prop) [Decidable p] (a : conn.Agreed),
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).receive_mss = a.receive_mss ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).scaling = a.scaling ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).send_mss = a.send_mss ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).stamps = a.stamps ∧
      ((if p then ({ a with ecn := .On } : conn.Agreed) else a).ecn = .On →
        a.ecn = .On ∨ p) ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).sack = a.sack := by
    intro p _ a
    by_cases hp : p
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hp]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hp]
  obtain ⟨ar, asc, asm, ast, aecn, ask⟩ := hagr
    (TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true) c2.incarnation.agreed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (if _ then _ else _ : conn.Agreed).receive_mss = _
    rw [ar, hrmss]
    exact congrArg conn.Agreed.receive_mss h1agr
  · show (if _ then _ else _ : conn.Agreed).scaling = _ ↔ _
    rw [asc, hc2]
    cases ws <;> simp [TcpLayerTopHandshakeSynSentEstFacts.agreeWs]
  · show (if _ then _ else _ : conn.Agreed).send_mss.val = _
    rw [asm, hc2]
    show smss.val = _
    rw [hv]
    show min (min (TcpLayerTier1.peerSendMss c1.incarnation.ends.network mss)
        c1.incarnation.agreed.receive_mss.val) c1.incarnation.send_cold.path_mss.val -
      (if TcpLayerUser.connSynTimestampOffer
          { c1 with
            incarnation :=
              { c1.incarnation with
                last_ack_sent := nxt
                recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
                recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } } &&
          seg.stamps.isSome then 12 else 0) = _
    rw [h1ends, h1agr, hcold.2.2]
    have ho : TcpLayerUser.connSynTimestampOffer
          ({ c1 with
            incarnation :=
              { c1.incarnation with
                last_ack_sent := nxt
                recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
                recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } } : conn.Conn B E) =
        TcpLayerUser.connSynTimestampOffer c1 := rfl
    rw [ho, hoffer]
  · show (if _ then _ else _ : conn.Agreed).stamps = _
    rw [ast, hc2]
    show (TcpLayerTopHandshakeSynSentEstFacts.agreeTs _ _ seg.stamps).2.1 = _
    rw [TcpLayerTopHandshakeSynSentEstFacts.agreeTs_stamps]
    have ho : TcpLayerUser.connSynTimestampOffer
          ({ c1 with
            incarnation :=
              { c1.incarnation with
                last_ack_sent := nxt
                recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
                recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } } : conn.Conn B E) =
        TcpLayerUser.connSynTimestampOffer c1 := rfl
    rw [ho, hoffer]
  · have e1 := congrArg conn.Receiving.unacknowledged hrcv2
    have e2 := congrArg conn.Receiving.unacknowledged h1rcv
    exact e1.trans e2
  · show c2.incarnation.recv_cold.urgent_signaled = _
    rw [furg]
    exact hcold.1
  · show c2.incarnation.recv_cold.early_fin = _
    rw [ffin]
    exact hcold.2.1
  · intro hon
    rcases aecn hon with h | h
    · left
      rw [hc2] at h
      have e := congrArg conn.Agreed.ecn h1agr
      exact e.symm.trans h
    · right
      unfold TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup at h
      simp only [Bool.and_eq_true] at h
      exact ⟨h.1.2, h.2⟩
  · show (if _ then _ else _ : conn.Agreed).sack = _
    rw [ask, hc2]

#print axioms crossing_more_native

/-- The peer crossing SYN disables scaling only when its decoded Window Scale
option is absent. The native agreement sets the send shift to zero in that case. -/
theorem send_shift_off_after_active_crossing {B E : Type}
    (br : core.convert.AsRef B (Slice U8)) (bm : core.convert.AsMut B (Slice U8))
    (er : core.convert.AsRef E (Slice assemble.Run)) (em : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for br bm er em { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (state : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent br bm er em { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after)) :
    after.agreed.scaling = .Off → after.agreed.send_shift.val = 0 := by
  intro off
  have nativeScaling := (TcpLayerTopHandshakeSynSentCrossingCompose.crossing_more_native
    br bm er em row clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound
    state after run).2.1
  have absent : ws = none := by
    cases ws with
    | none => rfl
    | some sh =>
      have on := nativeScaling.mpr rfl
      change after.incarnation.agreed.scaling = .Off at off
      rw [off] at on
      cases on
  obtain ⟨heard, agreed, _, _, _, _, _, -, -, -, -, -, accepted, -, result⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec br bm er em
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window br bm er em
        noAck noRst syn room positive shiftBound run)
  obtain ⟨_, _, _, result⟩ := result
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at result
  rw [run] at result
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj result)
  have zero := ((TcpLayerTopHandshakeSynSentCrossingArrive.agree_crossing_parts
    br bm er em _ agreed mss ws seg.stamps sack shift accepted).2.1 absent).1
  change (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup agreed seg.flags then
    ({ agreed.incarnation.agreed with ecn := .On } : conn.Agreed)
    else agreed.incarnation.agreed).send_shift.val = 0
  split <;> exact congrArg UScalar.val zero

#print axioms send_shift_off_after_active_crossing

theorem selected_crossing_awaited_reads {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {v clock : U64}
    (matched : RowMatchesInc deviceMtu lwB lwE log nm row inc) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (fresh : TcpLayerTopRowReads.SynSentFresh row inc) (noProc : NoProc inc.proto)
    (oursInitial : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true)
    (oldClock : row.now.val ≤ clock.val)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (header : TcpSegmentRfc.hdrOf decoded.fields = x.seg.header)
    (hx : x = TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx { row with now := clock }
      x.t x.bytes x.arrival (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val))
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : row.agreed.receive_shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift =
        ok (.None, after)) :
    TcpLayerTopRowReads.AwaitedFresh after (crossingInc inc a x more) ∧
      TcpLayerTopRowReads.AwaitedOpen after (crossingInc inc a x more) ∧
      TcpLayerTopRowReads.AwaitedQuiet after (crossingInc inc a x more) := by
  obtain ⟨spec, -, hdr, -, -, -, -, -, -, -, stampShape, flags, -⟩ :=
    TcpLayerTopCloseArriveCommon.decode_received_ok_spec_facts decode segment
  have headerRead : x.seg.header = spec.header := header.symm.trans hdr
  have syn : x.seg.isSyn = true := by
    change x.seg.header.flags.syn = true
    rw [headerRead, flags]
    exact (TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.SYN))).trans synSet
  have ack : x.seg.header.flags.ack = false := by
    rw [headerRead, flags]
    exact (TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))).trans noAck
  have initial : x.seg.isInitialSyn = true := by
    simp [Segment.isInitialSyn, show x.seg.header.flags.syn = true from syn, ack]
  have processed : x.d.action = .process := by
    rw [congrArg Rx.d hx]
    rfl
  have stampRead : x.d.tsVal = sg.stamps.map (fun t => UInt32.ofNat t.1.val) := by
    rw [congrArg Rx.d hx, stampShape, Option.map_map]
    rfl
  obtain ⟨after', nativeRun, -, -, -, -, nowRead, -, -, -, -, -, -, -, -, -, -, -, -, -,
    irsRead, nextRead, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet
      room positive shiftBound
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive shiftBound run)
  rw [run] at nativeRun
  obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj nativeRun)).2
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  have cold := kept .sendColdTs (by decide)
  simp only [TcpLayerTopFrame.Part.Same] at cold
  obtain ⟨-, -, ackOffset, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native bR bM eR eM row clock
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
  obtain ⟨-, -, -, stamps, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingCompose.crossing_more_native bR bM eR eM row clock
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
  have offer := crossing_syn_timestamp_offer bR bM eR eM row clock decoded.options.mss
    decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
    v noAck noRst synSet room positive shiftBound after run
  have nonempty : ourSyns inc.proto ≠ [] := by
    intro hs
    have ph := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
    unfold phase at ph
    rw [hs] at ph
    split at ph
    · cases ph
    · split at ph
      · cases ph
      · simp at ph
  have next : after.recv.next.val = after.recv.irs.val + 1 := by
    show after.incarnation.recv.next.val = after.incarnation.recv.irs.val + 1
    rw [irsRead, nextRead]
  have small : after.send_cold.ts_bytes.val = 0 := by
    show after.incarnation.send_cold.ts_bytes.val = 0
    rw [cold.1]
    exact fresh.ts_bytes_zero
  have stampClock : after.send_cold.ts_bytes_at.val ≤ after.now.val := by
    show after.incarnation.send_cold.ts_bytes_at.val ≤ after.now.val
    rw [cold.2, nowRead]
    exact Nat.le_trans fresh.ts_bytes_at_le oldClock
  have shift := send_shift_off_after_active_crossing bR bM eR eM row clock
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
  have ece := kept .ecnState (by decide)
  simp only [Part.Same] at ece
  have hactive : passiveOpen (crossingInc inc a x more).proto = false := by
    have hactOpen : x.d.activeOpen = true := by
      rw [congrArg Rx.d hx]
      rfl
    rw [crossingInc_proto]
    unfold passiveOpen peerSyn
    rw [TcpLayerTopHandshakeSynSentOwed.rxs_snoc]
    have hnpNone : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) = none :=
      TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc noProc
    simp [Event.rx?, hnpNone, syn, processed, hactOpen]
  refine ⟨?_, TcpLayerTopRowReadsAwaited.awaitedOpen_of_crossing noProc
    (crossingInc_proto inc a x more) hactive initial oursInitial nonempty shift,
    TcpLayerTopHandshakeSynRecvCrossingRowArm.awaitedQuiet_of_crossing matched state fresh
      (crossingInc_proto inc a x more) ece.1⟩
  intro _ _ _ off offerOn
  exact crossing_awaited_fresh_receipt matched state noProc nonempty processed syn ackOffset next
    fresh.bytes_zero small stampClock offer stamps stampRead off offerOn

#print axioms selected_crossing_awaited_reads

/-- The selected bare SYN preserves the challenge counter and the native probe
mark, and can enable agreed ECN only if the row had ECN enabled. -/
theorem crossing_read_frames {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (bytes : Slice U8)
    (v : U64) (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : row.agreed.receive_shift.val ≤ 14)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (ecnOff : row.agreed.ecn = .Off) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
       sg bytes row.agreed.receive_shift = ok (.None, after)) :
    after.challenge = row.challenge ∧ after.retrans.probe_seen = row.retrans.probe_seen ∧
      after.send_cold.crossing = .Awaited ∧ (after.agreed.ecn = .On → row.ecn.enabled = .On) := by
  obtain ⟨c1, c2, nxtIrs, nxt, _, _, _, _, _, _, _, heard, agree, _, arrival⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack sg bytes row.agreed.receive_shift v
      noAck noRst synSet room positive shiftBound
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive shiftBound run)
  obtain ⟨_, _, _, arrival⟩ := arrival
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at arrival
  rw [run] at arrival
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj arrival)
  obtain ⟨d, heard', idleOff, idleOn⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [heard] at heard'
  obtain rfl := ok_inj heard'
  have frame : c1.challenge = row.challenge ∧ c1.retrans.probe_seen = row.retrans.probe_seen ∧
      c1.send = row.send ∧ c1.agreed.ecn = row.agreed.ecn ∧
      c1.ecn.enabled = row.ecn.enabled ∧ c1.state = row.state := by
    cases hd : row.incarnation.idle
    · rw [idleOff hd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨tm, shape, -⟩ := idleOn hd
      rw [shape]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, shape, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM _
      mss ws sg.stamps sack row.agreed.receive_shift c2 _
      (by show c1.state = _; rw [frame.2.2.2.2.2, state]) rfl agree
  have c2Ecn : c2.agreed.ecn = row.agreed.ecn := by rw [shape]; exact frame.2.2.2.1
  have c2Enabled : c2.ecn.enabled = row.ecn.enabled := by rw [shape]; exact frame.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shape]; exact frame.1
  · rw [shape]; exact frame.2.1
  · change (if c2.send.iss < c2.send.max then conn.Crossing.Awaited else .Settled) = .Awaited
    rw [shape]
    change (if c1.send.iss < c1.send.max then conn.Crossing.Awaited else .Settled) = .Awaited
    rw [frame.2.2.1]
    simp [show row.send.iss < row.send.max from sent]
  · intro on
    change ((if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 sg.flags then
      { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed) : conn.Agreed).ecn = .On at on
    by_cases setup : TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 sg.flags = true
    · simp only [TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup,
        Bool.and_eq_true] at setup
      have enabled := setup.1.1
      change (match c2.ecn.enabled with | .On => true | .Off => false) = true at enabled
      rw [c2Enabled] at enabled
      cases he : row.ecn.enabled <;> simp [he] at enabled ⊢
    · simp only [setup, ↓reduceIte] at on
      change c2.agreed.ecn = .On at on
      rw [c2Ecn, ecnOff] at on
      cases on

end TcpLayerTopHandshakeSynSentCrossingCompose
