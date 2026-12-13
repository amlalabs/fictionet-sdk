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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Rules
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.CrossingShiftNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.SelectedCrossingAwaitedReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingHrest
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingOurFinSeqNone
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingProcRowOk
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingHrow
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingProbeAt
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingRetransSync
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingSyncNative
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Burst
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.NoProc
import TcpLayer.Lemmas.Handshake.SynSent.Est.PreLog
import TcpLayer.Lemmas.Handshake.SynSent.Owed
import TcpLayer.Lemmas.Handshake.SynSent.SynTrace
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Reads.Awaited.AwaitedOpenOfCrossing
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Agreed
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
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

/-- **The crossing row's congestion state.** `agree` opens it with the send MSS and
at most the initial window (RFC 5681 section 3.1). When the SYN-SENT row's
SYN was resent, the crossing retains timeout recovery and uses one SMSS. -/
theorem crossing_congestion_opened {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, after)) :
    after.congestion.mss = after.agreed.send_mss ∧
      after.congestion.recovery =
        (match c.incarnation.congestion.recovery with | .Timeout => .Timeout | _ => .None) ∧
      after.congestion.cwnd.val ≤ initialWindow after.congestion.mss.val ∧
      (c.incarnation.state = .SynSent → c.incarnation.congestion.recovery = .Timeout →
        after.congestion.cwnd.val ≤ after.congestion.mss.val) ∧
      (after.congestion.repair = .Sack → after.agreed.sack = .On) ∧
      after.congestion.ssthresh.val = 65535 * 2 ^ 14 ∧ after.congestion.mss.val ≤ 65535 ∧
      (c.incarnation.congestion.recovery ≠ .Timeout →
        after.congestion.cwnd.val = initialWindow after.congestion.mss.val) ∧
      after.congestion.mss.val ≤ after.congestion.cwnd.val := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      c mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift
  rw [run] at harr
  obtain rfl := (Prod.mk.inj (ok_inj harr)).2
  obtain ⟨c1', hheard', hst1, -, -, -, -, -, -, -, -, hcg1, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM { c with owes := true } c.now
  have hc1 : c1' = c1 := ok_inj (hheard'.symm.trans hheard)
  rw [hc1] at hst1 hcg1
  obtain ⟨c2', ⟨ha, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsm1460, -, -, -,
      hmss, -, hrec, -, -, -, -⟩, -, hcw, -, hss, -, hge⟩ :=
    TcpLayerTopHandshakeConnOps.agree_full_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  have repair := TcpLayerTopHandshakeConnOps.agree_repair_sack_sync bR bM eR eM hshift hagree
  refine ⟨?_, ?_, hcw.1, fun hst hto => hcw.2.1 (hst1.trans hst)
    ((congrArg (·.recovery) hcg1).trans hto), ?_, ?_, ?_,
    fun hto => hcw.2.2 (fun h => hto ((congrArg (·.recovery) hcg1).symm.trans h.2)), hge⟩
  · show c2.incarnation.congestion.mss =
      (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true then
        ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else
          c2.incarnation.agreed).send_mss
    split <;> exact hmss
  · change (if c1.incarnation.congestion.recovery = .Timeout then .Timeout
      else c2.incarnation.congestion.recovery) = _
    rw [hcg1, hrec]
    cases c.incarnation.congestion.recovery <;> rfl
  · show c2.congestion.repair = .Sack →
      (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true then
        ({ c2.agreed with ecn := .On } : conn.Agreed) else c2.agreed).sack = .On
    split <;> exact repair
  · exact hss
  · show c2.incarnation.congestion.mss.val ≤ 65535
    exact Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val hmss)) hsm1460

#print axioms crossing_congestion_opened

/-- **The budget gate's row clauses across the crossing `<SYN>`** (RFC 9293 section
3.10.7.3, fourth check). The crossing row is in SYN-RECEIVED with SND.NXT = ISS and
`recover` = ISS (`opened`), so SND.NXT below SND.MAX means our SYN at ISS went and
`recover` + 1 = SND.MAX; SACK agreed means SACK repair (`crossing_sack_repair`); the
Limited Transmit credit and its mask bit are kept (`crossing_limited_kept`); and the
crossing leaves no fast recovery (`crossing_congestion_opened`). -/
theorem crossing_fastGate {B E : Type}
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
    (state : row.state = .SynSent) (unaIss : row.send.una = row.send.iss)
    (issMax : row.send.iss.val ≤ row.send.max.val)
    (maxOne : row.send.max.val ≤ row.send.iss.val + 1)
    {inc inc' : Inc Msg} (old : TcpLayerTopRowRecovery.FastGate row inc)
    (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    TcpLayerTopRowRecovery.FastGate after inc' := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨-, -, oldL, -⟩ := old four
  obtain ⟨after', selectedRun, -, -, -, -, -, -, -, -, -, -, -, maximum, -, nextAfter, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [run] at selectedRun
  obtain rfl := (Prod.mk.inj (ok_inj selectedRun)).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, recover, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
      mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift state unaIss
      after run
  obtain ⟨-, recovery, -⟩ := crossing_congestion_opened bR bM eR eM { row with now := clock }
    mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift after run
  have notFast : after.congestion.recovery ≠ .Fast := by
    intro h
    change after.incarnation.congestion.recovery = .Fast at h
    rw [recovery] at h
    split at h <;> cases h
  obtain ⟨credit, bit⟩ := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_limited_kept bR bM eR eM
    row clock mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift after run
  have sack := crossing_sack_repair bR bM eR eM { row with now := clock } mss ws sack_perm seg bytes
    shift v noAck noRst synSet room positive hshift after run
  intro _
  refine ⟨fun ne => ?_, fun _ on => sack on, fun hc => ?_, fun f => absurd f notFast⟩
  · have n : after.send.next.val = row.send.iss.val := congrArg UScalar.val nextAfter
    have m : after.send.max.val = row.send.max.val := congrArg UScalar.val maximum
    have r : after.congestion.recover.val = row.send.iss.val := congrArg UScalar.val recover
    have ne' : after.send.next.val ≠ after.send.max.val := fun h => ne (UScalar.eq_of_val_eq h)
    omega
  · rw [bit]
    exact oldL (by rw [← credit]; exact hc)

#print axioms crossing_fastGate

/-- **The crossing row's SMSS is positive**: it is the send MSS `v ≠ 0`
(`crossing_congestion_opened`, `crossing_more_native`, `send_mss_for_val`). -/
theorem crossing_mssPos {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64)
    (mss : Option U16) (ws : Option U8)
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
    0 < after.congestion.mss.val := by
  have opened := crossing_congestion_opened bR bM eR eM { row with now := clock } mss ws
    sack_perm seg bytes shift v noAck noRst synSet room positive hshift after harr
  obtain ⟨-, -, smss, -⟩ := crossing_more_native bR bM eR eM row clock mss ws sack_perm seg bytes
    shift v noAck noRst synSet room positive hshift hst after harr
  have hv := TcpLayerTier1.send_mss_for_val bR bM eR eM _ _ _ v room
  have hv0 : v.val ≠ 0 := fun h => positive (UScalar.eq_of_val_eq (by rw [h]; rfl))
  rw [opened.1]
  change 0 < after.incarnation.agreed.send_mss.val
  rw [smss]
  rw [hv] at hv0
  exact Nat.pos_of_ne_zero hv0

#print axioms crossing_mssPos

/-- **The crossing row's send MSS is nonzero**: `crossing_mssPos` read through
`crossing_congestion_opened` (SMSS = the agreed send MSS). -/
theorem crossing_sendMssPos {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64)
    (mss : Option U16) (ws : Option U8)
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
    after.incarnation.agreed.send_mss ≠ 0#u64 := by
  have h := crossing_mssPos bR bM eR eM row clock mss ws sack_perm seg bytes shift v noAck noRst
    synSet room positive hshift hst after harr
  have opened := crossing_congestion_opened bR bM eR eM { row with now := clock } mss ws
    sack_perm seg bytes shift v noAck noRst synSet room positive hshift after harr
  rw [opened.1] at h
  change 0 < after.incarnation.agreed.send_mss.val at h
  intro h0
  rw [h0] at h
  exact absurd h (by decide)

#print axioms crossing_sendMssPos

/-- **`RowReads.iss_guard` of the crossing row.** From the SYN-SENT row's reads: the crossing
keeps the hold, the marker, SND.UNA, the ISS, SND.MAX and the FIN (`crossing_hrow`,
`arrive_syn_sent_crossing_facts`), opens the window at `initialWindow v` with `v ≠ 0`, or at
one SMSS after a SYN RTO (`crossing_congestion_opened`), and `v` is the send MSS
(`crossing_more_native`, `send_mss_for_val`). -/
theorem crossing_issGuard {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {inc : Inc Msg} (row : conn.Conn B E) (clock : U64) (oldClock : row.now.val ≤ clock.val)
    (mss : Option U16) (ws : Option U8)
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
      seg bytes shift = ok (.None, after))
    (old : TcpLayerTopRowReads.RowReads deviceMtu row inc) :
    TcpLayerTopRowReads.IssGuard after := by
  obtain ⟨after', nativeRun, -, -, -, -, -, -, -, -, -, iss, una, maxRead, finRead, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at nativeRun
  obtain rfl := (Prod.mk.inj (ok_inj nativeRun)).2
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift after harr
  have ece : Part.Same .ecnState row after := kept .ecnState (by decide)
  simp only [Part.Same] at ece
  have opened := crossing_congestion_opened bR bM eR eM { row with now := clock } mss ws
    sack_perm seg bytes shift v noAck noRst synSet room positive hshift after harr
  have mssPos := crossing_mssPos bR bM eR eM row clock mss ws sack_perm seg bytes shift v noAck
    noRst synSet room positive hshift hst after harr
  have st : row.state = .SynSent := hst
  exact issGuard_of_crossing old.iss_guard (old.syn_sent st).hold_clear ece.2.2.2 ece.2.2.1 st
    una iss (TcpLayerTier1.eceDataEnd_congr finRead maxRead)
    (fun hu => crossing_win old.syn_sent_timeout st hu mssPos opened.2.2.2.2.2.2.2.1) maxRead

#print axioms crossing_issGuard

/-! ## The row clauses -/

/-- `CrossingRowOk` from the SYN-SENT row facts: the match of the SYN-RECEIVED
row through the generic producer, then the other clauses. -/
theorem crossingRowOk_of
    (facts : (TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk cookieKey deviceMtu))
    (extra : (CrossingSynSentExtra cookieKey deviceMtu)) : (CrossingRowOk cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key base l h cs at_ row after init inc net bytes decoded sg
    clock x m rowsFinal rel reads rows notBefore due records slot state sent list matched baseClock oldClock
    callTime _ decode segment _ header optionsRep hx route ports harr guard netMatch
    pairNet agreedOk receive _ _ _
  -- The segment.
  obtain ⟨noAck0, noRst0, synSet0, v, room0, positive⟩ := guard
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨spec, -, header', -, -, flags, seqEq, ackEq, windowEq, -, stampsEq, flagSpec, specSeq,
    specAck, specWindow, -, -⟩ := decode_received_ok_spec_facts decode segment
  have xHeader : x.seg.header = spec.header := header.symm.trans header'
  have noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false := by rw [flags]; exact noAck0
  have noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by rw [flags]; exact noRst0
  have synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true := by rw [flags]; exact synSet0
  have wireAck : x.seg.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))
  have wireRst : x.seg.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.RST))
  have wireSyn : x.seg.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.SYN))
  have wireEce : x.seg.header.flags.ece = ((sg.flags &&& arrive.ECE) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact wire_bit sg.flags arrive.ECE 6 (by simp [arrive.ECE_eq])
  have wireCwr : x.seg.header.flags.cwr = ((sg.flags &&& arrive.CWR) != 0#u8) := by
    rw [xHeader, flagSpec]
    exact wire_bit sg.flags arrive.CWR 7 (by simp [arrive.CWR_eq])
  have hackf : x.seg.header.flags.ack = false := wireAck.trans noAck
  have hsynf : x.seg.header.flags.syn = true := wireSyn.trans synSet
  have hsyn : x.seg.isSyn = true := hsynf
  have hinit : x.seg.isInitialSyn = true := by
    simp [Segment.isInitialSyn, hsynf, hackf]
  have hxd := congrArg Rx.d hx
  simp only [crossingRx] at hxd
  have hact : x.d.action = .process := by rw [hxd]
  have htaken : x.taken = true := by unfold Rx.taken; rw [hxd]; rfl
  have hq : x.d.queued = [] := by rw [hxd]
  have hce : x.d.ceHonored = false := by rw [hxd]
  have htsv : x.d.tsVal = decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val := by
    rw [hxd]
  have room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact room0
  -- The SYN-SENT row.
  have bound := (rows.slot_wf at_ row slot).connected fourTuple
  have := bound.iss_min
  have := bound.iss_le_una
  have := bound.una_le_next
  have := bound.next_le_max
  have := bound.max_lt_limit
  have shiftBound := bound.receive_shift_le
  obtain ⟨rfin0, rbuf0, maxBound, -, early0⟩ := (rows.pre_sync_clean at_ row slot).2.2 state
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  obtain ⟨fx, -⟩ := facts rel reads rows records slot state sent list matched
  obtain ⟨stOff, ecnOff, probeFar, openedActive⟩ := extra rel reads rows records slot state sent list matched
  have fromTw : row.reopen.from_tw = false := by
    cases hf : row.reopen.from_tw
    · rfl
    · have hs := (rows.reopen_saved_sync at_ row inc
        ⟨slot, (by rw [state]; intro hc; cases hc), (by rw [list]; simp), matched⟩ hf).1
      rw [state] at hs
      cases hs
  -- The native run.
  obtain ⟨after', arrival', stateAfter, -, -, -, nowAfter, -, -, -, -, issAfter, unaAfter,
      maxAfter, finAfter, nextAfter, windowAfter, maxWindowAfter, wl1After, wl2After, irsAfter,
      rnextAfter, edgeAfter, urgentAfter, rfinAfter, rtAfter, -, -, ackTimerAfter, -, -, rbufAfter,
      earlyAfter⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := clock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound
  rw [harr] at arrival'
  obtain rfl := (Prod.mk.inj (ok_inj arrival')).2
  have hrow := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row clock oldClock decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive shiftBound after harr
  obtain ⟨hoffN, honN, hlasN, hkarnN, hkactN, hkoffN, htsN, hecnAN, hecnSN⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after
      harr
  obtain ⟨rmssN, scaleN, smssN, stampsN, unackN, urgN, efinN, ecnN, sackN⟩ :=
    crossing_more_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after
      harr
  have hsame : ∀ p, p ∉ TcpLayerTopHandshakeSynSentCrossingRowOk.crossingChanged → p.Same row after :=
    hrow
  have sameOf : ∀ p, p ∉ TcpLayerTopHandshakeSynSentCrossingRowOk.crossingChanged →
      p.Same row after := hsame
  have hecnState := sameOf .ecnState (by decide)
  have hretrans := sameOf .retransState (by decide)
  have hrxAck := sameOf .rxAckWindow (by decide)
  have hsendCold := sameOf .sendColdTs (by decide)
  simp only [Part.Same] at hecnState hretrans hrxAck hsendCold
  have hidle : after.idle = row.idle := sameOf .idle (by decide)
  have hpa : after.probe_answered = row.probe_answered := sameOf .probeAnswered (by decide)
  have houts : after.outstanding_since = row.outstanding_since :=
    sameOf .outstandingSince (by decide)
  have hrtt : after.rtt = row.rtt := sameOf .rtt (by decide)
  have hbuf : after.send_buffer = row.send_buffer := sameOf .sendBuffer (by decide)
  have hopen : after.opened = row.opened := sameOf .opened (by decide)
  have htw : after.reopen.from_tw = row.reopen.from_tw := sameOf .reopenFromTw (by decide)
  -- The log before the arrival.
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have phaseEq := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
  have incMember : inc ∈ cs (slotRecordId at_ row) := by rw [list]; simp
  obtain ⟨net0, hnet0, _, traceOld⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMember
  rw [pairNet] at hnet0
  obtain rfl := Option.some.inj hnet0
  have eventsOld := traceOld.events_ok
  have noProc : NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  have noProcE : NoProc (proj (entries inc.log)) := noProc
  have oursNe : ourSyns inc.proto ≠ [] := by
    intro syns
    have ph := phaseEq
    unfold phase at ph
    rw [syns] at ph
    split at ph
    · cases ph
    · split at ph
      · cases ph
      · simp at ph
  obtain ⟨lastSyn, hlast⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr oursNe)
  have oursInit : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true :=
    fun o member => TcpLayerTopHandshakeSynSentCrossingArrive.ourSyns_initial_of_noProc _ _ _ _
      eventsOld noProc o member
  have hactOpen : x.d.activeOpen = true := by
    rw [congrArg Rx.d hx]
    rfl
  have hreopen : x.d.reopen = false := by
    rw [congrArg Rx.d hx]
    rfl
  have hpass : passiveOpen (inc.proto ++ [.received x]) = false := by
    unfold passiveOpen peerSyn
    rw [TcpLayerTopHandshakeSynSentOwed.rxs_snoc]
    have hnpNone : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) = none :=
      noPeer
    simp [Event.rx?, hnpNone, hsyn, hact, hactOpen]
  have hreo : reopenedLog (inc.proto ++ [.received x]) = false := by
    unfold reopenedLog peerSyn
    rw [TcpLayerTopHandshakeSynSentOwed.rxs_snoc]
    have hnpNone : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) = none :=
      noPeer
    simp [Event.rx?, hnpNone, hsyn, hact, hreopen]
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names
    rw [list] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have hfin0 : ourFinSeq inc.proto = none :=
    TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none matched state sent maxBound una
      traceOld
  have hnotSent : ∀ at', row.send.fin ≠ conn.Fin.Sent at' := by
    intro at' hsentFin
    have h := ((matched.fin_sent_iff fourTuple).1 at' hsentFin)
    rw [hfin0] at h
    cases h
  have hrs := TcpLayerTopHandshakeSynSentEstPreLog.receivedStream_nil_of_noProc traceOld noProcE
  have hnoCong := TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_take_none_of_noProc traceOld noProcE
  have hsa0 := TcpLayerTopHandshakeSynSentEstNoProc.sentAcks_nil_of_noProc _ _ _ _ eventsOld noProc
    inc.agreed
  have hs : TcpLayerTopHandshakeSynSentEstFields.SynSentSnd row inc :=
    TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match matched state sent maxBound una
  -- The log after the arrival.
  let net' := TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)
  let a' : Agreed := crossingAgreed decoded.options.mss net'.version after
  have hest : established a' (inc.proto ++ [.received x]) = false :=
    TcpLayerTopHandshakeSynSentCrossingFields.not_established_crossing hs noProc hact hackf hinit
  have hrcv := TcpLayerTopHandshakeSynSentCrossingFields.receiveState_crossing (a' := a') noProc
    hlast htaken hq hest
  have hup0 : rcvUpOffset a' (inc.proto ++ [.received x]) = none := rcvUpOffset_crossing noProc hest hfin0
  have hostTimes : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := rel.clock_inv.host_time_le e member te recorded
    rw [callTime]
    exact Nat.le_trans before baseClock
  have entryTimes : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads reads hostTimes matched.in_names inc
      incMember
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx reads matched.in_names
    incMember ⟨ports.1, ports.2.1⟩
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _
    have sync := matched.snd_sync fourTuple sent
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]
    simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
    omega
  have hloc : ∀ n, network inc.pair = some n → m.localAddress = n.localAddress := by
    intro n hn
    rw [ports.2.2]
    unfold network at hn
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hn
    · subst hn; rfl
    · subst hn; rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) tcpEndpointConfig
      a' (entries inc.log) x := by
    rw [hx]
    simp [ChallengeArrivalOk, crossingRx]
  obtain ⟨htr', hnoNew⟩ := TcpLayerTopHandshakeSynSentSynTrace.endpointTraceUntimed_crossingSyn (hclk := TcpLayerTopHandshakeSynSentAgreedEventTrace.tsClockClause_of_bytes_zero (tcpLocalConfigOf config.receive_bytes deviceMtu) key a' _ rfl fx.bytes_zero)
    (tcpLocalConfigOf config.receive_bytes deviceMtu) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m traceOld matched.no_pending_obl noPeer
    (Or.inl phaseEq)
    matched.not_ended matched.not_awaiting_rst matched.not_pending_abort matched.no_abort_call
    flightBound entryTimes hact hactOpen hreopen challenge hinit (hloc _ pairNet) route hports
    (fun cap hcap => by simp [tcpLocalConfigOf] at hcap) agreedOk receive
  have hproj : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
    have e := crossingInc_proto inc a' x m
    have e2 : (crossingInc inc a' x m).proto = proj (entries inc.log ++ [Entry.received x m]) := by
      show proj (entries (crossingInc inc a' x m).log) = _
      rw [crossingInc_entries]
    rw [e2] at e
    exact e
  have hv := htr'.2.2.2.2.1
  rw [hproj] at hv
  -- The new row against the new log.
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hseqb : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hackb : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hirs : x.seg.header.seq = UInt32.ofNat after.recv.irs.val := by
    show x.seg.header.seq = UInt32.ofNat after.incarnation.recv.irs.val
    rw [xHeader, specSeq, irsAfter, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hwl1 : x.seg.header.seq = UInt32.ofNat after.send.wl1.val := by
    show x.seg.header.seq = UInt32.ofNat after.incarnation.send.wl1.val
    rw [xHeader, specSeq, wl1After, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hwl2 : x.seg.header.ack = UInt32.ofNat after.send.wl2.val := by
    show x.seg.header.ack = UInt32.ofNat after.incarnation.send.wl2.val
    rw [xHeader, specAck, wl2After, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hrnext : after.recv.next.val = after.recv.irs.val + 1 := by
    show after.incarnation.recv.next.val = after.incarnation.recv.irs.val + 1
    rw [rnextAfter, irsAfter]
  have hnextU : UInt32.ofNat after.recv.next.val = x.seg.header.seq + 1 := by
    show UInt32.ofNat after.incarnation.recv.next.val = _
    rw [rnextAfter, xHeader, specSeq, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]
    omega
  have hwinN : x.seg.header.window.toNat = sg.window.val := by
    rw [xHeader, specWindow, UInt16.toNat_ofNat']
    have := sg.window.hBounds
    simp only [UScalar.size_def, UScalarTy.U16_numBits_eq] at this
    omega
  have hwin : peerWindow x.seg 0 = after.send.window.val := by
    unfold peerWindow
    simp only [hsyn, ↓reduceIte]
    rw [hwinN]
    exact windowAfter.symm
  have hmw : peerWindow x.seg 0 = after.send.max_window.val := by
    unfold peerWindow
    simp only [hsyn, ↓reduceIte]
    rw [hwinN]
    exact maxWindowAfter.symm
  have hkf : keptPeerFin after = none := by
    have hef : after.recv_cold.early_fin.val = 18446744073709551615 := by
      show after.incarnation.recv_cold.early_fin.val = _
      rw [efinN, fx.early_far]; rewrite [seq.FAR_eq]; rfl
    have hed : after.recv.edge.val < 17179869184 := by
      show after.incarnation.recv.edge.val < _
      rw [edgeAfter, rnextAfter, hcyc]
      omega
    unfold keptPeerFin
    split
    · rename_i hc
      exfalso
      obtain ⟨-, -, h3⟩ := hc
      omega
    · rfl
  have hends : after.ends = row.ends := sameOf .ends (by decide)
  have hsm : after.agreed.send_mss.val ≤
      min a'.sendMss (TcpEffect.deviceMss after.ends.network deviceMtu).val -
        (match after.agreed.stamps with | .On => 12 | .Off => 0) := by
    have ha : a'.sendMss = TcpLayerTier1.peerSendMss row.incarnation.ends.network
        decoded.options.mss := by
      show (match decoded.options.mss with
        | none => defaultSendMss net'.version | some mm => max mm.val 48) = _
      cases hmo : decoded.options.mss with
      | none => exact (peerSendMss_default netMatch).symm
      | some mm => rfl
    rw [ha, hends]
    show after.incarnation.agreed.send_mss.val ≤
      min (TcpLayerTier1.peerSendMss row.incarnation.ends.network decoded.options.mss)
        (TcpEffect.deviceMss row.incarnation.ends.network deviceMtu).val -
        (match after.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
    rw [smssN, stampsN]
    have hrm0 : row.incarnation.agreed.receive_mss = TcpEffect.deviceMss row.incarnation.ends.network deviceMtu :=
      matched.receive_mss_ok fourTuple
    rw [hrm0]
    cases hb : (TcpLayerUser.connSynTimestampOffer row && sg.stamps.isSome) <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;>
      exact TcpLayerTopHandshakeSynSentEstFields.sub_min_le _ _ _ _
  have hsack : after.agreed.sack = conn.Sack.On ↔ x.seg.hasSackPermitted = true := by
    have hsp : TcpSegmentRfc.isYes decoded.options.sack_permitted = x.seg.hasSackPermitted :=
      optionsRep.sp
    show after.incarnation.agreed.sack = _ ↔ _
    rw [sackN, ← hsp]
    cases decoded.options.sack_permitted <;>
      simp [TcpLayerTopHandshakeSynSentEstFacts.sackOf, TcpSegmentRfc.isYes]
  have hscale : after.agreed.scaling = conn.Scaling.On ↔ x.seg.wsValues.isEmpty = false := by
    have hw : decoded.options.window_scale.map (·.val) = x.seg.wsValues.head? := optionsRep.ws
    show after.incarnation.agreed.scaling = _ ↔ _
    rw [scaleN]
    cases hws : decoded.options.window_scale with
    | none =>
      rw [hws] at hw
      cases hvs : x.seg.wsValues with
      | nil => simp
      | cons _ _ => rw [hvs] at hw; cases hw
    | some sh =>
      rw [hws] at hw
      cases hvs : x.seg.wsValues with
      | nil => rw [hvs] at hw; cases hw
      | cons _ _ => simp
  have hecn : after.agreed.ecn = .On → x.seg.isEcnSetupSyn = true := by
    intro hon
    rcases ecnN hon with h | ⟨he, hc⟩
    · have h' : row.agreed.ecn = .On := h
      rw [ecnOff] at h'
      cases h'
    · simp [Segment.isEcnSetupSyn, hinit, wireEce, wireCwr, he, hc]
  have hstamps : after.agreed.stamps = .On →
      TcpLayerUser.connSynTimestampOffer row = true ∧ (!x.seg.tsValues.isEmpty) = true := by
    intro hon
    have h' : after.incarnation.agreed.stamps = .On := hon
    rw [stampsN] at h'
    cases hb : (TcpLayerUser.connSynTimestampOffer row && sg.stamps.isSome)
    · simp [hb] at h'
    · rw [Bool.and_eq_true] at hb
      obtain ⟨ho, hsome⟩ := hb
      refine ⟨ho, ?_⟩
      have hts : decoded.options.timestamps.map TcpSegmentRfc.tsPair = x.seg.tsValues.head? :=
        optionsRep.ts
      rw [stampsEq] at hsome
      cases hd : decoded.options.timestamps with
      | none => simp [hd] at hsome
      | some t =>
        rw [hd] at hts
        cases hv : x.seg.tsValues with
        | nil => rw [hv] at hts; cases hts
        | cons _ _ => rfl
  have hshiftX : after.agreed.scaling = .On →
      ∃ sc ∈ x.seg.wsValues, after.agreed.send_shift.val = effectiveShift sc := by
    intro hon
    obtain ⟨sh, hsh, hval⟩ := crossing_shift_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row clock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound state after harr hon
    have hw : decoded.options.window_scale.map (·.val) = x.seg.wsValues.head? := optionsRep.ws
    rw [hsh] at hw
    cases hvs : x.seg.wsValues with
    | nil => rw [hvs] at hw; cases hw
    | cons h t =>
      rw [hvs] at hw
      simp only [Option.map_some, List.head?_cons, Option.some.injEq] at hw
      refine ⟨h, List.mem_cons_self, ?_⟩
      show after.incarnation.agreed.send_shift.val = _
      rw [hval, ← hw]
      rfl
  have htsX : after.agreed.stamps = .On → x.seg.tsValues ≠ [] := by
    intro hon
    have h := (hstamps hon).2
    intro hv; rw [hv] at h; cases h
  -- The five sync fields.
  let es : List (CallsEv Msg) :=
    [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m]
  have hnowv : after.now.val = clock.val := by rw [nowAfter]
  have hTs := TcpLayerTopHandshakeSynSentCrossingSync.crossing_ts_sync (deviceMtu := deviceMtu) (lwB := bufLaw laws)
    (lwE := runsLaw laws) (l' := l ++ es) (nm := slotRecordId at_ row) (a' := a') (m := m)
    noProc hact hsyn fx.bytes_zero
    (by show after.incarnation.send_cold.ts_bytes.val < _; rw [hsendCold.1]; exact fx.ts_bytes_small)
    (by
      show after.incarnation.send_cold.ts_bytes_at.val ≤ after.now.val
      rw [hsendCold.2, hnowv]
      exact Nat.le_trans fx.ts_bytes_at_le oldClock)
    (by
      intro hon
      obtain ⟨p, hp, hrec, hat⟩ := htsN hon
      refine ⟨p.1, ?_, hrec, by show after.incarnation.recv_cold.ts_recent_at.val = x.t; rw [hat, callTime]⟩
      rw [htsv]
      rw [stampsEq] at hp
      cases hts : decoded.options.timestamps with
      | none => rw [hts] at hp; cases hp
      | some t => rw [hts] at hp; obtain rfl := Option.some.inj hp; rfl)
    hlasN hnextU edgeAfter
  have hEcn := TcpLayerTopHandshakeSynSentCrossingSync.crossing_ecn_sync (l' := l ++ es) (a' := a')
    (m := m) matched state hs noProc hact hackf hsyn hinit hce fx.ece_clear fx.hold_clear
    hecnState.1 hecnState.2.1 hecnState.2.2.1 hecnState.2.2.2 hecnAN
    (fun he hset => by
      unfold Segment.isEcnSetupSyn at hset
      rw [wireEce, wireCwr] at hset
      simp only [Bool.and_eq_true] at hset
      exact hecnSN he hset.1.2 hset.2)
    unaAfter maxAfter finAfter issAfter
  have hAlive := TcpLayerTopHandshakeSynSentCrossingSync.crossing_alive_sync (l' := l ++ es)
    (a' := a') (x := x) (m := m) matched state noProc hact una hidle hoffN
    (fun hi => by
      obtain ⟨h1, h2, h3⟩ := honN hi
      exact ⟨h1, by show after.incarnation.last_heard.val = x.t; rw [h2, callTime],
        by show after.incarnation.keep_alive_from.val = x.t; rw [h3, callTime]⟩)
    hpa
  have hKarn := TcpLayerTopHandshakeSynSentCrossingSync.crossing_karn_sync (l' := l ++ es)
    (a' := a') (x := x) (m := m) matched state noProc unaAfter maxAfter hkarnN hkactN hkoffN stOff
  have hRetrans := TcpLayerTopHandshakeSynSentCrossingSync.crossing_retrans_sync (l' := l ++ es)
    (a' := a') (x := x) (m := m) matched state hs noProc hact hackf hinit una maxEq unaAfter hretrans.1
    hretrans.2.1 hretrans.2.2 hidle houts probeFar
  have opened := crossing_congestion_opened
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := clock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive shiftBound after harr
  have repair := opened.2.2.2.2.1
  have hrest := TcpLayerTopHandshakeSynSentCrossingFields.crossing_hrest (hnoCong := hnoCong)
    (hcmss := opened.1)
    (hsendPos := crossing_sendMssPos
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after
      harr) (l' := l ++ es) (a' := a')
    (m := m) matched state una maxEq hnotSent stateAfter noProc hact hackf hsyn hinit hq hrcv
    fx.no_owed hsa0 hrs hpass hreo hstart hup0 hv hnoNew issAfter unaAfter maxAfter finAfter hbuf
    (nextAfter.trans issAfter.symm) hwin hmw hwl1 hwl2 hirs hrnext urgentAfter
    (rfinAfter.trans rfin0) hkf
    (by show after.incarnation.recv_cold.early_fin = _; rw [efinN, fx.early_far])
    (by show after.recv_buffer.len = _; rw [rbufAfter]; exact rbuf0)
    (by show after.early.len = _; rw [earlyAfter]; exact early0)
    (urgN.trans fx.urgent_clear) (unackN.trans fx.unacked_zero) (ackTimerAfter.trans fx.ack_far)
    hrxAck.1 hrxAck.2 rtAfter hrtt
    (by
      change after.incarnation.agreed.receive_mss = TcpEffect.deviceMss after.ends.network deviceMtu
      rw [rmssN, hends]
      exact matched.receive_mss_ok fourTuple)
    (hopen.trans openedActive) (htw.trans fromTw) hecn
    hscale hshiftX htsX hsack repair hsm rfl rfl rfl rfl hTs hEcn hAlive hKarn hRetrans hstamps
    (sameOf .offerTs (by decide)) (sameOf .probeAt (by decide))
  -- The kept log reads.
  have hlisten : listens inc.log = false := (matched.live_sync fourTuple).2 state
  have hkept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_fieldKept (deviceMtu := deviceMtu)
    (nm := slotRecordId at_ row) (l := l) (es := es) (a' := a') (x := x) (m := m) noProc hact
    hlisten hfin0
    (Or.inl (TcpLayerTopHandshakeSynSentCrossingSync.crossing_hclose hrcv))
    (TcpLayerTopHandshakeSynSentCrossingFields.crossing_hoff hs noProc hact hackf hinit)
  have hmatch := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_rowMatchesInc
    (inc' := crossingInc inc a' x m) matched state
    stateAfter hsame ⟨rfl, rfl⟩ hkept hrest
  exact TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_procRowOk rows notBefore due slot list
    matched state sent oldClock baseClock noAck noRst synSet room positive harr
    fx.hold_clear (hecnState.2.2.2.trans fx.hold_clear) hmatch

#print axioms crossingRowOk_of

/-- The recovery state across a crossing `<SYN>`: timeout recovery exactly when
the SYN-SENT row was in it. -/
theorem crossing_recovery_timeout_iff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, after)) :
    after.congestion.recovery = .Timeout ↔ c.congestion.recovery = .Timeout := by
  rw [(crossing_congestion_opened bR bM eR eM c mss ws sack_perm seg bytes shift v noAck noRst
    synSet room positive hshift after run).2.1]
  show (match c.incarnation.congestion.recovery with
    | .Timeout => (.Timeout : congestion.Recovery) | _ => .None) = .Timeout ↔
      c.incarnation.congestion.recovery = .Timeout
  cases c.incarnation.congestion.recovery <;> simp

/-- Read all post-crossing fields from the selected bare SYN and its native row. -/
theorem selected_crossing_row_reads {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {v clock : U64}
    (matched : RowMatchesInc deviceMtu lwB lwE log nm row inc) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (old : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (maxEq : row.send.max.val = row.send.iss.val + 1)
    (unaIss : row.send.una = row.send.iss)
    (notReopened : row.reopen.from_tw = false) (noProc : NoProc inc.proto)
    (noFin : ourFinSeq inc.proto = none)
    (oursInitial : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true)
    (resent : 1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length →
      row.congestion.recovery = .Timeout)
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
    TcpLayerTopRowReads.RowReads deviceMtu after (crossingInc inc a x more) := by
  have fresh := old.syn_sent state
  have seeds := selected_crossing_awaited_reads (a := a) (more := more)
    matched state sent fresh noProc oursInitial
    oldClock decode segment header hx noAck noRst synSet room positive shiftBound run
  obtain ⟨spec, -, hdr, _, _, _, _, _, _, _, _, flags, wireSeq, -⟩ :=
    TcpLayerTopCloseArriveCommon.decode_received_ok_spec_facts decode segment
  have headerRead : x.seg.header = spec.header := header.symm.trans hdr
  have syn : x.seg.isSyn = true := by
    change x.seg.header.flags.syn = true
    rw [headerRead, flags]
    exact (ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.SYN))).trans synSet
  have ack : x.seg.header.flags.ack = false := by
    rw [headerRead, flags]
    exact (ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))).trans noAck
  have initial : x.seg.isInitialSyn = true := by
    simp [Segment.isInitialSyn, show x.seg.header.flags.syn = true from syn, ack]
  have processed : x.d.action = .process := by rw [congrArg Rx.d hx]; rfl
  obtain ⟨after', nativeRun, st, -, -, -, nowRead, -, ackOwed, -, -, iss, una, maxRead,
    -, nextRead, -, -, _, _, irs, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet
      room positive shiftBound
  rw [run] at nativeRun
  obtain rfl := (Prod.mk.inj (ok_inj nativeRun)).2
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  obtain ⟨challenge, seen, marker, enabled⟩ := crossing_read_frames bR bM eR eM row clock
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes v noAck noRst synSet room positive shiftBound state sent fresh.ecn_off after run
  have four : HasFourTuple row.state := by rw [state]; trivial
  have hmax : after.send.max.val = after.send.iss.val + 1 := by rw [maxRead, iss]; exact maxEq
  have unsent := TcpLayerTopRowReads.unsent_of_not (row := after) (Or.inr (by
    intro he
    have hv := congrArg UScalar.val he
    omega))
  obtain ⟨probesOff, probesOn, -⟩ := TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
    bR bM eR eM row clock decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive shiftBound state after run
  have probeAnswered : after.probe_answered = row.probe_answered := kept .probeAnswered (by decide)
  have ece := kept .ecnState (by decide)
  simp only [Part.Same] at ece
  have loss := kept .sendColdLoss (by decide)
  simp only [Part.Same] at loss
  have opened := crossing_congestion_opened bR bM eR eM { row with now := clock }
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
    row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  -- the crossing SYN keeps SYN-SENT's `early_fin = FAR`: no FIN is kept
  have earlyFar : after.recv_cold.early_fin = seq.FAR := by
    obtain ⟨-, -, -, -, -, -, efinN, -⟩ := crossing_more_native bR bM eR eM row clock
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state
      after run
    exact efinN.trans fresh.early_far
  have noPeerAck : crossingAckSeen (inc.proto ++ [.received x]) = false :=
    TcpProtoSpec.Progress.crossingAckSeen_false_of _ (fun r member hpr => by
      rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.mem_append] at member
      rcases member with oldRx | current
      · exact absurd hpr (noProc r oldRx)
      · obtain rfl := List.mem_singleton.mp current
        exact ack)
  -- the crossing row has sent no SYN,ACK yet: every SYN of ours is an initial SYN
  have noSynAck : (ourSyns (crossingInc inc a x more).proto).any (·.isSynAck) = false := by
    rw [crossingInc_proto, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    apply List.any_eq_false.mpr
    intro s hs h
    have hi := oursInitial s hs
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hi
    simp only [Segment.isSynAck, hi.2, Bool.and_false, Bool.false_eq_true] at h
  have fsa := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_first_syn_ack bR bM eR eM row
    clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
    bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  have firstAck : after.send_cold.first_syn_ack = .Owed := by
    rw [fsa]
    simp only [show row.incarnation.send.iss < row.incarnation.send.max from sent, ↓reduceIte]
  refine TcpLayerTopRowReads.RowReads.of_states [.SynReceived] (TcpLayerTopRowReads.state_mem_single (show after.state = .SynReceived from st)) ?_
  states_rest
  case first_syn_ack =>
    intro _
    exact ⟨fun _ _ _ => by rw [firstAck, noSynAck]; rfl,
      fun _ => ⟨(fun e => by cases st.symm.trans e), fun _ _ => noSynAck⟩⟩
  case fin_past_iss =>
    exact TcpLayerTopRowReads.finPastIss_of_same old.fin_past_iss (fun _ => four) (kept .sendFin (by decide)) iss maxRead
  case mss_pos =>
    exact fun _ => crossing_mssPos bR bM eR eM row clock decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      v noAck noRst synSet room positive shiftBound state after run
  case iss_guard =>
    exact crossing_issGuard bR bM eR eM row clock oldClock decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      v noAck noRst synSet room positive shiftBound state after run old
  case fast_recover_lt_ru =>
    exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case timer_resend_cursor =>
    intro _ t
    have resendKept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resend bR bM eR eM row
      clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
      bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
    have oldT : row.congestion.recovery = .Timeout := by
      rw [opened.2.1] at t
      cases hr : row.incarnation.congestion.recovery <;> simp [hr] at t ⊢
    refine ⟨by rw [resendKept]; exact (old.timer_resend_cursor four oldT).1, fun _ => ?_⟩
    change after.incarnation.send.next.val ≤ max after.incarnation.send.una.val _
    rw [nextRead, una]
    exact Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val unaIss.symm)) (Nat.le_max_left _ _)
  case fast_una_le =>
    exact TcpLayerTopRowReads.fastUnaLe_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case cwnd_le_largest =>
    exact TcpLayerTopRowReads.cwndLeLargest_of_iw opened.2.2.1
      (Nat.le_trans opened.2.2.2.2.2.2.1 (by decide))
      (by rw [opened.2.2.2.2.2.1]; decide)
  case cwnd_floor =>
    -- the crossing opens ssthresh at the largest window and cwnd at least SMSS; SND.UNA and the
    -- probe position are kept
    intro _
    obtain ⟨-, -, ord0⟩ := old.cwnd_floor four
    refine ⟨?_, fun _ => opened.2.2.2.2.2.2.2.2, ?_⟩
    · rw [opened.2.2.2.2.2.1]; have := opened.2.2.2.2.2.2.1; omega
    · rw [TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_probe_at bR bM eR eM row clock
        oldClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run, una, iss]
      exact ord0
  case ka_off_probes =>
    intro _ off
    cases hid : row.idle
    · have ka : after.keep_alive_ms = row.keep_alive_ms := kept .keepAliveMs (by decide)
      change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]
      exact old.ka_off_probes four (ka.symm.trans off)
    · exact (probesOn hid).1
  case ecn_off_quiet =>
    exact TcpLayerTopRowReads.ecnOffQuiet_of_clear (ece.1.trans fresh.ece_clear)
  case ecn_may_mark =>
    intro _ _ _ on
    have hen := enabled on
    have allSetup : ∀ s ∈ ourSyns inc.proto, s.isEcnSetup = true := by
      intro s h
      simpa [hen] using (matched.syn_sent_syns state s h).2.2.1
    have oursNe : ourSyns inc.proto ≠ [] := by
      intro empty
      have ph := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
      simp [TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_noProc _ noProc, empty] at ph
    have ourSetup : (txs inc.proto).any (·.seg.isEcnSetup) = true := by
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ oursNe
      have hset := allSetup s hs
      unfold ourSyns at hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hs).1
      exact List.any_eq_true.mpr ⟨t, ht, hset⟩
    have noOurNonSetup : (txs inc.proto).any (·.seg.isNonEcnSetup) = false := by
      apply List.any_eq_false.mpr
      intro t ht
      by_cases hs : t.seg.isSyn = true
      · have hm : t.seg ∈ ourSyns inc.proto := List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hs⟩
        simp [Segment.isNonEcnSetup, allSetup t.seg hm]
      · simp [Segment.isNonEcnSetup, Bool.eq_false_iff.mpr hs]
    have native := crossing_more_native bR bM eR eM row clock decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes
      row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
    have bits := native.2.2.2.2.2.2.2.1 on
    rcases bits with oldOn | ⟨hece, hcwr⟩
    · rw [fresh.ecn_off] at oldOn
      cases oldOn
    have wireEce : x.seg.header.flags.ece = true := by
      rw [headerRead, flags]
      exact (wire_bit sg.flags arrive.ECE 6 (by simp [arrive.ECE_eq])).trans hece
    have wireCwr : x.seg.header.flags.cwr = true := by
      rw [headerRead, flags]
      exact (wire_bit sg.flags arrive.CWR 7 (by simp [arrive.CWR_eq])).trans hcwr
    have peerSetup : x.seg.isEcnSetup = true := by
      simp [Segment.isEcnSetup, Segment.isEcnSetupSyn, initial, wireEce, wireCwr]
    rw [crossingInc_proto, ecnMayMark, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn noProc processed syn]
    have peerNot : x.seg.isNonEcnSetup = false := by simp [Segment.isNonEcnSetup, peerSetup]
    simp [ourSetup, noOurNonSetup, peerSetup, peerNot]
  case challenge_sync =>
    intro _
    obtain ⟨oldWindow, count⟩ := old.challenge_sync four
    rw [challenge]
    refine ⟨by rw [nowRead]; exact oldWindow.trans oldClock, ?_⟩
    intro rb key
    have zeroBound := count rb key
    rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.challengeCountSince_noProc
      _ _ _ _ noProc] at zeroBound
    exact zeroBound.trans (Nat.zero_le _)
  case probe_sync =>
    intro _
    obtain ⟨oldSeen, oldAnswered⟩ := old.probe_sync four
    have same : TcpLayerTopRowReads.effProbeAny a (inc.proto ++ [.received x]) =
        TcpLayerTopRowReads.effProbeAny inc.agreed inc.proto :=
      (effProbeAny_crossing a (x := x) noProc).2.trans
        (effProbeAny_crossing inc.agreed (x := x) noProc).1.symm
    rw [seen, probeAnswered, crossingInc_proto]
    refine ⟨?_, oldAnswered⟩
    change (row.retrans.probe_seen = true ↔
      TcpLayerTopRowReads.effProbeAny a (inc.proto ++ [.received x]) = true)
    rw [same]
    exact oldSeen
  case crossing_taken =>
    exact TcpLayerTopRowReads.crossingTaken_of_awaited marker
  case crossing_awaited =>
    exact TcpLayerTopRowReads.crossingAwaited_of_none (by
      rw [crossingInc_proto,
        TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn noProc processed syn]
      simp [Segment.isSynAck, ack]) (by rw [crossingInc_proto]; exact noPeerAck)
  case unsent_wnd =>
    exact unsent.1
  case unsent_crossing =>
    exact unsent.2
  case awaited_syns =>
    have seqRead : x.seg.header.seq = UInt32.ofNat sg.seq.val := by
      rw [headerRead]
      exact wireSeq
    exact TcpLayerTopRowReadsAwaited.awaitedSyns_of_crossing noProc
      (crossingInc_proto inc a x more) processed initial seqRead irs iss maxRead fresh.our_syn
  case reopened_settled =>
    exact TcpLayerTopRowReads.reopenedSettled_of_not_from_tw
      ((kept .reopenFromTw (by decide)).trans notReopened)
  case fin_ack_owed =>
    exact TcpLayerTopRowReads.finAckOwed_of_owed ackOwed
  case awaited_fresh =>
    exact seeds.1
  case synrecv_max =>
    exact TcpLayerTopRowReads.synRecvMaxLe_of_le (by omega)
  case awaited_open =>
    exact seeds.2.1
  case awaited_quiet =>
    exact seeds.2.2
  case syn_unseen =>
    exact fun _ =>
      TcpLayerTopRowSynUnacked.unseen_of_step
        (old.syn_unseen (by rw [state]; exact conn.State.noConfusion)) (fun _ => four)
        (fun same => by rw [← una, ← iss]; exact same)
        (fun probe => by rw [← seen]; exact probe)
  case synack_head =>
    exact fun _ _ => by
      change TcpLayerTopRowSynUnacked.SynAckHeadLog a (crossingInc inc a x more).proto
      rw [crossingInc_proto]
      have phaseNew : phase a inc.proto = .synSent :=
        (TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a noProc).symm.trans
          (TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent)
      have owed : owedReplies a (inc.proto ++ [.received x]) = [.synAck] := by
        rw [TcpLayerTopHandshakeSynSentEstFields.owedReplies_synAck noProc processed, fresh.no_owed]
        simp [demandedReply, processed, phaseNew, ack]
      constructor
      · intro _
        exact (TcpLayerTopHandshakeSynSentDropSpec.ourFinSeq_snoc_rx x inc.proto).trans noFin
      · intro _ _
        rw [owed]
        exact ⟨rfl, by simp⟩
  case shift_off =>
    exact fun _ _ =>
      send_shift_off_after_active_crossing bR bM eR eM row clock decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
  case synack_ack =>
    exact TcpLayerTopRowReads.synAckAck_of_ack ackOwed firstAck
  case seat_reads =>
    exact TcpLayerTopRowReads.seatReads_of_sent (by
      intro he
      have hv := congrArg UScalar.val he
      omega)
  case isn_due_passive =>
    exact TcpLayerTopRowReads.isnDuePassive_of_sent (by
      intro he
      have hv := congrArg UScalar.val he
      omega)
  case syn_recv_unheld =>
    -- the crossing keeps SYN-SENT's clear ECN hold
    exact fun _ => by
      have ecnKept : after.ecn.timer_hold = row.ecn.timer_hold := (kept .ecnState (by decide)).2.2.2
      rw [ecnKept]; exact fresh.hold_clear
  case syn_timers_quiet =>
    -- the crossing keeps SYN-SENT's delayed-ACK and persist deadlines; `heard` keeps or
    -- zeroes the probes
    intro _
    obtain ⟨ack0, per0, prb0⟩ := old.syn_timers_quiet (Or.inl state)
    have ackKept : after.timers.ack = row.timers.ack := kept .timersAck (by decide)
    have perKept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_persist bR bM eR eM row
      clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
      bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
    refine ⟨ackKept.trans ack0, perKept.trans per0, ?_⟩
    cases hid : row.idle
    · change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]; exact prb0
    · exact (probesOn hid).1
  case syn_recv_fresh =>
    exact TcpLayerTopRowReads.synRecvFresh_of_cong
      { mss_eq := opened.1
        not_fast := by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide
        prev_loss_zero := loss.2.2.2.2.2.2.trans fresh.prev_loss_zero
        iw_cap := opened.2.2.1
        early_far := earlyFar
        recover_iss := fun _ => by
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecIss, -⟩ :=
            TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
              decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
              bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state
              unaIss after run
          rw [hrecIss]
          exact (kept .sendIss (by decide)).symm }
  case rto_armed =>
    exact fun _ hold lt => by
      have ecnKept : after.ecn.ece_owed = row.ecn.ece_owed ∧
          after.ecn.cwr_owed = row.ecn.cwr_owed ∧
          after.ecn.reduced_until = row.ecn.reduced_until ∧
          after.ecn.timer_hold = row.ecn.timer_hold := kept .ecnState (by decide)
      have unaKept : after.send.una = row.send.una := kept .sendUna (by decide)
      have maxKept : after.send.max = row.send.max := kept .sendMax (by decide)
      have rtKept : after.timers.retransmit = row.timers.retransmit :=
        kept .timersRetransmit (by decide)
      have rttKept : after.rtt = row.rtt := kept .rtt (by decide)
      have nowKept : row.now.val ≤ after.now.val := kept .now (by decide)
      rw [ecnKept.2.2.2] at hold
      rw [unaKept, maxKept] at lt
      exact TcpLayerTopRowReads.rtoDisj_of_same rtKept (congrArg (·.rto) rttKept) nowKept
        (old.rto_armed four hold lt)
  case syn_recv_lost =>
    exact fun _ => by
      -- RFC 5681 section 3.1: a lost SYN is our initial SYN resent, after which `agree` opens
      -- at one SMSS
      refine ⟨fun ha => (by rw [noSynAck] at ha; cases ha), fun hl => ?_⟩
      rw [crossingInc_proto] at hl
      exact opened.2.2.2.1 state
        (resent (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc oursInitial hl))

#print axioms selected_crossing_row_reads

/-- Recovery records for the selected sent SYN after processing the peer's
crossing SYN. The old row's recover value is the seated ISS. -/
theorem selected_crossing_recovery {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {clock shiftValue : U64} {shift : U8}
    (matched : RowMatchesInc deviceMtu lwB lwE log nm row inc)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (maxOne : row.send.max.val ≤ row.send.iss.val + 1) (unaIss : row.send.una = row.send.iss)
    (old : TcpLayerTopRowRecovery.RowRecovery row inc)
    (oldOff : row.agreed.stamps = .Off) (recoverIss : row.congestion.recover = row.send.iss)
    (noProc : NoProc inc.proto)
    (action : x.d.action = .process) (ackOff : x.seg.header.flags.ack = false)
    (initial : x.seg.isInitialSyn = true)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok shiftValue)
    (positive : shiftValue ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after))
    (retransmitKept : after.timers.retransmit = row.timers.retransmit)
    (oursInit : ∀ s ∈ ourSyns inc.proto, s.isInitialSyn = true)
    (notFast : row.congestion.recovery ≠ .Fast) :
    TcpLayerTopRowRecovery.RowRecovery after (crossingInc inc a x more) := by
  let result := crossingInc inc a x more
  have four : HasFourTuple row.state := by rw [state]; trivial
  have send := TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match matched state sent maxOne unaIss
  have notEstablished := TcpLayerTopHandshakeSynSentCrossingFields.not_established_crossing
    (a' := a) send noProc action ackOff initial
  obtain ⟨after', selectedRun, stateAfter, _, _, _, _, _, _, _, _, issAfter, una, maximum, finAfter,
      nextAfter, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift shiftValue noAck noRst syn room
      positive shiftBound
  rw [run] at selectedRun
  obtain rfl := (Prod.mk.inj (ok_inj selectedRun)).2
  obtain ⟨_, _, _, _, _, rtt, _, retrans, _, _, _, _, _, _, _, _, _, _, _, recover, _, _,
      rxtAfter, resendAfter⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss after run
  obtain ⟨position, stall, timeouts, rtoPoint⟩ := crossing_retry_log
    (a := a) (more := more) send noProc action ackOff initial
  have timers :
    TcpLayerTopRowRecovery.RtoEst after result ∧
    TcpLayerTopRowRecovery.LastSendLe after result ∧
    (earliestRtoPosition result.agreed (entries result.log) = some (UInt32.ofNat after.send.una.val) ∧
      ordinaryRtoStallSince result.agreed (entries result.log) (UInt32.ofNat after.send.una.val) =
        some after.retrans.retry_since.val ∧
      after.retrans.retransmissions.val =
        min (retransmissionTimeouts result.agreed (entries result.log) (UInt32.ofNat after.send.una.val))
          U8.max) ∧
    (∀ rp, rtoRecoveryPoint result.agreed (entries result.log) = some rp →
      rp = UInt32.ofNat (after.congestion.recover.val + 1) ∧
      after.send.una.val ≤ after.congestion.recover.val ∧
      after.congestion.recover.val + 1 ≤ after.send.max.val) := by
    refine ⟨TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync (fun _ => four) rtt ?_,
      TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync (fun _ => four)
        (crossing_last_send_native bR bM eR eM row clock mss ws sack seg bytes shift shiftValue
          noAck noRst syn room positive shiftBound state after run) ?_, ?_, ?_⟩
    · change (rtoAfter tcpEndpointConfig.rto a (entries result.log)).estimate = _
      rw [crossingInc_entries,
        TcpLayerTopHandshakePreEstRxTrace.rtoAfter_snoc_rx_not_est tcpEndpointConfig.rto a
          (entries inc.log) x more notEstablished,
        ← TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc inc.agreed a tcpEndpointConfig.rto
          (q := entries inc.log) noProc]
    · change TcpLayerTopRowRecovery.lastTextSendAt (entries (crossingInc inc a x more).log) = _
      unfold TcpLayerTopRowRecovery.lastTextSendAt
      rw [crossingInc_entries, TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
      change ((txs (inc.proto ++ [.received x])).filter _).getLast?.map _ =
        ((txs inc.proto).filter _).getLast?.map _
      have sameTx : txs (inc.proto ++ [.received x]) = txs inc.proto := by
        simp [txs, List.filterMap_append, Event.tx?]
      rw [sameTx]
    · have before := old.retrans_origin_sync four (by rw [unaIss]; exact sent)
      have selectedUna : after.send.una = row.send.iss := una.trans unaIss
      rw [selectedUna]
      refine ⟨position, stall.trans ?_, ?_⟩
      · rw [retrans, ← unaIss]; exact before.2.1
      · rw [retrans, timeouts, ← unaIss]; exact before.2.2
    · intro rp point
      rw [rtoPoint] at point
      have bound := TcpLayerTopHandshakeSynSentEstPreLog.synSent_rtoRecoveryPoint
        old state sent maxOne unaIss rp point
      rw [recover, una, maximum, unaIss]
      exact ⟨bound, Nat.le_refl _, Nat.succ_le_of_lt sent⟩
  obtain ⟨_, _, _, marker, _, active, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state after run
  have keepMarker (off : after.agreed.stamps = .Off) : after.karn = row.karn := by
    change after.incarnation.karn = row.incarnation.karn
    rw [marker, active off]
  obtain ⟨estimate, lastSend, origin, rto⟩ := timers
  have hfh : after.retrans.first_handoff = .None := by
    rw [retrans]
    exact (old.deferred_origin four).flight_no_handoff (by rw [unaIss]; exact sent)
  have deferred : TcpLayerTopRowRecovery.DeferredOriginRowInv after result := by
    refine
      { unheld_deferred := fun _ _ _ h4 _ _ => by
          rw [una, maximum, unaIss] at h4
          exact absurd (congrArg UScalar.val h4) (Nat.ne_of_lt sent)
        flight_no_handoff := fun _ => hfh
        non_live_no_handoff := fun _ => hfh
        fin_acked_no_handoff := fun _ => hfh
        syn_prefix_sync := ?_
        idle_probe_sync := fun _ _ hd => by rw [hfh] at hd; cases hd
        idle_probe_far := TcpLayerTopRowRecovery.IdleProbeFar.of_flight
          (by rw [una, maximum, unaIss]; exact sent) }
    show ∀ pre, pre <+: entries (crossingInc inc a x more).log → ∀ o,
      deferredRtoOrigin a pre = some o → o.syn = !(sndState a (proj pre)).synAcked
    rw [crossingInc_entries]
    refine TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received a _ x more ?_
    intro pre hpre o ho
    have hnp' : NoProc (proj pre) :=
      TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefix noProc
        (by obtain ⟨r, hr⟩ := hpre; exact ⟨r, hr⟩)
    rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc inc.agreed a hnp']
      at ho
    rw [← TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ hnp']
    exact (old.deferred_origin four).syn_prefix_sync pre hpre o ho
  have r1New : TcpLayerTopRowRecovery.R1Row after result := by
    obtain ⟨-, recoveryEq, -⟩ := crossing_congestion_opened bR bM eR eM { row with now := clock }
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound after run
    obtain ⟨_, _, _, settingsEq, _⟩ :=
      TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
        mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss
        after run
    have afterNotFast : after.congestion.recovery ≠ .Fast := by
      intro h
      change after.incarnation.congestion.recovery = .Fast at h
      rw [recoveryEq] at h
      split at h <;> cases h
    have prior := old.r1.agreed_noProc a noProc
    have hy : TcpLayerTopRowRecovery.r1Pos after = UInt32.ofNat row.send.iss.val := by
      show UInt32.ofNat after.send.una.val = _; rw [una, unaIss]
    have hy0 : TcpLayerTopRowRecovery.r1Pos row = UInt32.ofNat row.send.iss.val := by
      show UInt32.ofNat row.send.una.val = _; rw [unaIss]
    have ent : entries result.log = entries inc.log ++ [Entry.received x more] :=
      crossingInc_entries inc a x more
    have protoAfter : proj (entries inc.log ++ [Entry.received x more]) = inc.proto ++ [.received x] := by
      rw [TcpLayerTopHandshakeListenSynTrace.proj_append_entry]; rfl
    have sndAfter := TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc
      (a' := a) send noProc action ackOff initial
    have sndPrior := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ noProc
    have issEq : after.send.iss = row.send.iss := issAfter
    have ext : ∀ k, sameR1Stall a (entries inc.log) (UInt32.ofNat row.send.iss.val) k
          (entries inc.log).length →
        sameR1Stall a (entries inc.log ++ [Entry.received x more]) (UInt32.ofNat row.send.iss.val) k
          (entries inc.log ++ [Entry.received x more]).length := by
      intro k st
      refine TcpLayerTopRowRecovery.sameR1Stall_snoc_keep (fun _ => ?_) ?_ ?_ ?_ st
      · rw [protoAfter, sndAfter]
        change (sndState inc.agreed inc.proto).una = (sndState a inc.proto).una
        rw [sndPrior]
      · rw [protoAfter, sndAfter]
        change outstanding (sndState a inc.proto) _ = true →
          outstanding { sndState inc.agreed inc.proto with
            wnd := some (x.seg.header.seq, x.seg.header.ack, peerWindow x.seg 0)
            effWnd := peerWindow x.seg 0
            maxWnd := max (sndState inc.agreed inc.proto).maxWnd (peerWindow x.seg 0) } _ = true
        rw [← sndPrior]
        exact id
      · intro r m h
        cases h
        exact fun hc => by rw [ackOff] at hc; cases hc.1
      · intro _
        have hpos := position
        have hst := stall
        change earliestRtoPosition a (entries (crossingInc inc a x more).log) = _ at hpos
        change ordinaryRtoStallSince a (entries (crossingInc inc a x more).log) _ = _ at hst
        rw [ent] at hpos hst
        refine ⟨hpos, hst.trans ?_⟩
        have e := TcpLayerTopHandshakeSynSentAgreedRttRules.take_ordinaryRtoStallSince a inc.agreed
          noProc (entries inc.log).length (UInt32.ofNat row.send.iss.val)
        rw [List.take_length] at e
        exact e.symm
    refine ⟨fun _ _ _ => ?_, fun _ _ _ _ nsa => ?_, fun _ => ?_, fun _ run adv on => ?_,
      fun _ _ acked _ _ => ?_⟩
    · rw [una, unaIss, recover]
      exact ⟨Nat.le_refl _, afterNotFast⟩
    · refine absurd ⟨by rw [una, unaIss, issEq], by rw [issEq, maximum]; exact sent, ?_, ?_⟩ nsa
      · rw [show result.proto = inc.proto ++ [.received x] from crossingInc_proto inc a x more]
        unfold peerSyn
        rw [List.find?_isSome]
        refine ⟨x, by rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx]; simp, ?_⟩
        have hsyn : x.seg.header.flags.syn = true := by
          unfold Segment.isInitialSyn at initial; simp at initial; exact initial.1
        simp [Segment.isSyn, hsyn, action]
      · rw [show result.proto = inc.proto ++ [.received x] from crossingInc_proto inc a x more]
        have same : ourSyns (inc.proto ++ [.received x]) = ourSyns inc.proto := by
          unfold ourSyns; rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
        rw [same, List.any_eq_false]
        intro s hs
        have hi := oursInit s hs
        unfold Segment.isInitialSyn at hi
        unfold Segment.isSynAck
        simp at hi ⊢
        exact fun _ => hi.2
    · change TcpLayerTopRowRecovery.ReportInStall a (entries result.log)
        (TcpLayerTopRowRecovery.r1Pos after)
      rw [ent, hy]
      have old0 := prior.report four
      change TcpLayerTopRowRecovery.ReportInStall a (entries inc.log)
        (TcpLayerTopRowRecovery.r1Pos row) at old0
      rw [hy0] at old0
      exact old0.append (by simp) ext
    · have run0 : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred :=
        Or.inl (by rw [unaIss]; exact sent)
      rw [retrans] at adv
      rw [show after.settings = row.settings from settingsEq] at on
      obtain ⟨k, t, st, hr, rep⟩ := prior.advised four run0 adv on
      change sameR1Stall a (entries inc.log) (TcpLayerTopRowRecovery.r1Pos row) k
        (entries inc.log).length at st
      change reached a ((entries inc.log).take k) (TcpLayerTopRowRecovery.r1Pos row) t
        (thresholds tcpEndpointConfig a ((entries inc.log).take k)
          (TcpLayerTopRowRecovery.r1Pos row)).1 = true at hr
      change (entries inc.log)[k]? = some _ at rep
      rw [hy0] at st hr
      have hk := TcpLayerTopRowRecovery.sameR1Stall_lt st
      change ∃ k t, sameR1Stall a (entries result.log) (TcpLayerTopRowRecovery.r1Pos after) k
          (entries result.log).length ∧ _ ∧ _
      rw [ent, hy]
      exact ⟨k, t, ext k st, by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hr,
        by rw [List.getElem?_append_left hk]; exact rep⟩
    · exact absurd (by rw [una, unaIss, issEq]) acked
  refine
    { r1 := r1New
      recover_cover := TcpLayerTopRowRecovery.RecoverCover.of_recover (by
        have hm : after.incarnation.send.max.val = row.incarnation.send.max.val :=
          congrArg UScalar.val maximum
        have hr : after.incarnation.congestion.recover.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val recover
        have hmo : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1 := maxOne
        show after.incarnation.send.max.val ≤ after.incarnation.congestion.recover.val + 1
        omega)
      iw_count := TcpLayerTopRowIwCount.IwCount.of_not_est (by
        change established a (crossingInc inc a x more).proto = false
        rw [crossingInc_proto]; exact notEstablished)
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_not_est (by
        change established a (crossingInc inc a x more).proto = false
        rw [crossingInc_proto]; exact notEstablished)
      newreno_sync := ?_
      limited_sync := ?_
      retrans_origin_sync := fun _ _ => origin
      rto_sync := fun _ _ => rto
      handoff_sync := ?_
      syn_resent_timeout := by
        intro impossible
        change after.incarnation.state = .SynSent at impossible
        rw [stateAfter] at impossible
        cases impossible
      karn_unsampled := crossing_karn_unsampled old.karn_unsampled state noProc oldOff keepMarker una maximum
      rto_est_sync := estimate
      last_send_sync := lastSend
      deferred_origin := fun _ => deferred
      rxt_high := fun _ hep z lo hi hz => by
        change (lossEpisode a (entries (crossingInc inc a x more).log)).1.isSome = true at hep
        change episodeRetransmitted a (entries (crossingInc inc a x more).log)
          (UInt32.ofNat z) = true at hz
        rw [crossingInc_entries] at hep hz
        obtain ⟨hep0, hz0⟩ := TcpLayerTopRowRecovery.episodeRetransmitted_snoc_nosent
          (fun _ _ h => by cases h) hz
        have np : NoProc (proj (entries inc.log)) := noProc
        rw [TcpLayerTopHandshakeSynSentAgreedCongFns.lossEpisode_eqA a inc.agreed np] at hep0
        rw [episodeRetransmitted_noProc a inc.agreed np] at hz0
        change after.incarnation.send.una.val ≤ z at lo
        change z < after.incarnation.send.max.val at hi
        rw [una] at lo
        rw [maximum] at hi
        rcases old.rxt_high four hep0 z lo hi hz0 with l | ⟨p, hp, pz, e⟩
        · left
          change z < after.incarnation.send_cold.rxt.val
          rw [show after.incarnation.send_cold.rxt = row.send_cold.rxt from rxtAfter]; exact l
        · right
          refine ⟨p, ?_, pz, ?_⟩
          · change after.incarnation.send.fin = _; rw [finAfter]; exact hp
          · change z = after.incarnation.send.una.val ∨ z = after.incarnation.send_cold.rxt.val
            rw [una, show after.incarnation.send_cold.rxt = row.send_cold.rxt from rxtAfter]
            exact e
      lost_owed := fun _ _ l => by
        change after.incarnation.resend = _ at l
        rw [resendAfter] at l
        exact absurd (old.lost_owed four (by rw [unaIss]; exact sent) l) notFast
      una_since_far := old.una_since_far.of_same (fun _ => four) (by rw [una])
        (by rw [maximum]) (by rw [retrans]) (by rw [retrans]) retransmitKept
      flight_cover := TcpLayerTopRowRecovery.flightCover_of_syn_only
        (by
          show after.incarnation.send.max.val ≤ after.incarnation.send.iss.val + 1
          rw [maximum, issAfter]; exact maxOne)
        (by
          show after.incarnation.send.iss.val ≤ after.incarnation.send.una.val
          rw [una, issAfter]; exact Nat.le_of_eq (congrArg UScalar.val unaIss).symm)
      fast_gate := crossing_fastGate bR bM eR eM row clock mss ws sack seg bytes shift shiftValue
        noAck noRst syn room positive shiftBound state unaIss (Nat.le_of_lt sent) maxOne
        old.fast_gate after run
      spec_round := by
        intro _ establishedAfter _ _
        change established a (crossingInc inc a x more).proto = true at establishedAfter
        rw [crossingInc_proto, notEstablished] at establishedAfter
        cases establishedAfter
      go_back := TcpLayerTopRowRecovery.GoBackCover.of_caught (by
        have hn : after.incarnation.send.next.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val nextAfter
        have hu : after.incarnation.send.una.val = row.incarnation.send.una.val :=
          congrArg UScalar.val una
        have w : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val unaIss
        show after.incarnation.send.next.val ≤ after.incarnation.send.una.val
        omega)
      go_back_pending := by
        intro _ z hz1 _ hz2
        have hn : after.incarnation.send.next.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val nextAfter
        have hm : after.incarnation.send.max.val = row.incarnation.send.max.val :=
          congrArg UScalar.val maximum
        have hi : after.incarnation.send.iss.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val issAfter
        change after.incarnation.send.next.val ≤ z at hz1
        change z < after.incarnation.send.max.val at hz2
        have hmo : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1 := maxOne
        have peerIn : (peerSyn (crossingInc inc a x more).proto).isSome = true := by
          rw [crossingInc_proto]
          unfold peerSyn rxs
          rw [List.filterMap_append, List.find?_append]
          cases (List.filterMap Event.rx? inc.proto).find?
              (fun r => r.seg.isSyn && r.d.action == .process) with
          | some r => rfl
          | none =>
            have hs : x.seg.isSyn = true := by
              unfold Segment.isInitialSyn at initial
              unfold Segment.isSyn
              simp only [Bool.and_eq_true] at initial
              exact initial.1
            simp [Event.rx?, hs, action]
        refine Or.inr (Or.inl ⟨by show z = after.incarnation.send.iss.val; omega, ?_, peerIn⟩)
        rw [crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx, List.any_eq_false]
        intro s hs hsa
        have hinit := oursInit s hs
        unfold Segment.isInitialSyn at hinit
        unfold Segment.isSynAck at hsa
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinit hsa
        rw [hinit.2] at hsa
        cases hsa.2
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_flight (by
        intro e
        have v : after.incarnation.send.una.val = after.incarnation.send.max.val :=
          congrArg UScalar.val e
        have hu : after.incarnation.send.una.val = row.incarnation.send.una.val :=
          congrArg UScalar.val una
        have hm : after.incarnation.send.max.val = row.incarnation.send.max.val :=
          congrArg UScalar.val maximum
        have w : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val unaIss
        have s : row.incarnation.send.iss.val < row.incarnation.send.max.val := sent
        omega)
      resent_sync := resentSync_crossing old.resent_sync four noProc issAfter una maximum
        (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resent_end bR bM eR eM row clock mss ws
          sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound after run)
        (crossing_recovery_timeout_iff bR bM eR eM { row with now := clock } mss ws sack seg bytes
          shift shiftValue noAck noRst syn room positive shiftBound after run)
        (fun y => by
          rw [TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc (a' := a) send noProc
            action ackOff initial]; rfl)
        (by
          unfold acksNew
          rw [TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc (a' := a) send noProc
              action ackOff initial,
            TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a inc.agreed _ noProc,
            TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]) }
  · intro _ _
    have same := crossing_newreno_log (a := a) (more := more) send noProc action ackOff initial
    change newRenoRecoveryEnd a (entries result.log) = _ at same
    change (∀ e, newRenoRecoveryEnd a (entries result.log) = some e → _) ∧
      (newRenoRecoveryEnd a (entries result.log) = none → _)
    rw [same, recover, una, maximum, unaIss]
    obtain ⟨someEnd, noEnd⟩ := old.newreno_sync four sent
    refine ⟨fun e h => ⟨?_, Nat.le_succ _, Or.inl (Nat.succ_le_of_lt sent)⟩, fun h => ?_⟩
    · rw [← recoverIss]
      exact (someEnd e h).1
    · have impossible := noEnd h
      rw [recoverIss, unaIss] at impossible
      omega
  · intro _ establishedAfter
    change established a (crossingInc inc a x more).proto = true at establishedAfter
    rw [crossingInc_proto, notEstablished] at establishedAfter
    cases establishedAfter
  · intro _ empty
    rw [una, maximum, unaIss] at empty
    rw [← empty] at sent
    exact (Nat.lt_irrefl _ sent).elim

#print axioms selected_crossing_recovery

end TcpLayerTopHandshakeSynSentCrossingCompose
