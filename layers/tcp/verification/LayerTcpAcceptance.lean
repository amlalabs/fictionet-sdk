import RfcAcceptance
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.User.SendWrittenUrgent
import Endpoints
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Step.User.SetUserTimeoutKeepAliveReadback
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.ArriveTextInorder
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Step.Arrive.TakeTextCap
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedSpec
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Segment.Out.SegmentOutRfc
import TcpLayer.Step.Segment.Out.RemOk
import TcpSegmentCheck
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Step.Host.PadsNothing
import TcpLayer.Step.Icmp
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc
import TcpLayer.Step.Dispatch.ListenRfc
import TcpLayer.Lemmas.SynSent.ArriveSynSentRfc
import TcpLayer.Lemmas.SynSent.ArriveTextSynAck
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Step.Congestion.CongestionStepRfc
import TcpLayer.Lemmas.Calls.FindEstablishedEnds
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Cubic.CubicNewAckCaBounds
import TcpLayer.Lemmas.Cubic.CubicNewAckNonfast
import TcpLayer.Lemmas.Cubic.CubicTargetIncreaseLeLargestWindow
import TcpLayer.Lemmas.Cubic.CubicWRfc
import TcpLayer.Step.Cubic.CubicNewAckRfc
import TcpLayer.Lemmas.NewReno.CubicTimeoutNewrenoRfc
import TcpLayer.Step.NewReno.CubicNewAckSackNewrenoRfc
import TcpLayer.Lemmas.SackEcn.EarlyFirstHoleSpec
import TcpLayer.Lemmas.SackEcn.FillSackRfc
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Step.SackEcn.ArriveOpenWithCeEceRfc
import TcpLayer.Step.SackEcn.OptionsSackRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.R1R2Thresholds
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Step.Tier1.HostOpenCollisionRfc
import TcpLayer.Step.Dispatch.FindForLowestListenerRfc
import StorageLaws
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Top.Assembly.TcpMeetsRfcOfPhases
import TcpLayer.Step.Start.TcpStartsNetDefault
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Congestion.Timeout
import TcpLayer.Effect.Congestion.Covers
import TcpLayer.Effect.Congestion.DuplicateAck
import TcpLayer.Effect.Congestion.SackWindow
import TcpLayer.Effect.Congestion.RecoveryAck
import TcpLayer.Effect.Congestion.Opened
import TcpLayer.Effect.Congestion.New
import TcpLayer.Effect.Congestion.CubicDuplicateAck
import TcpLayer.Effect.Congestion.CubicUpdateEst
import TcpLayer.Effect.Congestion.CubicIdleRestart
import TcpLayer.Effect.Congestion.CubicTimeout
import TcpLayer.Effect.Congestion.CubicOnEce
import TcpLayer.Effect.Congestion.CubicOnLoss
import TcpLayer.Effect.Congestion.CubicSsthresh
import TcpLayer.Effect.Congestion.CubicWMaxUpdate
import TcpLayer.Effect.Congestion.CubicTarget
import TcpLayer.Effect.Congestion.CubicW
import TcpLayer.Effect.Congestion.CubicKMs
import TcpLayer.Effect.Congestion.LossThreshold
import TcpLayer.Effect.Congestion.InitialWindow
import TcpLayer.Effect.Congestion.InitialWindowSegments
import TcpLayer.Effect.Congestion.LoweredBeforeData
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Congestion.IdleRestart
import TcpLayer.Effect.Congestion.NewAck
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.CubicNewAck
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.WindowField
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.FullHeaderLen
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Output.SentKarn
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.Icmp.Reading
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Arrive.PawsRejects
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Arrive.ArriveOpenWith
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Ring.Commit
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Seq.Lt32
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Tcp.Isn
import TcpLayer.Effect.Tcp.Listen
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.SynsOf
import TcpLayer.Effect.Tcp.TsOffset
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Effect.User.SynAckUnsent
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Effect.User.SendPastLimit
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Effect.Tcp.TakesPull
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.Conn.ReopenStateHasSaved
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.OweChallengeAck
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Conn.SetHopLimit
import TcpLayer.Effect.Conn.SetTos
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Effect.Conn.TakeReport
import TcpLayer.Effect.Conn.WindowOffered
import TcpLayer.Effect.Conn.WindowOfferedNearLimit
import TcpLayer.Effect.Conn.Room
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Effect.Conn.UpdateStep
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Arrive.Reset

/-! # RFC acceptance: the TCP layer

The top theorems of `layers/tcp`, each checked against the TCP spec
(`rfc/tcp`, `TcpProtoSpec`). The mutant answers wrong on a segment Table 6
accepts. See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-- An empty ACK with sequence number 0: no data, no SYN, no FIN. -/
def emptyAck : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 16, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }

#rfc_acceptance TcpLayerAcceptable.acceptable_rfc
  (witness := ⟨4294967296#u64, 0#u64, 0#u32, 0#u64, emptyAck, by decide, by decide, by decide,
    by decide, by decide, by decide, trivial⟩)
  (mutant arrive.acceptable := fun _ _ _ _ => ok false)
  (refutes := fun claim => by
    have h := claim 4294967296#u64 0#u64 0#u32 0#u64 emptyAck (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [Result.ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 1298701296620954343)


/-! ## The user calls (`TcpLayerUser`)

Rows for the witnesses and refutations: every field the default of its
type (CLOSED, no FIN), then the state and FIN each case needs. -/

deriving instance Inhabited for fictionet_core.rtt.Interval, fictionet_core.rtt.Estimate,
  fictionet_core.rtt.TcpConfig, fictionet_core.rtt.Tcp, fictionet_proto_tcp.segment.Network,
  conn.State, conn.Opened, conn.Isn, conn.Ends, conn.Bound, conn.Reset, ring.Ring, conn.Fin,
  conn.Sending, assemble.Run, assemble.Runs, conn.Receiving, conn.Scaling, conn.Stamps, conn.Sack, conn.Ecn,
  conn.Agreed, conn.Timers, congestion.Recovery,
  congestion.Repair, congestion.HyStart, congestion.Congestion, conn.Nagle, conn.KeepAlive, conn.Answered, conn.Idle, conn.Resend,
  conn.FirstHandoff, conn.RetransLimits, conn.KarnRtt, conn.ReportSwitch, conn.CloseReport, conn.IcmpReport,
  conn.Reports, conn.ChallengeLimit, conn.EcnState, conn.PartialAck, conn.SynTimestampOffer, conn.Crossing,
  conn.FirstSynAck, conn.SendCold, conn.RecvCold, congestion.Algorithm, congestion.Cubic, conn.Cc,
  conn.Settings, conn.Incarnation, conn.ReopenState, conn.Conn

/-- A row in ESTABLISHED, no CLOSE. -/
def heldRow : conn.Conn Unit Unit :=
  { (default : conn.Conn Unit Unit) with
    incarnation :=
      { (default : conn.Incarnation) with
        state := .Established,
        send := { (default : conn.Incarnation).send with fin := .None } } }

/-- A CLOSED row. -/
def closedRow : conn.Conn Unit Unit :=
  { (default : conn.Conn Unit Unit) with
    incarnation :=
      { (default : conn.Incarnation) with
        state := .Closed,
        send := { (default : conn.Incarnation).send with fin := .None } } }

/-- A row in FIN-WAIT-1 after CLOSE. -/
def closingRow : conn.Conn Unit Unit :=
  { (default : conn.Conn Unit Unit) with
    incarnation :=
      { (default : conn.Incarnation) with
        state := .FinWait1,
        send := { (default : conn.Incarnation).send with fin := .Queued } } }

/-- An active OPEN to the multicast group 224.0.0.1 (MUST-46's example
class) from 0.0.0.1, port 80. -/
def groupEnds : conn.Ends :=
  { network := .V4 1#u32 3758096385#u32, local_port := 1#u16, remote_port := 80#u16 }

def testAgreed : TcpProtoSpec.Agreed where
  sendMss := 536
  rcvShift := 0
  sndShift := 0
  tsOk := false

theorem no_refusals (net : TcpProtoSpec.Network) (a : TcpProtoSpec.Agreed) :
    TcpProtoSpec.RefusedOk (Message := Unit) net a [] := by
  intro pe h; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at h

#rfc_acceptance TcpLayerUser.calls_sockets
  (witness := ⟨Unit, Unit, heldRow, 0, ⟨by simp [heldRow], by simp [heldRow]⟩, by simp [heldRow], trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok (some .ConnectionClosing))
  (refutes := fun claim => by
    have h := (claim heldRow 0 ⟨by simp [heldRow], by simp [heldRow]⟩ (by simp [heldRow])).1
    simp only [heldRow, Sockets.afterCommand] at h
    exact absurd h (by simp))
  (pin := 4100333074937009902)

#rfc_acceptance TcpLayerUser.calls_rfc
  (witness := ⟨Unit, Unit, Unit, closedRow, .ipv4 0 0, testAgreed, [], 0, no_refusals _ _, fun _ => by decide,
    by simp [closedRow], by simp [closedRow], by simp [closedRow], by simp [closedRow],
    by simp [closedRow], [], none, trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok (some .ConnectionClosing))
  (refutes := fun claim => by
    have h := (claim closedRow (.ipv4 0 0) testAgreed ([] : List (TcpProtoSpec.Entry Unit)) 0
      (no_refusals _ _) (fun _ => by decide) (by simp [closedRow]) (by simp [closedRow]) (by simp [closedRow])
      (by simp [closedRow]) (by simp [closedRow]) [] none).1 .ConnectionClosing rfl
    have := h ([], TcpProtoSpec.Entry.refused 0 (TcpProtoSpec.UserCall.send [] false true)
      TcpProtoSpec.CallError.connectionClosing) (by simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux])
    simp at this)
  (pin := 1172022839744289661)

#rfc_acceptance TcpLayerUser.open_active_rfc
  (witness := ⟨Unit, Unit, Unit, closedRow, .ipv4 1 3758096385, testAgreed, [], 0, none, groupEnds,
    no_refusals _ _, by simp [closedRow], by simp [groupEnds], by simp [groupEnds], rfl, trivial⟩)
  (mutant user.Conn.open_active_refusal := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := (claim closedRow (.ipv4 1 3758096385) testAgreed ([] : List (TcpProtoSpec.Entry Unit))
      0 none groupEnds (no_refusals _ _) (by simp [closedRow]) (by simp [groupEnds])
      (by simp [groupEnds]) rfl).2 (Or.inl rfl) (by decide)
    simp at h)
  (pin := 15634606984468248409)

#rfc_acceptance TcpLayerUser.send_after_close_rfc
  (witness := ⟨Unit, Unit, Unit, heldRow, [], 0, [], by
      intro pe h; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at h,
    by simp, by simp [heldRow, TcpEffect.send_refusal_eq, TcpEffect.sendRefusal], trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok none)
  (refutes := fun claim => by
    have h := claim closingRow [TcpProtoSpec.Entry.user (Message := Unit) 0 .close] 0 []
      (by intro pe hpe; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at hpe; subst hpe; trivial)
      (by simp [closingRow]) rfl
    have := h ([TcpProtoSpec.Entry.user 0 .close],
      TcpProtoSpec.Entry.user 0 (TcpProtoSpec.UserCall.send [] false true))
      (by simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux])
    simp [TcpProtoSpec.Entry.closeCall] at this)
  (pin := 17523097546200571016)
/-! ## The arrival -/

/-- The send and receive buffers of the example rows: slices. -/
def asRef : core.convert.AsRef (Slice U8) (Slice U8) := ⟨fun x => ok x⟩
def asMut : core.convert.AsMut (Slice U8) (Slice U8) := ⟨fun x => ok (x, fun y => y)⟩

/-- An ACK segment with no data: sequence and acknowledgment numbers 0, the
checksum right for IPv4 between 0.0.0.0 and 0.0.0.0. -/
def ackBytes : List U8 := [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
  80#u8, 16#u8, 0#u8, 0#u8, 175#u8, 213#u8, 0#u8, 0#u8]

/-- What `rfc/tcp` decodes `ackBytes` to. -/
def ackSeg : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 0, dstPort := 0, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 16, window := 0, checksum := 0xAFD5, urgent := 0 },
    options := [], data := [] }

theorem ack_decodes : TcpProtoSpec.decode (TcpProtoSpec.Network.ipv4 (UScalar.bv (0#u32)) (UScalar.bv (0#u32)))
    ((sl ackBytes).val.map (fun b : U8 => UInt8.ofNat (UScalar.val b))) = .ok ackSeg := by
  rw [sl_val]; decide +kernel

def defRetrans : conn.RetransLimits :=
  { r2_syn_ms := 0#u64, una_since := 0#u64, retry_since := 0#u64,
    probe_since := 0#u64, probe_at := 0#u64, retransmissions := 0#u8, first_handoff := .None,
    r1_advised := false, probe_seen := false, negative_advice_owed := false }
def defKarn : conn.KarnRtt := { seq := 0#u64, sent_at := 0#u64, active := false }
def defIcmpRep : conn.IcmpReport := { active := false, ipv6 := false, kind := 0#u8, code := 0#u8 }
def defReports : conn.Reports :=
  { close := .None, urgent := false, urgent_remaining := 0#u64,
    icmp := defIcmpRep, r1 := false, abandoned := 0#u64, pending := false }
def defChallenge : conn.ChallengeLimit := { window_ms := 0#u64, count := 0#u32 }
def defAgreed : conn.Agreed :=
  { send_mss := 536#u64, receive_mss := 1460#u64, send_shift := 0#u8, receive_shift := 0#u8,
    stamps := .Off, scaling := .Off, sack := .Off, ecn := .Off }
def defEcn : conn.EcnState :=
  { enabled := .Off, ece_owed := false, cwr_owed := false, reduced_until := 0#u64, timer_hold := false }
def defSendCold : conn.SendCold :=
  { conn.SendCold.EMPTY with urgent := 0#u64, path_mss := 536#u64 }
def defCong : congestion.Congestion :=
  { cwnd := 0#u64, ssthresh := 0#u64, mss := 0#u64, duplicate_acks := 0#u64,
    recovery := .None, round_end := 0#u64, recover := 0#u64, repair := .Partial,
    hystart := congestion.HyStart.INITIAL }
def defRtt : fictionet_core.rtt.Tcp :=
  { estimate := none, rto := 0#u128, backoffs := 0#u8, short_syn_timeout := false }
def defReopen : conn.ReopenState :=
  { saved := none, from_tw := false, prev_max := 0#u64 }
/-- The run tables of the example rows: slices of rows, read and written
in place. -/
def asRefRuns : core.convert.AsRef (Slice assemble.Run) (Slice assemble.Run) := ⟨fun x => ok x⟩
def asMutRuns : core.convert.AsMut (Slice assemble.Run) (Slice assemble.Run) :=
  ⟨fun x => ok (x, fun y => y)⟩

def lawfulRuns : PoolProofs.Lawful asRefRuns asMutRuns where
  view := id
  as_ref := fun _ => rfl
  as_mut := fun _ => ⟨id, rfl, fun _ _ => rfl⟩

/-- Rows of a run table. -/
def runRows (l : List assemble.Run) (h : l.length ≤ 4294967295 := by decide) : Slice assemble.Run :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem runRows_val (l : List assemble.Run) (h : l.length ≤ 4294967295) : (runRows l h).val = l :=
  Slice.from_val _ _

/-- A table of no runs on four places. -/
def noRuns : assemble.Runs (Slice assemble.Run) :=
  { rows := runRows (List.replicate 4 { start := 0#u64, «end» := 0#u64 }), len := 0#usize,
    dropped := 0#u64 }
def defRecvCold : conn.RecvCold :=
  { consumed := 0#u64, urgent_signaled := false, early_fin := 0#u64,
    early_last := 0#usize, ts_recent_at := 0#u64,
    sack_recent := Array.repeat 4#usize 0#u64, sack_recent_len := 0#usize,
    invalid_ack_at := seq.FAR }
def defCubic : congestion.Cubic :=
  { w_max := 0#u64, cwnd_prior := 0#u64, cwnd_epoch := 0#u64, w_est := 0#u64,
    k_ms := 0#u64, t_epoch := 0#u64, epoch_active := false, fast_convergence := false,
    cwnd_cnt := 0#u64, est_rem := 0#u64 }
def defCc : conn.Cc := { cubic := defCubic }
def defSettings : conn.Settings :=
  { nagle := .On, r2_ms := 0#u64, user_timeout_ms := 0#u64, keep_alive_ms := 0#u64,
    keep_alive_intvl_ms := conn.TCP_KEEPALIVE_INTVL_MS, keep_alive_probes := conn.TCP_KEEPALIVE_PROBES,
    fin_timeout_ms := conn.TCP_FIN_TIMEOUT_MS,
    reports := .Off, tos := 0#u8, hop_limit := none, offer_timestamps := false,
    offer_ecn := .Off, ack_delay_ms := 0#u64, algorithm := .Reno,
    challenge_limit := 0#u32, challenge_interval_ms := 1000#u64 }

/-- An established row whose RCV.NXT is the position of sequence number 1
and whose receive window is closed; nothing else read. -/
def row : conn.Conn (Slice U8) (Slice assemble.Run) where
  incarnation :=
    { state := .Established
      ack_owed := false
      idle := .Off
      resend := .No
      keep_alive_owed := .No
      ts_recent := 0#u32
      cold_mask := 0#u8
      has_rx_ack_window := false
      last_rx_ack_window := 0#u16
      last_ack_sent := 4294967297#u64
      last_send := 0#u64
      ends := { network := v4, local_port := 0#u16, remote_port := 0#u16 }
      tx_base_sum := 6#u64
      tx_max_len := 65515#usize
      agreed :=
        { send_mss := 536#u64, receive_mss := 1460#u64, send_shift := 0#u8, receive_shift := 0#u8,
          stamps := .Off, scaling := .Off, sack := .Off, ecn := .Off }
      timers := { retransmit := 0#u64, persist := 0#u64, time_wait := 0#u64, ack := 0#u64, idle := 0#u64, wake := 0#u64 }
      send :=
        { iss := 4294967296#u64, una := 4294967296#u64, «next» := 4294967296#u64,
          «max» := 4294967296#u64, window := 0#u64, wl1 := 4294967296#u64, wl2 := 4294967296#u64,
          max_window := 0#u64, fin := .None }
      recv :=
        { irs := 4294967296#u64, «next» := 4294967297#u64, edge := 4294967297#u64,
          urgent := 4294967297#u64, fin := false, unacknowledged := 0#u8 }
      congestion :=
        { cwnd := 0#u64, ssthresh := 0#u64, mss := 0#u64, duplicate_acks := 0#u64,
          recovery := .None, round_end := 0#u64, recover := 0#u64, repair := .Partial,
          hystart := congestion.HyStart.INITIAL }
      rtt := { estimate := none, rto := 0#u128, backoffs := 0#u8, short_syn_timeout := false }
      min_rtt_sample := none
      rtt_config := { granularity := 0#u64, initial_rto := 0#u64, minimum := 0#u64, maximum := none }
      opened := .Active
      isn := .Seated
      probes_unanswered := 0#u8
      probe_answered := .No
      last_heard := 0#u64
      keep_alive_from := 0#u64
      last_keep_alive := 0#u64
      outstanding_since := 0#u64
      keep_alive_at := 0#u64
      user_timeout_at := 0#u64
      soft_error := none
      retrans := defRetrans
      karn := defKarn
      challenge := defChallenge
      ecn := defEcn
      send_cold := defSendCold
      recv_cold := defRecvCold
      cc := defCc
      tw_at_far := false, isn_chosen_at := 0#u64 }
  recovery_exit := none
  settings := defSettings
  next_rtt_config := fictionet_core.rtt.TcpConfig.DEFAULT
  orphaned := false
  owes := false
  changed := false
  now := 0#u64
  bound := .Any
  reset := .None
  generation := 0#u64
  reports := defReports
  reopen := defReopen
  sacked := noRuns
  send_buffer := { storage := sl [], start := 0#usize, len := 0#usize }
  recv_buffer := { storage := sl [], start := 0#usize, len := 0#usize }
  early := noRuns

/-- Outside TIME-WAIT the FIN-again check leaves the row as it is. -/
theorem time_wait_again_est {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (flags : U8) (seq : U32) (text : Usize)
    (hst : c.incarnation.state = .Established) :
    arrive.Conn.time_wait_again iR iM eR eM c flags seq text = ok c := by
  unfold arrive.Conn.time_wait_again
  rw [hst]
  simp only [bind_ok, TcpLayerArrive.has_fin, TcpLayerArrive.has_syn, uncurry_apply_pair,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [← hst]

theorem arrive_open_refuses {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (L W : U64) (hL : arrive.segment_length sg = ok L)
    (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
    (hacc : arrive.acceptable c.incarnation.recv.next W sg.seq L = ok false)
    (hseq_ne : ∀ w, seq.wire c.incarnation.recv.next = ok w → sg.seq ≠ w)
    (hp_ne : ∀ p, seq.lift_seq c.incarnation.recv.next sg.seq = ok p →
      p ≠ c.incarnation.recv.next ∧ p ≠ core.num.U64.saturating_add c.incarnation.recv.next 1#u64)
    (hB2 : c.incarnation.recv.next.val < 2 ^ 62)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hurg : (TcpProtoSpec.Flags.ofNat sg.flags.val).urg = false)
    (hstam : c.incarnation.agreed.stamps = .Off)
    (hst : c.incarnation.state = .Established) :
    ∃ r c', arrive.Conn.arrive_open iR iM eR eM c sg bytes = ok (r, c') := by
  have hgen : ∃ r c', arrive.Conn.arrive_open_general iR iM eR eM c sg bytes = ok (r, c') := by
    rw [TcpEffect.arrive_open_general_eq]
    obtain ⟨p, hp, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.incarnation.recv.next sg.seq hB2)
    obtain ⟨hne0, hne1⟩ := hp_ne p hp
    have huns : user.Conn.syn_ack_unsent iR iM eR eM c = ok false := by
      simp only [TcpEffect.syn_ack_unsent_eq, TcpEffect.synAckUnsent, hst]
    have hpaws : arrive.Conn.paws_rejects iR iM eR eM c sg = ok false := by
      rw [TcpLayerArrive.paws_rejects_eq, hrst, hstam]
      rfl
    let r : TcpEffect.OpenReads :=
      ⟨false, L, false, W, false, p, (TcpProtoSpec.Flags.ofNat sg.flags.val).syn,
        (TcpProtoSpec.Flags.ofNat sg.flags.val).ack, false⟩
    have checks : TcpEffect.OpenChecks iR iM eR eM c sg r :=
      ⟨(by rw [TcpLayerArrive.has_rst, hrst]), huns,
        hL, hpaws, hW, hacc, hp, TcpLayerArrive.has_syn _, TcpLayerArrive.has_ack _,
        (by rw [TcpLayerArrive.has_urg, hurg])⟩
    have rejected : r.rejected c.incarnation.recv.next = true := by
      simp [r, TcpEffect.OpenReads.rejected, TcpEffect.OpenReads.pawsHit,
        TcpEffect.OpenReads.zeroWindow, hne0, hne1]
    let pRes := TcpEffect.invalidAckPacedRow c (r.pacedLength c.incarnation.state)
    let challenge : conn.Conn B E := if pRes.1 then pRes.2 else TcpEffect.ackOwed pRes.2
    have hch_st : challenge.incarnation.state = .Established := by
      dsimp only [challenge, pRes, TcpEffect.invalidAckPacedRow, TcpEffect.ackOwed]
      split <;> (try split) <;> exact hst
    have same : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg = ok challenge :=
      TcpLayerArrive.crossing_arrived_inactive iR iM eR eM challenge sg (Or.inl (by rw [hch_st]; intro h; cases h))
    have tw := time_wait_again_est iR iM eR eM challenge sg.flags sg.seq sg.text hch_st
    refine ⟨.None, challenge, (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes _ _
      false _ _).mpr ?_⟩
    have pacing := TcpEffect.invalid_ack_paced_eq iR iM eR eM c (r.pacedLength c.incarnation.state)
    by_cases mask : sg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN ||| arrive.ACK
    · exact .unacceptable checks rejected pacing rfl (.crossing rfl mask same tw)
    · exact .unacceptable checks rejected pacing rfl (.outside rfl mask tw)
  unfold arrive.Conn.arrive_open
  rw [hst]
  simp only [lift, bind_ok, uncurry_apply_pair]
  have hw : seq.wire c.incarnation.recv.next = ok (UScalar.cast .U32 (c.incarnation.recv.next &&& 4294967295#u64)) :=
    TcpEffect.wire_eq _
  rw [hw, bind_ok]
  have hne : (sg.seq = UScalar.cast .U32 (c.incarnation.recv.next &&& 4294967295#u64)) = False := by
    simp [hseq_ne _ hw]
  simp only [hne, decide_false]
  cases hc_fin : c.incarnation.send.fin <;> cases hc_idle : c.incarnation.idle <;> cases hc_st : c.incarnation.agreed.stamps <;>
    simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hrew : { c with incarnation := { c.incarnation with state := .Established, idle := c.incarnation.idle, agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps }, send := { c.incarnation.send with fin := c.incarnation.send.fin } } } = c := by
      rw [← hst]
    rw [← hc_fin, ← hc_idle, ← hc_st, hrew, TcpLayerArrive.paws_rejects_fields_eq, bind_ok]
    exact hgen

theorem seg_of_ok (d : fictionet_proto_tcp.segment.Decoded) (len : Usize)
    (h : 4 * d.fields.data_offset.val ≤ len.val) : arrive.seg_of d len ⦃ _ => True ⦄ := by
  unfold arrive.seg_of
  have hd := d.fields.data_offset.hBounds
  step*
  have hi : i.val = d.fields.data_offset.val := by
    rw [i_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    apply Nat.mod_eq_of_lt
    have : d.fields.data_offset.val < 256 := by simpa using hd
    have : 256 ≤ 2 ^ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    omega
  split <;> (simp only [bind_ok]; step*)

/-- `row` takes the octets `ackBytes`: the arrival completes. -/
theorem witness_arrive : ∃ (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (reply : arrive.Reply) (c' : conn.Conn (Slice U8) (Slice assemble.Run)),
    fictionet_proto_tcp.segment.decode v4 (sl ackBytes) = ok (.Ok d) ∧
    arrive.seg_of d (Slice.len (sl ackBytes)) = ok sg ∧
    arrive.Conn.arrive_open asRef asMut asRefRuns asMutRuns row sg (sl ackBytes) = ok (reply, c') := by
  obtain ⟨r, hr, hm⟩ := TcpSegmentRfc.decode_rfc v4 (sl ackBytes)
  have hdec := ack_decodes
  simp only [v4] at hm hr ⊢
  rw [hdec] at hm
  rcases r with d | e
  · obtain ⟨hh, -⟩ := hm
    have hoff : d.fields.data_offset.val = 5 := by
      have := congrArg TcpProtoSpec.Header.dataOffset hh; simpa [ackSeg] using this.symm
    have hlen : (Slice.len (sl ackBytes)).val = 20 := by simp [sl, ackBytes]
    obtain ⟨sg, hsg, -⟩ := TcpLayerAcceptable.ok_of_spec (seg_of_ok d _ (by rw [hoff, hlen]))
    obtain ⟨gseq, gack, gfl, -, gat, gtext, -, gst⟩ := TcpLayerArrive.seg_of_facts d _ sg hsg
    rw [hlen, hoff] at gtext
    have hseq0 : sg.seq.val = 0 := by
      have := congrArg TcpProtoSpec.Header.seq hh
      simp only [ackSeg] at this
      have e := congrArg UInt32.toNat this
      rw [gseq]
      rw [TcpLayerArrive.ofNat32] at e
      have := d.fields.sequence.hBounds
      simp at this e
      omega
    have hfl : TcpProtoSpec.Flags.ofNat sg.flags.val = TcpProtoSpec.Flags.ofNat 16 := by
      have := congrArg TcpProtoSpec.Header.flags hh
      simp only [ackSeg] at this
      rw [gfl]; exact this.symm
    obtain ⟨L, hL, hLv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerArrive.segment_length_spec sg (by omega))
    rw [hfl] at hLv
    have hL0 : L.val = 0 := by rw [hLv, gtext]; decide
    obtain ⟨W, hW, hWv⟩ := TcpLayerArrive.receive_window_eq asRef asMut asRefRuns asMutRuns row
    have hW0 : W.val = 0 := by rw [hWv]; rfl
    have hacc := TcpLayerAcceptable.acceptable_rfc row.incarnation.recv.next W sg.seq L ackSeg (by decide)
      (by decide) (by rw [hW0]; decide) (by rw [hL0]; decide) (by rw [hseq0]; rfl)
      (by rw [hL0]; decide)
    rw [hW0] at hacc
    have hf : TcpProtoSpec.acceptableWith true true (UInt32.ofNat row.incarnation.recv.next.val) 0 ackSeg = false := by
      decide +kernel
    rw [hf] at hacc
    have hseq_ne : ∀ w, seq.wire row.incarnation.recv.next = ok w → sg.seq ≠ w := by
      intro w hw heq
      have h1 := TcpLayerSegmentOut.wire_val row.incarnation.recv.next w hw
      have h2 := congrArg UScalar.val heq
      rw [hseq0, h1] at h2
      simp [row] at h2
    have hp_ne : ∀ p, seq.lift_seq row.incarnation.recv.next sg.seq = ok p →
        p ≠ row.incarnation.recv.next ∧ p ≠ core.num.U64.saturating_add row.incarnation.recv.next 1#u64 := by
      intro p hp
      obtain ⟨p', hp', hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row.incarnation.recv.next sg.seq (by simp [row]))
      have hp_eq : p' = p := TcpLayerScoreboard.ok_inj (hp'.symm.trans hp)
      subst hp_eq
      rw [hseq0] at hpv
      have hlv : TcpLayerAcceptable.lifted row.incarnation.recv.next.val 0 = 4294967296 := by decide
      rw [hlv] at hpv
      have hsat : (core.num.U64.saturating_add row.incarnation.recv.next 1#u64).val = 4294967298 := by
        rw [core.num.U64.saturating_add_val_eq]; simp only [row]; scalar_tac
      constructor
      · intro h; have := congrArg UScalar.val h; simp [row] at this; omega
      · intro h; have := congrArg UScalar.val h; omega
    obtain ⟨r, c', ho⟩ := arrive_open_refuses asRef asMut asRefRuns asMutRuns row sg (sl ackBytes) L W hL hW hacc hseq_ne hp_ne
      (by simp [row]) (by rw [hfl]; decide) (by rw [hfl]; decide) rfl rfl
    exact ⟨d, sg, r, c', hr, hsg, ho⟩
  · exact hm.elim


#rfc_acceptance TcpLayerArrive.arrive_rfc
  (witness := by
    obtain ⟨d, sg, r, c', h1, h2, h3⟩ := witness_arrive
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, row, v4, sl ackBytes, ackSeg, d, sg, r, c', ack_decodes, h1, h2,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun h => by cases h), h3, trivial⟩)
  (mutant arrive.Conn.arrive_open := fun _ _ _ _ c _ _ => ok (.None, c))
  (refutes := fun claim => by
    obtain ⟨d, sg, r, c', h1, h2, -⟩ := witness_arrive
    have h := (claim asRef asMut asRefRuns asMutRuns row v4 (sl ackBytes) ackSeg d sg .None row ack_decodes h1 h2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun h => by cases h) rfl).2.1 (by decide +kernel) (by decide)
      (fun hz => by rcases hz.2.2.1 with ⟨h0, _⟩ | ⟨h0, _⟩ <;> (revert h0; decide))
    have h2 := h.2.2 (fun x => by have := x.1; simp [row] at this)
    have hpacedF : decide (row.incarnation.recv_cold.invalid_ack_at.val ≤ row.now.val ∧
        row.now.val - row.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = false := by
      simp [row, defRecvCold, seq.FAR_val]
    simp only [hpacedF, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h2
    have hcr : ∀ c0 : conn.Conn (Slice U8) (Slice assemble.Run),
        c0.incarnation.state ≠ .SynReceived →
        arrive.Conn.crossing_syn_ack_arrived asRef asMut asRefRuns asMutRuns c0 sg = ok c0 :=
      fun c0 hns => TcpLayerArrive.crossing_arrived_inactive asRef asMut asRefRuns asMutRuns c0 sg (Or.inl hns)
    have hst0 : ∀ b : Bool,
        ({ (if b = true then { row with incarnation.recv_cold.invalid_ack_at := row.now } else row) with
          incarnation.ack_owed := true, owes := true } :
          conn.Conn (Slice U8) (Slice assemble.Run)).incarnation.state ≠ .SynReceived := by
      intro b; cases b <;> (intro h; simp [row] at h)
    rw [hcr _ (hst0 _), ite_self] at h2
    have := congrArg conn.Conn.owes (TcpLayerArrive.ok_inj h2)
    simp [row] at this)
  (pin := 7816128633278299488)

/-! ## The segment out -/

def rowA : conn.Conn (Slice U8) (Slice assemble.Run) where
  incarnation :=
    { state := .Established
      ack_owed := true
      idle := .Off
      resend := .No
      keep_alive_owed := .No
      ts_recent := 0#u32
      cold_mask := 0#u8
      has_rx_ack_window := false
      last_rx_ack_window := 0#u16
      last_ack_sent := 4294967297#u64
      last_send := 0#u64
      ends := { network := v4, local_port := 0#u16, remote_port := 0#u16 }
      tx_base_sum := 6#u64
      tx_max_len := 65515#usize
      agreed :=
        { send_mss := 536#u64, receive_mss := 1460#u64, send_shift := 0#u8, receive_shift := 0#u8,
          stamps := .Off, scaling := .Off, sack := .Off, ecn := .Off }
      timers := { retransmit := 0#u64, persist := 0#u64, time_wait := 0#u64, ack := 0#u64, idle := 0#u64, wake := 0#u64 }
      send :=
        { iss := 4294967296#u64, una := 4294967297#u64, «next» := 4294967297#u64,
          «max» := 4294967297#u64, window := 0#u64, wl1 := 4294967296#u64, wl2 := 4294967296#u64,
          max_window := 0#u64, fin := .None }
      recv :=
        { irs := 4294967296#u64, «next» := 4294967297#u64, edge := 4294967297#u64,
          urgent := 4294967297#u64, fin := false, unacknowledged := 0#u8 }
      congestion :=
        { cwnd := 0#u64, ssthresh := 0#u64, mss := 0#u64, duplicate_acks := 0#u64,
          recovery := .None, round_end := 0#u64, recover := 0#u64, repair := .Partial,
          hystart := congestion.HyStart.INITIAL }
      rtt := { estimate := none, rto := 0#u128, backoffs := 0#u8, short_syn_timeout := false }
      min_rtt_sample := none
      rtt_config := { granularity := 0#u64, initial_rto := 0#u64, minimum := 0#u64, maximum := none }
      opened := .Active
      isn := .Seated
      probes_unanswered := 0#u8
      probe_answered := .No
      last_heard := 0#u64
      keep_alive_from := 0#u64
      last_keep_alive := 0#u64
      outstanding_since := 0#u64
      keep_alive_at := 0#u64
      user_timeout_at := 0#u64
      soft_error := none
      retrans := defRetrans
      karn := defKarn
      challenge := defChallenge
      ecn := defEcn
      send_cold := defSendCold
      recv_cold := defRecvCold
      cc := defCc
      tw_at_far := false, isn_chosen_at := 0#u64 }
  recovery_exit := none
  settings := defSettings
  next_rtt_config := fictionet_core.rtt.TcpConfig.DEFAULT
  orphaned := false
  owes := true
  changed := false
  now := 0#u64
  bound := .Any
  reset := .None
  generation := 0#u64
  reports := defReports
  reopen := defReopen
  sacked := noRuns
  send_buffer := { storage := sl [], start := 0#usize, len := 0#usize }
  recv_buffer := { storage := sl [], start := 0#usize, len := 0#usize }
  early := noRuns

def rowT : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { rowA with incarnation := { rowA.incarnation with state := .TimeWait } }

def ackPlan : output.Plan := { flags := 16#u8, seq := 4294967297#u64, text := 0#u64 }

theorem plan_T : output.Conn.plan asRef asMut asRefRuns asMutRuns rowT = ok (.Segment ackPlan) := by
  have same : TcpEffect.ackPlan rowT = ackPlan := by
    unfold TcpEffect.ackPlan
    simp [rowT, rowA, ackPlan, arrive.ACK_eq]
  rw [← same]
  exact (TcpEffect.plan_effect _ _ _ _ _ _).mpr
    (.ack (by simp [TcpEffect.AckOnly, rowT])
      ((TcpEffect.plan_ack_effect _ _ _ _ _ _).mpr
        (.owed (by simp [rowT, rowA]) (by simp [TcpEffect.BeforeSync, rowT])))
      (TcpEffect.segment_or_nothing_eq _))

theorem sat_sub_val (a b : U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  obtain ⟨r, hr, hv⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec a b)
  rw [TcpEffect.sub0_eq] at hr
  rw [← TcpLayerArrive.ok_inj hr] at hv
  exact hv

theorem window_offered_near_limit_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (room : U64)
    (hsh : c.incarnation.agreed.receive_shift.val < 64)
    (hn : c.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) :
    conn.Conn.window_offered_near_limit iR iM eR eM c room ⦃ _ => True ⦄ := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  rw [hlim] at hn
  (rewrite [conn.Conn.window_offered_near_limit_eq]; simp only [TcpEffect.min64_eq, TcpEffect.lesser]; rewrite [seq.LIMIT_eq])
  step*
  split <;> (simp only [lift, bind_ok]; step*)

theorem window_field_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (f : U8) (st : Slice U8)
    (hst : iR.as_ref c.recv_buffer.storage = ok st) (hl : c.recv_buffer.len.val ≤ st.length)
    (hsh : c.incarnation.agreed.receive_shift.val < 64)
    (hk : c.incarnation.recv.edge.val - c.incarnation.recv.next.val + c.incarnation.agreed.send_mss.val ≤ U64.max)
    (hn : c.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) :
    output.Conn.window_field iR iM eR eM c f ⦃ _ => True ⦄ := by
  have hwo_spec : conn.Conn.window_offered iR iM eR eM c ⦃ _ => True ⦄ := by
    simp only [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq, conn.Conn.room_eq,
      TcpEffect.room_query_eq, conn.Conn.update_step_eq, TcpEffect.capacity_eq hst, TcpEffect.sub0_eq]
    simp only [bind_ok, hst]
    obtain ⟨rm, hrm, -⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.sub_spec (x := Slice.len st) (y := c.recv_buffer.len)
        (by simpa [Slice.len_val] using hl))
    rw [hrm, bind_ok]
    simp only [bind_ok]
    split
    · simp only [WP.spec_ok]
    · obtain ⟨half, hhalf, -⟩ := TcpLayerAcceptable.ok_of_spec
        (core.num.Usize.div_ceil.spec (Slice.len st) 2#usize (by decide))
      rw [hhalf, bind_ok]
      simp only [lift, bind_ok]
      obtain ⟨step, hstep, hstepv⟩ :=
        TcpEffect.min64_exists (UScalar.cast .U64 half) c.incarnation.agreed.send_mss
      rw [hstep, bind_ok]
      have hkept_val : (core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val =
          c.incarnation.recv.edge.val - c.incarnation.recv.next.val :=
        sat_sub_val c.incarnation.recv.edge c.incarnation.recv.next
      have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      have hu64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
      obtain ⟨sum, hsum, -⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next)
          (y := step) (by
            have : step.val ≤ c.incarnation.agreed.send_mss.val := by
              rw [hstepv]; exact Nat.min_le_right _ _
            rw [hkept_val, hmax64]; rw [hu64] at hk; omega))
      rw [hsum, bind_ok]
      split
      · obtain ⟨i2, hi2, hi2v, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
        have hsz64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
          rw [UScalar.size_def]; simp [UScalarTy.numBits]
        have hi2_val : i2.val = 2147483648 := by rw [hi2v, hsz64]; decide
        have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
        obtain ⟨i3, hi3, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.sub_spec (x := seq.LIMIT) (y := i2) (by rw [hi2_val, hlim_val]; decide))
        rw [hi2, bind_ok, hi3, bind_ok]
        split
        · exact window_offered_near_limit_ok iR iM eR eM c (UScalar.cast .U64 rm) hsh hn
        · simp only [WP.spec_ok]
      · simp only [WP.spec_ok]
  obtain ⟨offered, hwo, -⟩ := TcpLayerAcceptable.ok_of_spec hwo_spec
  by_cases hsyn : (f &&& arrive.SYN) = 0#u8
  · obtain ⟨shifted, hsh_ok, -⟩ := TcpLayerAcceptable.ok_of_spec
      (U64.ShiftRight_spec offered c.incarnation.agreed.receive_shift hsh)
    have hw : output.Conn.window_field iR iM eR eM c f =
        ok (UScalar.cast .U16 (TcpEffect.lesser shifted 65535#u64)) :=
      (TcpEffect.window_field_effect iR iM eR eM c f _).mpr
        (.scaled hsyn hwo hsh_ok (TcpEffect.min64_eq shifted 65535#u64))
    rw [hw]
    simp only [WP.spec_ok]
  · have hw : output.Conn.window_field iR iM eR eM c f =
        ok (UScalar.cast .U16 (TcpEffect.lesser offered 65535#u64)) :=
      (TcpEffect.window_field_effect iR iM eR eM c f _).mpr
        (.syn hsyn hwo (TcpEffect.min64_eq offered 65535#u64))
    rw [hw]
    simp only [WP.spec_ok]

theorem options_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (f : U8) (has_text : Bool)
    (hs : c.incarnation.agreed.stamps = .Off) (hsk : c.incarnation.agreed.sack = .Off) (hf : f &&& arrive.SYN = 0#u8) :
    output.Conn.options iR iM eR eM c f has_text = fictionet_proto_tcp.segment.Summary.absent := by
  have hstamps : TcpEffect.optionsStampsOn c = false := by
    unfold TcpEffect.optionsStampsOn
    rw [hs]
  have hsynOnly : TcpEffect.optionsSynOnly f = false := by
    unfold TcpEffect.optionsSynOnly
    simp [hf]
  have hbase : TcpEffect.OptionsBase iR iM eR eM c f TcpEffect.optionsAbsent :=
    .no_timestamps (TcpLayerUser.syn_timestamp_offer_readback iR iM eR eM c)
      (by simp [hstamps, hsynOnly])
  have hnot_syn : ((f &&& arrive.SYN) != 0#u8) = false := by simp [hf]
  have hrun : TcpEffect.OptionsRun iR iM eR eM c f has_text TcpEffect.optionsAbsent := by
    by_cases htry : TcpEffect.optionsTrySack c f = true
    · refine .sack_zero_cap hnot_syn hbase htry
        (TcpEffect.sack_blocks_cap_eq iR iM eR eM c has_text) ?_
      have hval : (TcpEffect.sackBlocksCapValue c has_text).val = 0 := by
        rw [TcpEffect.sackBlocksCapValue_val]
        simp [TcpEffect.sackBlocksCapNat, hsk]
      have hzero : TcpEffect.sackBlocksCapValue c has_text = 0#usize := UScalar.eq_of_val_eq hval
      intro hgt
      rw [hzero] at hgt
      exact absurd hgt (Nat.lt_irrefl _)
    · exact .no_sack hnot_syn hbase (Bool.eq_false_iff.mpr htry)
  have habs : ok TcpEffect.optionsAbsent = fictionet_proto_tcp.segment.Summary.absent := by
    unfold TcpEffect.optionsAbsent fictionet_proto_tcp.segment.Summary.absent
    rfl
  rw [← habs]
  exact (TcpEffect.options_effect iR iM eR eM c f has_text TcpEffect.optionsAbsent).mpr hrun

theorem needs_full_header_T :
    output.Conn.needs_full_header asRef asMut asRefRuns asMutRuns rowT ackPlan = ok false := by
  rw [TcpEffect.needs_full_header_val]
  simp only [rowT, rowA, ackPlan, arrive.SYN_eq, conn.COLD_TX_eq, Result.ok.injEq]
  decide

theorem build_T : ∃ w, output.Conn.build asRef asMut asRefRuns asMutRuns rowT ackPlan =
    ok (some { plan := ackPlan, header := 20#usize, window := w }) := by
  obtain ⟨w, hw, -⟩ := TcpLayerAcceptable.ok_of_spec
    (window_field_ok asRef asMut asRefRuns asMutRuns rowT ackPlan.flags (sl []) rfl (by simp [rowT, rowA])
      (by simp [rowT, rowA]) (by simp only [rowT, rowA]; scalar_tac) (by simp [rowT, rowA, seq.LIMIT_eq]))
  refine ⟨w, ?_⟩
  have h3 : UScalar.cast UScalarTy.Usize (0#u64 : U64) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have hhdr : TcpEffect.buildFastHeader rowT.incarnation.agreed.stamps = 20#usize := by
    simp [rowT, rowA, TcpEffect.buildFastHeader]
  have hcap : TcpEffect.buildFastCap rowT.incarnation.agreed.stamps = 65495#usize := by
    simp [rowT, rowA, TcpEffect.buildFastCap]
  have hrun : TcpEffect.BuildRun asRef asMut asRefRuns asMutRuns rowT ackPlan
      (some { plan := ackPlan, header := 20#usize, window := w }) :=
    hhdr ▸ TcpEffect.BuildRun.fast hw needs_full_header_T
      (by rw [hcap]; simp only [ackPlan, h3]; decide)
  exact (TcpEffect.build_effect asRef asMut asRefRuns asMutRuns rowT ackPlan _).mpr hrun

theorem write_T (w : U16) : ∃ out',
    output.Conn.write asRef asMut asRefRuns asMutRuns rowT { plan := ackPlan, header := 20#usize, window := w }
      (sl (List.replicate 20 0#u8)) = ok (true, out') := by
  let b : output.Built := { plan := ackPlan, header := 20#usize, window := w }
  let buf : Slice U8 := sl (List.replicate 20 0#u8)
  have h3 : (UScalar.cast UScalarTy.Usize (0#u64 : U64)) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have htxt : TcpEffect.writeText b = 0#usize := h3
  have h4 : (20#usize : Usize) + 0#usize = ok 20#usize := by
    obtain ⟨z, hz, hzv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 20#usize) (y := 0#usize) (by scalar_tac))
    rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hzv))
  have hlen_ok : b.header + TcpEffect.writeText b = ok 20#usize := by
    change (20#usize : Usize) + TcpEffect.writeText b = ok 20#usize
    rw [htxt]; exact h4
  have hlen_eq : Slice.len buf = 20#usize := by
    apply UScalar.eq_of_val_eq; simp [buf, sl]
  have hack_flag : (b.plan.flags &&& arrive.ACK != 0#u8) = true := by
    simp only [b, ackPlan, arrive.ACK_eq]; decide
  have hwire_ack : seq.wire rowT.incarnation.recv.next = ok 1#u32 := by
    rewrite [TcpEffect.wire_eq]; simp only [rowT, rowA]
    exact congrArg ok (by decide)
  have hack_run : TcpEffect.OutputWriteAck rowT b.plan 1#u32 := .ack hack_flag hwire_ack
  have hts_run : TcpEffect.OutputWriteTimestamps asRef asMut asRefRuns asMutRuns rowT none :=
    .off (by simp [rowT, rowA])
  have hwire_seq : seq.wire b.plan.seq = ok 1#u32 := by
    rewrite [TcpEffect.wire_eq]; simp only [b, ackPlan]
    exact congrArg ok (by decide)
  obtain ⟨⟨s1, back⟩, hs1, -, hs1l, hback⟩ := TcpLayerAcceptable.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 20#usize }
      buf (by simp [buf, sl, Slice.length]))
  have hs1_idx : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) buf { «end» := b.header } = ok (s1, back) := by
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]; exact hs1
  have hs1len : s1.length = 20 := by simpa using hs1l
  have hbeg_ok : ∃ sum s2, fictionet_proto_tcp.segment.begin_established 6#u64 65515#usize 0#u16 0#u16
      1#u32 1#u32 16#u8 w none s1 0#usize = ok (some sum, s2) := by
    unfold fictionet_proto_tcp.segment.begin_established
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_ok, lift]
    have hne : (Slice.len s1 != 20#usize || decide (65515#usize < 20#usize)) = false := by
      have hlen : Slice.len s1 = 20#usize := UScalar.eq_of_val_eq (by simpa using hs1len)
      rw [hlen]; decide
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : (65515#usize : Usize) - 20#usize = ok 65495#usize := by
      obtain ⟨z, hz, hzv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.sub_spec (x := 65515#usize) (y := 20#usize) (by decide))
      rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hzv))
    rw [hsub, bind_ok]
    have hlt0 : ¬ (65495#usize : Usize) < 0#usize := by decide
    simp only [hlt0, ↓reduceIte]
    have hfrom16 : ∀ x : U16, (core.convert.num.FromU64U16.from x).val = x.val :=
      core.convert.num.FromU64U16.from_val_eq
    have hfrom32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val :=
      core.convert.num.FromU64U32.from_val_eq
    have hfrom8 : ∀ x : U8, (core.convert.num.FromU64U8.from x).val = x.val :=
      core.convert.num.FromU64U8.from_val_eq
    have hw_lt : w.val < 65536 := by scalar_tac
    have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hsz64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
      rw [UScalar.size_def]; simp [UScalarTy.numBits]
    obtain ⟨w1, hw1, hw1v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU64U16.from 0#u16) 48#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hw1_0 : w1.val = 0 := by rw [hw1v, hfrom16, hsz64]; decide
    obtain ⟨w2, hw2, hw2v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU64U16.from 0#u16) 32#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hw2_0 : w2.val = 0 := by rw [hw2v, hfrom16, hsz64]; decide
    have h11 : (20#usize : Usize) / 4#usize = ok 5#usize := by
      obtain ⟨z, hz, hzv⟩ := UScalar.div_spec 20#usize (y := 4#usize) (by decide)
      rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hzv))
    obtain ⟨a1, ha1, ha1v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := w1) (y := w2) (by rw [hw1_0, hw2_0, hmax64]; omega))
    obtain ⟨a2, ha2, -⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := a1) (y := core.convert.num.FromU64U32.from 1#u32) (by rw [ha1v, hw1_0, hw2_0, hfrom32, hmax64]; decide))
    obtain ⟨h1s, hh1s, hh1v⟩ := TcpLayerAcceptable.ok_of_spec (TcpSegmentRfc.put64_spec s1 0#usize a2 (by simp [hs1len]))
    have hh1l : h1s.length = 20 := by
      show h1s.val.length = 20
      rw [hh1v, TcpSegmentRfc.wr_length _ _ _ (by simp [Wire.beBytes, Slice.length] at *; omega)]; exact hs1len
    obtain ⟨b1, hb1, hb1v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU64U32.from 1#u32) 32#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hb1_v : b1.val = 4294967296 := by rw [hb1v, hfrom32, hsz64]; decide
    have h5u64 : (UScalar.cast UScalarTy.U64 (5#usize : Usize)).val = 5 := by rw [TcpLayerArrive.cast_usize_u64]; rfl
    obtain ⟨b2, hb2, hb2v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U64 (5#usize : Usize)) 28#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hb2_v : b2.val = 1342177280 := by rw [hb2v, h5u64, hsz64]; decide
    obtain ⟨b3, hb3, hb3v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := b1) (y := b2) (by rw [hb1_v, hb2_v, hmax64]; omega))
    obtain ⟨b4, hb4, hb4v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU64U8.from 16#u8) 16#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hb4_v : b4.val = 1048576 := by rw [hb4v, hfrom8, hsz64]; decide
    obtain ⟨b5, hb5, hb5v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := b3) (y := b4) (by rw [hb3v, hb1_v, hb2_v, hb4_v, hmax64]; omega))
    obtain ⟨b6, hb6, -⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := b5) (y := core.convert.num.FromU64U16.from w) (by rw [hb5v, hb3v, hb1_v, hb2_v, hb4_v, hfrom16, hmax64]; omega))
    obtain ⟨h2s, hh2s, hh2v⟩ := TcpLayerAcceptable.ok_of_spec (TcpSegmentRfc.put64_spec h1s 8#usize b6 (by simp [hh1l]))
    have hh2l : h2s.length = 20 := by
      show h2s.val.length = 20
      rw [hh2v, TcpSegmentRfc.wr_length _ _ _ (by simp [Wire.beBytes, Slice.length] at *; omega)]; exact hh1l
    obtain ⟨h3s, hh3s, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpSegmentRfc.put32_spec h2s 16#usize 0#u32 (by simp [hh2l]))
    have h20u64 : (UScalar.cast UScalarTy.U64 (20#usize : Usize)).val = 20 := by rw [TcpLayerArrive.cast_usize_u64]; rfl
    obtain ⟨c1, hc1, hc1v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 6#u64) (y := UScalar.cast .U64 (20#usize : Usize)) (by rw [h20u64, hmax64]; decide))
    obtain ⟨c2, hc2, hc2v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c1) (y := core.convert.num.FromU64U32.from 1#u32) (by rw [hc1v, h20u64, hfrom32, hmax64]; decide))
    obtain ⟨c3, hc3, hc3v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c2) (y := core.convert.num.FromU64U32.from 1#u32) (by rw [hc2v, hc1v, h20u64, hfrom32, hmax64]; decide))
    obtain ⟨c4, hc4, hc4v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U64 (5#usize : Usize)) 12#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hc4_v : c4.val = 20480 := by rw [hc4v, h5u64, hsz64]; decide
    obtain ⟨c5, hc5, hc5v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c4) (y := core.convert.num.FromU64U8.from 16#u8) (by rw [hc4_v, hfrom8, hmax64]; decide))
    obtain ⟨c6, hc6, hc6v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c3) (y := c5) (by rw [hc3v, hc2v, hc1v, hc5v, h20u64, hfrom32, hc4_v, hfrom8, hmax64]; decide))
    obtain ⟨c7, hc7, -⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c6) (y := core.convert.num.FromU64U16.from w) (by rw [hc6v, hc3v, hc2v, hc1v, hc5v, h20u64, hfrom32, hc4_v, hfrom8, hfrom16, hmax64]; simp; omega))
    obtain ⟨sm, hsm, -⟩ := TcpLayerAcceptable.ok_of_spec (CodecMeaning.of_total_spec c7)
    simp only [hw1, hw2, ha1, ha2, hh1s, hb1, h11, hb2, hb3, hb4, hb5, hb6, hh2s, hh3s, h4,
      hc1, hc2, hc3, hc4, hc5, hc6, hc7, bind_ok]
    exact ⟨sm, h3s, by
      show (do let i33 ← fictionet_codec.checksum.Internet.of_total c7; ok (some i33, h3s)) = ok (some sm, h3s)
      rw [hsm, bind_ok]⟩
  obtain ⟨sum, s2, hbeg⟩ := hbeg_ok
  have hbeg' : fictionet_proto_tcp.segment.begin_established
      rowT.incarnation.tx_base_sum rowT.incarnation.tx_max_len
      rowT.incarnation.ends.local_port rowT.incarnation.ends.remote_port
      1#u32 1#u32 b.plan.flags b.window none s1 (TcpEffect.writeText b) = ok (some sum, s2) := by
    rw [htxt]
    simpa only [rowT, rowA, b, ackPlan] using hbeg
  have hhdr_run : TcpEffect.OutputWriteHeader asRef asMut asRefRuns asMutRuns rowT b buf (some sum, back s2) :=
    .established needs_full_header_T hack_run hts_run hwire_seq hs1_idx hbeg'
  have hbl : (back s2).length = 20 := by
    show (back s2).val.length = 20
    have hb' : ∀ s', (back s').val = buf.val.setSlice! 0 s'.val := hback
    rw [hb', List.length_setSlice!]; simp [buf, sl]
  obtain ⟨⟨s5, back2⟩, hs5, -, hs5l, -⟩ := TcpLayerAcceptable.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 20#usize } (back s2)
      (by simp [hbl]))
  have hs5_idx : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) (back s2) { «end» := b.header } = ok (s5, back2) := by
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]; exact hs5
  obtain ⟨v, hv, -⟩ := TcpLayerAcceptable.ok_of_spec (CodecMeaning.value_spec sum)
  obtain ⟨s6, hs6, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpSegmentRfc.put16_spec s5 16#usize v (by simp only at hs5l; rw [hs5l]; simp))
  have hseal : fictionet_proto_tcp.segment.seal s5 sum = ok s6 := by
    unfold fictionet_proto_tcp.segment.seal
    rw [hv, bind_ok, hs6]
  have htail_run : TcpEffect.OutputWriteTail asRef asMut asRefRuns asMutRuns rowT b (back s2) sum (back2 s6) :=
    .empty_text htxt hs5_idx hseal
  refine ⟨back2 s6, ?_⟩
  exact (TcpEffect.output_write_effect asRef asMut asRefRuns asMutRuns rowT b buf (true, back2 s6)).mpr
    (.written hlen_ok hlen_eq hhdr_run htail_run)

/-- The plan, header and octets of `rowT`'s ACK, which complete. -/
theorem witness_out : ∃ (b : output.Built) (out' : Slice U8),
    output.Conn.build asRef asMut asRefRuns asMutRuns rowT ackPlan = ok (some b) ∧
    output.Conn.write asRef asMut asRefRuns asMutRuns rowT b (sl (List.replicate 20 0#u8)) = ok (true, out') := by
  obtain ⟨w, hb⟩ := build_T
  obtain ⟨out', hw⟩ := write_T w
  exact ⟨{ plan := ackPlan, header := 20#usize, window := w }, out', hb, hw⟩

theorem pseudo_const_v4_zero : fictionet_proto_tcp.segment.pseudo_const v4 = ok 6#u64 := by
  unfold fictionet_proto_tcp.segment.pseudo_const v4 fictionet_proto_tcp.segment.PROTOCOL
  simp only [lift, bind_ok]
  have h1 : UScalar.cast UScalarTy.U64 (0#u32 : U32) = 0#u64 := UScalar.eq_of_val_eq (by simp)
  have h2 : UScalar.cast UScalarTy.U64 (6#u8 : U8) = 6#u64 := UScalar.eq_of_val_eq (by simp)
  rw [h1, h2]
  obtain ⟨a, ha, hav⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 0#u64) (y := 0#u64) (by scalar_tac))
  have ha0 : a = 0#u64 := UScalar.eq_of_val_eq (by simpa using hav)
  rw [ha, ha0, bind_ok]
  obtain ⟨b, hb, hbv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 0#u64) (y := 6#u64) (by scalar_tac))
  rw [hb]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hbv))

theorem rowT_hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const rowT.ends.network = ok pc ∧
    rowT.tx_base_sum.val = pc.val + rowT.ends.local_port.val + rowT.ends.remote_port.val :=
  ⟨6#u64, pseudo_const_v4_zero, by simp [rowT, rowA, conn.Conn.tx_base_sum, conn.Conn.ends]⟩

theorem rowT_hml : fictionet_proto_tcp.segment.max_segment_len rowT.ends.network = ok rowT.tx_max_len := by
  simp [rowT, rowA, v4, fictionet_proto_tcp.segment.max_segment_len]

/-- `rowT` owes no lost segment, so `segment_out_rfc` asks nothing of its
scoreboard. -/
theorem rowT_not_lost : rowT.resend = conn.Resend.Lost →
    ∃ lw : PoolProofs.Lawful asRefRuns asMutRuns,
      TcpProtoSpec.SackRecovery.Apart
        (List.map (fun r : assemble.Run => (r.start.val, r.end.val))
          (List.take rowT.sacked.len.val (lw.view rowT.sacked.rows).val)) ∧
      ∀ r ∈ List.map (fun r : assemble.Run => (r.start.val, r.end.val))
          (List.take rowT.sacked.len.val (lw.view rowT.sacked.rows).val),
        r.2 ≤ rowT.send.max.val := by
  intro h
  simp [rowT, rowA] at h

/-- The scoreboard facts `segment_out_rfc` asks for while lost segments
are owed hold together: on the example connection of
`TcpLayerSackRecovery` (`resend = Lost`, one run `[12, 20)`, `max = 24`),
where `plan_lost` answers a segment. -/
theorem lost_hypothesis_holds (c0 : conn.Conn (Slice U8) (Slice assemble.Run)) :
    (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).resend = conn.Resend.Lost ∧
    (∃ pl, output.Conn.plan_lost TcpLayerSackRecovery.bufRef TcpLayerSackRecovery.bufMut
      TcpLayerSackRecovery.runsRef TcpLayerSackRecovery.runsMut
      (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64) = ok (some pl)) ∧
    ∃ lw : PoolProofs.Lawful TcpLayerSackRecovery.runsRef TcpLayerSackRecovery.runsMut,
      TcpProtoSpec.SackRecovery.Apart
        (List.map (fun r : assemble.Run => (r.start.val, r.end.val))
          (List.take (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).sacked.len.val
            (lw.view (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).sacked.rows).val)) ∧
      ∀ r ∈ List.map (fun r : assemble.Run => (r.start.val, r.end.val))
          (List.take (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).sacked.len.val
            (lw.view (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).sacked.rows).val),
        r.2 ≤ (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).send.max.val :=
  ⟨rfl, TcpLayerSackRecovery.witness_plan_lost c0, TcpLayerSackRecovery.runsLawful,
    TcpLayerSackRecovery.ex_apart c0 _ _,
    fun r hr => (TcpLayerSackRecovery.ex_within c0 _ _ r hr).2⟩

#rfc_acceptance TcpLayerSegmentOut.segment_out_rfc
  (witness := by
    obtain ⟨b, out', hb, hw⟩ := witness_out
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, rowT, ackPlan, b, sl (List.replicate 20 0#u8), out',
      by decide, by decide, by decide, by decide, rowT_hsum, rowT_hml, ⟨sl [], rfl⟩,
      rowT_not_lost, plan_T, hb, hw, trivial⟩)
  (mutant output.Conn.write := fun _ _ _ _ _ _ out => ok (true, out))
  (refutes := fun claim => by
    obtain ⟨b, out', hb, -⟩ := witness_out
    obtain ⟨s, hs, -⟩ := claim asRef asMut asRefRuns asMutRuns rowT ackPlan b
      (sl (List.replicate 20 0#u8)) (sl (List.replicate 20 0#u8)) (by decide) (by decide)
      (by decide) (by decide) rowT_hsum rowT_hml ⟨sl [], rfl⟩ rowT_not_lost plan_T hb rfl
    revert hs
    simp [rowT, rowA, v4, TcpProtoSpec.decode, TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt,
      TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 4703123016148842895)

#rfc_acceptance TcpLayerSegmentOut.segment_written_rfc
  (witness := by
    obtain ⟨b, out', hb, hw⟩ := witness_out
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, rowT, ackPlan, b, sl (List.replicate 20 0#u8), out',
      by decide, by decide, by decide, rowT_hsum, rowT_hml, ⟨sl [], rfl⟩, hb, hw, trivial⟩)
  (mutant output.Conn.write := fun _ _ _ _ _ _ out => ok (true, out))
  (refutes := fun claim => by
    obtain ⟨b, out', hb, -⟩ := witness_out
    obtain ⟨s, hs, -⟩ := claim asRef asMut asRefRuns asMutRuns rowT ackPlan b (sl (List.replicate 20 0#u8))
      (sl (List.replicate 20 0#u8)) (by decide) (by decide) (by decide)
      rowT_hsum rowT_hml ⟨sl [], rfl⟩ hb rfl
    revert hs
    simp [rowT, rowA, v4, TcpProtoSpec.decode, TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt,
      TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 9364833413816587069)

/-! ## The host (`TcpLayerHost`) -/

/-- A datagram IP hands up with no verdict against it: unicast, no
directed broadcast or anycast source. -/
def plainDatagram : fictionet_interface_datagrams.Datagram (Slice U8) :=
  { packet := Slice.new U8, start := 0#u32, «end» := 0#u32,
    specific := .Destination, link := .Unicast, reply_allowed := true,
    directed_broadcast := false, source_directed_broadcast := false, from_outside := true,
    source_anycast := false }

/-- A SYN with no options, ports 1 and 2. -/
def synSeg : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 2, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }

/-- MUST-57's example: a SYN from 0.0.0.1 to the multicast group
224.0.0.1 (this host's address in it is a group). -/
def toGroup : fictionet_proto_tcp.segment.Network := .V4 1#u32 3758096385#u32

#rfc_acceptance TcpLayerHost.syn_ignored_rfc
  (witness := ⟨plainDatagram, toGroup, 2#u8, synSeg, rfl, trivial⟩)
  (mutant syn_ignored := fun _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨syns, -, h⟩ := claim plainDatagram toGroup 2#u8 synSeg rfl
    simp [plainDatagram, toGroup, synSeg, TcpProtoSpec.discardsSyn,
      TcpProtoSpec.Network.localGroup] at h
    revert h
    decide)
  (pin := 8268774384660577185)

/-! ## ICMP errors (`TcpLayerIcmp`) -/

def quenchMsg : fictionet_interface_datagrams.IcmpMessage :=
  { kind := 4#u8, code := 0#u8, rest := Std.Array.repeat 4#usize 0#u8 }

def quenchControl : StackBoundary.Control where
  ipv6 := false
  source := []
  destination := []
  hopLimit := 64
  fragmentHeader := false
  header := []
  specDest := none
  bytes := [4, 0, 0, 0]

def quenchErr : TcpProtoSpec.IcmpError Unit where
  control := quenchControl
  protocol := 6
  originalHeader := []
  quoted := []
  message := ()

theorem quench_reading : icmp.reading quenchMsg false = ok .Quench := by
  exact (TcpEffect.reading_effect quenchMsg false .Quench).mpr (.quench (kind := rfl))

theorem quench_kept :
    icmp.Conn.icmp_error_with_quote asRef asMut asRefRuns asMutRuns row quenchMsg false 0#u32 0#u16 0#u16 =
      ok (.Kept, row) := by
  exact (TcpEffect.icmp_error_with_quote_effect _ _ _ _ _ _ _ _ _ _ _).mpr (.quench quench_reading)

#rfc_acceptance TcpLayerIcmp.icmp_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, Unit, row, row, quenchMsg, false, 0#u32,
    0#u16, 0#u16, .Kept, quenchErr, rfl, rfl, rfl, quench_kept, trivial⟩)
  (mutant icmp.Conn.icmp_error_with_quote := fun _ _ _ _ c _ _ _ _ _ => ok (.Abort, c))
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns row row quenchMsg false 0#u32 0#u16 0#u16 .Abort quenchErr
      rfl rfl rfl rfl).1
      (by decide)
    exact absurd h.1 (by simp))
  (pin := 9373571900211478045)

/-! ## Host dispatch, CLOSED and LISTEN (`TcpLayerDispatch`) -/

def asRefOwed : core.convert.AsRef (Slice Owed) (Slice Owed) := ⟨fun x => ok x⟩
def asMutOwed : core.convert.AsMut (Slice Owed) (Slice Owed) := ⟨fun x => ok (x, fun y => y)⟩

def lawfulOwed : PoolProofs.Lawful asRefOwed asMutOwed where
  view := id
  as_ref := fun _ => rfl
  as_mut := fun _ => ⟨id, rfl, fun _ _ => rfl⟩

def sliceRows : fictionet_core.layer.Rows (Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run)))) (conn.Conn (Slice U8) (Slice assemble.Run)) where
  count := fun rs => ok (Slice.len rs)
  row := fun rs i => ok (rs.val[i.val]?.join)
  row_mut := fun rs i => ok (rs.val[i.val]?.join, fun _ => rs)

def testMem : memory.Memory Unit (Slice U8) (Slice assemble.Run) (Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run)))) (Slice Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := asRef
  coreconvertAsMutSelf_BufferSliceU8Inst := asMut
  coreconvertAsRefSelf_RunsSliceRunInst := asRefRuns
  coreconvertAsMutSelf_RunsSliceRunInst := asMutRuns
  fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst := sliceRows
  fictionet_corelayerPlacesSelf_RowsConnInst.place := fun rs _ x => ok (.Err x, rs)
  fictionet_corelayerPlacesSelf_RowsConnInst.take := fun rs _ => ok (none, rs)
  coreconvertAsRefSelf_OwedSliceOwedInst := asRefOwed
  coreconvertAsMutSelf_OwedSliceOwedInst := asMutOwed

def owedRst : Owed where
  ends := { network := v4, local_port := 2#u16, remote_port := 1#u16 }
  seq := 0#u32
  ack := 0#u32
  flags := arrive.RST
  tos := 0#u8
  hop_limit := none
  ts_present := false
  ts_val := 0#u32
  ts_ecr := 0#u32

def zeroSack : fictionet_proto_tcp.segment.SackBlock := { left := 0#u32, right := 0#u32 }

def emptySummary : fictionet_proto_tcp.segment.Summary where
  mss := none
  window_scale := none
  timestamps := none
  sack_permitted := .No
  sack := Std.Array.repeat 4#usize zeroSack
  sack_len := 0#u8

def emptyBuilt : output.Built where
  plan := { flags := 0#u8, seq := 0#u64, text := 0#u64 }
  header := 20#usize
  window := 0#u16

def sl1 {α : Type} (x : α) : Slice α := Slice.from [x] (by simp; scalar_tac)

@[simp] theorem sl1_val {α : Type} (x : α) : (sl1 x).val = [x] := Slice.from_val _ _

def testHost : Tcp Unit (Slice U8) (Slice assemble.Run) (Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run)))) (Slice Owed) where
  rows := sl1 (some row)
  owed := sl1 owedRst
  owed_start := 0#usize
  owed_len := 1#usize
  key := Std.Array.repeat 32#usize 0#u8
  generation := 0#u64
  turn := 0#usize
  prepared := .Nothing
  built := emptyBuilt
  reports_owed := false
  advice_owed := false
  too_big := none
  deferred_mask := 0#u8
  deferred_at := seq.FAR
  clock := 0#u64

def ackSegR : arrive.Seg where
  seq := 0#u32
  ack := 0#u32
  flags := 16#u8
  window := 0#u16
  urgent := 0#u16
  «at» := 20#usize
  text := 0#usize
  stamps := none

def plainAckArr : TcpProtoSpec.Arrival where
  segment := emptyAck

def rstSeg : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 4, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }

def plainRstArr : TcpProtoSpec.Arrival where
  segment := rstSeg

def listenRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with incarnation := { row.incarnation with state := .Listen } }

def dummyDecoded : fictionet_proto_tcp.segment.Decoded where
  fields :=
    { source_port := 1#u16, destination_port := 2#u16, sequence := 0#u32, acknowledgment := 0#u32,
      data_offset := 5#u8, reserved := 0#u8, flags := 16#u8, window := 0#u16,
      checksum := 0#u16, urgent := 0#u16 }
  options := emptySummary

theorem ack_reset_for : arrive.reset_for ackSegR = ok (.Reset 0#u32) := by
  unfold arrive.reset_for
  rw [TcpLayerArrive.has_rst, bind_ok]
  have h1 : (TcpProtoSpec.Flags.ofNat ackSegR.flags.val).rst = false := by decide
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [TcpLayerArrive.has_ack, bind_ok]
  have h2 : (TcpProtoSpec.Flags.ofNat ackSegR.flags.val).ack = true := by decide
  rw [h2]
  rfl

theorem listen_ack_reply :
    fictionet_layer_tcp.listen asRef asMut asRefRuns asMutRuns listenRow (Array.repeat 32#usize 0#u8)
      dummyDecoded.options.mss dummyDecoded.options.window_scale dummyDecoded.options.sack_permitted
      ackSegR row.ends 0#u64 =
      ok (.Reset 0#u32, listenRow) := by
  simp only [TcpEffect.listen_eq]
  rw [TcpLayerArrive.has_rst, bind_ok]
  have h1 : (TcpProtoSpec.Flags.ofNat ackSegR.flags.val).rst = false := by decide
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [TcpLayerArrive.has_ack, bind_ok]
  have h2 : (TcpProtoSpec.Flags.ofNat ackSegR.flags.val).ack = true := by decide
  rw [h2]
  rfl

#rfc_acceptance TcpLayerDispatch.write_reset_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    lawfulOwed, testHost, sl (List.replicate 20 0#u8), ackSegR, emptyAck, .Reset 0#u32,
    by simp [testHost, lawfulOwed, sl1], by simp [testHost, lawfulOwed, sl1],
    by simp [testHost], by simp [sl, Slice.length], by simp [testHost, lawfulOwed, sl1, owedRst],
    rfl, rfl, by decide,
    by simp [ackSegR, emptyAck], by simp [ackSegR], by decide, ack_reset_for,
    ⟨by simp [testHost, lawfulOwed, sl1, owedRst, emptyAck],
     by simp [testHost, lawfulOwed, sl1, owedRst, emptyAck]⟩,
    ⟨by simp [testHost, lawfulOwed, sl1, owedRst],
     by simp [testHost, lawfulOwed, sl1, owedRst],
     by simp [testHost, lawfulOwed, sl1, owedRst]⟩, trivial⟩)
  (mutant Tcp.write_reset := fun _ s out => ok (s, out))
  (refutes := fun claim => by
    obtain ⟨s', out', r, hwr, henc, -⟩ := claim (mem := testMem) lawfulOwed testHost
      (sl (List.replicate 20 0#u8)) ackSegR emptyAck (.Reset 0#u32)
      (by simp [testHost, lawfulOwed, sl1]) (by simp [testHost, lawfulOwed, sl1])
      (by simp [testHost]) (by simp [sl, Slice.length]) (by simp [testHost, lawfulOwed, sl1, owedRst])
      rfl rfl (by decide)
      (by simp [ackSegR, emptyAck]) (by simp [ackSegR]) (by decide) ack_reset_for
      ⟨by simp [testHost, lawfulOwed, sl1, owedRst, emptyAck],
       by simp [testHost, lawfulOwed, sl1, owedRst, emptyAck]⟩
      ⟨by simp [testHost, lawfulOwed, sl1, owedRst],
       by simp [testHost, lawfulOwed, sl1, owedRst],
       by simp [testHost, lawfulOwed, sl1, owedRst]⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hwr)
    have hdec := henc.1
    revert hdec
    simp [testHost, lawfulOwed, sl1, owedRst, v4, sl, TcpProtoSpec.decode, TcpProtoSpec.parseHeader,
      TcpProtoSpec.byteAt, TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 10369394438824469696)

#rfc_acceptance TcpLayerDispatch.closed_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    lawfulOwed, ackSegR, plainAckArr, by decide, rfl, rfl, by decide,
    by simp [ackSegR, plainAckArr, emptyAck], by simp [ackSegR], trivial⟩)
  (mutant arrive.reset_for := fun _ => ok .None)
  (refutes := fun claim => by
    obtain ⟨rep, hrep, hnone, -⟩ := claim (mem := testMem) lawfulOwed ackSegR plainAckArr
      (by decide) rfl rfl (by decide) (by simp [ackSegR, plainAckArr, emptyAck]) (by simp [ackSegR])
    have e := TcpLayerArrive.ok_inj hrep
    subst e
    have hcl := hnone rfl
    simp [TcpProtoSpec.ClosedOk, TcpProtoSpec.discardsSyn, plainAckArr, emptyAck] at hcl
    exact absurd hcl (by decide))
  (pin := 16467752239363339914)

private theorem dummy_ack_segment : arrive.seg_of dummyDecoded 20#usize = ok ackSegR := by
  have offset : (UScalar.cast .Usize (5#u8) : Usize) = 5#usize := by
    apply UScalar.eq_of_val_eq
    rw [U8.cast_Usize_val_eq]
    scalar_tac
  have header : (4#usize * 5#usize : Result Usize) = ok 20#usize := by
    obtain ⟨size, run, value⟩ := TcpLayerAcceptable.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 5#usize) (by scalar_tac))
    have same : size = 20#usize := by scalar_tac
    simpa only [same] using run
  have text : (20#usize - 20#usize : Result Usize) = ok 0#usize := by
    obtain ⟨size, run, value⟩ := TcpLayerAcceptable.ok_of_spec (Usize.sub_spec (x := 20#usize) (y := 20#usize) (by scalar_tac))
    have same : size = 0#usize := by scalar_tac
    simpa only [same] using run
  simp [arrive.seg_of, dummyDecoded, emptySummary, ackSegR, offset, header, text, Std.lift, Std.bind_ok]

#rfc_acceptance TcpLayerDispatch.listen_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, listenRow,
    Array.repeat 32#usize 0#u8, dummyDecoded, ackSegR, row.ends, 0#u64,
    plainAckArr, .Reset 0#u32, listenRow, 20#usize, by decide, rfl,
    ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩, dummy_ack_segment, listen_ack_reply, trivial⟩)
  (mutant fictionet_layer_tcp.listen := fun _ _ _ _ r _ _ _ _ _ _ _ => ok (.None, r))
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns listenRow (Array.repeat 32#usize 0#u8)
      dummyDecoded ackSegR row.ends 0#u64 plainAckArr .None listenRow 20#usize (by decide) rfl
      ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩ dummy_ack_segment rfl).2.1 (by decide) (by decide)
    exact absurd h.1 (by simp))
  (pin := 10917545658442106769)

theorem testHost_count : testMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count testHost.rows = ok 1#usize := by
  simp only [testMem, sliceRows, testHost, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [sl1]

#rfc_acceptance TcpLayerDispatch.find_dispatch_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    testHost, [some row], v4, 0#u16, 0#u16, row.ends, rfl, plainRstArr, by decide, 1#usize,
    testHost_count, rfl,
    fun _ _ => by simp [testMem, sliceRows, testHost, sl1], trivial⟩)
  (mutant Tcp.find_for := fun _ _ _ _ _ => ok none)
  (refutes := fun claim => by
    obtain ⟨res, hfind, hpost⟩ := claim (mem := testMem) testHost [some row] v4 0#u16 0#u16 row.ends rfl
      plainRstArr (by decide) 1#usize testHost_count rfl
      (fun _ _ => by simp [testMem, sliceRows, testHost, sl1])
    have e := TcpLayerArrive.ok_inj hfind
    subst e
    have hd := hpost none (by
      simp only [TcpProtoSpec.ClosedOk, plainRstArr, rstSeg]
      have : (TcpProtoSpec.Flags.ofNat 4).rst = true := by decide
      simp [this])
    exact hd.1 (by simp [row]))
  (pin := 12638948198415117190)

/-! ## SYN-SENT arrival (`TcpLayerSynSent`) -/

def synSentRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        state := .SynSent,
        send :=
          { row.incarnation.send with
            iss := 4294967296#u64, una := 4294967296#u64,
            «next» := 4294967297#u64, «max» := 4294967297#u64 } } }

def testLocalCfg : TcpProtoSpec.LocalConfig where
  mmsR := 1460
  rcvBuff := 65535
  rcvShiftWanted := 0
  clock := { ticks := id, offset := 0 }
  isnClock := fun t => 250 * t
  isnOffset := fun _ _ _ => 0
  rfc5961Rst := false
  rfc5961Syn := false
  rfc5961Ack := false
  maxSndWndCap := none

def synTx : TcpProtoSpec.Tx where
  t := 0
  bytes := []
  seg := synSeg
  ect := false
  loc := { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false }

def synSentLog : List TcpProtoSpec.Event := [.sent synTx]

def badAckRx : TcpProtoSpec.Rx where
  t := 1
  bytes := []
  arrival := plainAckArr
  d :=
    { rcvNxt := 0, rcvWnd := 0, inWindow := true, tsVal := none, invalidate := false,
      verdict := .accept, action := .replyRst, ceHonored := false }

theorem syn_sent_bad_ack :
    arrive.Conn.arrive_syn_sent asRef asMut asRefRuns asMutRuns synSentRow dummyDecoded.options.mss
      dummyDecoded.options.window_scale dummyDecoded.options.sack_permitted ackSegR (sl []) 0#u8 =
      ok (.Reset 0#u32, { synSentRow with owes := true }) := by
  obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec synSentRow.incarnation.send.una ackSegR.ack (by decide))
  have hp_eq : p = 4294967296#u64 := UScalar.eq_of_val_eq (by rw [hpv]; decide)
  subst hp_eq
  exact (TcpEffect.arrive_syn_sent_effect asRef asMut asRefRuns asMutRuns synSentRow
    dummyDecoded.options.mss dummyDecoded.options.window_scale dummyDecoded.options.sack_permitted
    ackSegR (sl []) 0#u8 (.Reset 0#u32, { synSentRow with owes := true })).mpr
    (.unacceptable_ack (by decide +kernel) hp (Or.inl (by decide)) ack_reset_for)

private theorem syn_sent_no_timestamp_offer :
    conn.Conn.syn_timestamp_offer asRef asMut asRefRuns asMutRuns synSentRow ≠ ok true := by
  rw [TcpLayerUser.syn_timestamp_offer_readback]
  intro offered
  have equal := TcpLayerArrive.ok_inj offered
  revert equal
  decide +kernel

private theorem syn_sent_no_unsent_echo :
    arrive.Conn.echoes_unsent asRef asMut asRefRuns asMutRuns synSentRow ackSegR.stamps =
      ok (testLocalCfg.checkSynSentTsEcho &&
        TcpProtoSpec.synSentUnsentEcho testLocalCfg synSentLog badAckRx) := by
  rw [TcpEffect.echoes_unsent_eq]
  change ok (TcpEffect.echoesUnsent synSentRow ackSegR.stamps) = ok false
  congr 1
  simp [TcpEffect.echoesUnsent, TcpEffect.echoesUnsentAt, ackSegR]

#rfc_acceptance TcpLayerSynSent.arrive_syn_sent_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, synSentRow,
    { synSentRow with owes := true },
    dummyDecoded, ackSegR, sl [], 0#u8, .Reset 0#u32, testLocalCfg, testAgreed, synSentLog, badAckRx,
    by decide, by decide, rfl, rfl, rfl, by decide, by decide, rfl, by decide, by decide, by decide,
    rfl, rfl, by decide, by simp [ackSegR, badAckRx, plainAckArr, emptyAck], by simp [ackSegR],
    20#usize, ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩, dummy_ack_segment, by decide, by decide,
    (fun offered => (syn_sent_no_timestamp_offer offered).elim),
    (fun _ => syn_sent_no_unsent_echo),
    syn_sent_bad_ack, trivial⟩)
  (mutant arrive.Conn.arrive_syn_sent := fun _ _ _ _ c _ _ _ _ _ _ => ok (.None, { c with owes := true }))
  (refutes := fun claim => by
    obtain ⟨act, hact, _, hrst, _, _⟩ := claim asRef asMut asRefRuns asMutRuns synSentRow { synSentRow with owes := true }
      dummyDecoded ackSegR (sl []) 0#u8 .None testLocalCfg testAgreed synSentLog badAckRx
      (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
      rfl rfl (by decide) (by simp [ackSegR, badAckRx, plainAckArr, emptyAck]) (by simp [ackSegR])
      20#usize ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩ dummy_ack_segment (by decide) (by decide)
      (fun offered => (syn_sent_no_timestamp_offer offered).elim)
      (fun _ => syn_sent_no_unsent_echo) rfl
    have h1 : TcpProtoSpec.rstEchoAccepted testLocalCfg testAgreed synSentLog
        { badAckRx with d := { badAckRx.d with action := act } } = true := by
      cases act <;> decide
    have hp : TcpProtoSpec.phase testAgreed synSentLog = .synSent := by decide
    have hcond : ({ badAckRx with d := { badAckRx.d with action := act } }.seg.header.flags.ack = true ∧
        (TcpProtoSpec.le32 { badAckRx with d := { badAckRx.d with action := act } }.seg.header.ack
            ((TcpProtoSpec.sndState testAgreed synSentLog).iss.getD 0) = true ∨
         TcpProtoSpec.lt32 (TcpProtoSpec.sndState testAgreed synSentLog).nxt
            { badAckRx with d := { badAckRx.d with action := act } }.seg.header.ack = true)) := by
      cases act <;> decide
    have hr : ({ badAckRx with d := { badAckRx.d with action := act } }.seg.header.flags.rst = false) := by
      cases act <;> decide
    unfold TcpProtoSpec.ActionOk at hact
    simp only [h1, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hp, hcond, hr] at hact
    have reset := (hrst hact).1
    rw [ack_reset_for] at reset
    have impossible := TcpLayerArrive.ok_inj reset
    cases impossible)
  (pin := 17250811999845032214)

/-! ## Congestion control (`TcpLayerCongestion`) -/

def testCong : congestion.Congestion where
  cwnd := 4380#u64
  ssthresh := 65535#u64
  mss := 1460#u64
  duplicate_acks := 0#u64
  recovery := .None
  round_end := 0#u64
  recover := 0#u64
  repair := .Partial
  hystart := congestion.HyStart.INITIAL

/-- `seq.min64` on numbers. -/
theorem min64_lit {a b c : U64} (h : min a.val b.val = c.val) : seq.min64 a b = ok c := by
  rw [TcpEffect.min64_eq]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [TcpEffect.lesser_val]; exact h))

/-- `seq.max64` on numbers. -/
theorem max64_lit {a b c : U64} (h : max a.val b.val = c.val) : seq.max64 a b = ok c := by
  rw [TcpEffect.max64_eq]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [TcpEffect.greater_val]; exact h))

theorem iw_1460 : congestion.initial_window 1460#u64 = ok 4380#u64 :=
  (TcpEffect.Congestion.initial_window_effect _ _).mpr (.medium (by decide) (by decide) (by decide))

theorem lt_10000 : congestion.loss_threshold 10000#u64 1460#u64 = ok 5000#u64 :=
  (TcpEffect.Congestion.loss_threshold_effect _ _ _).mpr
    ⟨2920#u64, by decide, max64_lit (by rw [TcpEffect.Congestion.halfFlight_val]; decide)⟩

#rfc_acceptance TcpLayerCongestion.initial_window_rfc
  (witness := ⟨1460#u64, 4380#u64, iw_1460, trivial⟩)
  (mutant congestion.initial_window := fun _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim 1460#u64 0#u64 rfl
    revert h
    decide)
  (pin := 16388505137126944867)

#rfc_acceptance TcpLayerCongestion.loss_threshold_rfc
  (witness := ⟨10000#u64, 1460#u64, 5000#u64, lt_10000, trivial⟩)
  (mutant congestion.loss_threshold := fun _ _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim 10000#u64 1460#u64 0#u64 rfl
    revert h
    decide)
  (pin := 11173796154144585851)

#rfc_acceptance TcpLayerCongestion.congestion_step_rfc
  (witness := ⟨Unit, testAgreed, testCong, trivial⟩)
  (mutant congestion.timeout := fun c _ _ _ => ok { c with cwnd := 100000#u64 })
  (refutes := fun claim => by
    let txSyn : TcpProtoSpec.Tx :=
      { t := 0, bytes := [], seg := synSeg, ect := false, dontFragment := false,
        pathProbeLimit := none,
        loc := { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false } }
    let sm : TcpProtoSpec.SendMore :=
      { diffserv := 0, ttl := 64, sourceRoute := none,
        localAddress := .v4 0#32 }
    have h := (claim testAgreed testCong).2.2.1 0#u64 0#u64 { testCong with cwnd := 100000#u64 } false
      ([TcpProtoSpec.Entry.sent (Message := Unit) txSyn sm, TcpProtoSpec.Entry.timerExpired 1])
      1 rfl (by decide) (by decide) (by decide) rfl
    have hcwnd := h.2.1
    revert hcwnd
    decide)
  (pin := 3793818586243282033)

/-! ## Ingress dispatch and reset egress (`TcpLayerCalls`) -/

theorem take_empty_dropped :
    Tcp.take testMem testHost v4 (sl []) .Taken 0#u64 = ok (.Dropped, testHost) := by
  have clock : Tcp.step_clock testMem testHost 0#u64 = ok (0#u64, testHost) :=
    TcpLayerStepClock.step_clock_at_clock testMem rfl
  have decode : fictionet_proto_tcp.segment.decode_received v4 (sl []) = ok (.Err .TooShort) := by
    simp [fictionet_proto_tcp.segment.decode_received, fictionet_proto_tcp.segment.FIXED_LEN, sl]
  have general := TcpLayerTakeGeneral.of_run testMem (syns := .Taken) (ce := false) (.dropped clock decode)
  simpa [TcpEffect.Tcp.take_eq, clock, sl] using general

theorem plain_syns_of : syns_of plainDatagram = ok .Taken := by
  simp [TcpEffect.syns_of_eq, plainDatagram]

theorem row_cache : ∀ r, some r ∈ [some row] → r.state = .Established →
    (∃ pc, fictionet_proto_tcp.segment.pseudo_const r.ends.network = ok pc ∧
      r.tx_base_sum.val = pc.val + r.ends.local_port.val + r.ends.remote_port.val) ∧
    fictionet_proto_tcp.segment.max_segment_len r.ends.network = ok r.tx_max_len := by
  intro r hr _
  simp only [List.mem_singleton, Option.some.injEq] at hr
  subst hr
  exact ⟨⟨6#u64, pseudo_const_v4_zero, by simp [row, conn.Conn.tx_base_sum, conn.Conn.ends]⟩,
    by simp [row, v4, conn.Conn.tx_max_len, conn.Conn.ends, fictionet_proto_tcp.segment.max_segment_len]⟩

#rfc_acceptance TcpLayerCalls.take_dispatch_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    lawfulOwed, testHost, testHost, [some row], 1#usize, plainDatagram, v4, sl [], .Taken, 0#u64,
    .Dropped, testHost_count, rfl, fun _ _ => by simp [testMem, sliceRows, testHost, sl1],
    fun _ _ => ⟨fun _ => testHost.rows, by simp [testMem, sliceRows, testHost, sl1], rfl⟩,
    row_cache, by change TcpLayerCalls.UnicastDestination plainDatagram v4; unfold TcpLayerCalls.UnicastDestination; decide, plain_syns_of, take_empty_dropped, trivial⟩)
  (mutant Tcp.take := fun _ s _ _ _ _ => ok (.Closed, s))
  (refutes := fun claim => by
    have h := claim (mem := testMem) lawfulOwed testHost testHost [some row] 1#usize
      plainDatagram v4 (sl []) .Taken 0#u64 .Closed testHost_count rfl
      (fun _ _ => by simp [testMem, sliceRows, testHost, sl1])
      (fun _ _ => ⟨fun _ => testHost.rows, by simp [testMem, sliceRows, testHost, sl1], rfl⟩)
      row_cache (by change TcpLayerCalls.UnicastDestination plainDatagram v4; unfold TcpLayerCalls.UnicastDestination; decide) plain_syns_of rfl
    rcases h with ⟨_, hdrop, _, _⟩ | ⟨_, hacc, _⟩
    · cases hdrop
    · have h20 := hacc.1; simp [TcpProtoSpec.fixedHeaderLen, sl] at h20)
  (pin := 1238365311304287263)

#rfc_acceptance TcpLayerCalls.prepare_emit_reset_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    lawfulOwed, testHost, 0#u64, sl (List.replicate 20 0#u8), ackSegR, emptyAck, .Reset 0#u32,
    by simp [testHost, lawfulOwed, sl1], by simp [testHost, lawfulOwed, sl1],
    by simp [testHost], rfl, by simp [sl, Slice.length], by simp [testHost, lawfulOwed, sl1, owedRst], rfl, rfl, by decide,
    by simp [ackSegR, emptyAck], by simp [ackSegR], by decide, ack_reset_for,
    ⟨by simp [testHost, lawfulOwed, sl1, owedRst, emptyAck],
     by simp [testHost, lawfulOwed, sl1, owedRst, emptyAck]⟩,
    ⟨by simp [testHost, lawfulOwed, sl1, owedRst],
     by simp [testHost, lawfulOwed, sl1, owedRst],
     by simp [testHost, lawfulOwed, sl1, owedRst]⟩, trivial⟩)
  (mutant Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit :=
    fun _ s _ out => ok (s, out))
  (refutes := fun claim => by
    obtain ⟨-, hdr, s1, -, -, -, -, s2, out', r, hemit, -, henc, -⟩ :=
      claim (mem := testMem) lawfulOwed testHost 0#u64 (sl (List.replicate 20 0#u8)) ackSegR
        emptyAck (.Reset 0#u32) (by simp [testHost, lawfulOwed, sl1])
        (by simp [testHost, lawfulOwed, sl1]) (by simp [testHost]) rfl (by simp [sl, Slice.length])
        (by simp [testHost, lawfulOwed, sl1, owedRst])
        rfl rfl (by decide) (by simp [ackSegR, emptyAck]) (by simp [ackSegR]) (by decide)
        ack_reset_for
        ⟨by simp [testHost, lawfulOwed, sl1, owedRst, emptyAck],
         by simp [testHost, lawfulOwed, sl1, owedRst, emptyAck]⟩
        ⟨by simp [testHost, lawfulOwed, sl1, owedRst],
         by simp [testHost, lawfulOwed, sl1, owedRst],
         by simp [testHost, lawfulOwed, sl1, owedRst]⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hemit)
    have hdec := henc.1
    revert hdec
    simp [testHost, lawfulOwed, sl1, owedRst, v4, sl, TcpProtoSpec.decode, TcpProtoSpec.parseHeader,
      TcpProtoSpec.byteAt, TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 15223273445238779344)

/-! ## RFC 9438 fixed-point CUBIC congestion control (`TcpLayerCubic`) -/

theorem sat_add_u64_eq (a b c : U64) (h : min 18446744073709551615 (a.val + b.val) = c.val) :
    core.num.U64.saturating_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U64.saturating_add_val_eq, UScalar.max_def]
  simpa [UScalarTy.numBits] using h

theorem sat_sub_u64_eq (a b c : U64) (h : a.val - b.val = c.val) :
    core.num.U64.saturating_sub a b = c := by
  apply UScalar.eq_of_val_eq
  rw [sat_sub_val]; exact h

/-- `seq.sub0` on numbers. -/
theorem sub0_lit {a b prev : U64} (h : a.val - b.val = prev.val) : seq.sub0 a b = ok prev := by
  simp only [TcpEffect.sub0_eq]
  rw [sat_sub_u64_eq a b prev h]

def testCubicCong : congestion.Congestion where
  cwnd := 146000#u64
  ssthresh := 102200#u64
  mss := 1460#u64
  duplicate_acks := 0#u64
  recovery := .None
  round_end := 0#u64
  recover := 0#u64
  repair := .Partial
  hystart := congestion.HyStart.INITIAL

def testCubic : congestion.Cubic where
  w_max := 146000#u64
  cwnd_prior := 146000#u64
  cwnd_epoch := 102200#u64
  w_est := 102200#u64
  k_ms := 4217#u64
  t_epoch := 1000#u64
  epoch_active := true
  fast_convergence := true
  cwnd_cnt := 0#u64
  est_rem := 0#u64

theorem cubic_k_ms_zero_wit :
    congestion.cubic_k_ms 1000#u64 1000#u64 1460#u64 = ok 0#u64 :=
  (TcpEffect.Congestion.cubic_k_ms_effect _ _ _ _).mpr (.zero (.inl (by decide)))

theorem cubic_w_at_zero_wit :
    congestion.cubic_w 14600#u64 0#u64 1460#u64 0#u64 = ok 14600#u64 :=
  (TcpEffect.Congestion.cubic_w_effect _ _ _ _ _).mpr
    (.atOrAfterK (d := 0#u64) (by decide) (min64_lit (by rw [TcpEffect.Congestion.timeDiff_val]; decide))
      (by decide) (by decide)
      (by
        rw [sat_add_u64_eq 14600#u64 _ 14600#u64 (by rw [TcpEffect.Congestion.cubicOffsetBytes_val]; decide)]
        exact min64_lit (by decide)))

theorem cubic_target_zero_wit :
    congestion.cubic_target 14600#u64 14600#u64 0#u64 1460#u64 0#u64 0#u64 = ok 14600#u64 :=
  (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mpr
    (.within (upper := 21900#u64)
      (by rw [sat_add_u64_eq 0#u64 0#u64 0#u64 (by decide)]; exact cubic_w_at_zero_wit)
      (min64_lit (by rw [TcpEffect.Congestion.targetCeilingRaw_val, U64.max_eq]; decide)) (by decide) (by decide))

theorem cubic_w_max_update_wit :
    congestion.cubic_w_max_update 146000#u64 146000#u64 false = ok 146000#u64 := by
  rw [TcpEffect.Congestion.cubic_w_max_update_eq]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [TcpEffect.Congestion.wMaxUpdated_val]; decide))

/-- `W_max` with fast convergence when `cwnd` is at `W_max`: unchanged. -/
theorem cubic_w_max_update_fast_wit :
    congestion.cubic_w_max_update 146000#u64 146000#u64 true = ok 146000#u64 := by
  rw [TcpEffect.Congestion.cubic_w_max_update_eq]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [TcpEffect.Congestion.wMaxUpdated_val]; decide))

theorem cubic_ssthresh_wit :
    congestion.cubic_ssthresh 146000#u64 1460#u64 = ok 102200#u64 :=
  (TcpEffect.Congestion.cubic_ssthresh_effect _ _ _).mpr
    ⟨2920#u64, by decide, max64_lit (by rw [TcpEffect.Congestion.scaledBeta_val]; decide)⟩

theorem loss_threshold_146000 :
    congestion.loss_threshold 146000#u64 1460#u64 = ok 73000#u64 :=
  (TcpEffect.Congestion.loss_threshold_effect _ _ _).mpr
    ⟨2920#u64, by decide, max64_lit (by rw [TcpEffect.Congestion.halfFlight_val]; decide)⟩

def cubicLossAfter : congestion.Cubic :=
  { testCubic with
    w_max := 146000#u64, cwnd_prior := 146000#u64, epoch_active := false,
    cwnd_cnt := 0#u64, est_rem := 0#u64 }

def cubicTimeoutAfter : congestion.Cubic :=
  { testCubic with
    w_max := 0#u64, k_ms := 0#u64, epoch_active := false,
    cwnd_cnt := 0#u64, est_rem := 0#u64 }

theorem cubic_on_loss_wit :
    congestion.cubic_on_loss testCubicCong testCubic 146000#u64 =
      ok ({ testCubicCong with cwnd := 102200#u64, ssthresh := 102200#u64 }, cubicLossAfter) :=
  (TcpEffect.Congestion.cubic_on_loss_effect _ _ _ _).mpr
    ⟨146000#u64, 102200#u64, cubic_w_max_update_fast_wit, cubic_ssthresh_wit, rfl⟩

theorem cubic_on_ece_wit :
    congestion.cubic_on_ece testCubicCong testCubic 146000#u64 =
      ok ({ testCubicCong with cwnd := 102200#u64, ssthresh := 102200#u64 }, cubicLossAfter) :=
  (TcpEffect.Congestion.cubic_on_ece_effect _ _ _ _).mpr
    (.run (twoMss := 2920#u64) cubic_w_max_update_fast_wit (by decide)
      (max64_lit (by rw [TcpEffect.Congestion.scaledBeta_val]; decide))
      (max64_lit (by rw [TcpEffect.Congestion.scaledBeta_val]; decide)))

theorem cubic_timeout_wit :
    congestion.cubic_timeout { testCubicCong with recovery := .Timeout } testCubic 146000#u64 1#u64 true =
      ok ({ testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout },
          cubicTimeoutAfter) :=
  (TcpEffect.Congestion.cubic_timeout_effect _ _ _ _ _ _).mpr (.alreadyResent rfl (sub0_lit (by decide)))

theorem cubic_idle_restart_wit :
    congestion.cubic_idle_restart testCubicCong testCubic 500#u64 1000#u64 =
      ok (testCubicCong, testCubic) :=
  (TcpEffect.Congestion.cubic_idle_restart_effect _ _ _ _ _).mpr (.kept (by decide))

theorem cubic_update_est_wit :
    congestion.cubic_update_est testCubic 0#u64 1460#u64 1460#u64 = ok testCubic :=
  (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mpr (.zeroCwnd rfl)

theorem cubic_new_ack_wit :
    congestion.cubic_new_ack testCubicCong testCubic 0#u64 0#u64 50#u64 2000#u64 false =
      ok ({ testCubicCong with duplicate_acks := 0#u64, recovery := .None }, testCubic) :=
  (TcpEffect.Congestion.cubic_new_ack_effect testCubicCong testCubic 0#u64 0#u64 50#u64 2000#u64 false
    _).mpr (.nothing (by decide) rfl)

theorem cubic_duplicate_ack_wit :
    congestion.cubic_duplicate_ack testCubicCong testCubic 146000#u64 0#u64 0#u64 =
      ok ({ testCubicCong with duplicate_acks := 1#u64 }, testCubic, .No) := by
  have one : TcpEffect.Congestion.cubicNextDupCount testCubicCong = 1#u64 :=
    sat_add_u64_eq 0#u64 1#u64 1#u64 (by decide)
  have run := TcpEffect.Congestion.CubicDuplicateAckRun.countOnly (cb := testCubic) (flight := 146000#u64)
    (una := 0#u64) (next := 0#u64) (c := testCubicCong) nofun (by rw [one]; decide)
  rw [one] at run
  exact (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr run

#rfc_acceptance TcpLayerCubic.icbrt_spec
  (witness := ⟨27#u64, trivial⟩)
  (mutant congestion.icbrt := fun n =>
    ok (if n < 8#u64 then (if n = 0#u64 then 0#u64 else 1#u64) else 2#u64))
  (refutes := fun claim => by
    obtain ⟨r, hr, hfloor, -, -⟩ := claim 27#u64
    have hr2 : r = 2#u64 := (TcpLayerArrive.ok_inj hr).symm
    subst hr2
    have hlt := hfloor.2
    revert hlt
    decide)
  (pin := 909879004878648475)

#rfc_acceptance TcpLayerCubic.cubic_k_ms_rfc
  (witness := ⟨1000#u64, 1000#u64, 1460#u64, 0#u64, cubic_k_ms_zero_wit, trivial⟩)
  (mutant congestion.cubic_k_ms := fun w c m =>
    if (w ≤ c) || (m = 0#u64) then ok 0#u64 else ok 1000#u64)
  (refutes := fun claim => by
    have h := (claim 146000#u64 102200#u64 1460#u64 1000#u64 (by simp)).2.2
      (by decide) (by decide)
    have hlt := h.2 (by decide)
    have hsat := @TcpProtoSpec.Cubic.cubicK_satisfies (146000 : ℝ) (102200 : ℝ) (1460 : ℝ)
      (by norm_num)
    have hnn : (0 : ℝ) ≤ TcpProtoSpec.Cubic.cubicK 146000 102200 1460 := hsat.2.1
    have heq : TcpProtoSpec.Cubic.C * (1460 : ℝ) *
        (TcpProtoSpec.Cubic.cubicK 146000 102200 1460) ^ 3 = max 0 (146000 - 102200) := hsat.2.2
    have hC : TcpProtoSpec.Cubic.C = 4 / 10 := rfl
    rw [hC] at heq
    have hlt' : TcpProtoSpec.Cubic.cubicK 146000 102200 1460 < (1001 : ℝ) / 1000 := by
      have hv : ((1000#u64 : U64).val : ℝ) = 1000 := by norm_num
      have hw : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
      have hc : ((102200#u64 : U64).val : ℝ) = 102200 := by norm_num
      have hm : ((1460#u64 : U64).val : ℝ) = 1460 := by norm_num
      rw [hv, hw, hc, hm] at hlt
      linarith
    have hcube : (TcpProtoSpec.Cubic.cubicK 146000 102200 1460) ^ 3 < ((1001 : ℝ) / 1000) ^ 3 := by
      nlinarith [sq_nonneg (TcpProtoSpec.Cubic.cubicK 146000 102200 1460)]
    norm_num at heq hcube
    linarith)
  (pin := 8104928575568884643)

#rfc_acceptance TcpLayerCubic.cubic_w_rfc
  (witness := ⟨14600#u64, 0#u64, 1460#u64, 0#u64, 14600#u64, cubic_w_at_zero_wit, trivial⟩)
  (mutant congestion.cubic_w := fun w k m t =>
    if t < k then ok (core.num.U64.saturating_add w m) else ok w)
  (refutes := fun claim => by
    have h := (claim 146000#u64 4217#u64 1460#u64 2000#u64 147460#u64 (by
      simp only [show (2000#u64 < 4217#u64) from by decide, ↓reduceIte]
      rw [sat_add_u64_eq 146000#u64 1460#u64 147460#u64 (by decide)])).1 (by decide)
    revert h
    decide)
  (pin := 12435132355712307780)

#rfc_acceptance TcpLayerCubic.cubic_target_rfc
  (witness := ⟨14600#u64, 14600#u64, 0#u64, 1460#u64, 0#u64, 0#u64, 14600#u64,
    cubic_target_zero_wit, by decide, by decide, trivial⟩)
  (mutant congestion.cubic_target := fun cwnd _ _ _ _ _ =>
    ok (core.num.U64.saturating_add cwnd cwnd))
  (refutes := fun claim => by
    have h := (claim 14600#u64 14600#u64 0#u64 1460#u64 5000#u64 100#u64 29200#u64
      (by dsimp only; rw [sat_add_u64_eq 14600#u64 14600#u64 29200#u64 (by decide)])
      (by decide) (by decide)).2.1
    have h1 : ((29200#u64 : U64).val : ℝ) = 29200 := by norm_num
    have h2 : ((14600#u64 : U64).val : ℝ) = 14600 := by norm_num
    rw [h1, h2] at h
    norm_num at h)
  (pin := 9118425639664790242)

#rfc_acceptance TcpLayerCubic.cubic_w_max_update_rfc
  (witness := ⟨146000#u64, 146000#u64, false, 146000#u64, cubic_w_max_update_wit, trivial⟩)
  (mutant congestion.cubic_w_max_update := fun cwnd _ _ => ok cwnd)
  (refutes := fun claim => by
    have h := (claim 116800#u64 146000#u64 true 116800#u64 rfl).2.1
    unfold TcpProtoSpec.Cubic.fastConvergenceWMax at h
    rw [TcpProtoSpec.Cubic.fastConvFactor_eq] at h
    have h1 : ((116800#u64 : U64).val : ℝ) = 116800 := by norm_num
    have h2 : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
    rw [h1, h2] at h
    norm_num at h)
  (pin := 7092596445593716584)

#rfc_acceptance TcpLayerCubic.cubic_ssthresh_rfc
  (witness := ⟨146000#u64, 1460#u64, 102200#u64, cubic_ssthresh_wit, trivial⟩)
  (mutant congestion.cubic_ssthresh := fun flight mss => congestion.loss_threshold flight mss)
  (refutes := fun claim => by
    have h := (claim 146000#u64 1460#u64 73000#u64 loss_threshold_146000).1
    unfold TcpProtoSpec.Cubic.cubicSsthresh TcpProtoSpec.Cubic.betaCubic at h
    have h1 : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
    have h2 : ((1460#u64 : U64).val : ℝ) = 1460 := by norm_num
    have h3 : ((73000#u64 : U64).val : ℝ) = 73000 := by norm_num
    rw [h1, h2, h3] at h
    norm_num at h)
  (pin := 3845590918540562534)

#rfc_acceptance TcpLayerCubic.cubic_on_loss_rfc
  (witness := ⟨testCubicCong, { testCubicCong with cwnd := 102200#u64, ssthresh := 102200#u64 },
    testCubic, cubicLossAfter, 146000#u64, cubic_on_loss_wit, trivial⟩)
  (mutant congestion.cubic_on_loss := fun c cb flight => do
    let th ← congestion.loss_threshold flight c.mss
    ok ({ c with cwnd := th, ssthresh := th },
        { cb with
          w_max := c.cwnd, cwnd_prior := c.cwnd, epoch_active := false,
          cwnd_cnt := 0#u64, est_rem := 0#u64 }))
  (refutes := fun claim => by
    obtain ⟨s_rfc, hloss, -, -, -, hss_lo, -⟩ :=
      claim testCubicCong { testCubicCong with cwnd := 73000#u64, ssthresh := 73000#u64 }
        testCubic cubicLossAfter 146000#u64
        (by simp only [testCubicCong, testCubic, cubicLossAfter, loss_threshold_146000, bind_ok])
    have hsseq : s_rfc.ssthresh =
        TcpProtoSpec.Cubic.cubicSsthresh (146000#u64 : U64).val testCubicCong.mss.val :=
      hloss.2.2.1
    rw [hsseq] at hss_lo
    unfold TcpProtoSpec.Cubic.cubicSsthresh TcpProtoSpec.Cubic.betaCubic at hss_lo
    dsimp only [testCubicCong] at hss_lo
    have h1 : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
    have h2 : ((1460#u64 : U64).val : ℝ) = 1460 := by norm_num
    have h3 : ((73000#u64 : U64).val : ℝ) = 73000 := by norm_num
    rw [h1, h2, h3] at hss_lo
    norm_num at hss_lo)
  (pin := 4046685850732213031)

#rfc_acceptance TcpLayerCubic.cubic_on_ece_rfc
  (witness := ⟨testCubicCong, { testCubicCong with cwnd := 102200#u64, ssthresh := 102200#u64 },
    testCubic, cubicLossAfter, 146000#u64, cubic_on_ece_wit, trivial⟩)
  (mutant congestion.cubic_on_ece := fun c cb _ =>
    ok ({ c with cwnd := c.mss, ssthresh := c.mss },
        { cb with w_max := c.cwnd, cwnd_prior := c.cwnd, epoch_active := false }))
  (refutes := fun claim => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hss2, -⟩ :=
      claim testCubicCong { testCubicCong with cwnd := 1460#u64, ssthresh := 1460#u64 }
        testCubic { testCubic with w_max := 146000#u64, cwnd_prior := 146000#u64, epoch_active := false }
        1460#u64 rfl
    revert hss2
    decide)
  (pin := 1687197231014757322)

#rfc_acceptance TcpLayerCubic.cubic_timeout_rfc
  (witness := ⟨{ testCubicCong with recovery := .Timeout },
    { testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout },
    testCubic, cubicTimeoutAfter, 146000#u64, 1#u64, true, cubic_timeout_wit, trivial⟩)
  (mutant congestion.cubic_timeout := fun c cb _ _ _ =>
    ok ({ c with cwnd := c.mss, duplicate_acks := 0#u64, recovery := .Timeout },
        { cb with w_max := 0#u64, epoch_active := false }))
  (refutes := fun claim => by
    obtain ⟨s_rfc, hto, -, hk, -⟩ :=
      claim testCubicCong
        { testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout }
        testCubic { testCubic with w_max := 0#u64, epoch_active := false }
        146000#u64 1#u64 false rfl
    have hk0 : s_rfc.k = 0 := hto.2.1
    rw [hk0] at hk
    dsimp only [testCubic] at hk
    have h1 : ((4217#u64 : U64).val : ℝ) = 4217 := by norm_num
    rw [h1] at hk
    norm_num at hk)
  (pin := 15677377886955039474)

#rfc_acceptance TcpLayerCubic.cubic_idle_restart_rfc
  (witness := ⟨testCubicCong, testCubicCong, testCubic, testCubic,
    500#u64, 1000#u64, cubic_idle_restart_wit, trivial⟩)
  (mutant congestion.cubic_idle_restart := fun c cb _ _ => ok (c, cb))
  (refutes := fun claim => by
    have h := (claim testCubicCong testCubicCong { testCubic with epoch_active := false }
      { testCubic with epoch_active := false } 5000#u64 1000#u64 rfl).1
    unfold TcpProtoSpec.Cubic.IdleRestartOk TcpProtoSpec.Cubic.initialWindowBytes
      TcpProtoSpec.Cubic.initialWindowSegs at h
    have h5 : ((5000#u64 : U64).val : ℝ) = 5000 := by norm_num
    have h1 : ((1000#u64 : U64).val : ℝ) = 1000 := by norm_num
    have hc : ((testCubicCong.cwnd : U64).val : ℝ) = 146000 := by
      dsimp only [testCubicCong]; norm_num
    have hm : ((testCubicCong.mss : U64).val : ℝ) = 1460 := by
      dsimp only [testCubicCong]; norm_num
    simp only [h5, h1, hc, hm] at h
    rw [ite_eq_left (by norm_num)] at h
    have hcw := h.1
    norm_num at hcw)
  (pin := 10703972936788149780)

#rfc_acceptance TcpLayerCubic.cubic_update_est_rfc
  (witness := ⟨testCubic, testCubic, 0#u64, 1460#u64, 1460#u64,
    cubic_update_est_wit, by decide, by decide, by decide, trivial⟩)
  (mutant congestion.cubic_update_est := fun cb cwnd _ _ =>
    if cwnd = 0#u64 then ok cb
    else ok { cb with w_est := core.num.U64.saturating_add cb.w_est 20#u64, est_rem := 0#u64 })
  (refutes := fun claim => by
    have h := (claim testCubic { testCubic with w_est := 102220#u64, est_rem := 0#u64 }
      102200#u64 1460#u64 1460#u64
      (by simp only [show ¬ (102200#u64 = 0#u64) from by decide, ↓reduceIte, testCubic]
          rw [sat_add_u64_eq 102200#u64 20#u64 102220#u64 (by decide)])
      (by decide) (by decide) (by decide)).2 (by decide)
    have hle := h.2.2.1
    unfold TcpProtoSpec.Cubic.wEstStep TcpProtoSpec.Cubic.effectiveAlpha at hle
    rw [TcpProtoSpec.Cubic.alphaCubic_eq] at hle
    have h1 : ((102220#u64 : U64).val : ℝ) = 102220 := by norm_num
    have h2 : ((102200#u64 : U64).val : ℝ) = 102200 := by norm_num
    have h3 : ((testCubic.cwnd_prior : U64).val : ℝ) = 146000 := by
      dsimp only [testCubic]; norm_num
    have hw : ((testCubic.w_est : U64).val : ℝ) = 102200 := by
      dsimp only [testCubic]; norm_num
    have hr : ((testCubic.est_rem : U64).val : ℝ) = 0 := by
      dsimp only [testCubic]; norm_num
    have h4 : ((1460#u64 : U64).val : ℝ) = 1460 := by norm_num
    simp only [h1, h2, h3, hw, hr, h4] at hle
    norm_num at hle)
  (pin := 6203230816251536419)

#rfc_acceptance TcpLayerCubic.cubic_new_ack_rfc
  (witness := ⟨testCubicCong, { testCubicCong with duplicate_acks := 0#u64, recovery := .None },
    testCubic, testCubic, 0#u64, 0#u64, 50#u64, 2000#u64, false,
    cubic_new_ack_wit, by decide, by decide, by decide, by decide, trivial⟩)
  (mutant congestion.cubic_new_ack := fun c cb acked _ _ _ _ =>
    ok ({ c with
          cwnd := core.num.U64.saturating_add c.cwnd acked,
          duplicate_acks := 0#u64, recovery := .None },
        { cb with epoch_active := false }))
  (refutes := fun claim => by
    have h := (claim testCubicCong
      { testCubicCong with cwnd := 147460#u64, duplicate_acks := 0#u64, recovery := .None }
      testCubic { testCubic with epoch_active := false }
      1460#u64 0#u64 50#u64 2000#u64 true
      (by dsimp only [testCubicCong]
          rw [sat_add_u64_eq 146000#u64 1460#u64 147460#u64 (by decide)])
      (by decide) (by decide) (by decide) (by decide)).2.2.2.1
      (fun hc => by cases hc) (by decide) rfl
    have happ := h.1
    unfold TcpProtoSpec.Cubic.AppLimitedCwndOk at happ
    dsimp only [testCubicCong] at happ
    have h1 : ((147460#u64 : U64).val : ℝ) = 147460 := by norm_num
    have h2 : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
    rw [h1, h2] at happ
    norm_num at happ)
  (pin := 13909921354717114792)

#rfc_acceptance TcpLayerCubic.cubic_duplicate_ack_rfc
  (witness := ⟨testCubicCong, { testCubicCong with duplicate_acks := 1#u64 },
    testCubic, testCubic, 146000#u64, 0#u64, 0#u64, .No, cubic_duplicate_ack_wit, trivial⟩)
  (mutant congestion.cubic_duplicate_ack := fun c cb _ _ _ =>
    ok ({ c with duplicate_acks := core.num.U64.saturating_add c.duplicate_acks 1#u64 }, cb, .No))
  (refutes := fun claim => by
    have h := (claim { testCubicCong with duplicate_acks := 2#u64 }
      { testCubicCong with duplicate_acks := 3#u64 }
      testCubic testCubic 146000#u64 5#u64 10#u64 .No
      (by dsimp only [testCubicCong]
          rw [sat_add_u64_eq 2#u64 1#u64 3#u64 (by decide)])).1
      (fun hc => by cases hc) (by decide) (by decide)
    exact absurd h.1 (by simp))
  (pin := 10509418770406186448)

/-! ## NewReno and equation (2) (`TcpLayerNewReno`) -/

/-- Fast recovery entered with `recover` at 100. -/
def nrFast : congestion.Congestion := { testCong with recovery := .Fast, recover := 100#u64 }

/-- The third duplicate ACK is next, with `recover` at 100. -/
def nrDup : congestion.Congestion := { testCong with duplicate_acks := 2#u64, recover := 100#u64 }

theorem opened_wit : ∃ c, congestion.Congestion.opened 1460#u64 7#u64 .Partial = ok c :=
  ⟨_, (TcpEffect.Congestion.opened_effect _ _ _ _).mpr ⟨_, TcpEffect.Congestion.new_of_iw iw_1460, rfl⟩⟩

theorem recovery_ack_full_wit :
    congestion.recovery_ack nrFast 0#u64 200#u64 =
      ok { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None } :=
  (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.full (by decide))

theorem new_ack_wit : congestion.new_ack testCong 0#u64 0#u64 0#u64 0#u64 = ok testCong :=
  (TcpEffect.Congestion.new_ack_effect _ _ _ _ _ _).mpr
    (.openAck nofun (by simp [testCong, TcpEffect.Congestion.open_ack_eq, TcpEffect.Congestion.openAcked]))

def nrRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with incarnation := { row.incarnation with congestion := nrFast } }

theorem conn_recovery_ack_wit :
    ∃ d, arrive.Conn.recovery_ack asRef asMut asRefRuns asMutRuns nrRow 0#u64 200#u64 = ok d := by
  unfold arrive.Conn.recovery_ack
  have hep : arrive.Conn.ep_round_ack asRef asMut asRefRuns asMutRuns nrRow 200#u64 = ok nrRow := by
    unfold arrive.Conn.ep_round_ack arrive.Conn.ep_round_check
    simp only [nrRow, row, defSendCold, conn.SendCold.EMPTY_eq, nrFast, testCong, bind_ok, uncurry_apply_pair]
    split <;> rfl
  rw [hep, bind_ok]
  have hcong : nrRow.incarnation.congestion = nrFast := rfl
  rw [hcong, recovery_ack_full_wit, bind_ok]
  unfold arrive.Conn.recovery_acked arrive.Conn.finish_fast_recovery
  simp only [nrFast, nrRow, row, defSendCold, conn.SendCold.EMPTY_eq, TcpEffect.max64_eq, TcpEffect.greater, lift, bind_ok, uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte,
    show (200#u64 : U64) > 100#u64 from by decide,
    show (200#u64 : U64) < 4294967296#u64 from by decide,
    show (0#u64 : U64) < 1#u64 from by decide]
  rw [sat_add_u64_eq 200#u64 1#u64 201#u64 (by decide)]
  simp only [show (201#u64 : U64) < 4294967296#u64 from by decide, ↓reduceIte]
  obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq asRef asMut asRefRuns asMutRuns _
  exact ⟨_, hm⟩

theorem new_ack_full_wit :
    congestion.new_ack nrFast 0#u64 0#u64 200#u64 0#u64 =
      ok { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None } := by
  rw [TcpLayerNewReno.new_ack_fast nrFast 0#u64 0#u64 200#u64 0#u64 rfl]
  exact recovery_ack_full_wit

theorem sack_window_wit : congestion.sack_window testCong 1000#u64 0#u64 = ok testCong :=
  (TcpEffect.Congestion.sack_window_effect _ _ _ _).mpr
    ⟨1000#u64, testCong.cwnd, sub0_lit (by decide),
      by
        rw [sat_add_u64_eq testCong.ssthresh 1000#u64 66535#u64 (by decide)]
        exact min64_lit (by decide),
      rfl⟩

theorem duplicate_ack_held_wit :
    congestion.duplicate_ack nrDup 10000#u64 50#u64 60#u64 =
      ok ({ nrDup with duplicate_acks := 3#u64 }, .No) :=
  (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr
    (.thirdUncovered nofun (sat_add_u64_eq 2#u64 1#u64 3#u64 (by decide))
      ((TcpEffect.Congestion.covers_effect _ _ _).mpr (.no (sub0_lit (prev := 49#u64) (by decide)) (by decide))))

theorem timeout_newreno_wit :
    congestion.timeout { testCong with recovery := .Timeout } 0#u64 1#u64 true =
      ok { testCong with cwnd := 1460#u64, recovery := .Timeout } :=
  (TcpEffect.Congestion.timeout_effect _ _ _ _ _).mpr (.alreadyResent rfl (sub0_lit (by decide)))

def nrCubicDup : congestion.Congestion :=
  { testCubicCong with duplicate_acks := 2#u64, recover := 100#u64 }

theorem cubic_duplicate_ack_held_wit :
    congestion.cubic_duplicate_ack nrCubicDup testCubic 146000#u64 50#u64 60#u64 =
      ok ({ nrCubicDup with duplicate_acks := 3#u64 }, testCubic, .No) :=
  (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr
    (.thirdUncovered nofun (sat_add_u64_eq 2#u64 1#u64 3#u64 (by decide))
      ((TcpEffect.Congestion.covers_effect _ _ _).mpr (.no (sub0_lit (prev := 49#u64) (by decide)) (by decide))))

def nrCubicFast : congestion.Congestion :=
  { testCubicCong with recovery := .Fast, recover := 100#u64 }

theorem cubic_new_ack_full_wit :
    congestion.cubic_new_ack nrCubicFast testCubic 0#u64 200#u64 50#u64 2000#u64 false =
      ok ({ nrCubicFast with cwnd := 102200#u64, duplicate_acks := 0#u64, recovery := .None },
          { testCubic with epoch_active := false }) :=
  (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
    (.fast rfl ((TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.full (by decide))))

#rfc_acceptance TcpLayerNewReno.opened_rfc
  (witness := by
    obtain ⟨c, hc⟩ := opened_wit
    exact ⟨1460#u64, 7#u64, .Partial, c, hc, trivial⟩)
  (mutant congestion.Congestion.opened := fun _ _ _ => ok testCong)
  (refutes := fun claim => by
    have h := (claim 1460#u64 7#u64 .Partial testCong rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.InitOk
    decide)
  (pin := 11156348573913033589)

#rfc_acceptance TcpLayerNewReno.recovery_ack_rfc
  (witness := ⟨nrFast, { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None },
    0#u64, 200#u64, 0, rfl, rfl, recovery_ack_full_wit, trivial⟩)
  (mutant congestion.recovery_ack := fun c _ _ => ok { c with recovery := .None })
  (refutes := fun claim => by
    have h := (claim nrFast { nrFast with recovery := .None } 0#u64 200#u64 0 rfl rfl rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.RecoveryAckOk TcpProtoSpec.NewReno.FullAckOk
      TcpProtoSpec.NewReno.PartialAckOk
    decide)
  (pin := 8466220224864118309)

#rfc_acceptance TcpLayerNewReno.recovery_ack_full_rfc
  (witness := ⟨nrFast, { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None },
    0#u64, 200#u64, 0, by decide, recovery_ack_full_wit, trivial⟩)
  (mutant congestion.recovery_ack := fun c _ _ => ok { c with recovery := .None })
  (refutes := fun claim => by
    have h := (claim nrFast { nrFast with recovery := .None } 0#u64 200#u64 0 (by decide) rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.FullAckOk
    decide)
  (pin := 5093557690671844367)

#rfc_acceptance TcpLayerNewReno.sack_window_room_rfc
  (witness := ⟨testCong, testCong, 1000#u64, 0#u64, 1460, sack_window_wit, by decide, by decide,
    trivial⟩)
  (mutant congestion.sack_window := fun c _ _ => ok { c with cwnd := 100000#u64 })
  (refutes := fun claim => by
    have h := claim testCong { testCong with cwnd := 100000#u64 } 70000#u64 65000#u64 1460 rfl
      (by decide) (by decide)
    revert h
    unfold TcpProtoSpec.SackRecovery.RoomOk
    decide)
  (pin := 12420100768389371027)

#rfc_acceptance TcpLayerNewReno.new_ack_rfc
  (witness := ⟨testCong, testCong, 0#u64, 0#u64, 0#u64, 0#u64, new_ack_wit, trivial⟩)
  (mutant congestion.new_ack := fun c _ _ _ _ =>
    ok { c with duplicate_acks := 0#u64, recovery := .None })
  (refutes := fun claim => by
    have h := (claim testCong testCong 1460#u64 0#u64 0#u64 0#u64 rfl).2
      (fun hc => by cases hc)
    have hss := (h.2.2.2.2.2.2.2.1 (by decide) (by decide)).2 (by decide)
    revert hss
    unfold TcpProtoSpec.NewReno.equation2
    decide)
  (pin := 129866518438212094)

#rfc_acceptance TcpLayerNewReno.new_ack_full_rfc
  (witness := ⟨nrFast, { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None },
    0#u64, 0#u64, 200#u64, 0#u64, 0, rfl, by decide, new_ack_full_wit, trivial⟩)
  (mutant congestion.new_ack := fun c _ _ _ _ =>
    ok { c with duplicate_acks := 0#u64, recovery := .None })
  (refutes := fun claim => by
    have h := (claim nrFast { nrFast with duplicate_acks := 0#u64, recovery := .None }
      0#u64 0#u64 200#u64 0#u64 0 rfl (by decide) rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.FullAckOk
    decide)
  (pin := 5649958659455280095)

#rfc_acceptance TcpLayerNewReno.conn_recovery_ack_rfc
  (witness := by
    obtain ⟨d, hd⟩ := conn_recovery_ack_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, nrRow, d,
      0#u64, 200#u64, 0, rfl, rfl, hd, trivial⟩)
  (mutant arrive.Conn.recovery_ack := fun _ _ _ _ x _ _ => ok x)
  (refutes := fun claim => by
    let nrRowB : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { nrRow with
        incarnation :=
          { nrRow.incarnation with
            send_cold := { defSendCold with ep_seg_budget := 1#u64 } } }
    have h := (claim asRef asMut asRefRuns asMutRuns nrRowB nrRowB 0#u64 50#u64 0 rfl rfl rfl).2.1 rfl
    simp [nrRowB, nrRow, row, defSendCold, conn.SendCold.EMPTY_eq] at h)
  (pin := 18264688842194916709)

#rfc_acceptance TcpLayerNewReno.conn_recovery_ack_full_rfc
  (witness := by
    obtain ⟨d, hd⟩ := conn_recovery_ack_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, nrRow, d,
      0#u64, 200#u64, 0, by decide, hd, trivial⟩)
  (mutant arrive.Conn.recovery_ack := fun _ _ _ _ x _ _ => ok x)
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns nrRow nrRow 0#u64 200#u64 0 (by decide) rfl).2.1
    simp [nrRow, nrFast] at h)
  (pin := 351633440562786147)

#rfc_acceptance TcpLayerNewReno.duplicate_ack_newreno_rfc
  (witness := ⟨nrDup, { nrDup with duplicate_acks := 3#u64 }, .No,
    10000#u64, 50#u64, 60#u64, (fun hc => by cases hc), by decide, duplicate_ack_held_wit, trivial⟩)
  (mutant congestion.duplicate_ack := fun c _ _ _ =>
    ok ({ c with duplicate_acks := 3#u64, recovery := .Fast }, .First))
  (refutes := fun claim => by
    have h := (claim nrDup { nrDup with duplicate_acks := 3#u64, recovery := .Fast } .First
      10000#u64 50#u64 60#u64 (fun hc => by cases hc) (by decide) rfl).1
    simp [TcpProtoSpec.NewReno.ThirdDupAckOk, TcpProtoSpec.NewReno.covers, nrDup, testCong] at h)
  (pin := 13047947938817144765)

#rfc_acceptance TcpLayerNewReno.timeout_newreno_rfc
  (witness := ⟨{ testCong with recovery := .Timeout },
    { testCong with cwnd := 1460#u64, recovery := .Timeout }, 0#u64, 1#u64, true,
    timeout_newreno_wit, trivial⟩)
  (mutant congestion.timeout := fun c _ _ _ =>
    ok { c with cwnd := c.mss, duplicate_acks := 0#u64, recovery := .Timeout })
  (refutes := fun claim => by
    have h := claim testCong { testCong with cwnd := 1460#u64, recovery := .Timeout } 0#u64 100#u64 false rfl
    revert h
    unfold TcpProtoSpec.NewReno.TimeoutOk
    decide)
  (pin := 14324086093604695794)

#rfc_acceptance TcpLayerNewReno.cubic_duplicate_ack_newreno_rfc
  (witness := ⟨nrCubicDup, { nrCubicDup with duplicate_acks := 3#u64 }, testCubic, testCubic, .No,
    146000#u64, 50#u64, 60#u64, (fun hc => by cases hc), by decide, cubic_duplicate_ack_held_wit,
    trivial⟩)
  (mutant congestion.cubic_duplicate_ack := fun c cb _ _ _ =>
    ok ({ c with duplicate_acks := 3#u64, recovery := .Fast }, cb, .First))
  (refutes := fun claim => by
    have h := (claim nrCubicDup { nrCubicDup with duplicate_acks := 3#u64, recovery := .Fast }
      testCubic testCubic .First 146000#u64 50#u64 60#u64 (fun hc => by cases hc) (by decide) rfl).1
    simp [TcpProtoSpec.NewReno.ThirdDupAckOk, TcpProtoSpec.NewReno.covers, nrCubicDup,
      testCubicCong] at h)
  (pin := 15290185692205777548)

#rfc_acceptance TcpLayerNewReno.cubic_new_ack_newreno_rfc
  (witness := ⟨nrCubicFast,
    { nrCubicFast with cwnd := 102200#u64, duplicate_acks := 0#u64, recovery := .None },
    testCubic, { testCubic with epoch_active := false }, 0#u64, 200#u64, 50#u64, 2000#u64, false, 0,
    rfl, rfl, cubic_new_ack_full_wit, trivial⟩)
  (mutant congestion.cubic_new_ack := fun c cb _ _ _ _ _ =>
    ok ({ c with duplicate_acks := 0#u64, recovery := .None }, { cb with epoch_active := false }))
  (refutes := fun claim => by
    have h := (claim nrCubicFast { nrCubicFast with duplicate_acks := 0#u64, recovery := .None }
      testCubic { testCubic with epoch_active := false } 0#u64 200#u64 50#u64 2000#u64 false 0
      rfl rfl rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.RecoveryAckOk TcpProtoSpec.NewReno.FullAckOk
      TcpProtoSpec.NewReno.PartialAckOk
    decide)
  (pin := 7389062480334018399)

#rfc_acceptance TcpLayerNewReno.cubic_new_ack_full_newreno_rfc
  (witness := ⟨nrCubicFast,
    { nrCubicFast with cwnd := 102200#u64, duplicate_acks := 0#u64, recovery := .None },
    testCubic, { testCubic with epoch_active := false }, 0#u64, 200#u64, 50#u64, 2000#u64, false, 0,
    rfl, by decide, cubic_new_ack_full_wit, trivial⟩)
  (mutant congestion.cubic_new_ack := fun c cb _ _ _ _ _ =>
    ok ({ c with duplicate_acks := 0#u64, recovery := .None }, { cb with epoch_active := false }))
  (refutes := fun claim => by
    have h := (claim nrCubicFast { nrCubicFast with duplicate_acks := 0#u64, recovery := .None }
      testCubic { testCubic with epoch_active := false } 0#u64 200#u64 50#u64 2000#u64 false 0
      rfl (by decide) rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.FullAckOk
    decide)
  (pin := 17781137591547079082)

#rfc_acceptance TcpLayerNewReno.cubic_timeout_newreno_rfc
  (witness := ⟨{ testCubicCong with recovery := .Timeout },
    { testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout },
    testCubic, cubicTimeoutAfter, 146000#u64, 1#u64, true, cubic_timeout_wit, trivial⟩)
  (mutant congestion.cubic_timeout := fun c cb _ _ _ =>
    ok ({ c with cwnd := c.mss, duplicate_acks := 0#u64, recovery := .Timeout },
        { cb with w_max := 0#u64, epoch_active := false }))
  (refutes := fun claim => by
    have h := claim testCubicCong
      { testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout }
      testCubic { testCubic with w_max := 0#u64, epoch_active := false } 146000#u64 100#u64 false rfl
    revert h
    unfold TcpProtoSpec.NewReno.TimeoutOk
    decide)
  (pin := 17656412707844568857)

/-! ## SACK (RFC 2018 / RFC 6675) and ECN (RFC 3168 / RFC 9438) (`TcpLayerSackEcn`) -/

def eceGuardedRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        send := { row.incarnation.send with una := 100#u64, «max» := 300#u64 },
        congestion := testCubicCong,
        ecn := { row.incarnation.ecn with reduced_until := 200#u64 } } }

theorem handle_ece_guarded_wit :
    arrive.Conn.handle_ece asRef asMut asRefRuns asMutRuns eceGuardedRow = ok eceGuardedRow := by
  unfold arrive.Conn.handle_ece
  simp only [TcpLayerTier1.eceDataEnd_read, bind_ok]
  simp [eceGuardedRow, row,
    show (100#u64 < 200#u64) from by decide]

theorem options_row_ack_wit :
    output.Conn.options asRef asMut asRefRuns asMutRuns row 16#u8 false = ok emptySummary := by
  have h := options_ok asRef asMut asRefRuns asMutRuns row 16#u8 false
    (by simp [row]) (by simp [row]) (by rewrite [arrive.SYN_eq]; decide)
  have hsum : fictionet_proto_tcp.segment.Summary.absent = ok emptySummary := by
    unfold fictionet_proto_tcp.segment.Summary.absent emptySummary zeroSack
    rfl
  exact h.trans hsum

theorem refresh_cold_mask_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) :
    ∃ m, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with incarnation := { c.incarnation with cold_mask := m } } :=
  TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM c

theorem outgoing_row_reports_wit (rep : conn.Reports) :
    ∃ out, output.Conn.outgoing asRef asMut asRefRuns asMutRuns { row with reports := rep } ackPlan 0#u16 = ok out := by
  let c : conn.Conn (Slice U8) (Slice assemble.Run) := { row with reports := rep }
  have hack_flag : (ackPlan.flags &&& arrive.ACK != 0#u8) = true := by
    simp only [ackPlan, arrive.ACK_eq]; decide
  have hwire_ack : seq.wire c.incarnation.recv.next = ok 1#u32 := by
    rewrite [TcpEffect.wire_eq]; simp only [c, row]
    exact congrArg ok (by decide)
  have hack_run : TcpEffect.OutgoingAck c ackPlan 1#u32 := .ack hack_flag hwire_ack
  have hurg_run : TcpEffect.OutgoingUrgent c ackPlan
      (TcpEffect.outgoingBaseFlags c ackPlan) (TcpEffect.outgoingBaseFlags c ackPlan) 0#u16 :=
    .off (by simp [TcpEffect.outgoingUrgentCond, c, row, defSendCold, conn.SendCold.EMPTY_eq])
  have hseq_ok : seq.wire ackPlan.seq = ok 1#u32 := by
    rewrite [TcpEffect.wire_eq]; simp only [ackPlan]
    exact congrArg ok (by decide)
  have hopts : output.Conn.options asRef asMut asRefRuns asMutRuns c ackPlan.flags
      (ackPlan.text > 0#u64) = ok emptySummary := by
    have h := options_ok asRef asMut asRefRuns asMutRuns c ackPlan.flags (ackPlan.text > 0#u64)
      (by simp [c, row]) (by simp [c, row]) (by simp only [ackPlan, arrive.SYN_eq]; decide)
    have hsum : fictionet_proto_tcp.segment.Summary.absent = ok emptySummary := by
      unfold fictionet_proto_tcp.segment.Summary.absent emptySummary zeroSack
      rfl
    exact h.trans hsum
  exact ⟨_, (TcpEffect.outgoing_effect asRef asMut asRefRuns asMutRuns c ackPlan 0#u16 _).mpr
    (.mk hack_run hurg_run hseq_ok hopts)⟩

theorem outgoing_row_ack_wit :
    ∃ out, output.Conn.outgoing asRef asMut asRefRuns asMutRuns row ackPlan 0#u16 = ok out :=
  outgoing_row_reports_wit defReports

def ecnAgreedRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        recv := { row.incarnation.recv with «next» := 4294967296#u64, edge := 4294967396#u64 },
        agreed := { row.incarnation.agreed with ecn := .On } } }

def noAckSegR : arrive.Seg := { ackSegR with flags := 0#u8 }

theorem witness_arrive_open_with :
    ∃ (reply : arrive.Reply) (c' : conn.Conn (Slice U8) (Slice assemble.Run)),
      arrive.Conn.can_reopen_time_wait asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR = ok false ∧
      (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).rst = false ∧
      (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).syn = false ∧
      arrive.Conn.paws_rejects asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR = ok false ∧
      (∃ len win, arrive.segment_length noAckSegR = ok len ∧
        conn.Conn.receive_window asRef asMut asRefRuns asMutRuns ecnAgreedRow = ok win ∧
        arrive.acceptable ecnAgreedRow.incarnation.recv.next win noAckSegR.seq len = ok true) ∧
      ((TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).ack = true →
        ∃ c2, arrive.Conn.arrive_ack_with asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR
          dummyDecoded.options.sack dummyDecoded.options.sack_len = ok (.Go, c2) ∧
          c2.incarnation.agreed.ecn = .On ∧ c2.reopen.from_tw = false) ∧
      arrive.Conn.arrive_open_with asRef asMut asRefRuns asMutRuns ecnAgreedRow dummyDecoded noAckSegR (sl [])
        ecnAgreedRow.incarnation.ends true 0#u64 = ok (reply, c') ∧
      c'.incarnation.agreed.ecn = .On := by
  have htwf : arrive.Conn.time_wait_syn_freshness asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR = ok none := by
    unfold arrive.Conn.time_wait_syn_freshness; simp [ecnAgreedRow, row]
  have hre : arrive.Conn.can_reopen_time_wait asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR = ok false := by
    unfold arrive.Conn.can_reopen_time_wait; rw [htwf, bind_ok]
  have hpaws : arrive.Conn.paws_rejects asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR = ok false := by
    rw [TcpEffect.paws_rejects_eq, TcpLayerArrive.paws_rejects_fields_eq]; simp [ecnAgreedRow, row]
  obtain ⟨L, hL, hLv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerArrive.segment_length_spec noAckSegR (by simp [noAckSegR, ackSegR]))
  have hL0 : L = 0#u64 := UScalar.eq_of_val_eq (by rw [hLv]; decide)
  rw [hL0] at hL
  obtain ⟨W, hW, hWv⟩ := TcpLayerArrive.receive_window_eq asRef asMut asRefRuns asMutRuns ecnAgreedRow
  have hW100 : W = 100#u64 := UScalar.eq_of_val_eq (by rw [hWv]; decide)
  rw [hW100] at hW
  have hacc : arrive.acceptable ecnAgreedRow.incarnation.recv.next 100#u64 noAckSegR.seq 0#u64 = ok true := by
    have h1 := TcpLayerAcceptable.acceptable_rfc ecnAgreedRow.incarnation.recv.next 100#u64 noAckSegR.seq 0#u64 ackSeg
      (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
    have ht : TcpProtoSpec.acceptableWith true true (UInt32.ofNat ecnAgreedRow.incarnation.recv.next.val) 100 ackSeg = true := by
      decide +kernel
    simpa [ht] using h1
  have hrst : (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).rst = false := by decide
  have hsyn : (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).syn = false := by decide
  have hack : (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).ack = false := by decide
  have hhow : ∃ c'',
      arrive.Conn.arrive_open_with asRef asMut asRefRuns asMutRuns ecnAgreedRow dummyDecoded noAckSegR (sl [])
        ecnAgreedRow.incarnation.ends true 0#u64 = ok (.None, c'') ∧ c''.incarnation.agreed.ecn = .On := by
    have hca : arrive.Conn.crossing_awaited asRef asMut asRefRuns asMutRuns ecnAgreedRow = ok false := by
      unfold arrive.Conn.crossing_awaited; simp [ecnAgreedRow, row, defSendCold, conn.SendCold.EMPTY_eq]
    rw [TcpEffect.arrive_open_with_open_eq asRef asMut asRefRuns asMutRuns ecnAgreedRow dummyDecoded
      noAckSegR (sl []) ecnAgreedRow.incarnation.ends true 0#u64 htwf hca]
    have hpick : TcpEffect.withOptions ecnAgreedRow dummyDecoded noAckSegR true = true := rfl
    simp only [hpick, Bool.false_eq_true, ↓reduceIte]
    have hgw : ∃ c'', arrive.Conn.arrive_open_general_with asRef asMut asRefRuns asMutRuns ecnAgreedRow
        noAckSegR (sl []) dummyDecoded.options.sack dummyDecoded.options.sack_len true = ok (.None, c'') ∧
        c''.incarnation.agreed.ecn = .On := by
      have huns : user.Conn.syn_ack_unsent asRef asMut asRefRuns asMutRuns ecnAgreedRow = ok false := by
        simp [TcpEffect.syn_ack_unsent_eq, TcpEffect.synAckUnsent, ecnAgreedRow, row]
      obtain ⟨li, hli, -⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec ecnAgreedRow.incarnation.recv.next noAckSegR.seq (by decide))
      have hurg : (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).urg = false := by decide
      have checks : TcpEffect.OpenChecks asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR
          ⟨false, 0#u64, false, 100#u64, true, li, false, false, false⟩ :=
        ⟨(by rw [TcpLayerArrive.has_rst, hrst]), huns,
          hL, hpaws, hW, hacc, hli, (by rw [TcpLayerArrive.has_syn, hsyn]),
          (by rw [TcpLayerArrive.has_ack, hack]), (by rw [TcpLayerArrive.has_urg, hurg])⟩
      exact ⟨_, (TcpEffect.arrive_open_general_with_effect asRef asMut asRefRuns asMutRuns _ _ _ _ _ _
        _ _).mpr (.noAck checks rfl rfl rfl), rfl⟩
    obtain ⟨c'', hgw_eq, hc_ecn'⟩ := hgw
    refine ⟨c'', ?_, hc_ecn'⟩
    rw [hgw_eq]
    simp
  obtain ⟨c'', h'', hc_ecn⟩ := hhow
  exact ⟨.None, c'', hre, hrst, hsyn, hpaws,
    ⟨0#u64, 100#u64, hL, hW, hacc⟩, fun h => absurd h (by decide), h'', hc_ecn⟩

#rfc_acceptance TcpLayerSackEcn.arrive_open_with_ce_ece_rfc
  (witness := by
    obtain ⟨rep, c', hre, hrst, hsyn, hpaws, hacc, hack, hhow, -⟩ := witness_arrive_open_with
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, ecnAgreedRow, c', dummyDecoded, noAckSegR, sl [],
      ecnAgreedRow.incarnation.ends, 0#u64, rep, hre, hrst, hsyn, hpaws, hacc, hack, hhow, rfl, trivial⟩)
  (mutant arrive.Conn.arrive_open_with := fun _ _ _ _ c _ _ _ _ _ _ =>
    ok (.None, { c with incarnation := { c.incarnation with ecn := { c.incarnation.ecn with ece_owed := !c.incarnation.ecn.ece_owed } } }))
  (refutes := fun claim => by
    obtain ⟨_, _, hre, hrst, hsyn, hpaws, hacc, hack, -, -⟩ := witness_arrive_open_with
    have h := (claim asRef asMut asRefRuns asMutRuns ecnAgreedRow
      { ecnAgreedRow with incarnation := { ecnAgreedRow.incarnation with ecn := { ecnAgreedRow.incarnation.ecn with ece_owed := !ecnAgreedRow.incarnation.ecn.ece_owed } } }
      dummyDecoded noAckSegR (sl []) ecnAgreedRow.incarnation.ends 0#u64 .None hre hrst hsyn hpaws hacc hack rfl rfl).2
      (by decide)
    have hece := congrArg (fun c => c.incarnation.ecn.ece_owed) h
    simp [ecnAgreedRow, row, defEcn] at hece)
  (pin := 9451572955415783114)

#rfc_acceptance TcpLayerSackEcn.handle_ece_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, eceGuardedRow, eceGuardedRow, handle_ece_guarded_wit, trivial⟩)
  (mutant arrive.Conn.handle_ece := fun _ _ _ _ c =>
    ok { c with
         incarnation :=
           { c.incarnation with
             congestion := { c.incarnation.congestion with cwnd := c.incarnation.congestion.mss },
             ecn := { c.incarnation.ecn with cwr_owed := true, reduced_until := c.incarnation.send.max } } })
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns eceGuardedRow
      { eceGuardedRow with
        incarnation :=
          { eceGuardedRow.incarnation with
            congestion := { eceGuardedRow.incarnation.congestion with cwnd := 1460#u64 },
            ecn := { eceGuardedRow.incarnation.ecn with cwr_owed := true, reduced_until := 300#u64 } } }
      rfl).1 (Or.inl (by decide))
    have hcw := congrArg (fun c => c.incarnation.congestion.cwnd) h
    simp [eceGuardedRow, testCubicCong] at hcw)
  (pin := 8861488688483744322)

#rfc_acceptance TcpLayerSackEcn.ecn_syn_flags_rfc
  (witness := by
    obtain ⟨out, hout⟩ := outgoing_row_ack_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, row, ackPlan, 0#u16, out, hout, trivial⟩)
  (mutant output.Conn.outgoing := fun _ _ _ _ _ pl win =>
    ok { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32,
         acknowledgment := 0#u32, flags := pl.flags, window := win, urgent := 0#u16,
         options := emptySummary })
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns
      { row with incarnation := { row.incarnation with ecn := { row.incarnation.ecn with enabled := .On } } }
      { seq := 4294967296#u64, text := 0#u64, flags := 2#u8 } 0#u16
      { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32,
        acknowledgment := 0#u32, flags := 2#u8, window := 0#u16, urgent := 0#u16,
        options := emptySummary } rfl).1 (by decide) (by decide) rfl
    have hece := h.2.2.1
    revert hece
    decide)
  (pin := 4294851977703556776)

#rfc_acceptance TcpLayerSackEcn.options_sack_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, lawfulRuns, row, 16#u8, emptySummary, options_row_ack_wit, trivial⟩)
  (mutant output.Conn.options := fun _ _ _ _ _ _ _ =>
    ok { emptySummary with sack_permitted := .No, sack_len := 4#u8 })
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns lawfulRuns row 2#u8
      { emptySummary with sack_permitted := .No, sack_len := 4#u8 } rfl).1 (by decide)
    have hyes := h.mpr (Or.inl (by decide))
    cases hyes)
  (pin := 10251799456571669414)

/-! ## The SACK scoreboard and loss recovery (RFC 6675, `TcpLayerScoreboard`, `TcpLayerSackRecovery`)

The example of both files: one SACKed run `[12, 20)` with `una = 10`,
`max = 24`, SMSS 2 and nothing sent again (`rxt = 10`). The octets 10 and
11 are lost, the edge is 12, pipe is 4, and the first lost hole is
`[10, 12)`. The connection rows are `TcpLayerSackRecovery.exConn` over
`rowA`.

No row: `TcpLayerSackRecovery.plan_owed_rfc` and
`TcpLayerScoreboard.runs_lost_edge_eq`, `runs_pipe_eq` and
`runs_first_hole_eq` say which translated function a translated function
is; their statements name no constant of the RFC spec, which the
acceptance check refuses (check 2). -/

section SackRecovery

open TcpProtoSpec.SackRecovery
open TcpLayerScoreboard (exRows witness_board witness_apart witness_within witness_lost_edge
  witness_lost_edge_rfc witness_pipe witness_pipe_rfc witness_first_hole witness_max64)
open TcpLayerSackRecovery (bufRef bufMut runsRef runsMut runsLawful exConn ex_apart ex_within
  ex_buffer ex_send_mss_pos ex_send_mss_le ex_mss_pos ex_una_le_max witness_plan_lost
  witness_plan_lost_none witness_sack_recovery witness_resent witness_plan_first)

/-- Octet 10 of the example is not SACKed. -/
theorem ex_unsacked_10 :
    sacked (List.map (fun r : assemble.Run => (r.start.val, r.end.val))
      (List.take (1#usize : Usize).val exRows.val)) 10 = false := by
  rw [witness_board]; decide

/-- Octet 10 of the example meets `NextSeg` rule (1). -/
theorem ex_rule1_10 :
    Rule1 (List.map (fun r : assemble.Run => (r.start.val, r.end.val))
      (List.take (1#usize : Usize).val exRows.val)) 2 10 24 10 10 := by
  rw [witness_board]; decide

#rfc_acceptance TcpLayerScoreboard.lost_edge_rfc
  (witness := ⟨exRows, 1#usize, 2#u64, 12#u64, witness_lost_edge, witness_apart, 10,
    ex_unsacked_10, trivial⟩)
  (mutant assemble.lost_edge := fun _ _ _ _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim exRows 1#usize 2#u64 0#u64 rfl witness_apart 10 ex_unsacked_10
    have hl := (witness_lost_edge_rfc 10 ex_unsacked_10).1 (by simp)
    have h0 : 10 < (0#u64 : U64).val := h.2 hl
    simp at h0)
  (pin := 88906206073212248)

#rfc_acceptance TcpLayerScoreboard.pipe_rfc
  (witness := ⟨exRows, 1#usize, 2#u64, 10#u64, 24#u64, 12#u64, 10#u64, 4#u64, witness_pipe,
    witness_apart, witness_within, witness_lost_edge_rfc, trivial⟩)
  (mutant assemble.pipe := fun _ _ _ _ _ _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim exRows 1#usize 2#u64 10#u64 24#u64 12#u64 10#u64 0#u64 rfl witness_apart
      witness_within witness_lost_edge_rfc
    rw [witness_board] at h
    have h0 : ¬ PipeOk [(12, 20)] 2 10 24 10 0 := by decide
    exact h0 h)
  (pin := 3274030569933273069)

#rfc_acceptance TcpLayerScoreboard.first_hole_rfc
  (witness := ⟨exRows, 1#usize, 10#u64, 12#u64, 10#u64, 12#u64, witness_first_hole,
    witness_apart, trivial⟩)
  (mutant assemble.first_hole := fun _ _ frm _ => ok (frm, frm))
  (refutes := fun claim => by
    have h := claim exRows 1#usize 10#u64 12#u64 10#u64 10#u64 rfl witness_apart
    rcases h with ⟨h1, -⟩ | ⟨-, -, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> simp at h1)
  (pin := 7267649340495482741)

#rfc_acceptance TcpLayerScoreboard.next_lost_rfc
  (witness := ⟨exRows, 1#usize, 2#u64, 10#u64, 24#u64, 10#u64, 10#u64, 12#u64, 10#u64, 12#u64,
    witness_max64, witness_first_hole, witness_apart, fun r hr => (witness_within r hr).2,
    witness_lost_edge_rfc, trivial⟩)
  (mutant assemble.first_hole := fun _ _ frm _ => ok (frm, frm))
  (refutes := fun claim => by
    have h := claim exRows 1#usize 2#u64 10#u64 24#u64 10#u64 10#u64 12#u64 10#u64 10#u64
      witness_max64 rfl witness_apart (fun r hr => (witness_within r hr).2)
      witness_lost_edge_rfc
    exact h.2 (by simp) 10 ex_rule1_10)
  (pin := 14832815156111057571)

/-- The example connection with lost segments owed and cwnd 8. -/
local notation "exLost" => exConn rowA conn.Resend.Lost 8#u64

#rfc_acceptance TcpLayerSackRecovery.plan_lost_rfc
  (witness := by
    obtain ⟨pl, hpl⟩ := witness_plan_lost rowA
    exact ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, runsLawful, exLost,
      pl, hpl, ex_apart rowA _ _, ex_within rowA _ _, ex_buffer rowA _ _,
      ex_send_mss_pos rowA _ _, ex_send_mss_le rowA _ _, rfl, trivial⟩)
  (mutant output.Conn.plan_lost := fun _ _ _ _ c =>
    ok (some { seq := c.send.una, text := 0#u64, flags := 0#u8 }))
  (refutes := fun claim => by
    have h := claim bufRef bufMut runsRef runsMut runsLawful exLost
      { seq := (exLost).send.una, text := 0#u64, flags := 0#u8 } rfl (ex_apart rowA _ _)
      (ex_within rowA _ _) (ex_buffer rowA _ _) (ex_send_mss_pos rowA _ _)
      (ex_send_mss_le rowA _ _) rfl
    have h0 : 0 < (0#u64 : U64).val := h.1.2.2.1
    simp at h0)
  (pin := 8902906084119899562)

#rfc_acceptance TcpLayerSackRecovery.plan_lost_none_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, runsLawful,
    exConn rowA conn.Resend.Lost 0#u64, witness_plan_lost_none rowA, ex_apart rowA _ _,
    ex_within rowA _ _, ex_buffer rowA _ _, ex_send_mss_pos rowA _ _, rfl, trivial⟩)
  (mutant output.Conn.plan_lost := fun _ _ _ _ _ => ok none)
  (refutes := fun claim => by
    have h := claim bufRef bufMut runsRef runsMut runsLawful exLost rfl (ex_apart rowA _ _)
      (ex_within rowA _ _) (ex_buffer rowA _ _) (ex_send_mss_pos rowA _ _) rfl
    rcases h with h | ⟨start, text, -, hmin, htext, -, hcw⟩
    · exact h 10 ex_rule1_10
    · have h10 : ¬ 10 < start := fun hlt => hmin 10 hlt ex_rule1_10
      have ht : text ≤ 2 := htext
      rcases hcw with hcw | hwnd
      · have hc : 10 + 8 < start + text := hcw
        omega
      · have hw : 10 + 20 ≤ start := hwnd
        omega)
  (pin := 17055886750948271397)

#rfc_acceptance TcpLayerSackRecovery.sack_recovery_rfc
  (witness := by
    obtain ⟨c', hc', -⟩ := witness_sack_recovery rowA
    exact ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, runsLawful,
      exConn rowA conn.Resend.No 8#u64, c', hc', ex_apart rowA _ _, ex_within rowA _ _,
      ex_mss_pos rowA _ _, rfl, (4#u64 : U64).val, witness_pipe_rfc, trivial⟩)
  (mutant arrive.Conn.sack_recovery := fun _ _ _ _ c => ok c)
  (refutes := fun claim => by
    have h := (claim bufRef bufMut runsRef runsMut runsLawful (exConn rowA conn.Resend.No 8#u64)
      (exConn rowA conn.Resend.No 8#u64) rfl (ex_apart rowA _ _) (ex_within rowA _ _)
      (ex_mss_pos rowA _ _) rfl (4#u64 : U64).val witness_pipe_rfc).2.2.2 (by simp [exConn])
    have hroom : RoomOk 6 4 2 := by decide
    have h1 := (h.1 ⟨by simp [exConn], hroom, 10, ex_rule1_10⟩).1
    have h2 := congrArg conn.Conn.resend h1
    simp [exConn] at h2)
  (pin := 3079603739101057394)

#rfc_acceptance TcpLayerSackRecovery.resent_rfc
  (witness := by
    obtain ⟨c', hc', -⟩ := witness_resent rowA
    exact ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, exLost, c', 10#u64,
      2#u64, 24#u64, hc', trivial⟩)
  (mutant output.Conn.resent := fun _ _ _ _ c _ _ _ => ok c)
  (refutes := fun claim => by
    have h := (claim bufRef bufMut runsRef runsMut exLost exLost 10#u64 2#u64 24#u64 rfl).2
      (by simp) (by simp)
    have h1 : (10 : Nat) = 10 + 2 := h.1
    omega)
  (pin := 3054063762398644190)

#rfc_acceptance TcpLayerSackRecovery.plan_first_rfc
  (witness := by
    obtain ⟨pl, hpl⟩ := witness_plan_first rowA
    exact ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, runsLawful,
      exConn rowA conn.Resend.First 8#u64, pl, hpl, ex_apart rowA _ _, ex_una_le_max rowA _ _,
      trivial⟩)
  (mutant output.Conn.plan_first := fun _ _ _ _ c =>
    ok (some { seq := c.send.max, text := 1#u64, flags := 0#u8 }))
  (refutes := fun claim => by
    have h := claim bufRef bufMut runsRef runsMut runsLawful
      (exConn rowA conn.Resend.First 8#u64)
      { seq := (exConn rowA conn.Resend.First 8#u64).send.max, text := 1#u64, flags := 0#u8 }
      rfl (ex_apart rowA _ _) (ex_una_le_max rowA _ _)
    have h1 : 24 + 1 ≤ 24 := h.2.1
    omega)
  (pin := 12100433916692133827)

end SackRecovery

/-! ## Tier-1 RFC gaps 1–6 (`TcpLayerTier1`) -/

def r1r2AbortRetrans : conn.RetransLimits where
  r2_syn_ms := 180000#u64
  una_since := 0#u64
  retry_since := 0#u64
  probe_since := 0#u64
  probe_at := seq.FAR
  retransmissions := 3#u8
  first_handoff := .None
  r1_advised := false
  probe_seen := false
  negative_advice_owed := false

def r1r2AbortRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        state := .Established,
        send := { row.incarnation.send with una := 4294967297#u64, window := 1000#u64 },
        retrans := r1r2AbortRetrans },
    settings := { row.settings with r2_ms := 5000#u64 } }

theorem sat_add_u8_eq (a b r : U8) (h : min 255 (a.val + b.val) = r.val) :
    core.num.U8.saturating_add a b = r :=
  UScalar.eq_of_val_eq (by rw [core.num.U8.saturating_add_val_eq]; simpa [UScalar.max, U8.max, U8.numBits, UScalarTy.numBits] using h)

theorem retransmit_timeout_abort_wit :
    ∃ c', output.Conn.retransmit_timeout asRef asMut asRefRuns asMutRuns r1r2AbortRow 6000#u64 = ok c' := by
  have hcl : conn.Conn.clear_limited_transmit asRef asMut asRefRuns asMutRuns r1r2AbortRow =
      ok r1r2AbortRow := by
    (rewrite [conn.Conn.clear_limited_transmit_eq]; rewrite [conn.COLD_LIMITED_eq])
    simp [r1r2AbortRow, row, lift]
  have hsince : TcpLayerRetransmitTimeout.since r1r2AbortRow = 0#u64 := by
    unfold TcpLayerRetransmitTimeout.since
    split <;> rfl
  have elapsed : seq.sub0 6000#u64 (TcpLayerRetransmitTimeout.since r1r2AbortRow) = ok 6000#u64 := by
    rw [hsince, TcpEffect.sub0_eq, sat_sub_u64_eq 6000#u64 0#u64 6000#u64 (by decide)]
  have r2 : TcpLayerRetransmitTimeout.r2Due r1r2AbortRow 6000#u64 = true := by
    unfold TcpLayerRetransmitTimeout.r2Due TcpLayerRetransmitTimeout.counted
      TcpLayerRetransmitTimeout.r2Limit TcpLayerRetransmitTimeout.probeAnswered
      TcpLayerRetransmitTimeout.zeroWindow
    rw [hsince]
    simp only [r1r2AbortRow, r1r2AbortRetrans, row,
      show (4294967297#u64 = 4294967296#u64) = False from by decide,
      show (1000#u64 = 0#u64) = False from by decide,
      decide_false, decide_true, not_false_eq_true, Bool.false_and, Bool.and_false, Bool.false_eq_true,
      Bool.and_true, ↓reduceIte]
    rw [sat_add_u8_eq 3#u8 1#u8 4#u8 (by decide), seq.FAR_eq, conn.R1_RETRANSMISSIONS_eq]
    decide
  obtain ⟨_, r, -, closeRun, -⟩ := TcpLayerTopTimersTickRow.close_row_spec asRef asMut asRefRuns asMutRuns
    (TcpLayerRetransmitTimeout.aborted (TcpLayerRetransmitTimeout.advised r1r2AbortRow)
      { r1r2AbortRow.send_buffer with start := 0#usize, len := 0#usize }
      { r1r2AbortRow.recv_buffer with start := 0#usize, len := 0#usize }
      { r1r2AbortRow.early with len := 0#usize, dropped := 0#u64 }
      { r1r2AbortRow.sacked with len := 0#usize, dropped := 0#u64 })
  exact ⟨r, (TcpLayerRetransmitTimeout.retransmit_timeout_effect asRef asMut asRefRuns asMutRuns
    r1r2AbortRow 6000#u64 r).mpr (.close hcl elapsed r2 (TcpLayerTier1.reopen_has_saved_eq _) rfl
      (TcpLayerReturnsToListen.returns_to_listen_eq asRef asMut asRefRuns asMutRuns _) rfl
      (TcpEffect.ring_clear_eq _ _ _) (TcpEffect.ring_clear_eq _ _ _)
      (TcpEffect.runs_clear_eq _ _ _) (TcpEffect.runs_clear_eq _ _ _) closeRun)⟩

#rfc_acceptance TcpLayerTier1.r1_r2_thresholds_rfc
  (witness := by
    obtain ⟨c', hc'⟩ := retransmit_timeout_abort_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, r1r2AbortRow, c', 6000#u64, hc', trivial⟩)
  (mutant output.Conn.retransmit_timeout := fun _ _ _ _ c _ =>
    ok { c with
         incarnation := { c.incarnation with state := .Closed },
         reports := { c.reports with close := .Aborted, pending := true } })
  (refutes := fun claim => by
    let zwpRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { r1r2AbortRow with
        incarnation :=
          { r1r2AbortRow.incarnation with
            send := { r1r2AbortRow.incarnation.send with window := 0#u64 },
            probe_answered := .Yes } }
    have h := (claim asRef asMut asRefRuns asMutRuns zwpRow
      { zwpRow with
        incarnation := { zwpRow.incarnation with state := .Closed },
        reports := { zwpRow.reports with close := .Aborted, pending := true } }
      6000#u64 rfl).2.1 ⟨rfl, rfl, rfl⟩
    simp [zwpRow, r1r2AbortRow] at h)
  (pin := 17499403033151432911)

def karnRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        agreed := { row.incarnation.agreed with stamps := .Off },
        karn := { seq := 10#u64, sent_at := 100#u64, active := false } },
    now := 50#u64 }

theorem sent_karn_wit :
    output.Conn.sent_karn asRef asMut asRefRuns asMutRuns karnRow 0#u64 10#u64 10#u64 50#u64 = ok karnRow := by
  rw [TcpEffect.sent_karn_retransmit_eq asRef asMut asRefRuns asMutRuns karnRow 0#u64 10#u64 10#u64 50#u64
    (by decide)]
  simp [karnRow]

theorem sample_karn_wit :
    arrive.Conn.sample_karn asRef asMut asRefRuns asMutRuns karnRow = ok karnRow :=
  (TcpEffect.sample_karn_effect asRef asMut asRefRuns asMutRuns karnRow karnRow).mpr
    (.early (show (50#u64 : U64) < 100#u64 from by decide))

/-- The example rows do not run HyStart++ (ssthresh is not the largest window). -/
theorem karnRow_rounded (ack : U64) : TcpEffect.rounded karnRow ack = karnRow := by
  have off : TcpEffect.Congestion.hyStartOn karnRow.incarnation.congestion = false := by decide
  unfold TcpEffect.rounded
  rw [TcpEffect.Congestion.hyRound_of_off _ _ _ off]

theorem sample_from_ack_wit :
    arrive.Conn.sample_from_ack asRef asMut asRefRuns asMutRuns karnRow none 5#u64 = ok karnRow := by
  have run := TcpEffect.SampleFromAckRun.untimed (iR := asRef) (iM := asMut) (eR := asRefRuns) (eM := asMutRuns)
    (x := karnRow) (stamps := none) (ack := 5#u64) (Or.inl rfl) rfl
  rw [karnRow_rounded] at run
  exact (TcpEffect.sample_from_ack_effect asRef asMut asRefRuns asMutRuns karnRow karnRow none 5#u64).mpr run

#rfc_acceptance TcpLayerTier1.karn_rtt_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, Unit, asRef, asMut, asRefRuns, asMutRuns, karnRow, karnRow, karnRow, karnRow,
    0#u64, 10#u64, 10#u64, 50#u64, 5#u64, none,
    sent_karn_wit, sample_karn_wit, sample_from_ack_wit, trivial⟩)
  (mutant output.Conn.sent_karn := fun _ _ _ _ c _ _ _ _ => ok c)
  (refutes := fun claim => by
    let actRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { karnRow with
        incarnation := { karnRow.incarnation with karn := { karnRow.incarnation.karn with active := true } } }
    have hsk : arrive.Conn.sample_karn asRef asMut asRefRuns asMutRuns actRow = ok karnRow :=
      (TcpEffect.sample_karn_effect asRef asMut asRefRuns asMutRuns actRow karnRow).mpr
        (.early (show (50#u64 : U64) < 100#u64 from by decide))
    have hsa : arrive.Conn.sample_from_ack asRef asMut asRefRuns asMutRuns actRow none 5#u64 = ok actRow := by
      have off : TcpEffect.Congestion.hyStartOn actRow.incarnation.congestion = false := by decide
      have kept : TcpEffect.rounded actRow 5#u64 = actRow := by
        unfold TcpEffect.rounded
        rw [TcpEffect.Congestion.hyRound_of_off _ _ _ off]
      have run := TcpEffect.SampleFromAckRun.untimed (iR := asRef) (iM := asMut) (eR := asRefRuns)
        (eM := asMutRuns) (x := actRow) (stamps := none) (ack := 5#u64)
        (Or.inr (show (5#u64 : U64) < 10#u64 from by decide)) rfl
      rw [kept] at run
      exact (TcpEffect.sample_from_ack_effect asRef asMut asRefRuns asMutRuns actRow actRow none
        5#u64).mpr run
    have h := (claim (Message := Unit) asRef asMut asRefRuns asMutRuns actRow actRow karnRow actRow
      0#u64 10#u64 10#u64 50#u64 5#u64 none rfl hsk hsa).1 (by decide)
    simp [actRow] at h)
  (pin := 6871949917492780050)

theorem set_hop_limit_zero_wit :
    conn.Conn.set_hop_limit asRef asMut asRefRuns asMutRuns row (some 0#u8) = ok (false, row) := by
  exact (conn.Conn.set_hop_limit_effect asRef asMut asRefRuns asMutRuns row (some 0#u8) false row).mpr .zero

theorem set_tos_row_wit :
    ∃ c', conn.Conn.set_tos asRef asMut asRefRuns asMutRuns row 0#u8 = ok c' := by
  rewrite [conn.Conn.set_tos_eq]
  simp only [lift, bind_ok]
  obtain ⟨m, hm⟩ := refresh_cold_mask_ok asRef asMut asRefRuns asMutRuns
    { row with settings := { row.settings with tos := 0#u8 &&& 252#u8 } }
  exact ⟨_, hm⟩

theorem send_of_with_wit (tos : U8) (hl : Option U8) :
    ∃ ip, send_of_with v4 20#usize tos hl = ok ip := by
  simp only [TcpEffect.send_of_with_eq, TcpEffect.addresses_of_eq, fictionet_interface_datagrams.length,
    fictionet_core.addresses.Address.v4]
  simp only [v4, lift, bind_ok]
  split <;> (simp only [bind_ok]; exact ⟨_, rfl⟩)

#rfc_acceptance TcpLayerTier1.ip_fields_rfc
  (witness := by
    obtain ⟨c_tos, htos⟩ := set_tos_row_wit
    obtain ⟨ip, hip⟩ := send_of_with_wit 0#u8 (some 0#u8)
    exact ⟨Slice U8, Slice assemble.Run, Unit, asRef, asMut, asRefRuns, asMutRuns, row, row, c_tos, false, some 0#u8, 0#u8, v4, 20#usize,
      ip, set_hop_limit_zero_wit, htos, hip, trivial⟩)
  (mutant conn.Conn.set_hop_limit := fun _ _ _ _ c hl =>
    ok (true, { c with settings := { c.settings with hop_limit := hl } }))
  (refutes := fun claim => by
    obtain ⟨c_tos, htos⟩ := set_tos_row_wit
    obtain ⟨ip, hip⟩ := send_of_with_wit 0#u8 (some 0#u8)
    have h := (claim (Message := Unit) asRef asMut asRefRuns asMutRuns row
      { row with settings := { row.settings with hop_limit := some 0#u8 } } c_tos
      true (some 0#u8) 0#u8 v4 20#usize ip rfl htos hip).1 rfl
    exact absurd h.1 (by simp))
  (pin := 13890532752154751059)

/-- `Conn::send_past_limit` on a row with an empty send queue and SND.UNA far below `LIMIT`: SEND is not
refused for the sequence ceiling. -/
theorem send_past_limit_small (c : conn.Conn (Slice U8) (Slice assemble.Run))
    (h0 : (Slice.len c.send_buffer.storage).val = 0)
    (hu : c.incarnation.send.una.val < 1099511627776) :
    user.Conn.send_past_limit asRef asMut asRefRuns asMutRuns c = ok false := by
  have hcap : ring.Ring.capacity asRef asMut c.send_buffer = ok (Slice.len c.send_buffer.storage) := by
    exact TcpEffect.capacity_eq (show asRef.as_ref c.send_buffer.storage = ok c.send_buffer.storage from rfl)
  rw [TcpEffect.send_past_limit_eq asRef asMut asRefRuns asMutRuns hcap]
  congr 1
  unfold TcpEffect.pastLimit
  apply decide_eq_false
  show ¬ (seq.LIMIT.val ≤ _)
  have hmax : UScalar.max .U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hl : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hcy : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have h4 : (4#u64 : U64).val = 4 := rfl
  rw [core.num.U64.saturating_add_val_eq, core.num.U64.saturating_add_val_eq,
    core.num.U64.saturating_add_val_eq, TcpLayerArrive.cast_usize_u64, hmax, h4, h0]
  omega

theorem send_written_urgent_row_wit (rep : conn.Reports) (sc : conn.SendCold) :
    ∃ c_wr, user.Conn.send_written_urgent asRef asMut asRefRuns asMutRuns
      { row with reports := rep, incarnation := { row.incarnation with send_cold := sc } } 0#usize true =
      ok (.Ok (), c_wr) := by
  let c : conn.Conn (Slice U8) (Slice assemble.Run) :=
    { row with reports := rep, incarnation := { row.incarnation with send_cold := sc } }
  have hrefusal : user.Conn.send_refusal c = ok none := by
    simp [TcpEffect.send_refusal_eq, TcpEffect.sendRefusal, c, row]
  have hpast : user.Conn.send_past_limit asRef asMut asRefRuns asMutRuns c = ok false :=
    send_past_limit_small _ (by simp [c, row, sl]) (by simp [c, row])
  have hlen : ∀ h, Slice.len (sl ([] : List U8) h) = 0#usize := fun _ =>
    UScalar.eq_of_val_eq (by simp [sl])
  obtain ⟨s0, hs0, hs0v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.sub_spec (x := 0#usize) (y := 0#usize) (by decide))
  have hs0_0 : s0 = 0#usize := UScalar.eq_of_val_eq (by simpa using hs0v)
  obtain ⟨a0, ha0, ha0v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
  have ha0_0 : a0 = 0#usize := UScalar.eq_of_val_eq (by simpa using ha0v)
  have hroom : ring.Ring.room asRef asMut c.send_buffer = ok 0#usize := by
    rw [TcpEffect.room_query_eq]
    simp only [c, row]
    rw [show asRef.as_ref (sl ([] : List U8)) = ok (sl ([] : List U8)) from rfl, bind_ok]
    simp only [hlen, hs0, hs0_0]
  have hcommit : ring.Ring.commit asRef asMut c.send_buffer 0#usize =
      ok { c.send_buffer with len := 0#usize } := by
    rw [TcpEffect.commit_eq]
    simp only [c, row]
    rw [show asRef.as_ref (sl ([] : List U8)) = ok (sl ([] : List U8)) from rfl, bind_ok]
    simp only [hlen, hs0, hs0_0, ha0, ha0_0, bind_ok, TcpEffect.upTo, lt_irrefl, ↓reduceIte]
  have hmax : seq.max64 c.incarnation.send.una
      (core.num.U64.saturating_add c.incarnation.send.iss 1#u64) = ok 4294967297#u64 := by
    simp only [c, row]
    simp only [TcpEffect.max64_eq, TcpEffect.greater]
    rw [sat_add_u64_eq 4294967296#u64 1#u64 4294967297#u64 (by decide)]
    simp only [show (4294967296#u64 < 4294967297#u64) from by decide, ↓reduceIte]
  obtain ⟨m, hm⟩ := refresh_cold_mask_ok asRef asMut asRefRuns asMutRuns
    (TcpEffect.urgentRow c 0#usize 4294967297#u64 { c.send_buffer with len := 0#usize })
  exact ⟨_, (TcpEffect.send_written_urgent_effect asRef asMut asRefRuns asMutRuns c 0#usize true _).mpr
    (.takenUrgent hrefusal hpast hroom (by decide) hcommit hmax hm)⟩

theorem note_urgent_row_wit (rep : conn.Reports) :
    ∃ c_urg rem,
      seq.lift_seq 4294967296#u64 (core.num.U32.wrapping_add ackSegR.seq (UScalar.cast .U32 ackSegR.urgent)) =
        ok 4294967296#u64 ∧
      arrive.Conn.note_urgent asRef asMut asRefRuns asMutRuns { row with reports := rep } ackSegR 4294967296#u64 = ok c_urg ∧
      conn.Conn.urgent_remaining asRef asMut asRefRuns asMutRuns c_urg = ok rem := by
  have hup : seq.lift_seq 4294967296#u64
      (core.num.U32.wrapping_add ackSegR.seq (UScalar.cast .U32 ackSegR.urgent)) = ok 4294967296#u64 := by
    have hwa : core.num.U32.wrapping_add ackSegR.seq (UScalar.cast .U32 ackSegR.urgent) = 0#u32 := by
      apply UScalar.eq_of_val_eq; simp [ackSegR, core.num.U32.wrapping_add_val_eq]
    rw [hwa]
    obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec 4294967296#u64 0#u32 (by decide))
    rw [hp]; exact congrArg ok (UScalar.eq_of_val_eq (by rw [hpv]; decide))
  have hnote : ∃ c_urg, arrive.Conn.note_urgent asRef asMut asRefRuns asMutRuns { row with reports := rep } ackSegR 4294967296#u64 = ok c_urg := by
    unfold arrive.Conn.note_urgent; simp only [TcpEffect.sub0_eq]
    simp only [row, ackSegR, lift, bind_ok]
    have h0 : (UScalar.cast UScalarTy.U64 (0#usize : Usize)) = 0#u64 := UScalar.eq_of_val_eq (by simp)
    have h1 : (UScalar.cast_fromBool UScalarTy.U64 false) = 0#u64 := UScalar.eq_of_val_eq (by simp)
    rw [h0, h1]
    obtain ⟨a0, ha0, ha0v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 0#u64) (y := 0#u64) (by scalar_tac))
    have ha0_0 : a0 = 0#u64 := UScalar.eq_of_val_eq (by simpa using ha0v)
    rw [ha0, ha0_0, bind_ok]
    rw [sat_sub_u64_eq 4294967297#u64 0#u64 4294967297#u64 (by decide)]
    have hup' : seq.lift_seq 4294967296#u64
        (core.num.U32.wrapping_add 0#u32 (UScalar.cast UScalarTy.U32 0#u16)) = ok 4294967296#u64 := hup
    rw [hup', bind_ok]
    simp only [show ¬ (4294967296#u64 > 4294967297#u64) from by decide, ↓reduceIte, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨c_urg, hcu⟩ := hnote
  refine ⟨c_urg, core.num.U64.saturating_sub c_urg.incarnation.recv.urgent c_urg.incarnation.recv_cold.consumed, hup, hcu, ?_⟩
  exact TcpEffect.sub0_eq _ _

#rfc_acceptance TcpLayerTier1.send_urgent_rfc
  (witness := by
    obtain ⟨c_wr, hwr⟩ := send_written_urgent_row_wit defReports defSendCold
    obtain ⟨out, hout⟩ := outgoing_row_ack_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, row, c_wr, 0#usize, ackPlan, 0#u16, out, hwr, hout, trivial⟩)
  (mutant output.Conn.outgoing := fun _ _ _ _ _ pl win =>
    ok { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32,
         acknowledgment := 0#u32, flags := pl.flags, window := win, urgent := 0#u16,
         options := emptySummary })
  (refutes := fun claim => by
    let sc : conn.SendCold := { defSendCold with urgent_active := true, urgent := 4294967310#u64 }
    let urgRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { row with reports := defReports, incarnation := { row.incarnation with send_cold := sc } }
    obtain ⟨c_wr, hcwr⟩ := send_written_urgent_row_wit defReports sc
    have h := (claim asRef asMut asRefRuns asMutRuns urgRow c_wr 0#usize ackPlan 0#u16
      { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32,
        acknowledgment := 0#u32, flags := ackPlan.flags, window := 0#u16, urgent := 0#u16,
        options := emptySummary } hcwr rfl).2.1
      ⟨rfl, by decide, by decide, by decide⟩
    have hurg := h.1
    revert hurg
    decide)
  (pin := 6900332138095667173)

def softIcmpMsg : fictionet_interface_datagrams.IcmpMessage :=
  { kind := 3#u8, code := 0#u8, rest := Std.Array.repeat 4#usize 0#u8 }

def softIcmpErr : TcpProtoSpec.IcmpError Unit where
  control := { quenchControl with bytes := [3, 0, 0, 0] }
  protocol := 6
  originalHeader := []
  quoted := []
  message := ()

def icmpWindowRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        send := { row.incarnation.send with una := 4294967296#u64, «max» := 4294967310#u64 } },
    settings := { row.settings with reports := .On } }

theorem soft_icmp_lift_wit :
    seq.lift_seq icmpWindowRow.incarnation.send.una 0#u32 = ok 4294967296#u64 := by
  obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec icmpWindowRow.incarnation.send.una 0#u32 (by decide))
  rw [hp]; exact congrArg ok (UScalar.eq_of_val_eq (by rw [hpv]; decide))

theorem soft_icmp_reading : icmp.reading softIcmpMsg false = ok .Soft := by
  exact (TcpEffect.reading_effect softIcmpMsg false .Soft).mpr
    (.softV4 (notQuench := by decide)
      (notUnreachable := fun _ => ⟨by decide, by decide, by decide⟩))

theorem soft_icmp_error_wit :
    ∃ c', icmp.Conn.icmp_error_with_quote asRef asMut asRefRuns asMutRuns icmpWindowRow softIcmpMsg false 0#u32
      0#u16 0#u16 = ok (.Kept, c') := by
  exact ⟨_, (TcpEffect.icmp_error_with_quote_effect _ _ _ _ _ _ _ _ _ _ _).mpr
    (.ordinary soft_icmp_reading (Or.inr rfl) soft_icmp_lift_wit ⟨by decide, by decide⟩)⟩

#rfc_acceptance TcpLayerTier1.icmp_soft_report_rfc
  (witness := by
    obtain ⟨c', hc'⟩ := soft_icmp_error_wit
    exact ⟨Slice U8, Slice assemble.Run, Unit, asRef, asMut, asRefRuns, asMutRuns, icmpWindowRow, c', softIcmpMsg, false, 0#u32,
      0#u16, 0#u16, 4294967296#u64, .Kept, softIcmpErr, rfl, rfl, rfl, by decide, soft_icmp_lift_wit,
      ⟨by decide, by decide⟩, hc', trivial⟩)
  (mutant icmp.Conn.icmp_error_with_quote := fun _ _ _ _ c _ _ _ _ _ => ok (.Abort, c))
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns icmpWindowRow icmpWindowRow softIcmpMsg false 0#u32
      0#u16 0#u16 4294967296#u64 .Abort softIcmpErr rfl rfl rfl (by decide) soft_icmp_lift_wit
      ⟨by decide, by decide⟩ rfl).1
    cases h)
  (pin := 13767424067753999131)

#rfc_acceptance TcpLayerTier1.upward_reports_and_urgent_rfc
  (witness := by
    obtain ⟨c_urg, rem, hup, hnote, hrem⟩ := note_urgent_row_wit defReports
    obtain ⟨c_wr, hwr⟩ := send_written_urgent_row_wit defReports defSendCold
    obtain ⟨out, hout⟩ := outgoing_row_reports_wit defReports
    have hpos : seq.lift_seq row.incarnation.send.una 0#u32 = ok 4294967296#u64 := soft_icmp_lift_wit
    have hrep : conn.Conn.take_report asRef asMut asRefRuns asMutRuns row = ok (none, row) := by
      rewrite [conn.Conn.take_report_eq]; simp [row, defReports]
    exact ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, Unit, testMem,
      testHost, 0#u64, row, row, c_urg, c_wr, row, none, ackSegR, 4294967296#u64, 4294967296#u64,
      rem, 0#usize, ackPlan, 0#u16, out, quenchMsg, false, 0#u32, 0#u16, 0#u16, 4294967296#u64, .Kept,
      quenchErr, hrep, hup, hnote, hrem, hwr, hout, rfl, rfl, rfl, hpos, quench_kept, trivial⟩)
  (mutant conn.Conn.take_report := fun _ _ _ _ c => ok (none, c))
  (refutes := fun claim => by
    let rep : conn.Reports := { defReports with pending := true, close := .Normal }
    let rRep : conn.Conn (Slice U8) (Slice assemble.Run) := { row with reports := rep }
    obtain ⟨c_urg, rem, hup, hnote, hrem⟩ := note_urgent_row_wit rep
    obtain ⟨c_wr, hwr⟩ := send_written_urgent_row_wit rep defSendCold
    obtain ⟨out, hout⟩ := outgoing_row_reports_wit rep
    have hpos : seq.lift_seq rRep.incarnation.send.una 0#u32 = ok 4294967296#u64 := soft_icmp_lift_wit
    have hicmp : icmp.Conn.icmp_error_with_quote asRef asMut asRefRuns asMutRuns rRep quenchMsg false 0#u32
        0#u16 0#u16 = ok (.Kept, rRep) := by
      exact (TcpEffect.icmp_error_with_quote_effect _ _ _ _ _ _ _ _ _ _ _).mpr (.quench quench_reading)
    have h := (claim (mem := testMem) testHost 0#u64 rRep rRep c_urg c_wr rRep none ackSegR
      4294967296#u64 4294967296#u64 rem 0#usize ackPlan 0#u16 out quenchMsg false 0#u32 0#u16 0#u16
      4294967296#u64 .Kept quenchErr rfl hup hnote hrem hwr hout rfl rfl rfl hpos hicmp).2.1.1
      rfl rfl
    cases h.1)
  (pin := 14537200844045119630)

/-! ## Several passive OPENs on one port -/

section SeveralListeners


/-- A row in LISTEN on port 80, any local address. -/
def listenRow80 : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        state := .Listen,
        ends := { row.incarnation.ends with local_port := 80#u16 } } }

/-- A row in CLOSED, owing nothing. -/
def closedSliceRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with incarnation := { row.incarnation with state := .Closed } }

/-- Two places of rows, each written back where it was read. -/
def pairRows : fictionet_core.layer.Rows
    (Option (conn.Conn (Slice U8) (Slice assemble.Run)) ×
      Option (conn.Conn (Slice U8) (Slice assemble.Run)))
    (conn.Conn (Slice U8) (Slice assemble.Run)) where
  count := fun _ => ok 2#usize
  row := fun t i => ok (if i.val = 0 then t.1 else if i.val = 1 then t.2 else none)
  row_mut := fun t i => ok (if i.val = 0 then (t.1, fun o => (o, t.2))
    else if i.val = 1 then (t.2, fun o => (t.1, o)) else (none, fun _ => t))

theorem pairRows_lawful : Machines.Storage.RowsLawful pairRows := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i
    by_cases h0 : i.val = 0
    · exact ⟨t.1, fun o => (o, t.2), by simp [pairRows, h0], by simp [pairRows, h0]⟩
    · by_cases h1 : i.val = 1
      · exact ⟨t.2, fun o => (t.1, o), by simp [pairRows, h1], by simp [pairRows, h1]⟩
      · exact ⟨none, fun _ => t, by simp [pairRows, h0, h1], by simp [pairRows, h0, h1]⟩
  · intro t i x back h y
    refine ⟨rfl, fun j => ?_⟩
    simp only [pairRows] at h
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte] at h
      obtain rfl := (Prod.mk.inj (TcpLayerScoreboard.ok_inj h)).2
      by_cases hj : j = i
      · subst hj; simp [pairRows, h0]
      · have hj0 : j.val ≠ 0 := fun e => hj (UScalar.eq_of_val_eq (by omega))
        simp [pairRows, hj, hj0]
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceIte] at h
        obtain rfl := (Prod.mk.inj (TcpLayerScoreboard.ok_inj h)).2
        by_cases hj : j = i
        · subst hj; simp [pairRows, h1]
        · have hj1 : j.val ≠ 1 := fun e => hj (UScalar.eq_of_val_eq (by omega))
          simp [pairRows, hj, hj1]
      · simp only [h0, h1, ↓reduceIte] at h
        cases (Prod.mk.inj (TcpLayerScoreboard.ok_inj h)).1
  · intro t n i hn hle
    simp only [pairRows, Result.ok.injEq] at hn
    subst hn
    have h0 : i.val ≠ 0 := by simp at hle; omega
    have h1 : i.val ≠ 1 := by simp at hle; omega
    simp [pairRows, h0, h1]
  · intro t i back h
    simp only [pairRows] at h
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte] at h
      obtain ⟨e, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
      exact Prod.ext e.symm rfl
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceIte] at h
        obtain ⟨e, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
        exact Prod.ext rfl e.symm
      · simp only [h0, h1, ↓reduceIte] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
        rfl

def pairMem : memory.Memory Unit (Slice U8) (Slice assemble.Run)
    (Option (conn.Conn (Slice U8) (Slice assemble.Run)) ×
      Option (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := asRef
  coreconvertAsMutSelf_BufferSliceU8Inst := asMut
  coreconvertAsRefSelf_RunsSliceRunInst := asRefRuns
  coreconvertAsMutSelf_RunsSliceRunInst := asMutRuns
  fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst := pairRows
  fictionet_corelayerPlacesSelf_RowsConnInst.place := fun t _ x => ok (.Err x, t)
  fictionet_corelayerPlacesSelf_RowsConnInst.take := fun t _ => ok (none, t)
  coreconvertAsRefSelf_OwedSliceOwedInst := asRefOwed
  coreconvertAsMutSelf_OwedSliceOwedInst := asMutOwed

/-- A host with a CLOSED row at 0 and a row listening on port 80 at 1. -/
def pairHost : Tcp Unit (Slice U8) (Slice assemble.Run)
    (Option (conn.Conn (Slice U8) (Slice assemble.Run)) ×
      Option (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) :=
  { testHost with rows := (some closedSliceRow, some listenRow80) }

theorem pair_reusable : Tcp.row_reusable pairMem pairHost 0#usize = ok true := by
  have notMax : (0#u64 : U64) ≠ core.num.U64.MAX := fun h => by
    have := congrArg UScalar.val h
    simp [core.num.U64.MAX, U64.rMax] at this
  simp [Tcp.row_reusable, pairMem, pairRows, pairHost, closedSliceRow, row, defReports, testHost,
    notMax, asRefOwed]

theorem pair_ring : ∀ places,
    pairMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref pairHost.owed = ok places →
      pairHost.owed_start.val < places.length ∧ places.length ≤ Usize.max / 2 := by
  intro places hp
  simp only [pairMem, asRefOwed, pairHost, testHost, Result.ok.injEq] at hp
  subst hp
  exact ⟨by simp [pairHost, testHost, Slice.length], by simp [Slice.length]; scalar_tac⟩

#rfc_acceptance TcpLayerTier1.host_open_collision_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    testHost, 1#usize, testHost_count, 0#usize, 80#u16, .Any,
    .V4 (core.num.U32.to_be_bytes 1#u32), .V4 (core.num.U32.to_be_bytes 3758096385#u32), groupEnds,
    by simp [TcpEffect.network_of_eq, groupEnds, lift, AddressOctets.u32_from_to], 0#u64, row,
    by simp [testMem, sliceRows, testHost, sl1], trivial⟩)
  (mutant Tcp.host_open_passive := fun mem s at_ port b => do
    let o ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows 1#usize
    match o with
    | some r =>
      match r.incarnation.state with
      | .Listen => ok (.Refused .InsufficientResources, s)
      | _ => Tcp.host_open_passive mem s at_ port b
    | none => Tcp.host_open_passive mem s at_ port b)
  (refutes := fun claim => by
    obtain ⟨g, s', h, -⟩ := (claim pairMem pairHost 2#usize rfl 0#usize 80#u16 .Any
      (.V4 (core.num.U32.to_be_bytes 1#u32)) (.V4 (core.num.U32.to_be_bytes 3758096385#u32)) groupEnds
      (by simp [TcpEffect.network_of_eq, groupEnds, lift, AddressOctets.u32_from_to]) 0#u64 closedSliceRow
      (by simp [pairMem, pairRows, pairHost])).1
      (fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩)
      (fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩)
      pairRows_lawful
      (fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩)
      rfl pair_reusable pair_ring
    simp [pairMem, pairRows, pairHost, listenRow80] at h)
  (pin := 5307674016471324508)

/-- Two rows listening on port 80, any local address. -/
def twoListeners : Tcp Unit (Slice U8) (Slice assemble.Run)
    (Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run)))) (Slice Owed) :=
  { testHost with rows := Slice.from [some listenRow80, some listenRow80] (by simp; scalar_tac) }

theorem twoListeners_count :
    testMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count twoListeners.rows =
      ok 2#usize := by
  simp only [testMem, sliceRows, twoListeners, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp

/-- A segment from 0.0.0.3 port 1 to 0.0.0.2 port 80. -/
def toPort80 : fictionet_proto_tcp.segment.Network := .V4 3#u32 2#u32

#rfc_acceptance TcpLayerDispatch.find_for_lowest_listener_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    twoListeners, [some listenRow80, some listenRow80], toPort80, 1#u16, 80#u16, _, rfl,
    plainRstArr, 2#usize, twoListeners_count, rfl,
    fun _ _ => by simp [testMem, sliceRows, twoListeners],
    0#usize, listenRow80, rfl, rfl,
    by simp [TcpProtoSpec.Lookup.Dispatch, TcpProtoSpec.Lookup.Awaits.takes, listenRow80,
      row]; decide,
    fun _ _ hj => absurd hj (Nat.not_lt_zero _), trivial⟩)
  (mutant Tcp.find_for := fun _ _ _ _ _ => ok (some 1#usize))
  (refutes := fun claim => by
    have h := claim (mem := testMem) twoListeners [some listenRow80, some listenRow80] toPort80
      1#u16 80#u16 _ rfl plainRstArr 2#usize twoListeners_count rfl
      (fun _ _ => by simp [testMem, sliceRows, twoListeners]) 0#usize listenRow80 rfl rfl
      (by simp [TcpProtoSpec.Lookup.Dispatch, TcpProtoSpec.Lookup.Awaits.takes, listenRow80,
        row]; decide)
      (fun _ _ hj => absurd hj (Nat.not_lt_zero _))
    have e := Option.some.inj (TcpLayerScoreboard.ok_inj h)
    have v : (1#usize : Usize).val = (0#usize : Usize).val := congrArg UScalar.val e
    simp at v)
  (pin := 14050951463151406245)

end SeveralListeners

def chalThrottledRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    now := 500#u64,
    incarnation :=
      { row.incarnation with
        ack_owed := false,
        challenge := { window_ms := 100#u64, count := 100#u32 } },
    settings :=
      { row.settings with
        challenge_limit := 100#u32,
        challenge_interval_ms := 1000#u64 } }

def chalThrottledRowAfter : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { chalThrottledRow with
    incarnation.recv_cold.invalid_ack_at := chalThrottledRow.now }

theorem owe_challenge_throttled_wit :
    conn.Conn.owe_challenge_ack asRef asMut asRefRuns asMutRuns chalThrottledRow =
      ok chalThrottledRowAfter := by
  rw [TcpEffect.owe_challenge_ack_eq]
  congr 1
  have hp : TcpEffect.invalidAckWithinPace chalThrottledRow = false := by
    unfold TcpEffect.invalidAckWithinPace
    simp [chalThrottledRow, row, defRecvCold, seq.FAR_val]
  have hr : TcpEffect.challengeWindowRolls chalThrottledRow = false := by
    unfold TcpEffect.challengeWindowRolls
    simp [chalThrottledRow]
  unfold TcpEffect.oweChallengeAckRow
  rw [hp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold TcpEffect.challengeEffWindow TcpEffect.challengeEffCountU32
  rw [hr]
  simp [chalThrottledRow, chalThrottledRowAfter]

#rfc_acceptance TcpLayerTier1.owe_challenge_ack_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, chalThrottledRow,
    chalThrottledRowAfter, owe_challenge_throttled_wit, trivial⟩)
  (mutant conn.Conn.owe_challenge_ack := fun _ _ _ _ c =>
    ok { c with
         incarnation :=
           { c.incarnation with
             ack_owed := true,
             challenge := { c.incarnation.challenge with
               count := core.num.U32.saturating_add c.incarnation.challenge.count 1#u32 } } })
  (refutes := fun claim => by
    let cBad : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { chalThrottledRow with
        incarnation :=
          { chalThrottledRow.incarnation with
            ack_owed := true,
            challenge := { chalThrottledRow.incarnation.challenge with
              count := core.num.U32.saturating_add chalThrottledRow.incarnation.challenge.count 1#u32 } } }
    have hp : decide (chalThrottledRow.incarnation.recv_cold.invalid_ack_at.val ≤ chalThrottledRow.now.val ∧
        chalThrottledRow.now.val - chalThrottledRow.incarnation.recv_cold.invalid_ack_at.val <
          conn.INVALID_RATELIMIT_MS.val) = false := by
      simp [chalThrottledRow, row, defRecvCold, seq.FAR_val]
    have h := ((claim asRef asMut asRefRuns asMutRuns chalThrottledRow cBad rfl).2.1 hp).2.2.2
      (by simp [chalThrottledRow])
    have ha := h.1
    simp [cBad, chalThrottledRow] at ha)
  (pin := 2209541604744345116)

#rfc_acceptance TcpLayerTier1.can_reopen_time_wait_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, rowT, ackSegR, trivial⟩)
  (mutant arrive.Conn.can_reopen_time_wait := fun _ _ _ _ c _ =>
    ok (match c.incarnation.state with | .TimeWait => true | _ => false))
  (refutes := fun claim => by
    have h := claim asRef asMut asRefRuns asMutRuns rowT ackSegR
    simp [rowT, rowA, ackSegR, seq.LIMIT_eq, seq.FAR_eq] at h)
  (pin := 238813717095146429)

/-! ### Reopen ISN guard and combined Gap 6 witness (`plan_row`) -/

theorem quarter_round_ok (s : Array U32 16#usize) (a b c d : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    fictionet_core.entropy.quarter_round s a b c d ⦃ _ => True ⦄ := by
  unfold fictionet_core.entropy.quarter_round
  step*

theorem double_round_ok (s : Array U32 16#usize) :
    fictionet_core.entropy.double_round s ⦃ _ => True ⦄ := by
  unfold fictionet_core.entropy.double_round
  step with quarter_round_ok s 0#usize 4#usize 8#usize 12#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s1 1#usize 5#usize 9#usize 13#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s2 2#usize 6#usize 10#usize 14#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s3 3#usize 7#usize 11#usize 15#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s4 0#usize 5#usize 10#usize 15#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s5 1#usize 6#usize 11#usize 12#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s6 2#usize 7#usize 8#usize 13#usize (by decide) (by decide) (by decide) (by decide)
  exact quarter_round_ok s7 3#usize 4#usize 9#usize 14#usize (by decide) (by decide) (by decide) (by decide)

theorem chacha_loop0_ok (seed : Array U8 32#usize) :
    ∀ k (init : Array U32 16#usize) (i : Usize), 8 - i.val ≤ k →
      ∃ res, fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
        seed init i = ok res := by
  intro k
  induction k with
  | zero =>
    intro init i hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body
    have hnot : ¬ (i < 8#usize) := by intro h; have : i.val < 8 := h; omega
    simp [hnot]
  | succ k ih =>
    intro init i hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body
    by_cases hlt : i < 8#usize
    · have hlt_v : i.val < 8 := hlt
      have hbody : (do
          let «at» ← 4#usize * i
          let i1 ← Array.index_usize seed «at»
          let i2 ← lift (core.convert.num.FromU32U8.from i1)
          let i3 ← «at» + 1#usize
          let i4 ← Array.index_usize seed i3
          let i5 ← lift (core.convert.num.FromU32U8.from i4)
          let i6 ← i5 * 256#u32
          let i7 ← i2 + i6
          let i8 ← «at» + 2#usize
          let i9 ← Array.index_usize seed i8
          let i10 ← lift (core.convert.num.FromU32U8.from i9)
          let i11 ← i10 * 65536#u32
          let i12 ← i7 + i11
          let i13 ← «at» + 3#usize
          let i14 ← Array.index_usize seed i13
          let i15 ← lift (core.convert.num.FromU32U8.from i14)
          let i16 ← i15 * 16777216#u32
          let i17 ← i12 + i16
          let i18 ← 4#usize + i
          let a ← Array.update init i18 i17
          let i19 ← i + 1#usize
          (ok (ControlFlow.cont (a, i19)) :
            Result (ControlFlow ((Array U32 16#usize) × Usize) (Array U32 16#usize))))
          ⦃ r => ∃ a' i', r = ControlFlow.cont (a', i') ∧ i'.val = i.val + 1 ⦄ := by
        have hf : ∀ x : U8, (core.convert.num.FromU32U8.from x).val = x.val :=
          core.convert.num.FromU32U8.from_val_eq
        simp only [lift, bind_ok]
        step as ⟨at0, hat0⟩
        step as ⟨i1, hi1⟩
        have h1b : (core.convert.num.FromU32U8.from i1).val < 256 := by rw [hf]; scalar_tac
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        have h4b : (core.convert.num.FromU32U8.from i4).val < 256 := by rw [hf]; scalar_tac
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        step as ⟨i9, hi9⟩
        have h9b : (core.convert.num.FromU32U8.from i9).val < 256 := by rw [hf]; scalar_tac
        step as ⟨i11, hi11⟩
        step as ⟨i12, hi12⟩
        step as ⟨i13, hi13⟩
        step as ⟨i14, hi14⟩
        have h14b : (core.convert.num.FromU32U8.from i14).val < 256 := by rw [hf]; scalar_tac
        step as ⟨i16, hi16⟩
        step as ⟨i17, hi17⟩
        step as ⟨i18, hi18⟩
        step as ⟨a, ha⟩
        step as ⟨i19, hi19⟩
        exact ⟨a, i19, rfl, by omega⟩
      obtain ⟨r, hr, a', i', hr_eq, hi'⟩ := TcpLayerAcceptable.ok_of_spec hbody
      simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
      exact ih a' i' (by omega)
    · simp [hlt]

theorem chacha_loop1_ok :
    ∀ k (state : Array U32 16#usize) (round : I32), 0 ≤ round.val → (10 - round.val).toNat ≤ k →
      ∃ res, fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
        state round = ok res := by
  intro k
  induction k with
  | zero =>
    intro state round h0 hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body
    have hnot : ¬ (round < 10#i32) := by intro h; have : round.val < 10 := h; omega
    simp [hnot]
  | succ k ih =>
    intro state round h0 hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body
    by_cases hlt : round < 10#i32
    · have hlt_v : round.val < 10 := hlt
      obtain ⟨s1, hs1, -⟩ := TcpLayerAcceptable.ok_of_spec (double_round_ok state)
      obtain ⟨r1, hr1, hr1v⟩ := TcpLayerAcceptable.ok_of_spec
        (IScalar.add_spec (x := round) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      have h1 : (1#i32 : I32).val = 1 := rfl
      simp only [hlt, ↓reduceIte, hs1, hr1, bind_ok]
      exact ih s1 r1 (by omega) (by omega)
    · simp [hlt]

theorem chacha_loop2_ok (init state : Array U32 16#usize) :
    ∀ k (out : Array U8 64#usize) (i : Usize), 16 - i.val ≤ k →
      ∃ res, fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
        init state out i = ok res := by
  intro k
  induction k with
  | zero =>
    intro out i hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body
    have hnot : ¬ (i < 16#usize) := by intro h; have : i.val < 16 := h; omega
    simp [hnot]
  | succ k ih =>
    intro out i hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body
    by_cases hlt : i < 16#usize
    · have hlt_v : i.val < 16 := hlt
      have hbody : (do
          let i1 ← Array.index_usize state i
          let i2 ← Array.index_usize init i
          let word ← lift (core.num.U32.wrapping_add i1 i2)
          let «at» ← 4#usize * i
          let i3 ← lift (UScalar.cast .U8 word)
          let out1 ← Array.update out «at» i3
          let i4 ← word >>> 8#i32
          let i5 ← «at» + 1#usize
          let i6 ← lift (UScalar.cast .U8 i4)
          let out2 ← Array.update out1 i5 i6
          let i7 ← word >>> 16#i32
          let i8 ← «at» + 2#usize
          let i9 ← lift (UScalar.cast .U8 i7)
          let out3 ← Array.update out2 i8 i9
          let i10 ← word >>> 24#i32
          let i11 ← «at» + 3#usize
          let i12 ← lift (UScalar.cast .U8 i10)
          let a ← Array.update out3 i11 i12
          let i13 ← i + 1#usize
          (ok (ControlFlow.cont (a, i13)) :
            Result (ControlFlow ((Array U8 64#usize) × Usize) (Array U8 64#usize))))
          ⦃ r => ∃ a' i', r = ControlFlow.cont (a', i') ∧ i'.val = i.val + 1 ⦄ := by
        step*
      obtain ⟨r, hr, a', i', hr_eq, hi'⟩ := TcpLayerAcceptable.ok_of_spec hbody
      simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
      exact ih a' i' (by omega)
    · simp [hlt]

theorem chacha_block_ok (seed : Array U8 32#usize) (counter : U64) :
    ∃ b, fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block () seed counter = ok b := by
  unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block
  dsimp only
  obtain ⟨init1, h0, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec (Array.repeat 16#usize 0#u32) 0#usize 1634760805#u32 (by simp))
  obtain ⟨init2, h1, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init1 1#usize 857760878#u32 (by simp))
  obtain ⟨init3, h2, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init2 2#usize 2036477234#u32 (by simp))
  obtain ⟨a, h3, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init3 3#usize 1797285236#u32 (by simp))
  rw [h0, bind_ok, h1, bind_ok, h2, bind_ok, h3, bind_ok]
  obtain ⟨init4, h4⟩ := chacha_loop0_ok seed 8 a 0#usize (by decide)
  rw [h4, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨init5, h5, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init4 12#usize (UScalar.cast .U32 counter) (by simp))
  obtain ⟨i1, hi1, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec counter 32#i32 (by decide) (by decide))
  obtain ⟨init6, h6, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init5 13#usize (UScalar.cast .U32 i1) (by simp))
  rw [h5, bind_ok, hi1, bind_ok, h6, bind_ok]
  obtain ⟨st, hst⟩ := chacha_loop1_ok 10 init6 0#i32 (by decide) (by decide)
  rw [hst, bind_ok]
  exact chacha_loop2_ok init6 st 16 (Array.repeat 64#usize 0#u8) 0#usize (by decide)

theorem put_address_v4_ok (out : Array U8 40#usize) (pos : Usize) (a : Array U8 4#usize)
    (hpos : pos.val + 5 ≤ 40) :
    ∃ pos' out', fictionet_core.endpoints.put_address out pos (.V4 a) = ok (pos', out') ∧
      pos'.val = pos.val + 5 := by
  have hloop : ∀ k (o : Array U8 40#usize) (i : Usize), 4 - i.val ≤ k →
      ∃ o', fictionet_core.endpoints.put_address_loop0 o pos a i = ok o' := by
    intro k
    induction k with
    | zero =>
      intro o i hk
      unfold fictionet_core.endpoints.put_address_loop0
      rw [loop]
      unfold fictionet_core.endpoints.put_address_loop0.body
      have hnot : ¬ (i < 4#usize) := by intro h; have : i.val < 4 := h; omega
      simp [hnot]
    | succ k ih =>
      intro o i hk
      unfold fictionet_core.endpoints.put_address_loop0
      rw [loop]
      unfold fictionet_core.endpoints.put_address_loop0.body
      by_cases hlt : i < 4#usize
      · have hlt_v : i.val < 4 := hlt
        have hb : (do
            let i1 ← Array.index_usize a i
            let i2 ← pos + 1#usize
            let i3 ← i2 + i
            let a1 ← Array.update o i3 i1
            let i4 ← i + 1#usize
            (ok (ControlFlow.cont (a1, i4)) :
              Result (ControlFlow ((Array U8 40#usize) × Usize) (Array U8 40#usize))))
            ⦃ r => ∃ o' i', r = ControlFlow.cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih o' i' (by omega)
      · simp [hlt]
  unfold fictionet_core.endpoints.put_address
  dsimp only
  obtain ⟨a1, ha1, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec out pos 4#u8 (by simp; omega))
  obtain ⟨o1, ho1⟩ := hloop 4 a1 0#usize (by decide)
  obtain ⟨p1, hp1, hp1v⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := pos) (y := 5#usize) (by scalar_tac))
  rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
  exact ⟨p1, o1, rfl, by simpa using hp1v⟩

theorem put_port_ok (out : Array U8 40#usize) (pos : Usize) (port : U16)
    (hpos : pos.val + 2 ≤ 40) :
    ∃ pos' out', fictionet_core.endpoints.put_port out pos port = ok (pos', out') ∧
      pos'.val = pos.val + 2 := by
  unfold fictionet_core.endpoints.put_port
  have hb : (do
      let i ← lift (UScalar.cast .U8 port)
      let out1 ← Array.update out pos i
      let i1 ← port >>> 8#i32
      let i2 ← pos + 1#usize
      let i3 ← lift (UScalar.cast .U8 i1)
      let out2 ← Array.update out1 i2 i3
      let i4 ← pos + 2#usize
      ok (i4, out2)) ⦃ r => r.1.val = pos.val + 2 ⦄ := by
    step*
  obtain ⟨⟨p1, out2⟩, hr, hp1⟩ := TcpLayerAcceptable.ok_of_spec hb
  exact ⟨p1, out2, hr, hp1⟩

theorem prf_v4_ok (key : Array U8 32#usize) (msg : Slice U8) (hlen : msg.length = 14) :
    ∃ a, fictionet_core.endpoints.prf
      fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () key msg = ok a := by
  have hl0 : ∀ k (pad : Array U8 48#usize) (o : Usize), 8 - o.val ≤ k →
      ∃ p', fictionet_core.endpoints.prf_loop0 14#usize pad o = ok p' := by
    intro k; induction k with
    | zero =>
      intro pad o hk
      unfold fictionet_core.endpoints.prf_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop0.body
      have hnot : ¬ (o < 8#usize) := by intro h; have : o.val < 8 := h; omega
      simp [hnot]
    | succ k ih =>
      intro pad o hk
      unfold fictionet_core.endpoints.prf_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop0.body
      by_cases hlt : o < 8#usize
      · have hlt_v : o.val < 8 := hlt
        have hb : (do
            let i ← lift (UScalar.cast .U64 14#usize)
            let i1 ← 8#usize * o
            let i2 ← i >>> i1
            let i3 ← lift (UScalar.cast .U8 i2)
            let a ← Array.update pad o i3
            let octet1 ← o + 1#usize
            (ok (ControlFlow.cont (a, octet1)) :
              Result (ControlFlow ((Array U8 48#usize) × Usize) (Array U8 48#usize))))
            ⦃ r => ∃ p' o', r = ControlFlow.cont (p', o') ∧ o'.val = o.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, p', o', hr_eq, ho'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih p' o' (by omega)
      · simp [hlt]
  have hl1 : ∀ k (pad : Array U8 48#usize) (pos : Usize), 14 - pos.val ≤ k →
      ∃ p', fictionet_core.endpoints.prf_loop1 msg 14#usize pad pos = ok p' := by
    intro k; induction k with
    | zero =>
      intro pad pos hk
      unfold fictionet_core.endpoints.prf_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop1.body
      have hnot : ¬ (pos < 14#usize) := by intro h; have : pos.val < 14 := h; omega
      simp [hnot]
    | succ k ih =>
      intro pad pos hk
      unfold fictionet_core.endpoints.prf_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop1.body
      by_cases hlt : pos < 14#usize
      · have hlt_v : pos.val < 14 := hlt
        have hb : (do
            let i ← Slice.index_usize msg pos
            let i1 ← 8#usize + pos
            let a ← Array.update pad i1 i
            let at1 ← pos + 1#usize
            (ok (ControlFlow.cont (a, at1)) :
              Result (ControlFlow ((Array U8 48#usize) × Usize) (Array U8 48#usize))))
            ⦃ r => ∃ p' pos', r = ControlFlow.cont (p', pos') ∧ pos'.val = pos.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, p', pos', hr_eq, hpos'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih p' pos' (by omega)
      · simp [hlt]
  have hl20 : ∀ (pad : Array U8 48#usize) (done1 : Usize), done1.val < 3 →
      ∀ k (word : U64) (shift : Usize), 8 - shift.val ≤ k →
        ∃ w', fictionet_core.endpoints.prf_loop2_loop0 pad done1 word shift = ok w' := by
    intro pad done1 hdone k; induction k with
    | zero =>
      intro word shift hk
      unfold fictionet_core.endpoints.prf_loop2_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop0.body
      have hnot : ¬ (shift < 8#usize) := by intro h; have : shift.val < 8 := h; omega
      simp [hnot]
    | succ k ih =>
      intro word shift hk
      unfold fictionet_core.endpoints.prf_loop2_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop0.body
      by_cases hlt : shift < 8#usize
      · have hlt_v : shift.val < 8 := hlt
        have hb : (do
            let i ← 8#usize * done1
            let i1 ← i + shift
            let i2 ← Array.index_usize pad i1
            let i3 ← lift (core.convert.num.FromU64U8.from i2)
            let i4 ← 8#usize * shift
            let i5 ← i3 <<< i4
            let word1 ← lift (word ||| i5)
            let shift1 ← shift + 1#usize
            (ok (ControlFlow.cont (word1, shift1)) :
              Result (ControlFlow (U64 × Usize) U64)))
            ⦃ r => ∃ w' s', r = ControlFlow.cont (w', s') ∧ s'.val = shift.val + 1 ⦄ := by
          simp only [lift, bind_ok]
          step*
        obtain ⟨r, hr, w', s', hr_eq, hs'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih w' s' (by omega)
      · simp [hlt]
  have hl21 : ∀ (blk : Array U8 64#usize) k (st : Array U8 32#usize) (c : Usize), 32 - c.val ≤ k →
      ∃ st', fictionet_core.endpoints.prf_loop2_loop1 st blk c = ok st' := by
    intro blk k; induction k with
    | zero =>
      intro st c hk
      unfold fictionet_core.endpoints.prf_loop2_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop1.body
      have hnot : ¬ (c < 32#usize) := by intro h; have : c.val < 32 := h; omega
      simp [hnot]
    | succ k ih =>
      intro st c hk
      unfold fictionet_core.endpoints.prf_loop2_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop1.body
      by_cases hlt : c < 32#usize
      · have hlt_v : c.val < 32 := hlt
        have hb : (do
            let i ← Array.index_usize blk c
            let a ← Array.update st c i
            let copied1 ← c + 1#usize
            (ok (ControlFlow.cont (a, copied1)) :
              Result (ControlFlow ((Array U8 32#usize) × Usize) (Array U8 32#usize))))
            ⦃ r => ∃ s' c', r = ControlFlow.cont (s', c') ∧ c'.val = c.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, s', c', hr_eq, hc'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih s' c' (by omega)
      · simp [hlt]
  have hl2 : ∀ (pad : Array U8 48#usize) k (st : Array U8 32#usize) (d : Usize), 3 - d.val ≤ k →
      ∃ st', fictionet_core.endpoints.prf_loop2
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () pad 3#usize st d = ok st' := by
    intro pad k; induction k with
    | zero =>
      intro st d hk
      unfold fictionet_core.endpoints.prf_loop2; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2.body
      have hnot : ¬ (d < 3#usize) := by intro h; have : d.val < 3 := h; omega
      simp [hnot]
    | succ k ih =>
      intro st d hk
      unfold fictionet_core.endpoints.prf_loop2; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2.body
      by_cases hlt : d < 3#usize
      · have hlt_v : d.val < 3 := hlt
        obtain ⟨w, hw⟩ := hl20 pad d hlt_v 8 0#u64 0#usize (by decide)
        obtain ⟨blk, hblk⟩ := chacha_block_ok st w
        obtain ⟨st1, hst1⟩ := hl21 blk 32 st 0#usize (by decide)
        obtain ⟨d2, hd2, hd2v⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.add_spec (x := d) (y := 1#usize) (by scalar_tac))
        have h1 : (1#usize : Usize).val = 1 := rfl
        simp only [hlt, ↓reduceIte, hw, bind_ok]
        rw [show fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block () st w = ok blk from hblk,
          bind_ok, hst1, bind_ok, hd2, bind_ok]
        simp only [bind_ok]
        exact ih st1 d2 (by omega)
      · simp [hlt]
  unfold fictionet_core.endpoints.prf fictionet_core.endpoints.PRF_MESSAGE
  have hsl : Slice.len msg = 14#usize := UScalar.eq_of_val_eq (by simpa using hlen)
  rw [hsl]
  simp only [show (14#usize < 40#usize) from by decide, ↓reduceIte, bind_ok]
  obtain ⟨p1, hp1⟩ := hl0 8 (Array.repeat 48#usize 0#u8) 0#usize (by decide)
  rw [hp1, bind_ok]
  obtain ⟨p2, hp2⟩ := hl1 14 p1 0#usize (by decide)
  rw [hp2, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := 8#usize) (y := 14#usize) (by scalar_tac))
  have hi1_22 : i1 = 22#usize := UScalar.eq_of_val_eq (by simpa using hi1v)
  rw [hi1, hi1_22, bind_ok]
  obtain ⟨w, hw, hwv⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.div_ceil.spec 22#usize 8#usize (by decide))
  have hw_3 : w = 3#usize := UScalar.eq_of_val_eq (by rw [hwv]; decide)
  rw [show core.num.Usize.div_ceil 22#usize 8#usize = ok 3#usize by rw [core.num.Usize.div_ceil, hw, hw_3],
    bind_ok]
  exact hl2 p2 3 key 0#usize (by decide)

theorem isn_v4_ok (key : Array U8 32#usize) :
    ∃ v, isn key row.incarnation.ends 0#u64 = ok v := by
  simp only [TcpEffect.isn_eq]
  have haddr : addresses_of row.incarnation.ends.network =
      ok (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32),
          fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) := by
    simp only [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v4]
    simp [row, v4, lift]
  rw [haddr, bind_ok]
  simp only [row, uncurry_apply_pair, lift, bind_ok]
  obtain ⟨off, hoff⟩ := EndpointsProofs.isn_hash_total key
    (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) 0#u16
    (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) 0#u16
  rw [hoff, bind_ok]
  exact ⟨_, rfl⟩

theorem ts_offset_v4_ok (key : Array U8 32#usize) :
    ∃ v, ts_offset key row.incarnation.ends = ok v := by
  simp only [TcpEffect.ts_offset_eq]
  have haddr : addresses_of row.incarnation.ends.network =
      ok (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32),
          fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) := by
    simp only [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v4]
    simp [row, v4, lift]
  rw [haddr, bind_ok]
  simp only [row, uncurry_apply_pair]
  exact EndpointsProofs.ts_offset_hash_total key
    (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) 0#u16
    (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) 0#u16

def reopenRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        state := .SynSent,
        isn := .Due,
        send := { row.incarnation.send with iss := 4294967296#u64, una := 4294967296#u64,
                                            «next» := 4294967296#u64, «max» := 4294967296#u64 } },
    reopen := { defReopen with from_tw := true, prev_max := 100#u64 } }

theorem syn_unsent_reopen_wit :
    user.Conn.syn_unsent asRef asMut asRefRuns asMutRuns reopenRow = ok true := by
  simp only [TcpEffect.syn_unsent_eq, TcpEffect.synUnsent]
  simp [reopenRow, row]

theorem plan_row_reopen_wit :
    ∃ okFlag row' built',
      plan_row asRef asMut asRefRuns asMutRuns reopenRow (Array.repeat 32#usize 0#u8) emptyBuilt 0#u64 =
        ok (okFlag, row', built') := by
  simp only [TcpEffect.plan_row_eq]
  rw [syn_unsent_reopen_wit, bind_ok]
  simp only [↓reduceIte]
  simp only [TcpEffect.seat_syn_iss_eq]
  obtain ⟨iss, hiss⟩ := isn_v4_ok (Array.repeat 32#usize 0#u8)
  have hiss' : isn (Array.repeat 32#usize 0#u8) reopenRow.incarnation.ends 0#u64 = ok iss := hiss
  rw [hiss', bind_ok]
  simp only [reopenRow, defReopen, ↓reduceIte, TcpEffect.sub0_eq, TcpEffect.wire_eq, TcpEffect.lt32_eq, lift, bind_ok]
  have hiss1 : ∃ iss1 : U32,
      (if (decide (0#u32 < core.num.U32.wrapping_sub iss
            (UScalar.cast UScalarTy.U32 (core.num.U64.saturating_sub 100#u64 1#u64 &&& 4294967295#u64))) &&
          decide (core.num.U32.wrapping_sub iss
            (UScalar.cast UScalarTy.U32 (core.num.U64.saturating_sub 100#u64 1#u64 &&& 4294967295#u64)) < 2147483648#u32)) = true
      then ok iss
      else ok (core.num.U32.wrapping_add (UScalar.cast UScalarTy.U32 (100#u64 &&& 4294967295#u64)) 1#u32)) =
      ok iss1 := by
    by_cases hc : (decide (0#u32 < core.num.U32.wrapping_sub iss
            (UScalar.cast UScalarTy.U32 (core.num.U64.saturating_sub 100#u64 1#u64 &&& 4294967295#u64))) &&
          decide (core.num.U32.wrapping_sub iss
            (UScalar.cast UScalarTy.U32 (core.num.U64.saturating_sub 100#u64 1#u64 &&& 4294967295#u64)) < 2147483648#u32)) = true
    · rw [ite_eq_left hc]; exact ⟨_, rfl⟩
    · rw [ite_eq_right hc]; exact ⟨_, rfl⟩
  obtain ⟨iss1, hiss1_eq⟩ := hiss1
  rw [hiss1_eq, bind_ok]
  obtain ⟨st, hst, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := 4294967296#u64) (y := core.convert.num.FromU64U32.from iss1)
      (by have : (core.convert.num.FromU64U32.from iss1).val = iss1.val :=
            core.convert.num.FromU64U32.from_val_eq iss1
          have : iss1.val < 4294967296 := by scalar_tac
          scalar_tac))
  have hst' : seq.CYCLE + core.convert.num.FromU64U32.from iss1 = ok st := by
    rw [seq.CYCLE_eq]; exact hst
  have hseat : ∀ c : conn.Conn (Slice U8) (Slice assemble.Run),
      c.incarnation.send_cold.urgent_active = false →
      user.Conn.seat_iss asRef asMut asRefRuns asMutRuns c iss1 = ok (TcpEffect.seated c st) :=
    fun c hc => (TcpEffect.seat_iss_effect asRef asMut asRefRuns asMutRuns c iss1 _).mpr (.quiet hst' hc)
  rw [hseat _ ?quiet, bind_ok]
  case quiet => decide +kernel
  simp only [bind_ok, TcpEffect.seated]
  have hplan_syn : ∀ (c : conn.Conn (Slice U8) (Slice assemble.Run)),
      c.incarnation.state = .SynSent → c.incarnation.send.next = c.incarnation.send.iss →
      output.Conn.plan asRef asMut asRefRuns asMutRuns c =
        ok (output.Planned.Segment { seq := c.incarnation.send.iss, text := 0#u64, flags := arrive.SYN }) := by
    intro c hst_c hnx
    exact (TcpEffect.plan_effect _ _ _ _ _ _).mpr
      (.syn hst_c (TcpEffect.plan_syn_at_iss _ _ _ _ arrive.SYN hnx) (TcpEffect.segment_or_nothing_eq _))
  rw [hplan_syn _ rfl rfl, bind_ok]
  dsimp only
  rw [ite_eq_right (lt_irrefl (0#u64)), ite_eq_right (lt_irrefl _)]
  rw [ite_eq_right (show ¬ (0#u64 > row.now) from by decide), bind_ok]
  have hbuild : ∀ (c : conn.Conn (Slice U8) (Slice assemble.Run)) (pl : output.Plan),
      c.incarnation.recv = row.incarnation.recv → c.recv_buffer = row.recv_buffer →
      c.incarnation.agreed = row.incarnation.agreed → c.incarnation.ends = row.incarnation.ends →
      c.incarnation.ecn = defEcn → c.incarnation.send_cold.urgent_active = false →
      c.incarnation.send_cold.active_ts_offer = .Current → c.reports = defReports →
      pl.flags = arrive.SYN → pl.text = 0#u64 →
      ∃ o, output.Conn.build asRef asMut asRefRuns asMutRuns c pl = ok o := by
    intro c pl hrc hrb hag he _ hsc hts _ hfl htxt
    obtain ⟨w, hw, -⟩ := TcpLayerAcceptable.ok_of_spec
      (window_field_ok asRef asMut asRefRuns asMutRuns c pl.flags (sl []) (by rw [hrb]; rfl) (by rw [hrb]; simp [row])
        (by rw [hag]; simp [row]) (by rw [hrc, hag]; simp only [row]; scalar_tac) (by rw [hrc]; simp [row, seq.LIMIT_eq]))
    have hnf : output.Conn.needs_full_header asRef asMut asRefRuns asMutRuns c pl = ok true := by
      rw [TcpEffect.needs_full_header_val]
      simp only [hfl, arrive.SYN_eq, show (2#u8 &&& 2#u8 != 0#u8) = true from by decide,
        Bool.true_or]
    have hstamps : TcpEffect.optionsStampsOn c = false := by
      unfold TcpEffect.optionsStampsOn
      rw [hag]
      rfl
    have hsynOnly : TcpEffect.optionsSynOnly pl.flags = true := by
      unfold TcpEffect.optionsSynOnly
      rw [hfl, arrive.SYN_eq, arrive.ACK_eq]
      decide
    have hoffer : conn.Conn.syn_timestamp_offer asRef asMut asRefRuns asMutRuns c =
        ok c.settings.offer_timestamps := by
      rewrite [conn.Conn.syn_timestamp_offer_eq]
      rw [hts]
    have hbase : ∃ base, TcpEffect.OptionsBase asRef asMut asRefRuns asMutRuns c pl.flags base := by
      cases hoft : c.settings.offer_timestamps with
      | false =>
        rw [hoft] at hoffer
        exact ⟨_, .no_timestamps hoffer (by simp [hstamps, hsynOnly])⟩
      | true =>
        rw [hoft] at hoffer
        have htsval : conn.Conn.tx_tsval asRef asMut asRefRuns asMutRuns c =
            ok (core.num.U32.wrapping_add (UScalar.cast .U32 (c.now &&& 4294967295#u64))
              c.incarnation.send_cold.ts_offset) := by
          rewrite [conn.Conn.tx_tsval_eq, TcpEffect.wire_eq]
          simp only [bind_ok]
        exact ⟨_, .with_timestamps hoffer (by simp [hstamps, hsynOnly]) htsval⟩
    obtain ⟨base, hbase_run⟩ := hbase
    have hopts_run : TcpEffect.OptionsRun asRef asMut asRefRuns asMutRuns c pl.flags (pl.text > 0#u64)
        { base with
          mss := some (UScalar.cast .U16 c.incarnation.agreed.receive_mss),
          window_scale := TcpEffect.optionsSynWindowScale c pl.flags,
          sack_permitted := TcpEffect.optionsSynSackPermitted c pl.flags } :=
      .syn (by rw [hfl, arrive.SYN_eq]; decide) hbase_run
    have hopts := (TcpEffect.options_effect asRef asMut asRefRuns asMutRuns c pl.flags (pl.text > 0#u64) _).mpr hopts_run
    have hack_run : TcpEffect.OutgoingAck c pl 0#u32 :=
      .no_ack (by rw [hfl, arrive.SYN_eq, arrive.ACK_eq]; decide)
    have hurg_run : TcpEffect.OutgoingUrgent c pl
        (TcpEffect.outgoingBaseFlags c pl) (TcpEffect.outgoingBaseFlags c pl) 0#u16 :=
      .off (by simp [TcpEffect.outgoingUrgentCond, hsc])
    have hseq_ok : seq.wire pl.seq = ok (UScalar.cast .U32 (pl.seq &&& 4294967295#u64)) := by
      rewrite [TcpEffect.wire_eq]
      rfl
    have houtg := (TcpEffect.outgoing_effect asRef asMut asRefRuns asMutRuns c pl w _).mpr
      (.mk hack_run hurg_run hseq_ok hopts)
    obtain ⟨o, ho, -⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpSegmentRfc.header_len_spec v4 _ 0#usize (UScalar.cast UScalarTy.Usize 0#u64))
    have hnet : c.incarnation.ends.network = v4 := by
      rw [he]
      rfl
    have ho' : fictionet_proto_tcp.segment.header_len c.incarnation.ends.network
        { source_port := c.incarnation.ends.local_port,
          destination_port := c.incarnation.ends.remote_port,
          sequence := UScalar.cast .U32 (pl.seq &&& 4294967295#u64),
          acknowledgment := 0#u32,
          flags := TcpEffect.outgoingBaseFlags c pl,
          window := w,
          urgent := 0#u16,
          options :=
            { base with
              mss := some (UScalar.cast .U16 c.incarnation.agreed.receive_mss),
              window_scale := TcpEffect.optionsSynWindowScale c pl.flags,
              sack_permitted := TcpEffect.optionsSynSackPermitted c pl.flags } }
        0#usize (UScalar.cast .Usize pl.text) = ok o := by
      rw [hnet, htxt]
      exact ho
    have hfull := (TcpEffect.full_header_len_effect asRef asMut asRefRuns asMutRuns c pl w
      (UScalar.cast .Usize pl.text) o).mpr (.mk houtg ho')
    cases o with
    | none =>
      exact ⟨none, (TcpEffect.build_effect asRef asMut asRefRuns asMutRuns c pl none).mpr
        (.full_none hw hnf hfull)⟩
    | some hdr =>
      exact ⟨some { plan := pl, header := hdr, window := w },
        (TcpEffect.build_effect asRef asMut asRefRuns asMutRuns c pl _).mpr
          (.full_some hw hnf hfull)⟩
  have hsplit3 : ∀ {α β γ δ : Type} (r : Result α) (f : α → Result (β × γ × δ)),
      (∃ a, r = ok a) → (∀ a, ∃ b c d, f a = ok (b, c, d)) →
      ∃ b c d, (do let a ← r; f a) = ok (b, c, d) := by
    rintro _ _ _ _ _ _ ⟨a, ha⟩ hf; rw [ha, bind_ok]; exact hf a
  refine hsplit3 _ _ (hbuild _ _ rfl rfl rfl rfl rfl (by simp [row, defSendCold, conn.SendCold.EMPTY_eq])
    (by simp [row, defSendCold, conn.SendCold.EMPTY_eq]) rfl rfl rfl) (fun o => ?_)
  cases o <;> exact ⟨_, _, _, rfl⟩

#rfc_acceptance TcpLayerTier1.plan_row_reopen_isn_rfc
  (witness := by
    obtain ⟨okFlag, row', built', hp⟩ := plan_row_reopen_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, reopenRow, row', Array.repeat 32#usize 0#u8, emptyBuilt, built',
      0#u64, okFlag, syn_unsent_reopen_wit, rfl, hp, trivial⟩)
  (mutant plan_row := fun _ _ _ _ r _ b _ =>
    ok (0#u8, { r with incarnation := { r.incarnation with send := { r.incarnation.send with iss := core.num.U64.saturating_sub r.reopen.prev_max 1#u64 } } }, b))
  (refutes := fun claim => by
    let rBad : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { reopenRow with incarnation := { reopenRow.incarnation with send := { reopenRow.incarnation.send with iss := 99#u64 } } }
    have hp : (ok (0#u8,
      { reopenRow with incarnation := { reopenRow.incarnation with send := { reopenRow.incarnation.send with iss := core.num.U64.saturating_sub reopenRow.reopen.prev_max 1#u64 } } },
      emptyBuilt) : Result _) = ok (0#u8, rBad, emptyBuilt) := by
      dsimp only [rBad, reopenRow, defReopen]
      rw [sat_sub_u64_eq 100#u64 1#u64 99#u64 (by decide)]
    have h := (claim asRef asMut asRefRuns asMutRuns reopenRow rBad (Array.repeat 32#usize 0#u8) emptyBuilt emptyBuilt
      0#u64 0#u8 syn_unsent_reopen_wit rfl hp).1
    revert h
    decide)
  (pin := 13750845138672422072)

def twSavedInc : conn.Incarnation :=
  { row.incarnation with
    state := .TimeWait,
    ts_recent := 7#u32,
    last_ack_sent := 100#u64,
    timers := { row.incarnation.timers with time_wait := 5000#u64, wake := 5000#u64 },
    send := { row.incarnation.send with iss := 0#u64, una := 200#u64, «next» := 200#u64, «max» := 200#u64 },
    recv := { row.incarnation.recv with irs := 0#u64, «next» := 100#u64, edge := 100#u64, urgent := 100#u64 } }

def twSavedRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation := { row.incarnation with state := .SynReceived },
    reopen := { saved := some twSavedInc, from_tw := true, prev_max := 200#u64 } }

/-- The saved TIME-WAIT deadline (5000 ms) has not passed at the row clock (0). -/
theorem twSaved_not_expired :
    ¬ ((twSavedInc.timers.time_wait.val ≤ twSavedRow.now.val ∧
        twSavedInc.timers.time_wait.val < seq.FAR.val) ∨
      (twSavedRow.now = seq.FAR ∧ twSavedInc.tw_at_far = true)) := by
  have hnow : twSavedRow.now.val = 0 := rfl
  have htw : twSavedInc.timers.time_wait.val = 5000 := rfl
  have hfar : twSavedInc.tw_at_far = false := rfl
  rintro (⟨h, _⟩ | ⟨_, h⟩)
  · rw [hnow, htw] at h
    exact absurd h (by decide)
  · rw [hfar] at h
    cases h

theorem restore_tw_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) :
    ∃ c', arrive.Conn.restore_time_wait iR iM eR eM c = ok c' := by
  unfold arrive.Conn.restore_time_wait
  simp only [TcpEffect.ring_clear_eq]
  simp only [TcpEffect.runs_clear_eq]
  cases c.reopen.saved with
  | none => exact ⟨c, rfl⟩
  | some saved =>
    simp only [lift, bind_ok, TcpLayerSettleIdle.settle_idle_eq]
    split <;>
      (simp only [bind_ok]
       obtain ⟨m, hm⟩ := refresh_cold_mask_ok iR iM eR eM _
       rw [hm, bind_ok]
       exact ⟨_, rfl⟩)

theorem reset_tw_ok :
    ∃ c_rst c_res,
      arrive.Conn.restore_time_wait asRef asMut asRefRuns asMutRuns twSavedRow = ok c_rst ∧
      arrive.Conn.reset asRef asMut asRefRuns asMutRuns twSavedRow = ok c_res := by
  obtain ⟨c_rst, hrst⟩ := restore_tw_ok asRef asMut asRefRuns asMutRuns twSavedRow
  refine ⟨c_rst, c_rst, hrst, ?_⟩
  have ⟨_, _, _, _, _, clock⟩ := TcpLayerTier1.restore_time_wait_fields
    asRef asMut asRefRuns asMutRuns twSavedRow c_rst hrst rfl
  obtain ⟨deadline, atFar⟩ := Prod.mk.inj (Option.some.inj clock)
  obtain ⟨due, run, dueIff⟩ := TcpLayerTier1.time_wait_due_spec
    asRef asMut asRefRuns asMutRuns c_rst twSavedRow.now
  have clear : due = false := by
    cases due with
    | false => rfl
    | true =>
      have expired := (dueIff.mp rfl).2
      rw [← deadline, ← atFar] at expired
      exact False.elim (twSaved_not_expired expired)
  have step : arrive.Conn.restore_time_wait_at asRef asMut asRefRuns asMutRuns
      twSavedRow twSavedRow.now = ok c_rst := by
    rw [arrive.Conn.restore_time_wait_at, hrst, bind_ok, run, bind_ok, clear]
    rfl
  have hasSaved : conn.ReopenState.has_saved twSavedRow.reopen = ok true := by
    rw [TcpLayerTier1.reopen_has_saved_eq]; rfl
  exact (TcpLayerReset.reset_effect asRef asMut asRefRuns asMutRuns twSavedRow c_rst).mpr
    (.timeWait rfl rfl hasSaved step)

theorem owe_chal_tw_ok :
    ∃ c_chal, conn.Conn.owe_challenge_ack asRef asMut asRefRuns asMutRuns twSavedRow = ok c_chal :=
  ⟨_, TcpEffect.owe_challenge_ack_eq asRef asMut asRefRuns asMutRuns twSavedRow⟩

#rfc_acceptance TcpLayerTier1.challenge_ack_and_tw_reopen_rfc
  (witness := by
    obtain ⟨c_chal, hchal⟩ := owe_chal_tw_ok
    obtain ⟨c_rst, c_res, hrst, hres⟩ := reset_tw_ok
    obtain ⟨okFlag, row', built', hplan⟩ := plan_row_reopen_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, twSavedRow, c_chal, c_rst, c_res, reopenRow, row',
      ackSegR, Array.repeat 32#usize 0#u8, emptyBuilt, built', 0#u64, okFlag,
      hchal, hrst, hres, syn_unsent_reopen_wit, rfl, hplan, trivial⟩)
  (mutant arrive.Conn.reset := fun _ _ _ _ c =>
    ok { c with incarnation := { c.incarnation with state := .Closed } })
  (refutes := fun claim => by
    obtain ⟨c_chal, hchal⟩ := owe_chal_tw_ok
    obtain ⟨c_rst, -, hrst, -⟩ := reset_tw_ok
    obtain ⟨okFlag, row', built', hplan⟩ := plan_row_reopen_wit
    have h := (claim asRef asMut asRefRuns asMutRuns twSavedRow c_chal c_rst
      { twSavedRow with incarnation := { twSavedRow.incarnation with state := .Closed } }
      reopenRow row' ackSegR (Array.repeat 32#usize 0#u8) emptyBuilt built' 0#u64 okFlag
      hchal hrst rfl syn_unsent_reopen_wit rfl hplan).2.2.1 twSavedInc rfl rfl rfl
    have hst := h.1
    rw [ite_eq_right twSaved_not_expired] at hst
    cases hst)
  (pin := 4980193303828695514)

/-! ## Whole-layer TCP top theorem (`TcpLayerTop.tcp_meets_rfc`) -/

def emptyRows : fictionet_core.layer.Rows Unit (conn.Conn (Slice U8) (Slice assemble.Run)) where
  count := fun _ => ok 0#usize
  row := fun _ _ => ok none
  row_mut := fun _ _ => ok (none, fun _ => ())

def topMem : memory.Memory Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := asRef
  coreconvertAsMutSelf_BufferSliceU8Inst := asMut
  coreconvertAsRefSelf_RunsSliceRunInst := asRefRuns
  coreconvertAsMutSelf_RunsSliceRunInst := asMutRuns
  fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst := emptyRows
  fictionet_corelayerPlacesSelf_RowsConnInst.place := fun _ _ x => ok (.Err x, ())
  fictionet_corelayerPlacesSelf_RowsConnInst.take := fun _ _ => ok (none, ())
  coreconvertAsRefSelf_OwedSliceOwedInst := asRefOwed
  coreconvertAsMutSelf_OwedSliceOwedInst := asMutOwed

def topHost : Tcp Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed) :=
  { rows := (),
    owed := sl1 owedRst,
    owed_start := 0#usize,
    owed_len := 0#usize,
    key := Std.Array.repeat 32#usize 0#u8,
    generation := 0#u64,
    turn := 0#usize,
    prepared := .Nothing,
    built := emptyBuilt,
    reports_owed := false,
    advice_owed := false,
    too_big := none,
    deferred_mask := 0#u8,
    deferred_at := seq.FAR,
    clock := 0#u64 }

def topCfgOf : Unit → TcpProtoSpec.LocalConfig := fun _ => testLocalCfg

def topEndpointCfg : TcpProtoSpec.EndpointConfig where
  rto := { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := some 60000 }
  r1 := .count 3
  r2 := some (.elapsed 100000)
  r1Syn := .count 3
  r2Syn := some (.elapsed 180000)
  keepIdle := 7200000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 1000
  challengeIntervalMs := 1000

def ackPacket : List U8 :=
  [0x45#u8, 0#u8, 0#u8, 40#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 6#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ ackBytes

def ackDg : fictionet_interface_datagrams.Datagram (Slice U8) :=
  ⟨sl ackPacket, 20#u32, 40#u32, .Destination, .Unicast, true, false, false, true, false⟩

theorem topHost_prepare_none :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare topMem topHost 0#u64 =
      ok (none, topHost) := by
  simp only [TcpEffect.Tcp.layer_prepare_eq, TcpEffect.Tcp.choose_len_eq]
  simp [topHost, topMem, emptyRows, bind_ok, TcpLayerStepClock.clock_at_eq]

theorem topHost_wake_far :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake topMem topHost =
      ok seq.FAR := by
  simp only [TcpEffect.Tcp.layer_wake_eq]
  simp only [TcpEffect.Tcp.earliest_eq]
  simp (config := {singlePass := true}) only [TcpEffect.Tcp.earliest_loop_eq]
  simp only [topHost, topMem, emptyRows, lift, bind_ok]
  obtain ⟨h, hh, hhv⟩ := UScalar.div_spec (x := seq.FAR) (y := 2#u64) (by simp)
  have hh_ne0 : h.val ≠ 0 := by
    have hfar : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
    simp at hhv; omega
  simp [hh, hh_ne0]

theorem topHost_pull_nothing :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      topMem topHost 0#u64 = ok (.Nothing, topHost) := by
  simp only [TcpEffect.Tcp.takes_pull_eq]
  simp [topHost]

private theorem flatMap_nil_elem {α β : Type} {f : α → List β} {l : List α}
    (h : l.flatMap f = []) : ∀ x ∈ l, f x = [] := by
  intro x hx
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp hx with rfl | hr
    · exact h.1
    · exact ih h.2 hr

private theorem flatMap_singleton_exists {α β : Type} {f : α → List β} {l : List α} {b : β}
    (h : l.flatMap f = [b]) :
    ∃ pre e post, l = pre ++ e :: post ∧ f e = [b] ∧
      pre.flatMap f = [] ∧ post.flatMap f = [] := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.flatMap_cons] at h
    cases ha : f a with
    | nil =>
      rw [ha, List.nil_append] at h
      obtain ⟨pre, e, post, rfl, hfe, hpre, hpost⟩ := ih h
      exact ⟨a :: pre, e, post, rfl, hfe, by simp [ha, hpre], hpost⟩
    | cons x xs =>
      rw [ha, List.cons_append] at h
      injection h with hxb htail
      subst hxb
      simp only [List.append_eq_nil_iff] at htail
      obtain ⟨rfl, hrest⟩ := htail
      exact ⟨[], a, rest, rfl, ha, rfl, hrest⟩

private theorem subLog_append {Msg : Type} (nm : Nat)
    (l1 l2 : List (TcpProtoSpec.HostForm.HostEv Msg)) :
    TcpProtoSpec.HostForm.subLog nm (l1 ++ l2) =
      TcpProtoSpec.HostForm.subLog nm l1 ++ TcpProtoSpec.HostForm.subLog nm l2 := by
  induction l1 with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | conn n z =>
      simp only [List.cons_append, TcpProtoSpec.HostForm.subLog]
      by_cases h : n = nm <;> simp [h, ih]
    | closed _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | listen _ _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | ignored _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | discarded _ _ _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | refused _ _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih

private theorem subLog_mem {Msg : Type} (nm : Nat)
    (l : List (TcpProtoSpec.HostForm.HostEv Msg)) (x : TcpProtoSpec.HostForm.Tagged Msg)
    (hx : x ∈ TcpProtoSpec.HostForm.subLog nm l) :
    TcpProtoSpec.HostForm.HostEv.conn nm x ∈ l := by
  induction l with
  | nil => simp [TcpProtoSpec.HostForm.subLog] at hx
  | cons y ys ih =>
    cases y with
    | conn n z =>
      simp only [TcpProtoSpec.HostForm.subLog] at hx
      by_cases h : n = nm
      · subst h
        simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hr)
      · simp only [h, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | closed _ _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | listen _ _ _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | ignored _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | discarded _ _ _ _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | refused _ _ _ _ => exact List.mem_cons_of_mem _ (ih hx)

private theorem entries_mem_cases {Msg : Type} (xs : List (TcpProtoSpec.Ev Msg))
    (ent : TcpProtoSpec.Entry Msg) (hxs : ent ∈ TcpProtoSpec.entries xs) :
    (∃ e0 ∈ xs, e0 = .entry ent) ∨ ∃ t s err, ent = .optionReset t s err := by
  induction xs with
  | nil => simp [TcpProtoSpec.entries] at hxs
  | cons z zs ih =>
    cases z with
    | entry e' =>
      simp only [TcpProtoSpec.entries, List.mem_cons] at hxs
      rcases hxs with rfl | hr
      · exact Or.inl ⟨.entry ent, List.mem_cons_self, rfl⟩
      · rcases ih hr with ⟨e0, he0, rfl⟩ | hopt
        · exact Or.inl ⟨.entry ent, List.mem_cons_of_mem _ he0, rfl⟩
        · exact Or.inr hopt
    | dropped _ _ _ =>
      rcases ih hxs with ⟨e0, he0, rfl⟩ | hopt
      · exact Or.inl ⟨.entry ent, List.mem_cons_of_mem _ he0, rfl⟩
      · exact Or.inr hopt
    | reset t s err =>
      simp only [TcpProtoSpec.entries, List.mem_cons] at hxs
      rcases hxs with rfl | hr
      · exact Or.inr ⟨t, s.bytes, err, rfl⟩
      · rcases ih hr with ⟨e0, he0, rfl⟩ | hopt
        · exact Or.inl ⟨.entry ent, List.mem_cons_of_mem _ he0, rfl⟩
        · exact Or.inr hopt

private theorem eraseFirstAbort_len {nm : Nat} {abs : List (Nat × TcpProtoSpec.HostCalls.QueuedReply)}
    {p : Nat × TcpProtoSpec.HostCalls.QueuedReply}
    (hf : abs.find? (fun x => x.1 == nm) = some p) :
    (TcpProtoSpec.HostCalls.eraseFirstAbort nm abs).length + 1 = abs.length := by
  induction abs with
  | nil => simp at hf
  | cons a rest ih =>
    simp only [List.find?_cons, TcpProtoSpec.HostCalls.eraseFirstAbort] at hf ⊢
    cases h : (a.1 == nm) <;> simp [h] at hf ⊢
    have := ih hf; omega

private theorem owedFrom_ge_len {Msg : Type} (st : TcpProtoSpec.HostCalls.OwedState)
    (l : List (TcpProtoSpec.HostCalls.CallsEv Msg))
    (hdown : l.flatMap TcpProtoSpec.HostCalls.CallsEv.down = [])
    (st' : TcpProtoSpec.HostCalls.OwedState)
    (hq : TcpProtoSpec.HostCalls.owedFrom st l = some st') :
    st.replies.length + st.aborts.length ≤ st'.replies.length + st'.aborts.length ∧
      (∀ e ∈ l, match e with
        | .closedOwe _ _ _ _ | .listenOwe _ _ _ _ _
        | .connRstOwe _ _ _ _ _ _ _ | .abortOwe _ _ _ _ _ | .keepAliveAbortOwe _ _ _ _ _ =>
          st.replies.length + st.aborts.length < st'.replies.length + st'.aborts.length
        | _ => True) := by
  induction l generalizing st with
  | nil =>
    simp only [TcpProtoSpec.HostCalls.owedFrom, Option.some.injEq] at hq
    subst hq
    exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons e rest ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at hdown
    obtain ⟨hd_e, hd_rest⟩ := hdown
    simp only [TcpProtoSpec.HostCalls.owedFrom] at hq
    cases hs : TcpProtoSpec.HostCalls.owedStep st e with
    | none => rw [hs] at hq; cases hq
    | some st1 =>
      rw [hs] at hq
      obtain ⟨hle1, hmem1⟩ := ih st1 hd_rest hq
      have hq1_ge : st.replies.length + st.aborts.length ≤ st1.replies.length + st1.aborts.length := by
        cases e with
        | host he =>
          simp only [TcpProtoSpec.HostCalls.owedStep] at hs
          split at hs
          · cases hs; exact Nat.le_refl _
          · cases hs
        | closedOwe _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]; simp
        | listenOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]; simp
        | connRstOwe _ _ _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]; simp
        | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]; simp
        | flushAbort _ nm =>
          simp only [TcpProtoSpec.HostCalls.owedStep] at hs
          cases hf : st.aborts.find? (fun p => p.1 == nm) with
          | none => rw [hf] at hs; cases hs
          | some p =>
            rw [hf] at hs; simp only [Option.some.injEq] at hs; rw [← hs]
            have hlen := eraseFirstAbort_len hf
            simp only [List.length_append, List.length_singleton]; omega
        | sendReply _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | unsentReply _ _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | sendConnReply _ _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | unsentConnReply _ _ _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | unsentSeg _ _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | deferred _ _ | queueReport _ _ _ | release _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | negativeAdvice _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | pullReport _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | unmatchedIcmp _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | unmatchedPath _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | hostRefused _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | localSetting _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | clockTick _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | upperRefusal _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
      refine ⟨Nat.le_trans hq1_ge hle1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · cases x with
        | closedOwe _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs] at hle1; simp at hle1; omega
        | listenOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs] at hle1; simp at hle1; omega
        | connRstOwe _ _ _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs] at hle1; simp at hle1; omega
        | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs] at hle1; simp at hle1; omega
        | _ => trivial
      · have hm := hmem1 x hrest
        cases x with
        | closedOwe _ _ _ _ => exact Nat.lt_of_le_of_lt hq1_ge hm
        | listenOwe _ _ _ _ _ => exact Nat.lt_of_le_of_lt hq1_ge hm
        | connRstOwe _ _ _ _ _ _ _ => exact Nat.lt_of_le_of_lt hq1_ge hm
        | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ => exact Nat.lt_of_le_of_lt hq1_ge hm
        | _ => trivial

private theorem no_sent_recv_phase_start (a : TcpProtoSpec.Agreed) (tr : List TcpProtoSpec.Event)
    (hno : ∀ e ∈ tr, (∀ tx, e ≠ .sent tx) ∧ (∀ rx, e ≠ .received rx)) :
    TcpProtoSpec.phase a tr = .start := by
  have hrxs : TcpProtoSpec.rxs tr = [] := by
    unfold TcpProtoSpec.rxs
    rw [List.filterMap_eq_nil_iff]
    intro e he
    cases e with
    | received x => exact absurd rfl ((hno _ he).2 x)
    | _ => rfl
  have htxs : TcpProtoSpec.txs tr = [] := by
    unfold TcpProtoSpec.txs
    rw [List.filterMap_eq_nil_iff]
    intro e he
    cases e with
    | sent x => exact absurd rfl ((hno _ he).1 x)
    | _ => rfl
  unfold TcpProtoSpec.phase TcpProtoSpec.established TcpProtoSpec.peerSyn TcpProtoSpec.ourSyns
  rw [hrxs, htxs]
  rfl

private theorem prefix_record_empty {Msg Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig}
    (pre suf : List (TcpProtoSpec.HostForm.HostEv Msg))
    (cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)) (nm : Nat)
    (hrr : TcpProtoSpec.HostForm.RecReads cfgOf secret tolPpm cfg
      (TcpProtoSpec.HostForm.subLog nm (pre ++ suf)) (cs nm))
    (hab_pre : pre.flatMap TcpProtoSpec.HostForm.HostEv.above = [])
    (hbel_pre : pre.flatMap TcpProtoSpec.HostForm.HostEv.below = [])
    (hdown_pre : ∀ d ∈ pre.flatMap TcpProtoSpec.HostForm.HostEv.down,
      ∀ src dst b ec df m, d ≠ .conn src dst (.segment b ec df m)) :
    TcpProtoSpec.HostForm.recordAt cs pre nm = ⟨[], []⟩ := by
  have hsub_app := subLog_append nm pre suf
  have hawaits : TcpProtoSpec.HostForm.awaitsAt nm pre = none := by
    unfold TcpProtoSpec.HostForm.awaitsAt
    rw [List.getLast?_eq_none_iff, List.filterMap_eq_nil_iff]
    intro x hx
    have ha := flatMap_nil_elem hab_pre _ (subLog_mem nm pre x hx)
    simp only [TcpProtoSpec.HostForm.HostEv.above, TcpProtoSpec.HostForm.Tagged.above,
      List.map_eq_nil_iff] at ha
    cases hxev : x.ev with
    | entry ent =>
      cases ent with
      | user _ uc => cases uc <;> simp [hxev, TcpProtoSpec.Ev.above] at ha ⊢
      | _ => simp [TcpProtoSpec.Ev.isOpen]
    | _ => simp [TcpProtoSpec.Ev.isOpen]
  have hno_sr_pre : ∀ x ∈ TcpProtoSpec.HostForm.subLog nm pre,
      (∀ tx sm, x.ev ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, x.ev ≠ .entry (.received rx rm)) ∧
      (∀ t uc, x.ev = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk_all : (TcpProtoSpec.HostForm.subLog nm (pre ++ suf))[k]? =
        some (TcpProtoSpec.HostForm.subLog nm pre)[k] := by
      rw [hsub_app, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    obtain ⟨c, -, htag⟩ := hrr.2.2.2.2.2.2.2.1 k _ hk_all
    have hmem := subLog_mem nm pre _ (List.getElem_mem hk)
    refine ⟨?_, ?_, ?_⟩
    · intro tx sm heq
      have hpair := htag.2.1 (by simp [heq, TcpProtoSpec.Ev.addressed])
      have hd : TcpProtoSpec.HostForm.Down.conn c.pair.localSocket.address c.pair.remoteSocket.address
          (.segment tx.bytes tx.ect tx.dontFragment sm) ∈ pre.flatMap TcpProtoSpec.HostForm.HostEv.down :=
        List.mem_flatMap.mpr ⟨_, hmem, by
          simp [TcpProtoSpec.HostForm.HostEv.down, TcpProtoSpec.HostForm.Tagged.down,
            hpair, heq, TcpProtoSpec.Ev.down]⟩
      exact hdown_pre _ hd _ _ _ _ _ _ rfl
    · intro rx rm heq
      have hpair := htag.2.1 (by simp [heq, TcpProtoSpec.Ev.addressed])
      have hb := flatMap_nil_elem hbel_pre _ hmem
      simp [TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostForm.Tagged.below,
        hpair, heq, TcpProtoSpec.Ev.below] at hb
    · intro t uc heq
      have ha := flatMap_nil_elem hab_pre _ hmem
      cases uc <;> simp [TcpProtoSpec.HostForm.HostEv.above, TcpProtoSpec.HostForm.Tagged.above,
        heq, TcpProtoSpec.Ev.above] at ha ⊢
  obtain ⟨⟨c0, rest, hcs, hfresh, hcar⟩, hlink, -, -, -, hlog, -, -, hoks⟩ := hrr
  have hpre_take : (((cs nm).map fun x => x.own).flatten).take (TcpProtoSpec.HostForm.subLog nm pre).length =
      (TcpProtoSpec.HostForm.subLog nm pre).map TcpProtoSpec.HostForm.Tagged.ev := by
    rw [← hlog, hsub_app, List.map_append, List.take_left' (by simp)]
  have hno_ev_take : ∀ e ∈ (((cs nm).map fun x => x.own).flatten).take (TcpProtoSpec.HostForm.subLog nm pre).length,
      (∀ tx sm, e ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, e ≠ .entry (.received rx rm)) ∧
      (∀ t uc, e = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True) := by
    rw [hpre_take]
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact hno_sr_pre x hx
  have hcur_no_sr : ∀ (incs : List (TcpProtoSpec.HostForm.Inc Msg))
      (before : Option (TcpProtoSpec.Conn Msg)) (k : Nat) c l,
      (∀ d0 r0, incs = d0 :: r0 → d0.start = .fresh ∧ d0.carried = []) →
      TcpProtoSpec.Linked before (incs.map TcpProtoSpec.HostForm.Inc.toConn) →
      (∀ d ∈ incs, d.Ok cfgOf secret tolPpm cfg) →
      (∀ e ∈ ((incs.map fun x => x.own).flatten).take k,
        (∀ tx sm, e ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, e ≠ .entry (.received rx rm)) ∧
        (∀ t uc, e = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True)) →
      TcpProtoSpec.HostForm.current incs k = some (c, l) →
      c ∈ incs ∧ (∃ m, l = c.carried ++ c.own.take m ∧ c.carried = []) ∧
        ∀ e ∈ l, (∀ tx sm, e ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, e ≠ .entry (.received rx rm)) ∧
          (∀ t uc, e = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True) := by
    intro incs
    induction incs with
    | nil => intro _ _ _ _ _ _ _ _ hc; simp [TcpProtoSpec.HostForm.current] at hc
    | cons d rest ih =>
      intro before k c l hfirst hlnk hok hev hcur'
      obtain ⟨hstart_d, hcar_d⟩ := hfirst d rest rfl
      cases rest with
      | nil =>
        simp only [TcpProtoSpec.HostForm.current, Option.some.injEq, Prod.mk.injEq] at hcur'
        obtain ⟨rfl, rfl⟩ := hcur'
        refine ⟨List.mem_cons_self, ⟨k, rfl, hcar_d⟩, fun e he => ?_⟩
        simp only [hcar_d, List.nil_append] at he
        exact hev e (by simpa using he)
      | cons d2 rest2 =>
        simp only [TcpProtoSpec.HostForm.current] at hcur'
        split at hcur'
        · rename_i hlt
          simp only [Option.some.injEq, Prod.mk.injEq] at hcur'
          obtain ⟨rfl, rfl⟩ := hcur'
          refine ⟨List.mem_cons_self, ⟨k, rfl, hcar_d⟩, fun e he => ?_⟩
          simp only [hcar_d, List.nil_append] at he
          have hsub : d.own.take k = (((d :: d2 :: rest2).map fun x => x.own).flatten).take k := by
            simp only [List.map_cons, List.flatten_cons, List.take_append_of_le_length (Nat.le_of_lt hlt)]
          rw [hsub] at he
          exact hev e he
        · rename_i hge
          have hle : d.own.length ≤ k := Nat.le_of_not_lt hge
          have hd_no_sr : ∀ e ∈ d.own, (∀ tx sm, e ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, e ≠ .entry (.received rx rm)) ∧
              (∀ t uc, e = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True) := by
            intro e he
            apply hev e
            simp only [List.map_cons, List.flatten_cons]
            rw [List.take_append]
            exact List.mem_append_left _ (by rwa [List.take_of_length_le hle])
          have hd_shape : TcpProtoSpec.ShapeOk (TcpProtoSpec.entries d.own) := by
            obtain ⟨_, -, -, htr⟩ := hok d List.mem_cons_self
            have hlog_d : d.log = d.own := by simp [TcpProtoSpec.Conn.log, hcar_d]
            rw [hlog_d] at htr
            exact htr.1
          have hd2_fresh : d2.start = .fresh ∧ d2.carried = [] := by
            obtain ⟨-, hns, hcar2⟩ := hlnk.1
            have hns_f : TcpProtoSpec.nextStart d.toConn before = .fresh := by
              unfold TcpProtoSpec.nextStart TcpProtoSpec.Conn.proto TcpProtoSpec.Conn.log
              rw [hcar_d, List.nil_append]
              cases hgl : (TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).getLast? with
              | none => rfl
              | some ev_last =>
                cases ev_last with
                | received rx =>
                  exfalso
                  have hmem_p : TcpProtoSpec.Event.received rx ∈ TcpProtoSpec.proj (TcpProtoSpec.entries d.own) :=
                    List.mem_of_getLast? hgl
                  unfold TcpProtoSpec.proj at hmem_p
                  obtain ⟨ent, hent, hte⟩ := List.mem_filterMap.mp hmem_p
                  rcases entries_mem_cases d.own ent hent with ⟨e0, he0, rfl⟩ | ⟨t, s, err, rfl⟩
                  · cases ent with
                    | received rx' rm' => exact (hd_no_sr _ he0).2.1 rx' rm' rfl
                    | wire we =>
                      simp only [TcpProtoSpec.Entry.event?, Option.some.injEq] at hte
                      subst hte
                      exact hd_shape _ hent
                    | user _ uc => cases uc <;> simp [TcpProtoSpec.Entry.event?] at hte
                    | _ => simp [TcpProtoSpec.Entry.event?] at hte
                  · simp [TcpProtoSpec.Entry.event?] at hte
                | closed tc cause =>
                  have hd_proj_no_sr : ∀ e ∈ TcpProtoSpec.proj (TcpProtoSpec.entries d.own),
                      (∀ tx, e ≠ .sent tx) ∧ (∀ rx, e ≠ .received rx) := by
                    intro e he
                    unfold TcpProtoSpec.proj at he
                    obtain ⟨ent, hent, hte⟩ := List.mem_filterMap.mp he
                    rcases entries_mem_cases d.own ent hent with ⟨e0, he0, rfl⟩ | ⟨t, s, err, rfl⟩
                    · cases ent with
                      | sent tx' sm' => exact absurd rfl ((hd_no_sr _ he0).1 tx' sm')
                      | received rx' rm' => exact absurd rfl ((hd_no_sr _ he0).2.1 rx' rm')
                      | wire we =>
                        simp only [TcpProtoSpec.Entry.event?, Option.some.injEq] at hte
                        subst hte
                        exact ⟨fun _ h => by subst h; exact hd_shape _ hent,
                          fun _ h => by subst h; exact hd_shape _ hent⟩
                      | user _ uc =>
                        cases uc <;> simp [TcpProtoSpec.Entry.event?] at hte
                        subst hte
                        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                      | _ => simp [TcpProtoSpec.Entry.event?] at hte
                    · simp [TcpProtoSpec.Entry.event?] at hte
                  have hclose_not_sr : TcpProtoSpec.CloseOk d.agreed
                      ((TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).dropLast) tc cause := by
                    obtain ⟨_, -, -, htr⟩ := hok d List.mem_cons_self
                    have hlog_d : d.log = d.own := by simp [TcpProtoSpec.Conn.log, hcar_d]
                    rw [hlog_d] at htr
                    have hv_d := htr.2.2.2.2.1
                    have hne : (TcpProtoSpec.proj (TcpProtoSpec.entries d.own)) ≠ [] := by
                      intro h0; rw [h0] at hgl; cases hgl
                    obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat _).resolve_left hne
                    rw [List.concat_eq_append] at hsp
                    have hlast_eq : (TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).getLast? = some last := by
                      rw [hsp]; simp
                    rw [hgl] at hlast_eq; cases hlast_eq
                    have hinit_eq : (TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).dropLast = init := by
                      rw [hsp]; simp
                    rw [hinit_eq]
                    have hwp_last : ∀ (acc xs : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event),
                        (acc ++ xs, e) ∈ TcpProtoSpec.withPrefixAux acc (xs ++ [e]) := by
                      intro acc xs e
                      induction xs generalizing acc with
                      | nil => simp [TcpProtoSpec.withPrefixAux]
                      | cons y ys ih =>
                        simp only [List.cons_append, TcpProtoSpec.withPrefixAux, List.mem_cons]
                        right; simpa [List.append_assoc] using ih (acc ++ [y])
                    have hev_c := hv_d.2.2.2.2.2.2.2.2.2.2 (init, .closed tc cause)
                      (by rw [hsp]; exact hwp_last [] init (.closed tc cause))
                    exact hev_c.2.2.2.2.2.2
                  have hph_start : TcpProtoSpec.phase d.agreed
                      ((TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).dropLast) = .start :=
                    no_sent_recv_phase_start d.agreed _ (fun e he =>
                      hd_proj_no_sr e (List.dropLast_subset _ he))
                  cases cause with
                  | toListenTimeout =>
                    exfalso
                    have hrel : TcpProtoSpec.relistens d.agreed
                        ((TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).dropLast) = true := hclose_not_sr
                    simp [TcpProtoSpec.relistens, hph_start] at hrel
                  | hardIcmp passive =>
                    exfalso
                    rcases hclose_not_sr with hph | hph <;> (rw [hph_start] at hph; cases hph)
                  | _ => rfl
                | _ => rfl
            rw [hns_f] at hns
            have hns' : d2.start = .fresh := hns.resolve_right (fun ⟨h, _⟩ => by cases h)
            rw [hns'] at hcar2
            exact ⟨hns', hcar2⟩
          obtain ⟨hmem_r, hcar_r, hno_r⟩ := ih (some d.toConn) (k - d.own.length) c l
            (fun _ _ h => by injection h with h1 _; subst h1; exact hd2_fresh)
            hlnk.2
            (fun x hx => hok x (List.mem_cons_of_mem _ hx))
            (fun e he => by
              apply hev e
              simp only [List.map_cons, List.flatten_cons]
              rw [List.take_append]
              exact List.mem_append_right _ he)
            hcur'
          exact ⟨List.mem_cons_of_mem _ hmem_r, hcar_r, hno_r⟩
  unfold TcpProtoSpec.HostForm.recordAt
  rw [hawaits]
  unfold TcpProtoSpec.HostForm.stateOf
  cases hcur : TcpProtoSpec.HostForm.current (cs nm) (TcpProtoSpec.HostForm.subLog nm pre).length with
  | none => rfl
  | some cl =>
    obtain ⟨c, l⟩ := cl
    by_cases hend : TcpProtoSpec.ended (TcpProtoSpec.proj (TcpProtoSpec.entries l)) = true
    · simp [hend]
    · simp only [hend, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hc_mem, ⟨m, hl_eq, hc_car⟩, hl_no_sr⟩ := hcur_no_sr (cs nm) none
        (TcpProtoSpec.HostForm.subLog nm pre).length c l
        (fun _ _ h => by rw [hcs] at h; injection h with h1 _; subst h1; exact ⟨hfresh, hcar⟩)
        hlink hoks hno_ev_take hcur
      have hc_shape : TcpProtoSpec.ShapeOk (TcpProtoSpec.entries c.own) := by
        obtain ⟨_, -, -, htr⟩ := hoks c hc_mem
        have hlog_c : c.log = c.own := by simp [TcpProtoSpec.Conn.log, hc_car]
        rw [hlog_c] at htr
        exact htr.1
      have hproj_no_sr : ∀ e ∈ TcpProtoSpec.proj (TcpProtoSpec.entries l),
          (∀ tx, e ≠ .sent tx) ∧ (∀ rx, e ≠ .received rx) := by
        intro e he
        unfold TcpProtoSpec.proj at he
        obtain ⟨ent, hent, hte⟩ := List.mem_filterMap.mp he
        rcases entries_mem_cases l ent hent with ⟨e0, he0, rfl⟩ | ⟨t, s, err, rfl⟩
        · cases ent with
          | sent tx sm => exact absurd rfl ((hl_no_sr _ he0).1 tx sm)
          | received rx rm => exact absurd rfl ((hl_no_sr _ he0).2.1 rx rm)
          | wire we =>
            simp only [TcpProtoSpec.Entry.event?, Option.some.injEq] at hte
            subst hte
            have hent_c : TcpProtoSpec.Entry.wire we ∈ TcpProtoSpec.entries c.own := by
              rw [hl_eq, hc_car, List.nil_append] at he0
              have he0_c : TcpProtoSpec.Ev.entry (TcpProtoSpec.Entry.wire we) ∈ c.own :=
                List.mem_of_mem_take he0
              clear hent hc_shape
              generalize c.own = xs at he0_c ⊢
              induction xs with
              | nil => cases he0_c
              | cons z zs ihz =>
                rcases List.mem_cons.mp he0_c with rfl | hr
                · exact List.mem_cons_self
                · cases z with
                  | entry _ => exact List.mem_cons_of_mem _ (ihz hr)
                  | dropped _ _ _ => exact ihz hr
                  | reset _ _ _ => exact List.mem_cons_of_mem _ (ihz hr)
            have hsh := hc_shape _ hent_c
            constructor
            · intro tx h; subst h; exact hsh
            · intro rx h; subst h; exact hsh
          | user _ uc =>
            cases uc <;> simp [TcpProtoSpec.Entry.event?] at hte
            subst hte
            exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
          | _ => simp [TcpProtoSpec.Entry.event?] at hte
        · simp [TcpProtoSpec.Entry.event?] at hte
      rw [no_sent_recv_phase_start c.agreed _ hproj_no_sr]
      have hno_active : TcpProtoSpec.HostForm.activeOpen l = false := by
        unfold TcpProtoSpec.HostForm.activeOpen TcpProtoSpec.lastCall
        rw [beq_eq_false_iff_ne]
        intro heq
        have hmem := List.mem_of_head? heq
        obtain ⟨ent, hent_rev, hf⟩ := List.mem_filterMap.mp hmem
        have hent := List.mem_reverse.mp hent_rev
        rcases entries_mem_cases l ent hent with ⟨e0, he0, rfl⟩ | ⟨t, s, err, rfl⟩
        · cases ent with
          | user t uc =>
            have hna := (hl_no_sr _ he0).2.2 t uc rfl
            cases uc <;> simp at hf hna
          | _ => simp at hf
        · simp at hf
      simp [hno_active]

private theorem toHostLog_above_nil {Msg : Type} (l : List (TcpProtoSpec.HostCalls.CallsEv Msg))
    (h : l.flatMap TcpProtoSpec.HostCalls.CallsEv.above = []) :
    (TcpProtoSpec.HostCalls.toHostLog l).flatMap TcpProtoSpec.HostForm.HostEv.above = [] := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    cases z with
    | host he =>
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, List.append_eq_nil_iff]
      exact ⟨h.1, ih h.2⟩
    | abortOwe _ _ _ _ _ | release _ _ _ =>
      simp [TcpProtoSpec.HostCalls.CallsEv.above] at h
    | keepAliveAbortOwe _ _ _ _ _ =>
      simpa [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.above,
        TcpProtoSpec.HostForm.Tagged.above, TcpProtoSpec.Ev.above] using ih h.2
    | _ =>
      simp only [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.above,
        TcpProtoSpec.HostForm.Tagged.above, TcpProtoSpec.Ev.above,
        List.flatMap_cons, List.nil_append]
      exact ih h.2

private theorem toHostLog_below_nil {Msg : Type} (l : List (TcpProtoSpec.HostCalls.CallsEv Msg))
    (h : l.flatMap TcpProtoSpec.HostCalls.CallsEv.below = []) :
    (TcpProtoSpec.HostCalls.toHostLog l).flatMap TcpProtoSpec.HostForm.HostEv.below = [] := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    cases z with
    | host he =>
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, List.append_eq_nil_iff]
      have h1 : he.below = [] := by
        simpa [TcpProtoSpec.HostCalls.CallsEv.below] using h.1
      exact ⟨h1, ih h.2⟩
    | closedOwe _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at h
    | listenOwe _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at h
    | connRstOwe _ _ _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at h
    | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
      simp only [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.below,
        TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below,
        List.flatMap_cons, List.flatMap_nil, List.nil_append]
      exact ih h.2
    | release t n startsClose =>
      cases startsClose <;> simpa [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.below,
        TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below] using ih h.2
    | _ =>
      simp only [TcpProtoSpec.HostCalls.toHostLog]
      exact ih h.2

private theorem toHostLog_down_nil {Msg : Type} (l : List (TcpProtoSpec.HostCalls.CallsEv Msg))
    (h : l.flatMap TcpProtoSpec.HostCalls.CallsEv.down = [])
    (hno : ∀ z ∈ l, (∀ t a r bs, z ≠ .closedOwe t a r bs) ∧ (∀ t nm a r bs, z ≠ .listenOwe t nm a r bs) ∧
      (∀ t nm p x m tx mr, z ≠ .connRstOwe t nm p x m tx mr) ∧
      (∀ t nm p tx mr, z ≠ .abortOwe t nm p tx mr) ∧
      (∀ t nm p tx mr, z ≠ .keepAliveAbortOwe t nm p tx mr)) :
    ∀ d ∈ (TcpProtoSpec.HostCalls.toHostLog l).flatMap TcpProtoSpec.HostForm.HostEv.down,
      ∀ src dst b ec df m, d ≠ .conn src dst (.segment b ec df m) := by
  induction l with
  | nil => intro d hd; simp [TcpProtoSpec.HostCalls.toHostLog] at hd
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    have hz := hno z List.mem_cons_self
    have hzs := fun w hw => hno w (List.mem_cons_of_mem _ hw)
    cases z with
    | closedOwe t a r bs => exact absurd rfl (hz.1 t a r bs)
    | listenOwe t nm a r bs => exact absurd rfl (hz.2.1 t nm a r bs)
    | connRstOwe t nm p x m tx mr => exact absurd rfl (hz.2.2.1 t nm p x m tx mr)
    | abortOwe t nm p tx mr => exact absurd rfl (hz.2.2.2.1 t nm p tx mr)
    | keepAliveAbortOwe t nm p tx mr => exact absurd rfl (hz.2.2.2.2 t nm p tx mr)
    | host he =>
      intro d hd
      have hhe : he.down = [] := h.1
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, hhe, List.nil_append] at hd
      exact ih h.2 hzs d hd
    | unsentSeg _ _ _ _ _ =>
      simp [TcpProtoSpec.HostCalls.CallsEv.down] at h
    | negativeAdvice nm pair t =>
      intro d hd src dst b ec df m hseg
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, TcpProtoSpec.HostForm.HostEv.down,
        TcpProtoSpec.HostForm.Tagged.down, TcpProtoSpec.Ev.down, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons] at hd
      rcases hd with rfl | hd
      · cases hseg
      · exact ih h.2 hzs d hd src dst b ec df m hseg
    | release t n startsClose =>
      intro d hd
      cases startsClose <;>
        simp only [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.down,
          Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.flatMap_cons,
          List.nil_append] at hd <;>
        exact ih h.2 hzs d hd
    | _ =>
      intro d hd
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, TcpProtoSpec.HostForm.HostEv.down,
        TcpProtoSpec.HostForm.Tagged.down, List.nil_append] at hd
      exact ih h.2 hzs d hd

private theorem ackPacket_sl_val : ackDg.packet.val = ackPacket :=
  Slice.from_val _ _

private theorem stateOf_none_listening {Msg : Type} (cs : List (TcpProtoSpec.HostForm.Inc Msg))
    (k : Nat) : (TcpProtoSpec.HostForm.stateOf cs k none).listening = [] := by
  unfold TcpProtoSpec.HostForm.stateOf
  cases TcpProtoSpec.HostForm.current cs k with
  | none => rfl
  | some cl =>
    dsimp only
    split
    · rfl
    · split
      · split
        · rfl
        · split <;> rfl
      · rfl

#rfc_acceptance TcpLayerTop.tcp_meets_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Unit, Slice Owed, Unit, topMem, topCfgOf, (), 0, topEndpointCfg,
    topHost, 0#usize,
    ⟨id, fun _ => rfl, fun _ => ⟨id, rfl, fun _ _ => rfl⟩⟩,
    ⟨fun _ _ => ⟨none, fun _ => (), rfl, rfl⟩,
     fun _ _ _ _ h => by simp [topMem, emptyRows] at h,
     fun _ _ _ _ _ => rfl,
     fun t _ _ _ => Subsingleton.elim _ _⟩,
    rfl,
    fun places hp => by
      simp only [topMem, asRefOwed, topHost, sl1, Result.ok.injEq] at hp
      subst hp
      exact ⟨by simp [topHost, Slice.length], by simp [Slice.length]; scalar_tac⟩,
    rfl, rfl, rfl,
    fun i _ hi => by simp at hi,
    trivial⟩)
  (mutant Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple :=
    fun {M Bf Rn Rw Ow} mem =>
      { Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem with
        arrive := fun self _ _ => ok (.Done, self) })
  (refutes := fun claim => by
    obtain ⟨Rel, hRel0, hMeets⟩ := claim topMem topCfgOf () 0 topEndpointCfg topHost 0#usize
      ⟨id, fun _ => rfl, fun _ => ⟨id, rfl, fun _ _ => rfl⟩⟩
      ⟨fun _ _ => ⟨none, fun _ => (), rfl, rfl⟩,
       fun _ _ _ _ h => by simp [topMem, emptyRows] at h,
       fun _ _ _ _ _ => rfl,
       fun t _ _ _ => Subsingleton.elim _ _⟩
      rfl
      (fun places hp => by
        simp only [topMem, asRefOwed, topHost, sl1, Result.ok.injEq] at hp
        subst hp
        exact ⟨by simp [topHost, Slice.length], by simp [Slice.length]; scalar_tac⟩)
      rfl rfl rfl
      (fun i _ hi => by simp at hi)
    -- Step 1: deliver a valid 20-byte IPv4 ACK in CLOSED; the mutant silently drops it.
    let b1 : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport 6#u8 ackDg)
    obtain ⟨a1, s1, harr1, -, hor1⟩ := hMeets.arrive 0#u64 b1 hRel0
    rw [Result.ok.injEq, Prod.mk.injEq] at harr1
    obtain ⟨rfl, rfl⟩ := harr1
    rcases hor1 with ⟨es1, hRel1, hat1, hon1, -, -⟩ | ⟨-, hOwes, -⟩
    swap
    · obtain ⟨hd, s', hp⟩ := hOwes
      change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare topMem topHost 0#u64 = _ at hp
      rw [topHost_prepare_none] at hp
      simp at hp
    have hRel1 := hRel1 (by intro c; cases c)
    -- Step 2: `prepare` on the unchanged empty host returns `none`, forcing `Finished`.
    obtain ⟨o2, s2, es2, hprep2, hRel2, hat2, -, hnone2⟩ := hMeets.prepare 0#u64 hRel1
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare topMem topHost 0#u64 = _ at hprep2
    rw [topHost_prepare_none] at hprep2
    rw [Result.ok.injEq, Prod.mk.injEq] at hprep2
    obtain ⟨rfl, rfl⟩ := hprep2
    simp only [List.nil_append] at hat2 hnone2 hRel2
    have hrec0 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).Recoverable [] 0 :=
      TcpProtoSpec.HostCalls.recoverable_of_hostFinished TcpProtoSpec.HostForm.form_finished_nil rfl rfl List.Pairwise.nil
        (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h) 0
    have hclk0 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).clock [] 0#u64 = 0 := rfl
    have hrec1 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).Recoverable es1 0 := by
      rw [hclk0] at hon1
      simpa using hon1 hrec0
    have hlat_of_at : ∀ l : List (TcpProtoSpec.HostCalls.CallsEv fictionet_interface_datagrams.IcmpMessage),
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).At 0 l →
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).latest l = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [Machines.Rfc.latest]
        have hx0 : ((TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).time x).getD 0 = 0 := by
          cases ht : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).time x with
          | none => rfl
          | some t => rw [hl x List.mem_cons_self t ht]; rfl
        rw [hx0, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        rfl
    have hlat1 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).latest es1 = 0 := by
      rw [hclk0] at hat1
      exact hlat_of_at es1 hat1
    have hclk1 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).clock es1 0#u64 = 0 := by
      unfold Machines.Rfc.clock; rw [hlat1]; rfl
    have hlat2 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).latest (es1 ++ es2) = 0 := by
      rw [hclk0] at hat1
      rw [hclk1] at hat2
      exact hlat_of_at (es1 ++ es2) (fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hat1 e h1
        · exact hat2 e h2)
    obtain ⟨hon2, hpull2⟩ := hnone2 trivial
    rw [hclk1] at hon2
    have hrec2_1 := hon2 hrec1
    have hrec2_0 := Machines.Rfc.Recoverable.mono hrec2_1
      (t := (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).latest (es1 ++ es2))
      (by rw [hlat2]; omega)
    have hfin := (hpull2 ⟨topHost, topHost_pull_nothing⟩).2 seq.FAR topHost_wake_far
      (by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]) hrec2_0
    -- Extract Kept for `es := es1 ++ es2`.
    have k2 := hMeets.kept hRel2
    have hdown_nil : (es1 ++ es2).flatMap TcpProtoSpec.HostCalls.CallsEv.down = [] := by
      have kd := k2.down
      simp only [Machines.Calls.answer, Machines.Calls.downs, Machines.Rfc.madeDown,
        TcpProtoSpec.HostCalls.form] at kd
      exact List.forall₂_nil_left_iff.mp kd
    have hab_nil : (es1 ++ es2).flatMap TcpProtoSpec.HostCalls.CallsEv.above = [] := by
      simpa [Machines.Calls.answer, Machines.Calls.tookAbove, TcpProtoSpec.HostCalls.form] using k2.above
    have hbel_one : (es1 ++ es2).flatMap TcpProtoSpec.HostCalls.CallsEv.below =
        [TcpProtoSpec.HostCalls.CallsBelow.host
          (TcpProtoSpec.HostForm.Below.segment (.v4 0#32) (.v4 0#32)
            { bytes := List.map (fun b : U8 => UInt8.ofNat b.val) (sl ackBytes).val,
              facts := { segment := (), broadcastDestination := false, sourceValid := true,
                         more := false, ce := false, returnRoute := none, sourceUnspecified := true },
              ip := { localAddress := .v4 0#32, ipOptions := [] } })] := by
      have kb := k2.below
      simp only [List.nil_append, Machines.Calls.answer, Machines.Calls.tookBelow,
        List.append_nil, b1, TcpProtoSpec.HostCalls.form] at kb
      rw [kb]
      rw [ackPacket_sl_val]
      simp only [ackDg, sl_val]
      rfl
    obtain ⟨pre, e, post, hsplit, hfe, hpre_bel, -⟩ := flatMap_singleton_exists hbel_one
    obtain ⟨⟨cs, hreads, -⟩, hq0, -⟩ := hfin
    obtain ⟨-, hno_owe⟩ := owedFrom_ge_len TcpProtoSpec.HostCalls.OwedState.empty (es1 ++ es2) hdown_nil TcpProtoSpec.HostCalls.OwedState.empty hq0
    have he_mem : e ∈ es1 ++ es2 := by rw [hsplit]; simp
    have he_not_owe := hno_owe e he_mem
    cases e with
    | closedOwe _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
    | listenOwe _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
    | connRstOwe _ _ _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
    | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
      simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
    | flushAbort _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | sendReply _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | unsentReply _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | sendConnReply _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | unsentConnReply _ _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | unsentSeg _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | deferred _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | queueReport _ _ _ | release _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | negativeAdvice _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | pullReport _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | unmatchedIcmp _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | unmatchedPath _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | hostRefused _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | localSetting _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | clockTick _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | upperRefusal _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | host hev =>
      have htl : TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2) =
          TcpProtoSpec.HostCalls.toHostLog pre ++ hev :: TcpProtoSpec.HostCalls.toHostLog post := by
        rw [hsplit, TcpProtoSpec.HostCalls.toHostLog_append]; rfl
      have hidx : (TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2))[(TcpProtoSpec.HostCalls.toHostLog pre).length]? = some hev := by
        rw [htl, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hevok := hreads.2.1 (TcpProtoSpec.HostCalls.toHostLog pre).length hev hidx
      have htake : (TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2)).take (TcpProtoSpec.HostCalls.toHostLog pre).length =
          TcpProtoSpec.HostCalls.toHostLog pre := by
        rw [htl, List.take_left]
      rw [htake] at hevok
      cases hev with
      | refused _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below] at hfe
      | discarded _ src dst s err =>
        simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
          TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
          TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
        obtain ⟨rfl, rfl, rfl⟩ := hfe
        obtain ⟨-, net, hnet, hdrop⟩ := hevok
        simp only [TcpProtoSpec.HostForm.network, Option.some.injEq] at hnet
        subst hnet
        unfold TcpProtoSpec.Received at hdrop
        cases err with
        | tooShort => simp [TcpProtoSpec.HasError, TcpProtoSpec.fixedHeaderLen, sl, ackBytes] at hdrop
        | tooLong => simp [TcpProtoSpec.HasError, TcpProtoSpec.maxSegmentLen, sl, ackBytes] at hdrop
        | dataOffsetTooSmall => revert hdrop; simp [TcpProtoSpec.HasError, sl, ackBytes]; decide +kernel
        | dataOffsetBeyondSegment => revert hdrop; simp [TcpProtoSpec.HasError, sl, ackBytes]; decide +kernel
        | badChecksum => revert hdrop; simp [TcpProtoSpec.HasError, sl, ackBytes]; decide +kernel
        | illegalOptionLength k =>
          have hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea
              (List.map (fun b : U8 => UInt8.ofNat b.val) ackBytes)) = .ok [] := by
            decide +kernel
          have h6 := hdrop.2.2.2.2.2
          rw [sl_val, hpo] at h6
          cases h6
        | nonZeroPadding =>
          have hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea
              (List.map (fun b : U8 => UInt8.ofNat b.val) ackBytes)) = .ok [] := by
            decide +kernel
          have h6 := hdrop.2.2.2.2.2
          rw [sl_val, hpo] at h6
          cases h6
      | ignored _ a =>
        simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
          TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
          TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
        obtain ⟨-, -, hs⟩ := hfe
        obtain ⟨-, ⟨net, -, hacc⟩, hdisp⟩ := hevok
        have hhdr : a.seg.header = TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) (sl ackBytes).val) := by
          rw [hs] at hacc; exact hacc.2.2.2.2.2.1
        have hds : TcpProtoSpec.Lookup.discardsIngress a.arrival = true := hdisp
        simp only [TcpProtoSpec.Lookup.discardsIngress, TcpProtoSpec.discardsBroadcast,
          TcpProtoSpec.discardsSyn, TcpProtoSpec.HostForm.Arriving.arrival, hhdr, hs, sl_val] at hds
        have hsyn_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) ackBytes)).flags.syn = false := by
          decide +kernel
        rw [hsyn_f] at hds
        simp at hds
      | closed _ a reply =>
        simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
          TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
          TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
        obtain ⟨-, -, hs⟩ := hfe
        have hrep_none : reply = none := by
          have hd_e := flatMap_nil_elem hdown_nil _ he_mem
          cases reply with
          | none => rfl
          | some r => simp [TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down] at hd_e
        subst hrep_none
        obtain ⟨-, ⟨net, -, hacc⟩, -, hdisp⟩ := hevok
        have hhdr : a.seg.header = TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) (sl ackBytes).val) := by
          rw [hs] at hacc; exact hacc.2.2.2.2.2.1
        have hcl : TcpProtoSpec.ClosedOk a.arrival none := hdisp.2.2
        simp only [TcpProtoSpec.ClosedOk, TcpProtoSpec.discardsSyn, TcpProtoSpec.discardsBroadcast,
          TcpProtoSpec.HostForm.Arriving.arrival, hhdr, hs, sl_val] at hcl
        have hsyn_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) ackBytes)).flags.syn = false := by
          decide +kernel
        have hrst_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) ackBytes)).flags.rst = false := by
          decide +kernel
        rw [hsyn_f, hrst_f] at hcl
        simp at hcl
      | listen _ nm a reply =>
        obtain ⟨-, -, -, l, -, hholds, -⟩ := hevok
        have hawaits : TcpProtoSpec.HostForm.awaitsAt nm (TcpProtoSpec.HostCalls.toHostLog pre) = none := by
          unfold TcpProtoSpec.HostForm.awaitsAt
          rw [List.getLast?_eq_none_iff, List.filterMap_eq_nil_iff]
          intro x hx
          have hmem_pre := subLog_mem nm (TcpProtoSpec.HostCalls.toHostLog pre) x hx
          have hmem_all : TcpProtoSpec.HostForm.HostEv.conn nm x ∈ TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2) := by
            rw [htl]; exact List.mem_append_left _ hmem_pre
          have hab_all : (TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2)).flatMap TcpProtoSpec.HostForm.HostEv.above = [] :=
            toHostLog_above_nil (es1 ++ es2) hab_nil
          have ha := flatMap_nil_elem hab_all _ hmem_all
          simp only [TcpProtoSpec.HostForm.HostEv.above, TcpProtoSpec.HostForm.Tagged.above,
            List.map_eq_nil_iff] at ha
          cases hxev : x.ev with
          | entry ent =>
            cases ent with
            | user _ uc => cases uc <;> simp [hxev, TcpProtoSpec.Ev.above] at ha ⊢
            | _ => simp [TcpProtoSpec.Ev.isOpen]
          | _ => simp [TcpProtoSpec.Ev.isOpen]
        have hlis0 := stateOf_none_listening (cs nm)
          (TcpProtoSpec.HostForm.subLog nm (TcpProtoSpec.HostCalls.toHostLog pre)).length
        unfold TcpProtoSpec.HostForm.Holds TcpProtoSpec.HostForm.recordAt at hholds
        rw [hawaits, hlis0] at hholds
        cases hholds
      | conn nm x =>
        have hpre_ab : pre.flatMap TcpProtoSpec.HostCalls.CallsEv.above = [] := by
          rw [hsplit, List.flatMap_append, List.append_eq_nil_iff] at hab_nil; exact hab_nil.1
        have hpre_dn : pre.flatMap TcpProtoSpec.HostCalls.CallsEv.down = [] := by
          rw [hsplit, List.flatMap_append, List.append_eq_nil_iff] at hdown_nil; exact hdown_nil.1
        have hpre_no_owe : ∀ z ∈ pre,
            (∀ t a r bs, z ≠ .closedOwe t a r bs) ∧ (∀ t nm a r bs, z ≠ .listenOwe t nm a r bs) ∧
            (∀ t nm p x m tx mr, z ≠ .connRstOwe t nm p x m tx mr) ∧
            (∀ t nm p tx mr, z ≠ .abortOwe t nm p tx mr) ∧
            (∀ t nm p tx mr, z ≠ .keepAliveAbortOwe t nm p tx mr) := by
          intro z hz
          have hm := hno_owe z (by rw [hsplit]; exact List.mem_append_left _ hz)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro t a r bs h; subst h; simp at hm
          · intro t nm a r bs h; subst h; simp at hm
          · intro t nm p x m tx mr h; subst h; simp at hm
          · intro t nm p tx mr h; subst h; simp at hm
          · intro t nm p tx mr h; subst h; simp at hm
        have hab_pre := toHostLog_above_nil pre hpre_ab
        have hbel_pre := toHostLog_below_nil pre hpre_bel
        have hdown_pre := toHostLog_down_nil pre hpre_dn hpre_no_owe
        have hnm_mem : nm ∈ TcpProtoSpec.HostForm.names (TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2)) := by
          rw [htl]
          have hna : ∀ l1 l2 : List (TcpProtoSpec.HostForm.HostEv fictionet_interface_datagrams.IcmpMessage),
              TcpProtoSpec.HostForm.names (l1 ++ l2) = TcpProtoSpec.HostForm.names l1 ++ TcpProtoSpec.HostForm.names l2 := by
            intro l1 l2; induction l1 with
            | nil => rfl
            | cons y ys ihy => cases y <;> simp [TcpProtoSpec.HostForm.names, ihy]
          rw [hna]
          simp [TcpProtoSpec.HostForm.names]
        have hrr := hreads.1 nm hnm_mem
        rw [htl] at hrr
        have hrec_empty : TcpProtoSpec.HostForm.recordAt cs (TcpProtoSpec.HostCalls.toHostLog pre) nm = ⟨[], []⟩ :=
          prefix_record_empty (TcpProtoSpec.HostCalls.toHostLog pre)
            (.conn nm x :: TcpProtoSpec.HostCalls.toHostLog post) cs nm hrr hab_pre hbel_pre hdown_pre
        cases hxev : x.ev with
        | entry ent =>
          cases ent with
          | received r m =>
            cases hxp : x.pair <;>
              simp [hxev, hxp, TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostCalls.CallsEv.below,
                TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostCalls.hostBelowToCalls,
                TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below] at hfe hevok
            obtain ⟨w, -, hholds, -⟩ := hevok
            cases w <;> simp [TcpProtoSpec.HostForm.Holds, hrec_empty] at hholds
          | wire we =>
            cases we <;>
              simp [hxev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                TcpProtoSpec.HostCalls.hostBelowToCalls, TcpProtoSpec.HostForm.Tagged.below,
                TcpProtoSpec.Ev.below] at hfe
          | _ =>
            simp [hxev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
              TcpProtoSpec.HostCalls.hostBelowToCalls, TcpProtoSpec.HostForm.Tagged.below,
              TcpProtoSpec.Ev.below] at hfe
        | dropped _ _ _ =>
          cases hxp : x.pair <;>
            simp [hxev, hxp, TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostCalls.CallsEv.below,
              TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostCalls.hostBelowToCalls,
              TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below, TcpProtoSpec.HostForm.Holds,
              hrec_empty] at hfe hevok
        | reset _ _ _ =>
          cases hxp : x.pair <;>
            simp [hxev, hxp, TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostCalls.CallsEv.below,
              TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostCalls.hostBelowToCalls,
              TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below, TcpProtoSpec.HostForm.Holds,
              hrec_empty] at hfe hevok)
  (pin := 10701979351866377941)

/-! Stage 3A `#stack_shape` verification on `TcpLayerTopAssembly.tcp_meets_rfc_of_phases`
with Check B2 witness `TcpLayerTopStart.tcp_starts_net_default`:
B2, B3, C1, C2, C3, C4 and all storage/constructor B1 checks already pass;
the ONLY remaining items are the 4 phase hypotheses `p1..p4` to be discharged by
Phases 1–4. -/

/--
error: #stack_shape TcpLayerTopAssembly.tcp_meets_rfc_of_phases refused:
B1 (hypotheses): p1 names [mem, hBuf, hRuns, hRows, hOwed, config, key] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase1Handshake mem ⋯ config key
B1 (hypotheses): p2 names [mem, hBuf, hRuns, hRows, hOwed, config, key] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase2Data mem ⋯ config key
B1 (hypotheses): p3 names [mem, hBuf, hRuns, hRows, hOwed, config, key] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase3Close mem ⋯ config key
B1 (hypotheses): p4 names [mem, hBuf, hRuns, hRows, hOwed, config, key] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase4Timers mem ⋯ config key
-/
#guard_msgs in
#stack_shape TcpLayerTopAssembly.tcp_meets_rfc_of_phases
  (starts := TcpLayerTopStart.tcp_starts_net_default)

end TcpLayerAcceptance
