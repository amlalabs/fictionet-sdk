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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Closing.Host.GoTailTimeWait
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry.Step
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Close
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoClasses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Defs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # The ACK classes of a CLOSE-WAIT, CLOSING or LAST-ACK row past the ACK check (`TcpLayerTopCloseArriveClosingGoClasses`)

The premises of `TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs` for a CLOSE-WAIT, CLOSING or
LAST-ACK row past the ACK check (`Ctx`), its conclusion at given witnesses (`Out`), and `Out` for
the ACK classes proved on all three states (old row `c`, the ACK check's row `c2`, the ACK lifted
to `ack`):

* `ClassA`: ISS < SND.UNA, outside fast recovery and not entering it, no ECN-Echo cut, an
  advancing ACK (`classA_out`; `AdvReactionOk` by `TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any`, stated for every
  open-data, CLOSING or LAST-ACK row, with CUBIC's window bound `adv_cubic_cw_bound_any`).
* `ClassE`: as `ClassA` with SEG.ACK = SND.UNA (`classE_out`).
* `ClassF`: as `ClassA` with SEG.ACK < SND.UNA (`classF_out`).
* `ClassE3` at the third duplicate ACK (`classE3_third_out`): the loss reaction `lossSuffix`
  follows the receive's own reactions.
* `ClassB` on an advancing ACK that takes no SACK entry and no ECN-Echo cut (`classB_adv_out`).

Each is `out_of_parts` (the processed row's `ProcRowOk` by `close_go_procRowOk_reads`, its timing
fields by `close_go_timing_fields`) from the class's `AdvReactionOk`, `cong_sync` and `ecn_sync`,
with the retransmission timer of the processed row (`RetxArmed`) as a premise: on CLOSE-WAIT
`close_go_retransmit_armed_cw`. The remaining classes (SND.UNA = ISS, the SACK entries, the
ECN-Echo cut, fast recovery on an ACK of nothing new) are not here.
-/

/-! ## The premises, the witnesses and the conclusion -/

variable {M Bf Rn Rw Ow : Type}

/-- The premises of `CloseGoInputs`, the lifted ACK `ack` and the run's TSval `tv` included. -/
structure Ctx (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (now : U64) (at_ : Usize) (c c2 c' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg) (rs : ReceiveState)
    (net : Network) (bts : Bytes) (arv : Arrival) (m : RecvMore) (sg : arrive.Seg) (bytes : Slice U8)
    (netR : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (ack : U64) (tv : U32) : Prop where
  rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h
  reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey)
  rows : RowsInv mem laws config key cookieKey deviceMtu s cs l
  nb : NotBeforeInv deviceMtu mem laws s cs l
  due : DueInv deviceMtu mem laws s cs l
  slot : SlotSome mem s at_ c
  st : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck
  cs_nm : cs (slotRecordId at_ c) = init ++ [inc]
  match0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc
  recs : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc
  env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs
  now_eq : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  recv : Received net bts (.accept arv.segment)
  dec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)
  seg_of : arrive.seg_of decoded (Slice.len bytes) = ok sg
  bts_eq : bts = tcpOcts bytes.val
  rep : TcpSegmentRfc.Rep decoded.options arv.segment.options
  disc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false
  no_cross : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false
  ce_arv : ce = true → arv.ce = true
  ce_back : arv.ce = true → c.agreed.ecn = .On → ce = true
  net_eq : network inc.pair = some net
  loc : m.localAddress = inc.pair.localSocket.address
  dst : arv.segment.header.dstPort = inc.pair.localSocket.port
  src : arv.segment.header.srcPort = inc.pair.remoteSocket.port
  ret : arv.returnRoute = none
  v1 : rxVerd c arv.segment ≠ .rejectSendAck
  v2 : rxVerd c arv.segment ≠ .dropMissingTs
  rst : arv.segment.header.flags.rst = false
  syn : arv.segment.header.flags.syn = false
  ackf : arv.segment.header.flags.ack = true
  ingress : Lookup.discardsIngress arv = false
  act : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
    (openRx c c.now.val bts arv .process ceHon q samp)
  go : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)
  run : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')
  clk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  owed : s'.owed = s.owed
  owed_start : s'.owed_start = s.owed_start
  owed_len : s'.owed_len = s.owed_len
  key_eq : s'.key = s.key
  turn : s'.turn = s.turn
  reports_owed : s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending)
  advice_owed : s'.advice_owed = s.advice_owed
  deferred_mask : s'.deferred_mask = s.deferred_mask
  deferred_at : s'.deferred_at = s.deferred_at
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow c'))
  lift : seq.lift_seq c.send.una sg.ack = ok ack
  tsval : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv

variable {B E : Type}

/-- The processed decision of `CloseGoInputs`: the CE mark taken in the window with ECN
on, no out-of-order position queued, the run's RTT sample. -/
abbrev xOf {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (bts : Bytes) (arv : Arrival) (sg : arrive.Seg) (ack : U64) (tv : U32) : Rx :=
  openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
    (sampOf lwE c sg.stamps ack tv)

/-- The record's new last log: the arrival, the receive's own reactions, then `rr`. -/
abbrev incOf (inc : Inc Msg) (x : Rx) (m : RecvMore) (optRtt : Option Nat)
    (optCong : Option CongestionVars) (emit : Bool) (rr : List (Entry Msg)) : Inc Msg :=
  procInc inc (Entry.received x m :: (burstEs x.t optRtt none optCong emit ++ rr))

/-- The call log after the step. -/
abbrev logOf (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg) (x : Rx) (m : RecvMore)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emit : Bool)
    (rr : List (Entry Msg)) : List (CallsEv Msg) :=
  l ++ procEv nm inc.pair x m :: advRest nm x.t optRtt none optCong emit rr

variable {M Bf Rn Rw Ow : Type}

/-- The conclusion of `CloseGoInputs` at the witnesses `optRtt`, `optCong`, `emit`, `rr`. -/
def Out (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : RowPlaces) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (s' : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (at_ : Usize) (c c' : conn.Conn Bf Rn) (inc : Inc Msg)
    (net : Network) (bts : Bytes) (arv : Arrival) (m : RecvMore) (sg : arrive.Seg) (ack : U64)
    (tv : U32) (optRtt : Option Nat) (optCong : Option CongestionVars) (emit : Bool)
    (rr : List (Entry Msg)) : Prop :=
  (∀ e ∈ rr, Reaction e ∧ e.time = c.now.val) ∧
  ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
    (entries inc.log ++ Entry.received (xOf (runsLaw laws) c bts arv sg ack tv) m ::
      burstEs c.now.val optRtt none optCong emit) rr ∧
  AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
    (xOf (runsLaw laws) c bts arv sg ack tv) m optRtt none optCong emit (inc.own.any Ev.isRebuilt) ∧
  ProcRowOk mem laws config (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s'
    (logOf l (slotRecordId at_ c) inc (xOf (runsLaw laws) c bts arv sg ack tv) m optRtt optCong emit rr) at_ c'
    (incOf inc (xOf (runsLaw laws) c bts arv sg ack tv) m optRtt optCong emit rr) ∧
  TcpLayerTopRowRecovery.RtoEst c' (incOf inc (xOf (runsLaw laws) c bts arv sg ack tv) m optRtt optCong emit rr) ∧
  (∀ t y, Entry.lossDetected t y ∈ rr → y = UInt32.ofNat c'.send.una.val)

/-! The ACK classes (old row `c`, the ACK check's row `c2`, the segment, the lifted ACK). -/

abbrev ClassS (c _c2 : conn.Conn B E) (_sg : arrive.Seg) (_ack : U64) : Prop :=
  c.send.una = c.send.iss

abbrev ClassB (c _c2 : conn.Conn B E) (_sg : arrive.Seg) (_ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery = .Fast

abbrev ClassC (c c2 : conn.Conn B E) (_sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery = .Fast ∧ c.send.una.val < ack.val

abbrev ClassE3 (c c2 : conn.Conn B E) (_sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery = .Fast ∧ ¬ c.send.una.val < ack.val

abbrev ClassD (c c2 : conn.Conn B E) (sg : arrive.Seg) (_ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery ≠ .Fast ∧ eceCut c sg

abbrev ClassA (c c2 : conn.Conn B E) (sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery ≠ .Fast ∧ ¬ eceCut c sg ∧ c.send.una.val < ack.val

abbrev ClassE (c c2 : conn.Conn B E) (sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery ≠ .Fast ∧ ¬ eceCut c sg ∧ ack.val = c.send.una.val

abbrev ClassF (c c2 : conn.Conn B E) (sg : arrive.Seg) (ack : U64) : Prop :=
  c.send.iss.val < c.send.una.val ∧ c.congestion.recovery ≠ .Fast ∧
    c2.congestion.recovery ≠ .Fast ∧ ¬ eceCut c sg ∧ ack.val < c.send.una.val

/-- The congestion record of a processed row. -/
abbrev congOf (c' : conn.Conn B E) : CongestionVars :=
  ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩

/-- The receive's own reactions after its RTT sample, then the reactions `rr` after them. -/
abbrev es2Of (t : Nat) (optCong : Option CongestionVars) (emit : Bool) (rr : List (Entry Msg)) :
    List (Entry Msg) :=
  TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion t) ++
    TcpLayerTopDataProcBurst.optCwnd emit t ++ rr

theorem burstEs_split (t : Nat) (optRtt : Option Nat) (optCong : Option CongestionVars)
    (emit : Bool) (rr : List (Entry Msg)) :
    burstEs t optRtt none optCong emit ++ rr =
      TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt t) ++ es2Of t optCong emit rr := by
  simp [es2Of, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]

theorem es2Of_eq (t : Nat) (optCong : Option CongestionVars) (emit : Bool)
    (rr : List (Entry Msg)) :
    es2Of t optCong emit rr = burstEs t none none optCong emit ++ rr := by
  simp [es2Of, burstEs, TcpLayerTopDataProcBurst.optEntry]

theorem es2Of_nortt (t : Nat) (optCong : Option CongestionVars) (emit : Bool)
    {rr : List (Entry Msg)} (hrr : ∀ e ∈ rr, e.isRtt = false) :
    ∀ e ∈ es2Of t optCong emit rr, e.isRtt = false := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases optCong with _ | cv <;> cases emit <;>
      simp [TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd] at he <;>
      first
      | (subst he; rfl)
      | (rcases he with rfl | rfl <;> rfl)
  · exact hrr e he

/-- The third duplicate ACK (RFC 5681 section 3.2): SEG.ACK = SND.UNA, no text, no FIN, data in
flight, the window last heard and two duplicate ACKs counted outside fast recovery
(`DuplicateFirstGuard`). -/
abbrev Third (c : conn.Conn B E) (sg : arrive.Seg) (ack : U64) : Prop :=
  ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
    c.send.una.val < c.send.max.val ∧ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window

/-- A 32-bit value is below 2 ^ 32. -/
theorem u32_val_lt (x : U32) : x.val < 4294967296 := by
  have := x.hBounds; scalar_tac

/-- A FIN bit clear in the flag octet is a clear FIN flag on the wire segment. -/
theorem fin_flag_false {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (h : ((sg.flags &&& arrive.FIN) != 0#u8) = false) : s.header.flags.fin = false := by
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  obtain ⟨r, hr, hp⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.has_spec sg.flags arrive.FIN)
  rw [TcpLayerArrive.has_fin] at hr
  have hvr : (Flags.ofNat sg.flags.val).fin = r := TcpLayerArrive.ok_inj hr
  have hz : (sg.flags &&& arrive.FIN) = 0#u8 := by simpa using h
  have h0 : sg.flags.val &&& arrive.FIN.val = 0 := by
    have h1 := congrArg UScalar.val hz
    rw [UScalar.val_and] at h1
    exact h1
  rw [hfl, hvr, hp]
  simp only [decide_eq_false_iff_not, not_not]
  exact h0

#print axioms fin_flag_false

/-- The retransmission timer of a processed row with data outstanding (RFC 6298 section 5.1,
`DueInv.unacked_retransmit_armed`), the premise `hretx` of `close_go_procRowOk_reads`. -/
abbrev RetxArmed (c' : conn.Conn B E) (clock : U64) : Prop :=
  c'.send.una.val < c'.send.max.val →
    c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' clock ∨
      c'.state = .Listen

/-- The SACK arguments the run hands the ACK check (`TcpLayerTopCloseArriveClosingGo.runSack_arg`):
the decoded blocks and their count, or no block when SACK is off or the segment carries none. -/
abbrev SackArg (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop :=
  (sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
    (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))

/-- A clear FIN flag on the wire segment is a clear FIN bit in the flag octet. -/
theorem fin_u8_false {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (h : s.header.flags.fin = false) : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
  have h1 := TcpLayerArrive.has_fin sg.flags
  rw [TcpLayerHas.has_eq] at h1
  exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact h)

end Defs

section Classes

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws (config.places (slotRecordId at_ c)) key cookieKey deviceMtu s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf (runsLaw laws) c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-! ## The classes -/

/-- The verdict of `CloseGoInputs`: acceptable, or outside the window with the zero-window
allowance (`TcpLayerTopDataArriveQuietResidual.outsideWindow_zeroWindow_of_actionOk`). -/
theorem ctx_verd (H : CTX) :
    rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))) := by
  rcases TcpLayerTopDataArriveQuietResidual.rxVerd_accept_or_outsideWindow c arv.segment H.v1 H.v2
    with h0 | h0
  · exact Or.inl h0
  · exact Or.inr ⟨h0, TcpLayerTopDataArriveQuietResidual.outsideWindow_zeroWindow_of_actionOk
      (config := config.places (slotRecordId at_ c)) (key := key) H.env c.now.val bts arv false [] none (H.act false [] none) h0
      H.rst H.syn H.ackf⟩

theorem ctx_recv_fin (H : CTX) : c.recv.fin = true := by
  rcases H.st with h0 | h0 | h0
  · exact H.recs.records.2.1.recv_fin_state.1 h0
  · exact TcpLayerTopCloseArriveClosingHost.closing_recv_fin H.match0 h0
  · exact TcpLayerTopCloseArriveClosingGoStep.lastAck_recv_fin H.match0 h0

/-- A CLOSE-WAIT row has not sent our FIN (`closeWait_fin_not_sent`). -/
theorem ctx_cw_fin (H : CTX) : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' :=
  fun hcw => TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent H.match0 hcw
    (ctx_recv_fin H)

/-! ### The congestion closures of the reaction (`stream_closed`) -/

/-- A processed arrival with no ECN-Echo cut closes its own closures (`rxClosed_noCut`). -/
theorem sc_rx_noCut (H : CTX) (hiu : c.send.iss.val < c.send.una.val) (hncut : ¬ eceCut c sg)
    (sfx : List (Entry Msg)) :
    TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log) (Entry.received X m :: sfx) 0
      (Entry.received X m) := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  exact TcpLayerTopStreamClosedRx.rxClosed_noCut H.match0 hft
    (TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu) rfl rfl
    rfl hseg hiu hncut rfl sfx

/-- **An arrival on an ACK of nothing new that cuts closes its own closures** (RFC 3168 section
6.1.2) when its reaction carries a congestion record with the ACK check's values and a
`.cwndReduced`: the ACK check leaves cwnd and ssthresh within the cut (`same_ack_cut_cong`), and
`rxClosed_cut_of_cong` closes the arrival. -/
theorem sc_rx_cut (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hcut : eceCut c sg)
    (sfx : List (Entry Msg)) {k k' t t' : Nat} (cv : CongestionVars)
    (hk : sfx[k]? = some (.congestion t cv))
    (hcv : cv.cwnd = c2.congestion.cwnd.val ∧ cv.ssthresh = c2.congestion.ssthresh.val ∧
      cv.smss = c2.congestion.mss.val)
    (hk' : sfx[k']? = some (.wire (.cwndReduced t'))) :
    TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log) (Entry.received X m :: sfx) 0
      (Entry.received X m) := by
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.same_ack_cut_cong (runsLaw laws)
    H.env.sacked (Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim) H.env.cong hopen H.go H.lift
    hle hcut
  obtain ⟨h1, h2, h3⟩ := hcv
  exact TcpLayerTopStreamClosedRxCut.rxClosed_cut_of_cong H.match0 hft
    (TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu) hiu
    H.env.una_le_max H.env.flight_le sfx hk (by rw [h3, bm]) (by rw [h1]; exact bcw)
    (by rw [h2]; exact bss) ⟨k', t', hk'⟩

/-- The receive tail keeps the ACK check's congestion state (`close_tail_any`). -/
theorem tail_cong (H : CTX) : c'.congestion = c2.congestion := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env H.st
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  rw [hshape]

/-- An ECN-Echo cut puts ECN on (`eceCut_ecn_on`). -/
theorem ecnOn_of_cut (hcut : eceCut c sg) : ecnOn c = true := by
  unfold ecnOn
  rw [TcpLayerTopEceCutReaction.eceCut_ecn_on hcut]

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **The loss reaction of an ACK of nothing new that cuts closes the arrival** (`sc_rx_cut`
with the loss reaction's record of the ACK check's row and its `.cwndReduced`, ECN being on). -/
theorem sc_rx_cut_loss (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hcut : eceCut c sg) (r : Option Nat) :
    TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received X m :: (burstEs (X).t r none none false ++
        lossSuffix c c2 c.now.val (ecnOn c))) 0 (Entry.received X m) := by
  rw [ecnOn_of_cut hcut]
  refine sc_rx_cut H hiu hle hcut _
    (k := (burstEs (X).t r none none false).length + 1)
    (k' := (burstEs (X).t r none none false).length + 2) (t := c.now.val)
    (t' := c.now.val)
    ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩ ?_
    ⟨rfl, rfl, rfl⟩ ?_
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rfl
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rfl

/-- A burst with no congestion record and no window cut is quiet. -/
theorem burst_quiet (t : Nat) (r : Option Nat) :
    ∀ e ∈ (burstEs t r none none false : List (Entry Msg)), TcpLayerTopStreamClosed.QuietEntry e := by
  intro e he
  cases r <;> simp [burstEs, TcpLayerTopDataProcBurst.optEntry] at he
  subst he; trivial

/-- The head of a burst (its RTT sample) is quiet, sends nothing, and is no congestion record
and no idle restart. -/
theorem head_facts (t : Nat) (r : Option Nat) :
    ∀ e ∈ (TcpLayerTopDataGeneralGoAdvCong.headEs t r none : List (Entry Msg)),
      TcpLayerTopStreamClosed.QuietEntry e ∧ (∀ y, e.event? ≠ some (.sent y)) ∧
        ((∀ t c, e ≠ .congestion t c) ∧ (∀ t c, e ≠ .idleRestart t c)) := by
  intro e he
  cases r <;> simp [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] at he
  subst he
  exact ⟨trivial, by simp [Entry.event?], by simp, by simp⟩

/-- A burst with a congestion record, split at the record. -/
theorem burst_cong_split (t : Nat) (r : Option Nat) (cv : CongestionVars) (emit : Bool) :
    (burstEs t r none (some cv) emit : List (Entry Msg)) =
      TcpLayerTopDataGeneralGoAdvCong.headEs t r none ++
        Entry.congestion t cv :: TcpLayerTopDataProcBurst.optCwnd emit t := by
  simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry]

/-- `.cwndReduced` entries are quiet. -/
theorem optCwnd_quiet (b : Bool) (t : Nat) :
    ∀ e ∈ (TcpLayerTopDataProcBurst.optCwnd b t : List (Entry Msg)),
      TcpLayerTopStreamClosed.QuietEntry e := by
  intro e he
  cases b <;> simp [TcpLayerTopDataProcBurst.optCwnd] at he
  subst he; trivial

/-- **The reaction of an advancing ACK with a congestion record** closes every entry when the
record is followed by `.cwndReduced` (`emit`), does not lower cwnd (`hle`), or is the deflation
at the end of fast recovery (`hdef`). -/
theorem adv_es_closed (_H : CTX) (cv : CongestionVars) (emit : Bool)
    (hcv : emit = true ∨ (∀ pc, congestionNow (entries inc.log) = some pc → pc.cwnd ≤ cv.cwnd) ∨
      isRecoveryDeflation inc.agreed (entries inc.log ++ Entry.received X m ::
        TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none) = true) :
    ∀ j e, (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none (some cv) emit ++ [])[j]? = some e →
      TcpLayerTopStreamClosed.QuietEntry e ∨
        TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log)
          (Entry.received X m :: (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none (some cv) emit ++ []))
          (j + 1) e := by
  rw [List.append_nil, burst_cong_split]
  have hh := head_facts (X).t (rttOf (runsLaw laws) c sg.stamps ack tv)
  refine TcpLayerTopStreamClosedClose.esClosed_one (fun e he => (hh e he).1)
    (optCwnd_quiet emit _) ?_
  rcases hcv with rfl | hle | hd
  · exact Or.inl ⟨0, (X).t, by simp [TcpLayerTopDataProcBurst.optCwnd]⟩
  · refine Or.inr (Or.inl fun pc hpc => hle pc ?_)
    rwa [TcpLayerTopStreamClosedClose.congestionNow_rx_pre (fun e he => (hh e he).2.2)] at hpc
  · exact Or.inr (Or.inr (Or.inl hd))

/-- **The reaction of an ACK of nothing new with no congestion record of its own** closes every
entry. -/
theorem quiet_es_closed (t : Nat) (r : Option Nat) :
    ∀ j e, (burstEs t r none none false ++ ([] : List (Entry Msg)))[j]? = some e →
      TcpLayerTopStreamClosed.QuietEntry e ∨
        TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log)
          (Entry.received X m :: (burstEs t r none none false ++ [])) (j + 1) e := by
  rw [List.append_nil]
  exact TcpLayerTopStreamClosedClose.esClosed_quiet (burst_quiet t r)

/-- **The quiet reaction of an ECN-Echo cut** (`quietReaction … true`): its record is followed by
`.cwndReduced`. -/
theorem quietCut_es_closed (t : Nat) (r : Option Nat) (t' : Nat) :
    ∀ j e, (burstEs t r none none false ++
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t' true)[j]? = some e →
      TcpLayerTopStreamClosed.QuietEntry e ∨
        TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log)
          (Entry.received X m :: (burstEs t r none none false ++
            TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t' true)) (j + 1) e := by
  unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
  split
  · rw [List.append_nil]
    exact TcpLayerTopStreamClosedClose.esClosed_quiet (burst_quiet t r)
  · exact TcpLayerTopStreamClosedClose.esClosed_one (burst_quiet t r) (optCwnd_quiet true t')
      (Or.inl ⟨0, t', by simp [TcpLayerTopDataProcBurst.optCwnd]⟩)

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **The loss reaction after an ACK of nothing new** (`lossSuffix`) closes every entry: its
congestion record is followed by `.cwndReduced` with ECN on, and with ECN off no ECT was sent. -/
theorem loss_es_closed (H : CTX) (t : Nat) (r : Option Nat) :
    ∀ j e, (burstEs t r none none false ++ lossSuffix c c2 t (ecnOn c))[j]? = some e →
      TcpLayerTopStreamClosed.QuietEntry e ∨
        TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log)
          (Entry.received X m :: (burstEs t r none none false ++ lossSuffix c c2 t (ecnOn c)))
          (j + 1) e := by
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hsplit : (burstEs t r none none false ++ lossSuffix c c2 t (ecnOn c) : List (Entry Msg)) =
      (TcpLayerTopDataProcBurst.optEntry r (Entry.rtt t) ++
        [Entry.lossDetected t (UInt32.ofNat c.send.una.val)]) ++
      Entry.congestion t ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val,
        c2.congestion.mss.val⟩ :: TcpLayerTopDataProcBurst.optCwnd (ecnOn c) t := by
    simp [burstEs, lossSuffix, TcpLayerTopDataProcBurst.optEntry]
  rw [hsplit]
  have hpre : ∀ e ∈ (TcpLayerTopDataProcBurst.optEntry r (Entry.rtt t) ++
      [Entry.lossDetected t (UInt32.ofNat c.send.una.val)] : List (Entry Msg)),
      TcpLayerTopStreamClosed.QuietEntry e ∧ (∀ y, e.event? ≠ some (.sent y)) := by
    intro e he
    cases r <;> simp [TcpLayerTopDataProcBurst.optEntry] at he <;>
      (try rcases he with rfl | rfl) <;>
      exact ⟨trivial, by simp [Entry.event?]⟩
  refine TcpLayerTopStreamClosedClose.esClosed_one (fun e he => (hpre e he).1)
    (optCwnd_quiet _ _) ?_
  cases hr : ecnOn c
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [TcpLayerTopStreamClosedClose.ectEver_rx_pre (fun e he => (hpre e he).2)]
    exact TcpLayerTopStreamClosedRx.ectEver_false_of_off H.match0 hft
      (TcpLayerTopStreamClosedRx.off_of_ecnOn_false rfl hr)
  · exact Or.inl ⟨0, t, by simp [TcpLayerTopDataProcBurst.optCwnd]⟩

/-! ### An ACK of nothing new (classes E and F) -/

/-- `AdvReactionOk` of an ACK of nothing new (SEG.ACK ≤ SND.UNA): no RTT sample, no
congestion record, no window cut; nothing is newly acknowledged and nothing is repaired
(`TcpLayerTopCloseArrivePeerFinResidual.peerFin_nonAdv_advReactionOk`, any synchronized
state). -/
theorem nonadv_reaction (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log) X m
      (rttOf (runsLaw laws) c sg.stamps ack tv) none none false (inc.own.any Ev.isRebuilt) := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  have hs : sampOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.sampOf; simp [hnadv]
  have hx : X = openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
      none := by
    simp only [xOf, hs]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  rw [hr, hx]
  exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_nonAdv_advReactionOk (config := config.places (slotRecordId at_ c))
    (key := key) (net := net) (m := m) H.match0 H.env hft
    (Nat.lt_of_lt_of_le hiu H.env.una_le_max) hseg H.ackf H.go H.lift hnadv

/-- **An ACK of nothing new keeps our FIN's record** (SEG.ACK ≤ SND.UNA): the ACK check leaves
our FIN at or above SND.UNA (`hfin_flight`), so it keeps it (`arrive_ack_with_sync_total_detail_spec`),
and the receive tail keeps the send record (`close_tail_any`). -/
theorem nonadv_fin_kept (H : CTX) (hle : ack.val ≤ c.send.una.val) :
    c'.send.fin = c.send.fin := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hrfin := ctx_recv_fin H
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  obtain ⟨-, -, -, -, -, -, -, -, vsend, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack1, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold
      H.env.send_buf H.env.flight.planning H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight
  rw [H.go] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [H.lift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have inRangeFacts := inside rangeInside
  have hfa2 := inRangeFacts.fin_transition
  have hfa0 : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = false := by
    cases hf : c.send.fin with
    | None => rfl
    | Queued => rfl
    | Sent at' =>
      have h1 := (hfin_flight at' hf).1
      simp only [hnadv, ↓reduceIte, decide_eq_false_iff_not]
      omega
  have hfin2 : c2.send.fin = c.send.fin := (hfa2.1 hfa0).2.2.2.2.1
  have hfinS : c'.send.fin = c.send.fin := by rw [vsend]; exact hfin2
  exact hfinS

#print axioms nonadv_fin_kept

/-! ### Class E: SEG.ACK = SND.UNA, no SACK entry, no ECN-Echo cut -/

/-- `AdvReactionOk` of class E: no congestion record, no window cut. -/
theorem classE_reaction (H : CTX) (hE : ClassE c c2 sg ack) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log) X m
      (rttOf (runsLaw laws) c sg.stamps ack tv) none none false (inc.own.any Ev.isRebuilt) :=
  nonadv_reaction H hE.1 (Nat.le_of_eq hE.2.2.2.2)

/-! ### Class F: SEG.ACK < SND.UNA, no SACK entry, no ECN-Echo cut -/

/-- `AdvReactionOk` of class F: no congestion record, no window cut. -/
theorem classF_reaction (H : CTX) (hF : ClassF c c2 sg ack) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log) X m
      (rttOf (runsLaw laws) c sg.stamps ack tv) none none false (inc.own.any Ev.isRebuilt) :=
  nonadv_reaction H hF.1 (Nat.le_of_lt hF.2.2.2.2)

/-! ### Class E3: an ACK of nothing new entering fast recovery -/

/-- The wire SEG.ACK of an ACK the ACK check lifts to SND.UNA. -/
theorem ack_wire_una (H : CTX) (hak0 : ack = c.send.una) :
    arv.segment.header.ack = UInt32.ofNat c.send.una.val := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hge : 4294967296 ≤ c.send.una.val := by
    rw [← show seq.CYCLE.val = 4294967296 by rewrite [seq.CYCLE_eq]; rfl]
    exact Nat.le_trans H.env.iss_lo H.env.iss_le_una
  have hlt : c.send.una.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
    exact Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  obtain ⟨ack', lifted', value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hlt)
  have hsame : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans H.lift)
  rw [hsame, hak0] at value
  have hb : sg.ack.val < 4294967296 := u32_val_lt sg.ack
  rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb]
  exact (TcpLayerAcceptable.at_next _ _ hge hb).mp value.symm

#print axioms ack_wire_una

/-- **Class E3 is at SEG.ACK = SND.UNA**: an older ACK reaches neither the duplicate stage nor the
SACK entry, so the ACK check keeps the recovery state (`same_ack_congestion`). -/
theorem classE3_ack_una (H : CTX) (hE3 : ClassE3 c c2 sg ack) : ack = c.send.una := by
  obtain ⟨-, hnf, hf2, hnadv⟩ := hE3
  have hle : ack.val ≤ c.send.una.val := Nat.not_lt.mp hnadv
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  obtain ⟨cg0, c30, hframe0, -, -, hnodup0, hentry0, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle
  obtain ⟨-, -, f0recov, -, -, -, -⟩ := hframe0
  by_contra hne
  rcases hentry0 with ⟨same, -⟩ | ⟨r3, ha, -⟩
  · have e := congrArg congestion.Congestion.recovery (hnodup0 (fun ha => absurd ha hne)).1
    have hkept : c2.congestion.recovery = c.congestion.recovery := by
      rw [same]; exact e.trans f0recov
    exact hnf (hkept.symm.trans hf2)
  · exact hne ha

#print axioms classE3_ack_una

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **The loss reaction of a SACK entry on an ACK of nothing new meets the endpoint rules**
(RFC 6675 section 5, on a CLOSE-WAIT, CLOSING or LAST-ACK row, no third duplicate ACK):
`TcpLayerTopDataGeneralGoReactCong.same_ack_sack_entry_step` with the record's recovery facts
(`RowRecovery.rtoStrict`, `RowRecovery.newrenoNone`, `RowSackCong`), the SMSS cap of the
records bundle and the SACK arguments of the run (`hsack`). -/
theorem classE3_sack_step (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : ¬ Third c sg ack)
    (hsack : SackArg c decoded sack sack_len) :
    ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) none none false)
      (lossSuffix c c2 c.now.val (ecnOn c)) := by
  have hak0 := classE3_ack_una H hE3
  obtain ⟨hiu, hnf, hf2, -⟩ := hE3
  have hak := ack_wire_una H hak0
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hak0]; exact Nat.lt_irrefl _
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  change ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
    (entries inc.log ++ Entry.received X m ::
      TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
        (fun n => Entry.report (X).t (.urgent n)))
    (lossSuffix c c2 (X).t (ecnOn c))
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hestL : established inc.agreed inc.proto = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have hsyn_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have htime : ∀ e ∈ entries inc.log, e.time ≤ (X).t := by
    have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
    have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 H.recs H.net_eq H.syn
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
        (entries inc.log ++ [Entry.received X m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
        (sampOf (runsLaw laws) c sg.stamps ack tv) none none []
  intro offer handed
  refine TcpLayerTopDataGeneralGoReactCong.same_ack_sack_entry_step (config.receive_bytes (slotRecordId at_ c)) key net
    (bufLaw laws) (runsLaw laws) (x := X) (m := m) H.env H.match0 hiu
    (fun hfw2 => by rcases H.st with h0 | h0 | h0 <;> rw [h0] at hfw2 <;> cases hfw2)
    H.go hseg rfl H.ackf H.syn hak ?_ (fun h => hnf (h.symm.trans hf2)) htime (ecnOn c) none
    H.recs.records.2.2.2 (ds := decoded.options) H.rep hsack hsmssCap
    (H.recs.records.1.rtoStrict hft hsyn_max) (H.recs.records.1.newrenoNone hft hsyn_max)
  intro hfin ⟨ht, hfl, hg⟩
  exact hT ⟨hak0, ht, fin_u8_false hseg hfin, hfl, hg⟩

#print axioms classE3_sack_step

end Classes
end TcpLayerTopCloseArriveClosingGoClasses
