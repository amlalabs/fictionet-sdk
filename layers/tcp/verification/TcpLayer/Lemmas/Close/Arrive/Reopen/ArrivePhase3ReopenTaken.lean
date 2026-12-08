import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.EndpointReopenSettingsReceived
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.EndpointSnocReopenOld
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.ReopenCarriedTransport
import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralReopenRetained
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenStamp
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.HostReadsSnocReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.EstablishedOfTimeWaitRow
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.ReopenFromTimeWaitSynWindow
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Conn.CcDefault
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.KarnRttOff
import TcpLayer.Effect.Conn.RecvColdEmpty
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Conn.TimersNone

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveReopen

variable {M Bf Rn Rw Ow : Type}

/-- Construct the RFC 6191 §2 closing arrival `x_reop` on the old `TIME-WAIT`
incarnation and prove `RecvOk`. -/
private theorem reopen_recvOk_old
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segSpec : TcpProtoSpec.Segment} {now1 : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = .TimeWait)
    (hrec_net : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hseq_eq : segSpec.header.seq = UInt32.ofNat seg.seq.val)
    (hfl_eq : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val)
    (hstmp_eq : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (hdis_f : discardsSyn (dgArrival dg net segSpec) = false)
    (hloc_f : (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (action : RxAction)
    (outcome : (canReopenTw row seg = true ∧ (action = .reopen ∨
        noSendRoom (tsUsedWith row.settings.offer_timestamps segSpec) segSpec = true ∧
        action = .replyRst)) ∨
      (reopenTwScope row seg = true ∧ TcpLayerTier1.timeWaitSynFresh row seg = false ∧
        tsOkNow inc.agreed inc.proto =
          (match row.agreed.stamps with | .On => true | .Off => false) ∧ action = .dropSilent)) :
    ∃ x_reop : Rx,
      x_reop.t = now1.val ∧
      x_reop.bytes = tcpOcts bytes.val ∧
      x_reop.seg = segSpec ∧
      x_reop.arrival = dgArrival dg net segSpec ∧
      x_reop.d.action = action ∧
      x_reop.d.timestampOffer = row.settings.offer_timestamps ∧
      ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
        inc.agreed (entries inc.log) x_reop ∧
      (x_reop.d.queued = [] ∧ x_reop.d.ceHonored = false ∧ x_reop.d.throttled = false ∧
        x_reop.d.hostThrottled = false) ∧
      RecvOk (netSwap (TcpSegmentRfc.netOf net))
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x_reop := by
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hrmi := hact.2.2.2
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := hrmi.state_sync h4t; rw [htw] at this; exact this.1
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  have hsy_t : synced inc.agreed inc.proto = true := by
    unfold synced; rw [hph_sync]
  obtain ⟨rs, hrs, hrs_nxt, hrs_fin, -, -⟩ := hrmi.rcv_sync h4t (by rw [htw]; intro h; cases h)
  have hinc_mem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? hact.2.2.1
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hrs_fd : rs.finDone = true := by
    unfold timeWait at htw_proto
    have hpf_s := (Bool.and_eq_true _ _ |>.mp htw_proto).2
    unfold peerFinSeq at hpf_s; rw [hrs] at hpf_s
    cases hfd : rs.finDone <;> simp [hfd] at hpf_s ⊢
  have hpf_eq : peerFinSeq inc.agreed inc.proto = some (UInt32.ofNat row.recv.next.val - 1) := by
    have h1 := peerFinSeq_eq_rcvNxt_sub_one het0.2.2.2.2.1 hrs hrs_fd
    rw [← hrs_nxt]; exact h1
  have eligible : reopenTwScope row seg = true :=
    outcome.elim (fun opened => (Bool.and_eq_true_iff.mp opened.1).1) And.left
  obtain ⟨_, hack, hrst, _, _, hisInit⟩ := reopenTwScope_flags_facts eligible hfl_eq
  have hIncoming : segSpec.tsValues.head? = seg.stamps.map fun pair =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val) := by
    rw [tsValues_eq_filterMap, ← hrep.ts, hstmp_eq]
    cases decoded.options.timestamps <;> rfl
  have hOld : tsOkNow inc.agreed inc.proto = true →
      row.agreed.stamps = .On ∧ lastTsVal inc.agreed inc.proto =
        some (UInt32.ofNat row.ts_recent.val) := by
    intro hTs
    have hAgreed : inc.agreed.tsOk = true := by
      unfold tsOkNow at hTs
      simp only [Bool.and_eq_true] at hTs
      exact hTs.1.1.2
    obtain ⟨_, _, _, hStamps, _, _⟩ := hrmi.agreed_sync h4t (by rw [htw]; intro h; cases h)
    have hOn : row.agreed.stamps = .On := by
      rw [hAgreed] at hStamps
      cases h : row.agreed.stamps <;> simp [h] at hStamps ⊢
    have hTsRead := hrmi.ts_sync h4t hOn
    refine ⟨hOn, ?_⟩
    unfold lastTsVal
    cases hState : tsState inc.agreed inc.proto with
    | none =>
      have existsState := hTsRead.1 (by rw [htw]; intro h; cases h)
      rw [hState] at existsState
      cases existsState
    | some state => exact congrArg some (hTsRead.2.2.2.2.2.2 state hState).1
  have hDecision : if rfc6191Honor row.settings.offer_timestamps inc.agreed inc.proto segSpec then
      action = .reopen ∨ noSendRoom (tsUsedWith row.settings.offer_timestamps segSpec) segSpec = true ∧
        action = .replyRst
    else action = .dropSilent := by
    rcases outcome with ⟨fresh, reply⟩ | ⟨_, stale, stamps, reply⟩
    · have honor := TcpLayerTier1.timeWaitSynFresh_honor row seg inc.agreed inc.proto segSpec
        (offer := row.settings.offer_timestamps) rfl hseq_eq hpf_eq hIncoming hOld
        (Bool.and_eq_true_iff.mp fresh).2
      simpa only [honor, ↓reduceIte] using reply
    · have honor := TcpLayerTier1.timeWaitSynFresh_eq_honor row seg inc.agreed inc.proto segSpec
        (offer := row.settings.offer_timestamps) rfl hseq_eq hpf_eq hIncoming stamps
        (fun enabled => (hOld enabled).2)
      rw [← honor, stale]
      exact reply
  let rcvNxt : UInt32 := UInt32.ofNat row.recv.next.val
  classical
  let inWin : Bool := decide (acceptableWith true true rcvNxt 0 segSpec = true ∨
    ∃ p ∈ sentAcks inc.agreed inc.proto, ∃ w, remainingWindow rcvNxt p = some w ∧
      acceptableWith true true w.1 w.2 segSpec = true)
  let tsVal : Option UInt32 :=
    if tsOkNow inc.agreed inc.proto then (segSpec.tsValues.map (·.1)).head? else none
  let invalidate : Bool :=
    match tsState inc.agreed inc.proto with
    | none => false
    | some state =>
      inc.agreed.pawsEnabled && tsOkNow inc.agreed inc.proto &&
        decide (tsIdleLimitMs < now1.val - state.lastSegmentMs)
  let dPre : RxDecision :=
    { rcvNxt := rcvNxt, rcvWnd := 0, inWindow := inWin, tsVal := tsVal, invalidate := invalidate,
      rstEcho := none, verdict := .accept, action := action, queued := [],
      rttSampleTicks := none, ceHonored := false, timestampOffer := row.settings.offer_timestamps }
  let xPre : Rx :=
    { t := now1.val, bytes := tcpOcts bytes.val,
      arrival := dgArrival dg net segSpec, d := dPre }
  let verd : PawsVerdict := (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto xPre).1
  let d : RxDecision := { dPre with verdict := verd }
  let x_reop : Rx :=
    { t := now1.val, bytes := tcpOcts bytes.val,
      arrival := dgArrival dg net segSpec, d := d }
  -- `rxEffect` `.1` does not read `x.d.verdict`, so `(rxEffect ... x_reop).1 = (rxEffect ... xPre).1`!
  have hrxEff_eq : (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto x_reop).1 =
      (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto xPre).1 := by
    unfold rxEffect
    cases tsState inc.agreed inc.proto
    · dsimp only; split <;> [split <;> rfl; rfl]
    · dsimp only; split <;> [split <;> rfl; (split <;> rfl)]
  have notProcess : action ≠ .process := by
    rcases outcome with ⟨_, rfl | ⟨_, rfl⟩⟩ | ⟨_, _, _, rfl⟩ <;> decide
  have hnot_hs : isHandshakeSyn inc.proto x_reop = false := by
    unfold isHandshakeSyn crossingSynAck crossingSynAckTests
    simp only [x_reop, Rx.seg, dgArrival, d, dPre, Segment.isSynAck, hack, Bool.and_false,
      Bool.false_and, Bool.or_false, beq_eq_false_iff_ne.mpr notProcess]
    split <;> simp
  refine ⟨x_reop, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · simp [ChallengeArrivalOk, x_reop, d, dPre]
  refine ⟨hrec_net, by simp [x_reop, Rx.seg, dgArrival, d, dPre, hrst], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnot_hs]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold PawsTsInput
    change if tsOkNow inc.agreed inc.proto = true then OptionChoice (segSpec.tsValues.map (·.1)) tsVal else tsVal = none
    dsimp only [tsVal]
    by_cases hts : tsOkNow inc.agreed inc.proto = true
    · simp only [hts, ↓reduceIte]; exact optionChoice_head_map _
    · simp only [hts, Bool.false_eq_true, ↓reduceIte]
  · left; rw [hrxEff_eq]
  · unfold InvalidateOk
    cases hState : tsState inc.agreed inc.proto with
    | none => simp [x_reop, d, dPre, invalidate, hState]
    | some state =>
      have hTimes := het0.2.2.2.2.1.2.2.2.2.2.2.1
      have hOrder := (tsState_lastRecord_le_lastSegment _ _ hTimes state hState).1
      simp only [x_reop, d, dPre, invalidate, hState, Rx.seg, dgArrival, hrst,
        Bool.not_false, Bool.and_true]
      by_cases hPaws : (inc.agreed.pawsEnabled && tsOkNow inc.agreed inc.proto) = true
      · simp only [hPaws, Bool.true_and, ↓reduceIte, decide_eq_true_eq]
        exact ⟨fun h => h.1, fun h => by omega⟩
      · simp [hPaws]
  · unfold ReceiveQueueOk; cases receiveArrival inc.agreed inc.proto (receiveState inc.agreed inc.proto) x_reop <;> simp [x_reop, d, dPre]
  · unfold RttmOk; trivial
  · have hguard_f : (discardsSyn x_reop.arrival || (x_reop.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
      change (discardsSyn (dgArrival dg net segSpec) || (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
      rw [hdis_f, hloc_f]; rfl
    rw [hguard_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ActionOk
    change (if (phase inc.agreed inc.proto != .start) && segSpec.header.flags.rst && !rstEchoAccepted _ _ _ _ then _ else _)
    rw [hph_sync, hrst]
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    left
    refine ⟨htw_proto, hisInit, hrst, Or.inr ⟨rfl, ?_⟩⟩
    change if rfc6191Honor row.settings.offer_timestamps inc.agreed inc.proto segSpec then
      twReopenOk x_reop else _
    exact hDecision
  · intro h; cases h
  · intro h; rw [hsy_t] at h; cases h
  · intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold InWindowOkWith InWindowOkFlags
      change inWin = true ↔ _
      exact decide_eq_true_iff
    · unfold RcvNxtOk; rw [hrs]; exact hrs_nxt.symm
    · dsimp only [x_reop, d, dPre]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    · intro _ _ hproc; exact False.elim (notProcess hproc)

/-- A stale eligible SYN supplies a silent receive observation for the old owner. -/
theorem stale_reopen_observation
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segSpec : TcpProtoSpec.Segment} {now : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l) (notBefore : NotBeforeInv mem laws s cs l)
    (active : ActiveRowInc mem laws s cs l i row inc) (timeWait : row.state = .TimeWait)
    (wire : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (options : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (sequence : segSpec.header.seq = UInt32.ofNat seg.seq.val)
    (flags : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val)
    (timestamps : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (admitted : discardsSyn (dgArrival dg net segSpec) = false)
    (localHost : (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (scope : reopenTwScope row seg = true) (stale : TcpLayerTier1.timeWaitSynFresh row seg = false) :
    ∃ x : Rx,
      x.t = now.val ∧ x.bytes = tcpOcts bytes.val ∧ x.seg = segSpec ∧
      x.arrival = dgArrival dg net segSpec ∧ x.d.action = .dropSilent ∧
      x.d.timestampOffer = row.settings.offer_timestamps ∧
      ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
        inc.agreed (entries inc.log) x ∧
      (x.d.queued = [] ∧ x.d.ceHonored = false ∧ x.d.throttled = false ∧ x.d.hostThrottled = false) ∧
      RecvOk (netSwap (TcpSegmentRfc.netOf net))
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
  have matched := active.2.2.2
  have four : HasFourTuple row.state := by rw [timeWait]; trivial
  have noSynSent : row.state ≠ .SynSent := by rw [timeWait]; exact conn.State.noConfusion
  have ⟨unaMax, _, _, _, _, _, _, issUna, _⟩ := timeWait_send_facts reads rows notBefore active timeWait
  have issMax : row.send.iss.val < row.send.max.val := by rwa [← unaMax]
  have synAcked := (matched.snd_sync four issMax).2.2.2.1
  obtain ⟨receive, readReceive, _⟩ := matched.rcv_sync four noSynSent
  have member := List.mem_of_getLast? active.2.2.1
  obtain ⟨_, _, _, endpoint⟩ :=
    (reads.1 (slotRecordId i row) matched.in_names).2.2.2.2.2.2.2.2 inc member
  have valid := endpoint.2.2.2.2.1
  have state := matched.state_sync four
  rw [timeWait] at state
  have ourSyn : ourSyns inc.proto ≠ [] := ourFinAcked_implies_ourSyns_ne_nil valid state.2.2.2
  have peer : (peerSyn inc.proto).isSome = true := by
    have readPeer := receiveState_isSome_iff_peerSyn_of_valid valid.2.2.2.2.2.2.2.2.2.2
    change (receiveState inc.agreed inc.proto).isSome = (peerSyn inc.proto).isSome at readPeer
    rw [readReceive] at readPeer
    exact readPeer.symm
  have ready : established inc.agreed inc.proto = true := by
    simp [established, peer, synAcked, issUna]
  have seen : handshakeSeen inc.proto = true := by
    unfold handshakeSeen
    cases known : ourSyns inc.proto with
    | nil => exact False.elim (ourSyn known)
    | cons a l => simp [peer]
  obtain ⟨_, _, _, agreedTs, _, settled⟩ := matched.agreed_sync four noSynSent
  have nonempty : inc.proto ≠ [] := by
    intro empty
    rw [empty] at ourSyn
    exact ourSyn rfl
  have agreement := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid valid nonempty
  have hTs := (TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled
    agreement seen (settled ready)).2.2
  have timestampAgreement : tsOkNow inc.agreed inc.proto =
      (match row.agreed.stamps with | .On => true | .Off => false) :=
    hTs.trans agreedTs
  exact reopen_recvOk_old reads active timeWait wire options sequence flags timestamps
    admitted localHost .dropSilent (.inr ⟨scope, stale, timestampAgreement, rfl⟩)

private theorem rmi_reopen_new
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row row2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment}
    {now1 : U64} {net : fictionet_proto_tcp.segment.Network}
    {y_syn : Rx} {m : RecvMore} {aNew : Agreed}
    (hRows : RowsInv mem laws config key s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = .TimeWait)
    (htp02 : TwPreserved row row2 now1)
    (hrf : TcpLayerTopCloseArriveSpec.ReopenNativeFacts (bufLaw laws) row2 c' decoded seg row.ends now1)
    (hnm_in' : slotRecordId i row ∈ names (toHostLog l'))
    (hnet_ver : (netSwap (TcpSegmentRfc.netOf net)).version =
      match row.ends.network with | .V4 _ _ => .v4 | .V6 _ _ => .v6)
    (haNew_eq : aNew =
      { sendMss := (decoded.options.mss.map (·.val)).getD (defaultSendMss (netSwap (TcpSegmentRfc.netOf net)).version)
        rcvShift := if decoded.options.window_scale.isSome then tcpShiftFor config.receive_bytes.val else 0
        sndShift := (decoded.options.window_scale.map (fun s => min s.val 14)).getD 0
        tsOk := row.settings.offer_timestamps && !segSpec.tsValues.isEmpty
        pawsEnabled := true })
    (hy_seg : y_syn.seg = segSpec)
    (hy_ce : y_syn.d.ceHonored = false)
    (hy_proc : y_syn.d.action = .process)
    (hy_passive : y_syn.d.activeOpen = false)
    (hy_reopen : y_syn.d.reopen = true)
    (hy_initial : y_syn.seg.isInitialSyn = true)
    (hy_time : y_syn.t = now1.val)
    (hy_stamps : y_syn.d.tsVal = (segSpec.tsValues.map (·.1)).head?)
    (hseg_stamps : seg.stamps = decoded.options.timestamps.map (fun ts => (ts.value, ts.echo)))
    (hflags : segSpec.header.flags = Flags.ofNat seg.flags.val)
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hseq_eq : segSpec.header.seq = UInt32.ofNat seg.seq.val)
    (hwin_eq : segSpec.header.window = UInt16.ofNat seg.window.val)
    (hno_new : NoPendingEndpointObligations (Message := Msg) tcpEndpointConfig aNew
      (entries (reopenCarried inc.log y_syn m)) true)
    (howed_new : owedReplies aNew [.received y_syn] = [.synAck])
    (hend_new : ended [.received y_syn] = false)
    (hnrst_new : awaitingRstClose [.received y_syn] = false)
    (hpab_new : pendingAbort aNew [.received y_syn] = false)
    (hph_new : phase aNew [.received y_syn] = .synReceived)
    (hest_new : established aNew [.received y_syn] = false)
    (hos_new : ourSyns [.received y_syn] = [])
    (hps_new : peerSyn [.received y_syn] = some y_syn)
    (hrcv_new : receiveState aNew [.received y_syn] =
      some { next := y_syn.seg.header.seq + 1, queued := [], fin := none, finDone := false }) :
    let cNew : Inc Msg :=
      { pair := inc.pair, start := .reopened, agreed := aNew,
        carried := reopenCarried inc.log y_syn m, own := [] }
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c' cNew := by
  intro cNew
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hid_eq : slotRecordId i c' = slotRecordId i row := by
    unfold slotRecordId; rw [hrf.generation, htp02.generation]
  have hlog_eq : cNew.log = reopenCarried inc.log y_syn m := List.append_nil _
  have hent_eq : entries cNew.log = entries (reopenCarried inc.log y_syn m) := congrArg entries hlog_eq
  have hproto_eq : cNew.proto = [.received y_syn] := by
    change proj (entries cNew.log) = _
    rw [hent_eq, reopenCarried_proj]
  have hsettings := reopenCarried_calls inc.log y_syn m
  have htransport := reopenCarried_transport inc.log y_syn m tcpEndpointConfig.rto aNew
  have hfrom_tw : c'.reopen.from_tw = true := by rw [hrf.reopen]
  have hy_ack : y_syn.seg.header.flags.ack = false := by
    cases ack : y_syn.seg.header.flags.ack
    · rfl
    · simp [Segment.isInitialSyn, Segment.isSyn, ack] at hy_initial
  have hno_sent : txs [.received y_syn] = [] := rfl
  have hno_acks : sentAcks aNew [.received y_syn] = [] := rfl
  have headSeen : segSpec.tsValues.head? = seg.stamps.map (fun pair =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val)) := by
    rw [tsValues_eq_filterMap, ← hrep.ts, hseg_stamps]
    cases decoded.options.timestamps <;> rfl
  have stampsPresent : seg.stamps.isSome = !segSpec.tsValues.isEmpty := by
    cases stamped : seg.stamps <;> cases values : segSpec.tsValues <;>
      simp [stamped, values] at headSeen ⊢
  have stampAgreement : (row2.settings.offer_timestamps && seg.stamps.isSome) =
      (row.settings.offer_timestamps && !segSpec.tsValues.isEmpty) := by
    rw [htp02.settings, stampsPresent]
  have hrx_sh : tcpShiftFor ((bufLaw laws).view row2.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val := by
    rw [htp02.recv_buffer]; exact hRows.rx_shift_eq i row hslot
  have hcycle_mod : UInt32.ofNat (seq.CYCLE.val + seg.seq.val + 1) = y_syn.seg.header.seq + 1 := by
    rw [hy_seg, hseq_eq]
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    apply UInt32.toNat_inj.mp
    rw [hcyc]
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat]
    change (4294967296 + seg.seq.val + 1) % 2 ^ 32 = (seg.seq.val % 2 ^ 32 + 1 % 2 ^ 32) % 2 ^ 32
    omega
  have hirs_seq : y_syn.seg.header.seq = UInt32.ofNat c'.recv.irs.val := by
    show y_syn.seg.header.seq = UInt32.ofNat c'.incarnation.recv.irs.val
    rw [hrf.recv_irs, hy_seg, hseq_eq]
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    apply UInt32.toNat_inj.mp
    rw [hcyc]
    simp only [UInt32.toNat_ofNat']
    omega
  refine TcpLayerTopFrame.rowMatchesInc_of_states [.SynReceived] (List.mem_singleton.mpr hrf.state) ?_
  fields_rest
  case in_names => rw [hid_eq]; exact hnm_in'
  case orphan_release => exact fun _ _ hasFin _ => (hasFin hrf.send_fin).elim
  case stream_closed =>
    exact StreamClosed.of_noCongEntries (by
        rw [hent_eq, reopenCarried, TcpLayerTopDataRfc.entries_snoc_entry,
          TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
        intro e he
        rcases List.mem_append.1 he with h | h
        · exact TcpLayerTopStreamClosed.noCong_of_setting (List.mem_filter.1 h).2
        · rw [List.mem_singleton] at h; subst h; simp) (by
        rw [hent_eq, reopenCarried, TcpLayerTopDataRfc.entries_snoc_entry,
          TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
        intro e he t heq
        subst heq
        rcases List.mem_append.1 he with h | h
        · have := (List.mem_filter.1 h).2
          simp [Entry.setting] at this
        · simp at h)
  case unacked_rx_le =>
        rw [hproto_eq]
        exact unackedRxLe_first_syn (p := []) (fun _ h => by cases h) rfl hrcv_new
          (by rw [show c'.state = .SynReceived from hrf.state]; intro h; cases h)
  case ack_timer_unacked =>
    exact fun _ _ active => by
        rw [hrf.timers] at active
        exact False.elim (active (by simp [conn.Timers.NONE_eq]))
  case syn_probe_unanswered =>
    exact fun _ _ => hrf.probe_answered
  case settings_reads =>
        have same : c'.settings = row.settings := hrf.settings.trans htp02.settings
        have defaultsRead :
            Settings.read {} (entries (reopenCarried inc.log y_syn m)) =
              Settings.read {} (entries inc.log) :=
          reopenCarried_read {} inc.log y_syn m
        have configuredRead :
            settingsNow tcpEndpointConfig (entries (reopenCarried inc.log y_syn m)) =
              settingsNow tcpEndpointConfig (entries inc.log) :=
          reopenCarried_read _ inc.log y_syn m
        rw [hent_eq]
        exact RowSettingsRead.of_log_reads hrmi.settings_reads same defaultsRead configuredRead
  case not_ended => rw [hproto_eq]; exact hend_new
  case not_awaiting_rst => rw [hproto_eq]; exact hnrst_new
  case not_pending_abort => rw [hproto_eq]; exact hpab_new
  case no_abort_call => rw [hent_eq]; exact hsettings.1
  case no_owed_rst => rw [hproto_eq, howed_new]; simp
  case no_pending_obl => rw [hent_eq]; exact hno_new
  case sent_le_now =>
    exact fun _ _ => by rw [hproto_eq]; simp [bytesSent, hno_sent]
  case pair_eq =>
    exact fun _ => by rw [hrf.ends_eq]; exact hrmi.pair_eq h4t
  case phase_eq => rw [hproto_eq, hph_new]; unfold rowPhase; rw [hrf.state]
  case listening_eq => rw [hent_eq, hrf.state]; exact hsettings.2.2
  case syn_recv_passive =>
    exact fun _ => by
        simp [hproto_eq, passiveOpen, hps_new, hy_passive, hfrom_tw]
  case syn_recv_reopened =>
    exact fun _ _ => hfrom_tw
  case syn_recv_reopen_log =>
    exact fun _ => by
        simp [hproto_eq, reopenedLog, hps_new, hy_reopen, hfrom_tw]
  case syn_recv_not_resumed =>
    exact fun _ => rfl
  case syn_recv_listen_carried =>
    exact fun _ passive => by rw [hrf.opened] at passive; cases passive
  case syn_recv_crossing_offer =>
    exact fun _ hcr => by
        exfalso; apply hcr; rw [hrf.send_cold]; simp [conn.SendCold.EMPTY_eq]
  case agreed_scaling_sync =>
    exact fun _ _ => by
        have hpss : peerSyns cNew.proto = [segSpec] := by
          rw [hproto_eq]
          simp [peerSyns, rxs, Event.rx?, hy_initial, hy_proc, Segment.isSynAck, hy_ack,
            withPrefix, withPrefixAux]
          exact hy_seg
        have choice : decoded.options.window_scale.map (·.val) = segSpec.wsValues.head? := by
          rw [TcpSegmentRfc.wsValues_eq]
          exact hrep.ws
        rw [hpss]
        refine ⟨?_, fun hon => ?_, fun hst_on => ?_⟩
        · rw [hrf.agreed_scaling, TcpLayerTopPeerWsOffered.peerWsOffered_singleton]
          cases hs : decoded.options.window_scale <;> cases hv : segSpec.wsValues <;>
            simp [hs, hv] at choice ⊢
        · rw [hrf.agreed_scaling] at hon
          cases hs : decoded.options.window_scale with
          | none => rw [hs] at hon; cases hon
          | some w =>
            have hmem : w.val ∈ segSpec.wsValues := by
              rw [hs] at choice
              cases hv : segSpec.wsValues with
              | nil => rw [hv] at choice; cases choice
              | cons h t =>
                rw [hv] at choice
                simp only [Option.map_some, List.head?_cons, Option.some.injEq] at choice
                rw [choice]; exact List.mem_cons_self
            refine ⟨segSpec, List.mem_singleton_self _, w.val, hmem, ?_⟩
            rw [hrf.agreed_send_shift, hs]
            rfl
        · rw [hrf.agreed_stamps] at hst_on
          have hsome : seg.stamps.isSome = true := by
            cases h : seg.stamps.isSome
            · simp [h] at hst_on
            · rfl
          have tsChoice : decoded.options.timestamps.map TcpSegmentRfc.tsPair =
              segSpec.tsValues.head? := by
            rw [TcpSegmentRfc.tsValues_eq]
            exact hrep.ts
          rw [hseg_stamps] at hsome
          cases hdo : decoded.options.timestamps with
          | none => rw [hdo] at hsome; cases hsome
          | some ts =>
            rw [hdo] at tsChoice
            cases hv : segSpec.tsValues with
            | nil => rw [hv] at tsChoice; cases tsChoice
            | cons _ _ => simp [hv]
  case agreed_sack_sync =>
    exact fun _ _ _ => by
        rw [hproto_eq, hps_new, hos_new]
        refine ⟨?_, fun _ hne => absurd rfl hne⟩
        rw [hrf.agreed_sack]
        have hsp : TcpSegmentRfc.isYes decoded.options.sack_permitted = segSpec.hasSackPermitted :=
          hrep.sp
        show _ ↔ y_syn.seg.hasSackPermitted = true
        rw [hy_seg, ← hsp]
        cases decoded.options.sack_permitted <;> simp [TcpSegmentRfc.isYes]
  case repair_sack_sync =>
    exact fun _ => hrf.repair_sack_sync
  case live_sync =>
    exact fun _ => by
        refine ⟨?_, ?_⟩
        · unfold connectionLive
          change ((_ || (true && (phase aNew cNew.proto != .start))) && !ended cNew.proto) = true
          simp [hproto_eq, hph_new, hend_new]
        · intro synSent; rw [hrf.state] at synSent; cases synSent
  case state_sync =>
    exact fun _ => by
        rw [hproto_eq, hrf.state]
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold timeWait peerFinSeq; rw [hrcv_new]; simp
        · unfold closing peerFinSeq; rw [hrcv_new]; simp
        · unfold lastAck peerFinSeq; rw [hrcv_new]; simp
        · unfold ourFinAcked ourFinSeq txs; simp [Event.tx?]
  case fin_called_iff =>
    exact fun _ => by
        rw [hrf.send_fin, hent_eq]
        have quiet : ∀ e ∈ entries (reopenCarried inc.log y_syn m), e.closeCall = false := by
          intro e member
          rcases reopenCarried_entry inc.log y_syn m member with setting | rfl
          · cases e with
            | user _ call => cases call <;> first | rfl | cases setting
            | _ => rfl
          · rfl
        have none : (entries (reopenCarried inc.log y_syn m)).any Entry.closeCall = false :=
          List.any_eq_false.mpr (fun e he => by rw [quiet e he]; decide)
        simp [none]
  case fin_sent_iff =>
    exact fun _ => ⟨(fun _ h => by rw [hrf.send_fin] at h; cases h),
        (fun _ => by rw [hproto_eq]; simp [ourFinSeq, txs, Event.tx?])⟩
  case snd_sync =>
    exact fun _ hlt => by rw [hrf.send_iss, hrf.send_max] at hlt; omega
  case unsent_syn_no_syns =>
    exact fun _ _ => by
        rw [hproto_eq, hps_new]
        refine ⟨hos_new, ?_, ?_⟩
        swap
        · -- the reopen takes the peer SYN passively: WL1 = IRS, WL2 = ISS = CYCLE (ISS not
          -- seated yet), the SYN's sequence number is IRS
          intro p hp _
          obtain rfl := Option.some.inj hp
          refine ⟨?_, ?_, hirs_seq⟩
          · apply UScalar.eq_of_val_eq
            show c'.incarnation.send.wl1.val = c'.incarnation.recv.irs.val
            rw [hrf.send_wl1, hrf.recv_irs]
          · show UInt32.ofNat c'.incarnation.send.wl2.val =
              initialWl2 y_syn (UInt32.ofNat c'.incarnation.send.iss.val)
            unfold initialWl2
            rw [hy_passive, hrf.send_wl2, hrf.send_iss]
            rfl
        show c'.send.max_window.val = peerWindow y_syn.seg 0
        have hsyn_y : y_syn.seg.isSyn = true := by
          have h := hy_initial
          unfold Segment.isInitialSyn at h
          simp only [Bool.and_eq_true] at h
          exact h.1
        unfold peerWindow
        simp only [hsyn_y, ↓reduceIte]
        rw [hrf.send_max_window, hy_seg, hwin_eq, UInt16.toNat_ofNat']
        have hwin_lt : seg.window.val < 65536 := seg.window.hBounds
        omega
  case rcv_sync =>
    exact fun _ _ => by
        rw [hproto_eq, hrcv_new, hrf.recv_fin]
        refine ⟨{ next := y_syn.seg.header.seq + 1, queued := [], fin := none, finDone := false },
          rfl, ?_, rfl, (fun _ => (keptPeerFin_fresh c' (by
            simp [hrf.recv_cold, conn.RecvCold.EMPTY_eq, seq.FAR_eq])).symm), ?_, ?_, ?_, ?_⟩
        · rw [hrf.recv_next, hcycle_mod]
        · unfold peerFinSeq; rw [hrcv_new]; rfl
        · simp [show cNew.agreed = aNew from rfl, hno_acks]
        · simp [show cNew.agreed = aNew from rfl, hno_acks]
        · simp
  case rx_ack_window_sync =>
    exact fun _ => by
        rw [hproto_eq, hrf.no_rx_ack_window]
        simp [rxs, Event.rx?, hy_ack]
  case rx_urgent_sync =>
    exact fun _ _ _ => by
        rw [hproto_eq]
        have hru : rcvUpOffset aNew [.received y_syn] = none := by
          simp [rcvUpOffset, withPrefix, withPrefixAux,
            phase_ne_synchronized_of_no_fin hest_new rfl]
        rw [hru]
        refine ⟨fun _ => ⟨?_, ?_⟩, fun _ h => by cases h⟩
        · simp [hrf.recv_cold, conn.RecvCold.EMPTY_eq]
        · rw [hrf.recv_urgent, hrf.recv_next, hrf.recv_irs]
  case agreed_sync =>
    exact fun _ _ => by
        dsimp only [cNew]
        have notEstablished : established aNew cNew.proto = false := by
          rw [hproto_eq]
          exact hest_new
        rw [hrf.ends_eq, hrf.agreed_send_mss, hrf.agreed_recv_shift, hrf.agreed_send_shift,
          hrf.agreed_stamps, stampAgreement, hrx_sh]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [haNew_eq]
          have hdef_eq : TcpLayerTier1.peerSendMss row.ends.network none =
              defaultSendMss (netSwap (TcpSegmentRfc.netOf net)).version := by
            rw [hnet_ver]
            cases row.ends.network <;> simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq,
              conn.DEFAULT_MSS_V6_eq, defaultSendMss]
          have hours_eq : TcpLayerTier1.ownMss row.ends.network =
              (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) := by
            cases row.ends.network <;> simp [TcpLayerTier1.ownMss, conn.MSS_V4_eq, conn.MSS_V6_eq]
          rw [hours_eq]
          unfold TcpLayerTier1.peerSendMss at hdef_eq
          cases offer : (row.settings.offer_timestamps && !segSpec.tsValues.isEmpty) <;>
            cases decoded.options.mss <;>
              simp only [offer, Bool.false_eq_true, ↓reduceIte, hdef_eq, TcpLayerTier1.peerSendMss,
                Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] <;>
              exact Nat.le_refl _
        · rw [haNew_eq]
          cases decoded.options.window_scale <;> simp
        · rw [haNew_eq]
          cases decoded.options.window_scale <;> simp
        · rw [haNew_eq]
          cases offer : (row.settings.offer_timestamps && !segSpec.tsValues.isEmpty) <;>
            simp only [offer, Bool.false_eq_true, ↓reduceIte]
        · rw [haNew_eq]
        · intro establishedNow _
          rw [notEstablished] at establishedNow
          cases establishedNow
  case our_syns_ws =>
    exact fun _ s1 hs1 => by rw [hproto_eq, hos_new] at hs1; cases hs1
  case crossing_offers =>
    exact fun _ _ hcr => by
        rw [hproto_eq] at hcr
        unfold crossingSyns at hcr
        rw [hos_new] at hcr
        simp at hcr
  case ts_sync =>
    exact fun _ negotiated => by
        rw [hproto_eq]
        have next : UInt32.ofNat c'.recv.next.val = y_syn.seg.header.seq + 1 := by
          rw [hrf.recv_next, hcycle_mod]
        have peerSynFlag : y_syn.seg.isSyn = true := by
          simpa [Segment.isInitialSyn, Segment.isSyn, hy_ack] using hy_initial
        obtain ⟨seen, sentBytes, sentAt, exactState⟩ :=
          reopen_timestamp_state hrf aNew y_syn segSpec hy_time peerSynFlag hy_proc hy_stamps hrep
            hseg_stamps next negotiated
        have bytes (t : Nat) : bytesSent [.received y_syn] t = 0 := by
          simp only [bytesSent, hno_sent, List.filter_nil, List.map_nil, List.sum_nil]
        refine ⟨fun _ => seen, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [sentBytes]; decide
        · rw [sentAt]; exact Nat.zero_le _
        · intro t; split <;> simp [bytes]
        · rw [sentBytes]; split <;> simp [bytes]
        · intro t _; split <;> simp [bytes]
        · intro tc observed
          obtain ⟨recent, ack, recorded, valid, leNext, edge⟩ := exactState tc observed
          exact ⟨recent, ack, recorded, (fun old => by rw [valid] at old; cases old), leNext, edge⟩
  case settings_sync =>
        rw [hent_eq]
        exact reopen_row_settings hrmi htp02 hrf y_syn m
  case cong_sync =>
    exact fun _ hest => by rw [hproto_eq, hest_new] at hest; cases hest
  case cubic_sync =>
    exact fun _ _ active => by
        simp [hrf.cc, conn.Cc.DEFAULT_eq, congestion.Cubic.INITIAL_eq] at active
  case ecn_sync =>
    exact fun _ => by
        rw [hproto_eq, hent_eq, hrf.agreed_ecn, hrf.ecn, hrf.timers, hrf.send_una,
          TcpLayerTier1.eceDataEnd_of_fin_none hrf.send_fin, hrf.send_max]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [ectEver, hno_sent]
        · simp [ecnMayMark, hno_sent]
        · simp [ecnRequired, hno_sent]
        · simp [eceOn, rxs, Event.rx?, hy_ce, conn.EcnState.OFF_eq]
        · simp [cwrPending, withPrefix, withPrefixAux]
        · simp [conn.EcnState.OFF_eq]
        · simp [conn.EcnState.OFF_eq, seq.CYCLE_eq]
        · intro _ j r more read _ _ mark
          rw [reopenCarried_entries] at read
          let pre := (entries inc.log).filter Entry.setting
          have endIndex : j = pre.length := by
            by_cases within : j < pre.length
            · rw [List.getElem?_append_left within] at read
              have onlySettings := (List.mem_filter.mp (List.mem_of_getElem? read)).2
              cases onlySettings
            · have bound := (List.getElem?_eq_some_iff.mp read).1
              simp only [List.length_append, List.length_singleton] at bound
              change j < pre.length + 1 at bound
              omega
          rw [reopenCarried_entries, endIndex, List.take_append_of_le_length (le_refl _),
            List.take_length] at mark
          have preQuiet : proj pre = [] := by
            change proj ((entries inc.log).filter Entry.setting) = []
            rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
            exact settingsCarried_proj inc.log
          rw [preQuiet] at mark
          cases mark
        · simp [conn.EcnState.OFF_eq, seq.CYCLE_eq]
        · simp [conn.EcnState.OFF_eq]
        · intro _ off hoff
          rw [reopenCarried_lastReductionOffset] at hoff
          cases hoff
  case owed_sync =>
    exact fun _ reply member => by
        rw [hproto_eq, howed_new] at member
        obtain rfl := List.mem_singleton.mp member
        exact Or.inr (Or.inr ⟨rfl, hrf.send_next.trans hrf.send_iss.symm⟩)
  case receive_mss_ok =>
    exact fun _ => by
        rw [hrf.agreed_recv_mss, hrf.ends_eq, TcpEffect.deviceMss_zero]
        rfl
  case path_room =>
        intro event member time mtu kind
        rw [hproto_eq] at member
        obtain rfl := List.mem_singleton.mp member
        rcases kind with impossible | impossible <;> cases impossible
  case early_fin_below_edge =>
    exact fun _ _ => Or.inl (by simp [hrf.recv_cold, conn.RecvCold.EMPTY_eq])
  case syn_ack_ts_stamps =>
    exact TcpLayerTopInv.syn_ack_ts_stamps_of_nil (by rw [hproto_eq, hos_new])
  case syn_unacked_syn_acks =>
    exact fun _ _ _ _ s hs => by rw [hproto_eq, hos_new] at hs; cases hs
  case syn_ack_ts_offer =>
    exact fun _ _ _ _ syn hpi => by
        rw [hproto_eq] at hpi
        have hsyn : syn = segSpec := by
          simp only [peerInitialSyn, rxs, List.filterMap_cons, List.filterMap_nil, Event.rx?,
            List.find?_cons, List.find?_nil] at hpi
          split at hpi
          · cases hpi; exact hy_seg
          · cases hpi
        subst syn
        refine ⟨(entries inc.log).filter Entry.setting, .received y_syn m, ?_, ?_⟩
        · rw [hent_eq, reopenCarried_entries]
          refine synTaken_find_snoc_of_proj_nil ?_ ?_
          · have h := hproto_eq
            change proj (entries cNew.log) = _ at h
            rw [hent_eq, reopenCarried_entries] at h
            simpa [proj, List.filterMap_append, Entry.event?] using h
          · simp [synTakenPe, hy_initial, hy_proc]
        · rw [hrf.agreed_stamps, stampAgreement]
          have hoff : row.settings.offer_timestamps =
              tsOfferSetting cNew.agreed ((entries inc.log).filter Entry.setting)
                cNew.start.isReopened := by
            rw [hrmi.settings_reads.1]
            have hread : Settings.read {} ((entries inc.log).filter Entry.setting) =
                Settings.read {} (entries inc.log) := by
              have h := reopenCarried_read {} inc.log y_syn m
              rw [reopenCarried_entries, Settings.read_append,
                Settings.read_of_noSettings _ _ (by simp [Entry.setting])] at h
              exact h
            unfold tsOfferSetting
            rw [hread]
          rw [hoff]
          cases (tsOfferSetting cNew.agreed ((entries inc.log).filter Entry.setting)
              cNew.start.isReopened && !segSpec.tsValues.isEmpty) <;> rfl
  case syn_ack_peer_sync =>
    exact fun _ _ _ => by
        rw [hproto_eq, hrf.recv_next, hcycle_mod]
        exact ⟨y_syn, hps_new, rfl⟩
  case ecn_setup_syn_ack =>
    exact fun _ enabled _ => by
        rw [hrf.agreed_ecn] at enabled
        have observed : ((seg.flags &&& arrive.ECE) != 0#u8) = true ∧
            ((seg.flags &&& arrive.CWR) != 0#u8) = true := by
          cases offer : row2.settings.offer_ecn <;>
            cases ece : ((seg.flags &&& arrive.ECE) != 0#u8) <;>
            cases cwr : ((seg.flags &&& arrive.CWR) != 0#u8) <;>
            simp [reopenEcn, offer, ece, cwr] at enabled ⊢
        have flagSet (flag : U8) (index : Nat) (mask : flag.val = 2 ^ index)
            (read : (seg.flags &&& flag != 0#u8) = true) : seg.flags.val.testBit index = true := by
          by_contra clear
          apply (bne_iff_ne.mp read)
          apply UScalar.eq_of_val_eq
          simp only [UScalar.val_and, mask, UScalar.ofNatCore_val_eq]
          apply Nat.eq_of_testBit_eq
          intro bit
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases same : index = bit
          · subst bit; simp_all
          · simp [same]
        have ece : y_syn.seg.header.flags.ece = true := by
          rw [hy_seg, hflags]
          exact flagSet arrive.ECE 6 (by simp [arrive.ECE_eq]) observed.1
        have cwr : y_syn.seg.header.flags.cwr = true := by
          rw [hy_seg, hflags]
          exact flagSet arrive.CWR 7 (by simp [arrive.CWR_eq]) observed.2
        rw [hproto_eq]
        simp [peerSyns, rxs, Event.rx?, Segment.isEcnSetupSyn, hy_initial, hy_proc, hy_ack, ece, cwr]
  case urgent_sync =>
    exact fun _ => by
        rw [hent_eq, htransport.2.1]
        rw [hrf.send_cold]; simp [conn.SendCold.EMPTY_eq]
  case alive_sync =>
    exact fun _ => by
        refine ⟨by rw [hrf.probes_unanswered]; exact Nat.zero_le _, ?_, ?_, ?_⟩
        · rw [hproto_eq]
          intro _
          simp [rxs, Event.rx?, hy_time, hrf.now_eq, hrf.last_heard, hrf.keep_alive_from,
            lastKeepAliveTime, withPrefix, withPrefixAux]
        · rw [hproto_eq, hrf.probe_answered]
          simp [probesAnswered, withPrefix, withPrefixAux]
        · rw [hproto_eq]
          intro _ t0 ht0
          simp [lastKeepAliveTime, withPrefix, withPrefixAux] at ht0
  case ack_owed_read =>
    exact fun _ _ h => by rw [hrf.ack_owed] at h; cases h
  case ack_allowance_sync =>
    exact fun _ _ =>
        ⟨by rw [hrf.recv_unack]; exact Nat.zero_le _, fun _ => hrf.recv_unack,
          fun h => by rw [hrf.ack_owed] at h; cases h⟩
  case probe_at_sync =>
    exact TcpLayerTopFrame.probeAt_far (by rw [hrf.probe_at])
  case retrans_sync =>
    exact fun _ less => by rw [hrf.send_una, hrf.send_max] at less; omega
  case rto_sync =>
    exact fun _ => by
        rw [hent_eq, htransport.2.2.1, hrf.rtt (htp02.next_rtt_config.trans (hRows.next_rtt_default i row hslot))]
        simp [tcpEndpointConfig]
  case last_send_rto =>
    exact fun _ establishedNow => by
        rw [hproto_eq, hest_new] at establishedNow
        cases establishedNow
  case retrans_timer_ge_lastSend =>
    exact fun _ active => by
        rw [hrf.timers] at active
        exact False.elim (active (by simp [conn.Timers.NONE_eq]))
  case karn_sync =>
    exact fun _ => by
        rw [hrf.karn]
        refine ⟨?_, ?_⟩
        · intro active
          simp [conn.KarnRtt.OFF_eq] at active
        · intro _ _ j sent more _ read
          have member := List.mem_of_getElem? read
          rw [hent_eq] at member
          rcases reopenCarried_entry inc.log y_syn m member with setting | impossible
          · cases setting
          · cases impossible
  case sent_before =>
    exact fun _ y hy1 hy2 => by
        unfold textStart at hy1 hy2
        rw [hrf.send_una, hrf.send_iss] at hy1 hy2
        rw [hrf.send_buffer] at hy2
        have hlen0 : ({ row2.send_buffer with start := 0#usize, len := 0#usize }.len).val = 0 := rfl
        rw [hlen0] at hy2
        omega
  case written_eq =>
    exact fun _ => by
        unfold textStart
        rw [hent_eq, hrf.send_buffer, hrf.send_una, hrf.send_iss, hrf.send_max]
        simp [written, htransport.1, htransport.2.2.2.2]
        exact htransport.2.2.2.2
  case send_buf_bytes =>
    exact fun _ => by
        rw [hent_eq, hrf.send_fin, hrf.send_buffer, hrf.send_una, hrf.send_iss]
        unfold textStart
        rw [hrf.send_una, hrf.send_iss]
        refine ⟨?_, fun k hk => by simp at hk⟩
        simp [htransport.1]
  case recv_buf_bytes =>
    exact fun _ _ => by
        rw [hent_eq, htransport.2.2.2.1, hproto_eq, hrf.recv_buffer, hrf.recv_fin, hrf.recv_next, hrf.recv_irs]
        have hrcvd : rcvdData aNew [.received y_syn] = 0 := by
          unfold rcvdData
          have h0 : receiveState aNew [] = none := rfl
          simp [withPrefix, withPrefixAux, h0, hrcv_new, UInt32.sub_self]
        rw [hrcvd]
        refine ⟨rfl, by simp, fun h _ => by rw [hrf.recv_cold] at h; simp [conn.RecvCold.EMPTY_eq] at h,
          fun k hk => by simp at hk⟩
  case recv_early_bytes =>
    exact fun _ _ r hr => by
        rw [hrf.recv_early] at hr
        simp [TcpLayerSackInv.boardOf] at hr
  case early_above_next =>
    exact fun _ r hr => by
        rw [hrf.recv_early] at hr
        simp [TcpLayerSackInv.boardOf] at hr
  case early_last_newest =>
    exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by rw [hrf.recv_early]; rfl)
  case ka_owed_rxs_due =>
    exact fun _ ho => by rw [hrf.keep_alive_owed] at ho; cases ho
  case kept_fin_backed =>
    exact fun _ active => by
        rw [keptPeerFin_fresh c' (by simp [hrf.recv_cold, conn.RecvCold.EMPTY_eq, seq.FAR_eq])] at active
        cases active
  case rx_urgent_floor =>
    exact fun _ _ _ => by
        rw [hproto_eq]
        have hru : rcvUpOffset aNew [.received y_syn] = none := by
          simp [rcvUpOffset, withPrefix, withPrefixAux,
            phase_ne_synchronized_of_no_fin hest_new rfl]
        rw [hru]
        exact ⟨by rw [hrf.recv_urgent, hrf.recv_next, hrf.recv_irs], fun _ _ h => by cases h⟩
  case invalid_ack_sync =>
    exact fun _ rb k => by
        rw [hproto_eq, TcpLayerTopInv.invalidAckAt_singleton_received]
        simp [hrf.recv_cold, conn.RecvCold.EMPTY]

/-- The fresh, zero-room SYN can be logged as a reset reply on the existing
TIME-WAIT incarnation using the actual native timestamp setting. -/
theorem zero_room_reopen_observation
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segment : TcpProtoSpec.Segment} {now : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (active : ActiveRowInc mem laws s cs l i row inc) (state : row.state = .TimeWait)
    (wire : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segment))
    (options : TcpSegmentRfc.Rep decoded.options segment.options)
    (sequence : segment.header.seq = UInt32.ofNat seg.seq.val)
    (flags : segment.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val)
    (timestamps : seg.stamps = decoded.options.timestamps.map (fun ts => (ts.value, ts.echo)))
    (admitted : discardsSyn (dgArrival dg net segment) = false)
    (localHost : (segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (fresh : canReopenTw row seg = true) (zero : reopenSendRoom row decoded seg = 0) :
    ∃ x : Rx,
      x.t = now.val ∧ x.bytes = tcpOcts bytes.val ∧ x.seg = segment ∧
      x.arrival = dgArrival dg net segment ∧ x.d.action = .replyRst ∧
      x.d.timestampOffer = row.settings.offer_timestamps ∧
      ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
        inc.agreed (entries inc.log) x ∧
      (x.d.queued = [] ∧ x.d.ceHonored = false ∧ x.d.throttled = false ∧ x.d.hostThrottled = false) ∧
      RecvOk (netSwap (TcpSegmentRfc.netOf net))
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
  exact reopen_recvOk_old reads active state wire options sequence flags timestamps admitted localHost
    .replyRst (.inl ⟨fresh, .inr ⟨reopen_noSendRoom options timestamps zero, rfl⟩⟩)

theorem arrive_phase3_reopen_taken
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (retransmitUnarmed : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (hcan_all : ∀ decoded seg, ReopenInput mem s b i decoded seg →
      canReopenTw row seg = true ∧ 0 < reopenSendRoom row decoded seg) :
    TimeWaitTakenRecords mem laws config key s cs l h now b := by
  let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  have hnot_tw1 : isTimeWaitDue row now1 = false := hnot_tw
  have hnot_ut1 : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val) := hnot_ut
  have hnow1_eq : now1.val = max (callTime now) s.clock.val := TcpLayerStepClock.effNow_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    unfold Machines.Rfc.clock; rw [← hrel.clock_inv.clock_eq]; omega
  -- Unpack `TargetsRow`, decode, `seg_of`, `ce_of`, and `find_for`
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign, hfind, hslot, hfin_eq⟩ := htarg
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  obtain ⟨hcan, room⟩ :=
    hcan_all decoded seg ⟨proto, dg, src, dst, net, bytes, sy, hb_eq, haddr, hnet, hbytes, hdec, hseg, hsy, hign, hfind⟩
  obtain ⟨segSpec, hrec_net, _, hrep, _, hfl_d, hseq_d, _, _, _, hstmp_d,
    hfl_s, hseq_s, _, hwin_s, hsrcp_s, hdstp_s⟩ := decode_received_ok_spec_facts hdec hseg
  have hign_seg : syn_ignored seg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hdis_f, hloc_f⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  obtain ⟨incomingSyn, _, _, _, _, _⟩ := canReopenTw_flags_facts hcan hfl_s
  have unicast := accepted_syn_transport_unicast dg net seg.flags segSpec sy hsy hign_seg hfl_s incomingSyn
  -- Unpack `TcpTopRel`
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf0 := hRows.slot_wf i row hslot
  have connected := hwf0.connected
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, inc, hinc_last, hrmi, hgen_pos⟩ :=
    connected h4t
  have hact : ActiveRowInc mem laws s cs l i row inc :=
    ⟨hslot, (by rw [htw]; intro h; cases h), hinc_last, hrmi⟩
  obtain ⟨huna_max, hnxt_una, hbuf0, hka_far, hidle_eq, hrecv_fin, hsnd_le,
    hiss_lt_una, hfin_sent⟩ := timeWait_send_facts hR hRows hNb hact htw
  have hOldOwed : owedReplies inc.agreed inc.proto = [] :=
    no_owed_replies_of_reopen hrmi htw seg hcan (by rw [hnxt_una]; exact hiss_lt_una)
  have hOldAcked := reopen_all_acks_sent hDue hact seg hcan
  -- Execute `Tcp.take_with_ce` → `Tcp.take_general` → `reopen_from_time_wait`
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [htw]; trivial)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy (dgCeBit dg) now
    hdec hfind hslot hfin_eq hp3
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  have hends_ok : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends :=
    ends_of_eq_row_ends hnet_m_sym hsp_eq.symm hdp_eq.symm
  have hrow_get : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrep_sound_i : row.reports.pending = true → s.reports_owed = true := fun hp => by
    cases hro : s.reports_owed
    · have := hQ.reports_owed_sound hro i row hslot; rw [hp] at this; cases this
    · rfl
  have hadv_sound_i : row.retrans.negative_advice_owed = true → s.advice_owed = true := by
    intro owed
    cases hadv : s.advice_owed
    · have clean := hQ.advice_owed_sound hadv i row hslot
      rw [owed] at clean
      cases clean
    · rfl
  obtain ⟨row2, reopened, c', rows_final, htp02, hreop_ok, stamped, htg, hcnt_f, hget_fi, hget_fne⟩ :=
    take_general_reopen_spec mem laws s rows' net bytes sy (dgCeBit dg) now1 hsame hdec hseg hign_seg
      hfind hrow_get htw (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le)
      hnot_tw1 hnot_ut1 hka_far hidle_eq retransmitUnarmed room hrep_sound_i hadv_sound_i hends_ok hcan
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final }
  have harr : (tcpTakes mem).arrive s now b = ok (.Done, s') := by
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s s' now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htg) unicast
  -- Connect addresses, ports, and `network inc.pair`
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hnet_ver : (netSwap (TcpSegmentRfc.netOf net)).version =
      match row.ends.network with | .V4 _ _ => .v4 | .V6 _ _ => .v6 := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m_sym <;>
      first | exact False.elim hnet_m_sym | rfl
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  -- Construct `x_reop`, `y_syn`, `m`, `aNew`, `xTag`, `es`, `cs'`
  let net' := netSwap (TcpSegmentRfc.netOf net)
  obtain ⟨x_reop, hxt, hxb, hxs, hxarr, hxact, hxoffer, hxchallenge, _, hrecv_old⟩ :=
    reopen_recvOk_old hR hact htw hrec_net hrep hseq_s hfl_s hstmp_d hdis_f hloc_f
      .reopen (Or.inl ⟨hcan, Or.inl rfl⟩)
  let aNew : Agreed :=
    { sendMss := (decoded.options.mss.map (·.val)).getD (defaultSendMss net'.version)
      rcvShift := if decoded.options.window_scale.isSome then tcpShiftFor config.receive_bytes.val else 0
      sndShift := (decoded.options.window_scale.map (fun s => min s.val 14)).getD 0
      tsOk := row.settings.offer_timestamps && !segSpec.tsValues.isEmpty
      pawsEnabled := true }
  let y_syn : Rx :=
    { t := now1.val, bytes := tcpOcts bytes.val,
      arrival := dgArrival dg net segSpec,
      d := { rcvNxt := 0, rcvWnd := 0, inWindow := true,
             tsVal := (segSpec.tsValues.map (·.1)).head?, invalidate := false,
             rstEcho := none, verdict := .accept, action := .process, queued := [],
             rttSampleTicks := none, ceHonored := false, timestampOffer := row.settings.offer_timestamps,
             reopen := true } }
  obtain ⟨hrecv_new, hag_new⟩ :=
    reopen_recvOk_agreedOk_new (config := config) (key := key) hrec_net hrep hfl_s hdis_f hloc_f hcan
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let nmId : Nat := slotRecordId i row
  let xTag : Tagged Msg := { pair := some inc.pair, opens := none, ev := .entry (.received x_reop m) }
  let es : List (CallsEv Msg) := [.host (.conn nmId xTag)]
  let l' : List (CallsEv Msg) := l ++ es
  have hhost_eq : toHostLog l' = toHostLog l ++ [HostEv.conn nmId xTag] := by
    dsimp only [l', es]; rw [toHostLog_append]; rfl
  -- Decompose `cs nmId = pre ++ [inc]`
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs nmId = pre ++ [inc] := by
    cases h0 : cs nmId with
    | nil => rw [h0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [h0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  let cOld' : Inc Msg := TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m))
  let cNew : Inc Msg :=
    { pair := inc.pair, start := .reopened, agreed := aNew,
      carried := reopenCarried inc.log y_syn m, own := [] }
  let cs' : Nat → List (Inc Msg) := csReopen cs nmId pre inc (.entry (.received x_reop m)) cNew
  have hcs'_nm : cs' nmId = pre ++ [cOld', cNew] := by simp [cs', csReopen, cOld', cNew]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by simp [cs', csReopen, hn]
  -- Extract `EndpointTraceUntimed` on `inc`, prove `endpoint_snoc_reopen_old` on `cOld'`
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  obtain ⟨net0, hnet0_p, hev_inc, het_inc⟩ := (hR.1 nmId hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0 = net' := by rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ x_reop.t := fun e he ta hta =>
    by rw [hxt]; exact Nat.le_trans (hClk.host_time_le e he ta hta) hclk_le
  have htr_le : ∀ e ∈ entries inc.log, e.time ≤ x_reop.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_le hrmi.in_names inc hinc_mem
  have hends_inc := hostReads_entries_ends_match_pair hR hrmi.in_names inc hinc_mem
  have hports_old : ∀ y ∈ (proj (entries inc.log)).filterMap (fun e => match e with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none),
      y = (x_reop.seg.header.dstPort, x_reop.seg.header.srcPort) := by
    intro y hy
    obtain ⟨ev, hev, hmap⟩ := List.mem_filterMap.mp hy
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    rw [hxs, hloc_port, hrem_port]
    cases en with
    | sent sx sm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := (hends_inc _ hen).1 sx sm rfl
      exact Prod.ext this.1 this.2.1
    | received rx rm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := (hends_inc _ hen).2 rx rm rfl
      exact Prod.ext this.1 this.2.1
    | wire w =>
      simp [Entry.event?] at hpr; subst hpr
      cases w with
      | sent sx => exfalso; exact het_inc.1 (.wire (.sent sx)) hen
      | received rx => exfalso; exact het_inc.1 (.wire (.received rx)) hen
      | _ => simp at hmap
    | user _ call =>
      cases call <;> simp [Entry.event?] at hpr
      all_goals
        subst ev
        simp at hmap
    | _ => simp [Entry.event?] at hpr
  have hnla : lastAck inc.agreed inc.proto = false := by
    have := hrmi.state_sync h4t; rw [htw] at this; exact this.2.2.1
  have htw_lt : x_reop.t < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    rw [hxt]
    obtain ⟨htw_ex, hfar_ex⟩ := hNb.time_wait_exact i row inc hact htw
    have hntw := hnot_tw1
    unfold isTimeWaitDue at hntw
    rw [htw] at hntw
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hntw
    have hnow_le : now1.val ≤ seq.FAR.val := by
      have hfar_v : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      have hb := now1.hBounds; change now1.val < 2 ^ 64 at hb; omega
    by_cases hlt : twAnchor inc.agreed inc.proto + 2 * mslMs < seq.FAR.val
    · have h1 : row.timers.time_wait.val = twAnchor inc.agreed inc.proto + 2 * mslMs := by
        rw [htw_ex, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rcases hntw.1 with hge | hgt
      · rw [h1] at hge; exact absurd hlt hge
      · rw [h1] at hgt; exact Nat.lt_of_not_ge hgt
    · by_cases heq : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val
      · have htf : row.tw_at_far = true := by rw [hfar_ex, heq]; simp
        rcases hntw.2 with hne | hff
        · have hne_v : now1.val ≠ seq.FAR.val := fun e => hne (UScalar.eq_of_val_eq e)
          exact heq ▸ Nat.lt_of_le_of_ne hnow_le hne_v
        · rw [htf] at hff; cases hff
      · exact Nat.lt_of_le_of_lt hnow_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
  have hm_loc : m.localAddress = net'.localAddress := by
    show toAddr dst = net'.localAddress
    rw [← hloc_a]
    have hnp : network inc.pair = some net' := hnet_pair
    cases h1 : inc.pair.localSocket.address <;> cases h2 : inc.pair.remoteSocket.address <;>
      simp [network, h1, h2] at hnp
    · rw [← hnp]; rfl
    · rw [← hnp]; rfl
  obtain ⟨het_old', hno_old', howed_old', hpab_old', hend_old', hret_old', hact_old'⟩ :=
    endpoint_snoc_reopen_old (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened x_reop m het_inc hrmi.no_pending_obl
      hports_old htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort hnla htw_lt
      hxact hrecv_old hsnd_le hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl)
      (fun _ => hxoffer.trans (offerRead cs inc hact)) hxchallenge
  -- The fresh SYN starts the protocol trace after the carried settings.
  obtain ⟨hsyn_s, -, -, hfin_s, hisSyn_s, hisInit_s⟩ := canReopenTw_flags_facts hcan hfl_s
  have hCfgV : tcpEndpointConfig.Valid := het_inc.2.2.1
  have hMms1 : fixedHeaderLen ≤ (tcpLocalConfigOf config.receive_bytes key).mmsR := het_inc.2.2.2.2.1.2.1
  have hMms2 : (tcpLocalConfigOf config.receive_bytes key).mmsR ≤ maxSegmentLen net' := het_inc.2.2.2.2.1.2.2.1
  have hCap : ∀ cap, (tcpLocalConfigOf config.receive_bytes key).maxSndWndCap = some cap → cap ≤ 65535 * 2 ^ maxShift :=
    fun _ h => by simp [tcpLocalConfigOf] at h
  have hPl1 : fixedHeaderLen ≤ ((tcpLocalConfigOf config.receive_bytes key).pathVersion net'.version).initialPathLimit :=
    het_inc.2.2.2.2.1.2.2.2.2.1
  have hPl2 : ((tcpLocalConfigOf config.receive_bytes key).pathVersion net'.version).initialPathLimit ≤ maxSegmentLen net' :=
    het_inc.2.2.2.2.1.2.2.2.2.2.1
  have hy_time_old : ∀ e ∈ entries inc.log, e.time ≤ y_syn.t := by
    intro e member
    change e.time ≤ now1.val
    rw [← hxt]
    exact htr_le e member
  obtain ⟨het_new, hno_new, howed_new, hend_new, hnrst_new, hpab_new, hph_new, hest_new, hos_new, hps_new, hrcv_new⟩ :=
    endpoint_reopen_new (M := Msg) (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig
      aNew inc.log y_syn m het_inc.2.1 hy_time_old hCfgV rfl hMms1 hMms2 hCap hPl1 hPl2
        hag_new hrecv_new rfl rfl rfl hisSyn_s hfin_s rfl rfl hm_loc rfl rfl
  -- Prove `cOld'.Ok`, `cNew.Ok`, `TagOk`, `EvOk`, `hc_tcb`, and `HostReads`
  have hcOld'_ent : entries cOld'.log = entries inc.log ++ [.received x_reop m] :=
    entries_extendLast_entry inc (.received x_reop m)
  have hcOld'_proto : cOld'.proto = inc.proto ++ [.received x_reop] := by
    show proj (entries cOld'.log) = _
    rw [hcOld'_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hcNew_ent : entries cNew.log = entries (reopenCarried inc.log y_syn m) := by
    simp [cNew, Conn.log]
  have hcNew_proto : cNew.proto = [.received y_syn] := by
    show proj (entries cNew.log) = _; rw [hcNew_ent, reopenCarried_proj]
  have hok_old' : cOld'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, by rw [hcOld'_ent]; exact het_old'⟩
    intro ev hev
    simp only [cOld', TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h0 | rfl
    · exact hev_inc ev h0
    · trivial
  have hok_new : cNew.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net', hnet_pair, (fun _ h => by cases h), by rw [hcNew_ent]; exact het_new⟩
  have htag_ok : TagOk inc.pair xTag :=
    tagOk_some_nonopen inc.pair (.received x_reop m)
      (fun lp rp la h => by
        simp [Ev.ends] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a.symm⟩) rfl
  -- Prove `recordAt cs (toHostLog l) nmId = ⟨[inc.pair], []⟩`
  have hrec_nm := hR.1 nmId hrmi.in_names
  have hlen_sub : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
    have hflat := hrec_nm.2.2.2.2.2.1
    rw [hcs_eq] at hflat
    have := congrArg List.length hflat
    simp only [List.length_map] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hcur_nm : current (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length) =
      some (inc, inc.log) := TcpLayerTopRecoverable.current_last inc pre
  have hph_ne_start : (phase inc.agreed inc.proto == .start) = false := by
    have hph0 := hrmi.phase_eq; unfold rowPhase at hph0; rw [htw] at hph0; rw [hph0]; rfl
  have hrecAt_nm : recordAt cs (toHostLog l) nmId = ⟨[inc.pair], []⟩ := by
    unfold recordAt stateOf
    rw [hcs_eq, hlen_sub, hcur_nm]
    dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hrmi.not_ended, hph_ne_start]
    rfl
  have hc_tcb : inc.pair ∈ (stateOf (pre ++ [inc])
      (TcpLayerTopRecoverable.total pre + inc.own.length) (awaitsAt nmId (toHostLog l))).tcbs := by
    have h1 : stateOf (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length)
        (awaitsAt nmId (toHostLog l)) = recordAt cs (toHostLog l) nmId := by
      unfold recordAt; rw [hcs_eq, hlen_sub]
    rw [h1, hrecAt_nm]; simp
  have hevok : EvOk cs (toHostLog l) (HostEv.conn nmId xTag)
      (tcpLocalConfigOf config.receive_bytes key).dropListenSynFin := by
    unfold EvOk
    dsimp only [xTag]
    refine ⟨.tcb inc.pair, ?_, ?_, fun _ h => by cases h⟩
    · have hp_of : pairOf inc.pair x_reop = inc.pair := by
        unfold pairOf; rw [hxs, hloc_port, hrem_port]
      rw [hp_of]
      refine ⟨?_, rfl, ?_⟩
      · rw [hxarr]
        unfold Lookup.discardsIngress discardsBroadcast
        exact Bool.or_eq_false_iff.mpr ⟨unicast, hdis_f⟩
      unfold held
      refine List.mem_flatMap.mpr ⟨nmId, hrmi.in_names, ?_⟩
      rw [hrecAt_nm]; simp
    · unfold Holds; rw [hrecAt_nm]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' := by
    rw [hhost_eq]
    exact hostReads_snoc_reopen hR hrmi.in_names hcs_eq xTag rfl hhost_le htag_ok hevok
      hxact rfl (by rw [hxt]) (by rw [hxb]) (by rw [hxarr]) hc_tcb hok_old' hok_new
      (by rw [hxoffer, hxs])
  -- Slot/record helpers for `s'`
  have hnames' : names (toHostLog l') = names (toHostLog l) ++ [nmId] := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append]; rfl
  have hnm_in' : nmId ∈ names (toHostLog l') := by rw [hnames']; simp
  have hnames_sub : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l) := by
    intro n hn; rw [hnames', List.mem_append, List.mem_singleton] at hn
    rcases hn with h | rfl; exact h; exact hrmi.in_names
  have hslot_back : ∀ j r', SlotSome mem s' j r' →
      (j = i ∧ r' = c') ∨ (j ≠ i ∧ SlotSome mem s j r') := by
    intro j r' ⟨n, hn, hjlt, hrj⟩
    rw [hcnt_f] at hn
    by_cases hji : j = i
    · subst hji; rw [hget_fi] at hrj; exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective hrj)).symm⟩
    · rw [hget_fne j hji] at hrj; exact Or.inr ⟨hji, n, hn, hjlt, hrj⟩
  have hslot_i' : SlotSome mem s' i c' := by
    obtain ⟨n, hn, hilt, -⟩ := hslot
    exact ⟨n, by rw [hcnt_f]; exact hn, hilt, hget_fi⟩
  have hslot_other_fwd : ∀ j r, j ≠ i → SlotSome mem s j r → SlotSome mem s' j r := by
    intro j r hji ⟨n, hn, hjlt, hrj⟩
    exact ⟨n, by rw [hcnt_f]; exact hn, hjlt, by rw [hget_fne j hji]; exact hrj⟩
  have hrf_reopened := reopen_facts_of_ok
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) hreop_ok
  have hrf := hrf_reopened.stamp stamped
  have resetNone : c'.reset = conn.Reset.None := by
    rw [hrf.reset, htp02.reset]
    exact hRows.live_no_reset i row hslot hact.2.1
  have hid_c' : slotRecordId i c' = nmId := by
    dsimp only [nmId]; unfold slotRecordId; rw [hrf.generation, htp02.generation]
  have hne_nm_other : ∀ j (r : conn.Conn Bf Rn), j ≠ i → slotRecordId j r ≠ nmId := by
    intro j r hji heq
    unfold slotRecordId nmId at heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hlast_c' : (cs' (slotRecordId i c')).getLast? = some cNew := by
    rw [hid_c', hcs'_nm]; simp
  have hrmi_new : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c' cNew :=
    rmi_reopen_new hRows hact htw htp02 hrf hnm_in' hnet_ver rfl rfl rfl rfl rfl rfl hisInit_s
      rfl rfl hstmp_d hfl_s hrep hseq_s hwin_s
      hno_new howed_new hend_new hnrst_new hpab_new hph_new hest_new hos_new hps_new hrcv_new
  have hslotWf_new : SlotWf laws config cs' l' i c' :=
    slotWf_reopen_new hRows hact htw htp02 hrf hlast_c' hrmi_new
  have hact_new : ActiveRowInc mem laws s' cs' l' i c' cNew :=
    ⟨hslot_i', (by rw [hrf.state]; intro h; cases h), hlast_c', hrmi_new⟩
  have hact_back : ∀ j r' c, ActiveRowInc mem laws s' cs' l' j r' c →
      (j = i ∧ r' = c' ∧ c = cNew ∧ slotRecordId j r' = nmId) ∨
      (j ≠ i ∧ slotRecordId j r' ≠ nmId ∧ ActiveRowInc mem laws s cs l j r' c) := by
    intro j r' c ⟨hsl', hne_cl', hlast', hrmi'⟩
    rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · rw [hlast_c'] at hlast'; obtain rfl := Option.some.inj hlast'
      exact Or.inl ⟨rfl, rfl, rfl, hid_c'⟩
    · have hne_n := hne_nm_other j r' hji
      rw [hcs'_ne _ hne_n] at hlast'
      have hwfj := hRows.slot_wf j r' hsl0
      by_cases hlis : r'.state = .Listen
      · obtain ⟨-, c0, hlast0, hrmi0, -⟩ := hwfj.listener hlis
        rw [hlast'] at hlast0; obtain rfl := Option.some.inj hlast0
        exact Or.inr ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi0⟩
      · have hftj : HasFourTuple r'.state := by
          cases h0 : r'.state <;> first | exact absurd h0 hne_cl' | exact absurd h0 hlis | trivial
        obtain ⟨_, hlast0, hrmi0, -⟩ := (hwfj.connected hftj).matched
        rw [hlast'] at hlast0; obtain rfl := Option.some.inj hlast0
        exact Or.inr ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi0⟩
  -- Prove `ClockInv` on `s'`, `l'`
  have hlat_l' : (tcpHostForm config.receive_bytes key).latest l' = now1.val := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes key).latest es = now1.val := by
      simp [es, Machines.Rfc.latest, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
        xTag, Ev.time, Entry.time, hxt]
    rw [hlat_es, ← hClk.clock_eq]; omega
  have hClk' : ClockInv mem laws config.receive_bytes key s' l' := by
    refine hClk.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => show now1.val < seq.FAR.val; rw [hnow1_clk]; exact hClk.call_lt_far now
      case non_decreasing =>
        simpa [l', es] using nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId xTag)) (t := now1.val)
          (by simpa using hClk.non_decreasing) (by simp [CallsEv.time, HostEv.time, xTag, Ev.time, Entry.time, hxt])
          (fun a ha ta hta => Nat.le_trans (time_le_latest config.receive_bytes key l a ha ta hta)
            (by rw [← hClk.clock_eq]; exact hclk_le))
          (fun _ hb => by cases hb)
      case clock_eq => exact hlat_l'.symm
      case host_time_le =>
        intro e he ta hta
        rw [hhost_eq, List.mem_append, List.mem_singleton] at he
        rcases he with h0 | rfl
        · exact Nat.le_trans (hClk.host_time_le e h0 ta hta) hclk_le
        · simp [HostEv.time, xTag, Ev.time, Entry.time, hxt] at hta
          show ta ≤ now1.val; omega
      case row_now_le =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrf.now_eq]
        · exact Nat.le_trans (hClk.row_now_le j r' hsl0) hclk_le
      case row_ecn_hold_clock =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · intro _ _ held
          simp [hrf.ecn, conn.EcnState.OFF_eq] at held
        · exact (hClk.row_ecn_hold_clock j r' previous).clock_mono hclk_le
      case row_fresh_isn =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact FreshIsnClock.of_reopened (by rw [hrf.reopen])
        · exact (hClk.row_fresh_isn j r' previous).clock_mono hclk_le
  -- Prove `HostQueueInv` on `s'`, `l'`
  have howed_l' : owedState l' = owedState l := by
    unfold owedState
    rw [show l' = l ++ es from rfl, owedFrom_append]
    obtain ⟨ost, host, -⟩ := hQ.owed_match
    unfold owedState at host
    rw [host]
    simp [es, owedFrom, HostCalls.owedStep, noDeferredReply, xTag]
  have hrep_l' : pendingReports l' = pendingReports l := by
    unfold pendingReports
    rw [show l' = l ++ es from rfl, pendingReportsFrom_append]
    obtain ⟨prs, hprs, -⟩ := hQ.pending_reports_match
    unfold pendingReports at hprs
    rw [hprs]
    simp [es, pendingReportsFrom, reportsStep, xTag]
  have hrep_pend_c' : c'.reports.pending = row.reports.pending := by
    simp only [hrf.reports]; exact congrArg conn.Reports.pending htp02.reports
  have hrep_list_c' : rowPendingReports c' = rowPendingReports row := by
    unfold rowPendingReports
    rw [hrf.reports, htp02.reports]
  have hQ' : HostQueueInv mem laws s' l' := by
    obtain ⟨ost, host, hlen, hk1, hnd, hab1, hab2⟩ := hQ.owed_match
    obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hQ.pending_reports_match
    refine
      { owed_match := ⟨ost, by rw [howed_l']; exact host, hlen, hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_
        deferred_row_logged := ?_, deferred_tw_live := ?_
        deferred_owed_imp := hQ.deferred_owed_imp
        deferred_mask_bits := hQ.deferred_mask_bits
        deferred_at_far := hQ.deferred_at_far
        reports_owed_sound := ?_
        advice_owed_sound := ?_
        pending_reports_match := ⟨prs, by rw [hrep_l']; exact hprs, hpnd, ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨j, r, ends0, seqNo, tos, hop, present, value, echo, hsl0, hid0, hre0, hm0⟩ := hab1 nm entry hmem
      by_cases hji : j = i
      · subst hji
        obtain ⟨_, _, _, hr0⟩ := hsl0
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        have hnr := hRows.live_no_reset j row hslot (by rw [htw]; intro h; cases h)
        rw [hnr] at hre0; cases hre0
      · exact ⟨j, r, ends0, seqNo, tos, hop, present, value, echo, hslot_other_fwd j r hji hsl0, hid0, hre0, hm0⟩
    · intro j r' ends0 seqNo tos hop present value echo hsl' hre'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [resetNone] at hre'; cases hre'
      · exact hab2 j r' ends0 seqNo tos hop present value echo hsl0 hre'
    · rintro ⟨j, r', hsl', hst', hdef'⟩
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrf.cold_def0 hdef'
      · exact hQ.deferred_rows_sync ⟨j, r', hsl0, hst', hdef'⟩
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrf.cold_def0 hdef'
      · exact List.mem_append_left _ (hQ.deferred_row_logged j r' hsl0 hst' hdef')
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrf.cold_def0 hdef'
      · deferred_tw (hQ.deferred_tw_live j r' hsl0 hst' hdef')
    · intro hro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hrep_pend_c']; exact hQ.reports_owed_sound hro j row hslot
      · exact hQ.reports_owed_sound hro j r' hsl0
    · intro quiet j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact hrf.neg_adv
      · exact hQ.advice_owed_sound quiet j r' hsl0
    · intro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hrep_pend_c', hrep_list_c']; exact hp1 j row hslot
      · exact hp1 j r' hsl0
    · intro nm rr
      rw [hp2]
      constructor
      · rintro ⟨j, r, hsl0, hid0, hin⟩
        by_cases hji : j = i
        · subst hji
          obtain ⟨_, _, _, hr0⟩ := hsl0
          rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
          exact ⟨j, c', hslot_i', hid_c'.trans hid0, by rw [hrep_list_c']; exact hin⟩
        · exact ⟨j, r, hslot_other_fwd j r hji hsl0, hid0, hin⟩
      · rintro ⟨j, r', hsl', hid', hin⟩
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrep_list_c'] at hin
          exact ⟨j, row, hslot, hid_c'.symm.trans hid', hin⟩
        · exact ⟨j, r', hsl0, hid', hin⟩
  -- Prove `RowsInv` on `s'`, `cs'`, `l'`
  have hreop_no_data' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      ∀ y0 m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y0 m0))) →
        y0.d.queued = [] ∧ y0.seg.header.flags.fin = false := by
    intro nm hnm inc0 hinc0 y0 m0 hcar
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_cons, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl | rfl
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y0 m0 hcar
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc hinc_mem y0 m0 hcar
      · have last := hcar.2
        simp only [cNew, reopenCarried_getLast, Option.some.injEq, Ev.entry.injEq, Entry.received.injEq] at last
        obtain ⟨rfl, rfl⟩ := last
        exact ⟨rfl, hfin_s⟩
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.reopen_no_syn_data nm (hnames_sub nm hnm) inc0 hinc0 y0 m0 hcar
  have hall_ws' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      crossingSyns inc0.proto = false →
      (∀ s1 ∈ ourSyns inc0.proto, ∀ s2 ∈ ourSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc0.proto, ∀ s2 ∈ peerSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro nm hnm inc0 hinc0 hnc
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_cons, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl | rfl
      · exact hRows.all_syns_ws nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · have hos_old' : ourSyns cOld'.proto = ourSyns inc.proto := by
          rw [hcOld'_proto]; unfold ourSyns txs; simp [List.filterMap_append, Event.tx?]
        have hps_old' : peerSyns cOld'.proto = peerSyns inc.proto := by
          rw [hcOld'_proto]; unfold peerSyns
          have hrxs : rxs (inc.proto ++ [.received x_reop]) = rxs inc.proto ++ [x_reop] := by
            simp [rxs, List.filterMap_append, Event.rx?]
          have h1 : (rxs inc.proto ++ [x_reop]).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) =
              (rxs inc.proto).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) := by
            rw [List.find?_append]; cases (rxs inc.proto).find? _ <;> simp [hxact]
          have hwp_snoc : ∀ (p : List Event) (e : Event),
              withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
            intro p e
            have haux : ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
              intro acc xs; induction xs generalizing acc with
              | nil => simp [withPrefixAux]
              | cons u v ihv =>
                simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
                  List.singleton_append, List.nil_append]
            simpa [withPrefix] using haux [] p
          have hnsa : x_reop.seg.isSynAck = false := by
            unfold Segment.isSynAck; rw [hxs]; obtain ⟨-, hack, -, -, -, -⟩ := canReopenTw_flags_facts hcan hfl_s; simp [hack]
          simp only [hrxs, h1, hwp_snoc, List.findSome?_append]
          cases (withPrefix inc.proto).findSome? (fun pe =>
              match pe.2 with | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none | _ => none) <;>
            simp [hnsa]
        have hcr_old' : crossingSyns cOld'.proto = crossingSyns inc.proto := by
          rw [hcOld'_proto]; unfold crossingSyns
          have hrxs : rxs (inc.proto ++ [.received x_reop]) = rxs inc.proto ++ [x_reop] := by
            simp [rxs, List.filterMap_append, Event.rx?]
          have hos : ourSyns (inc.proto ++ [.received x_reop]) = ourSyns inc.proto := by
            unfold ourSyns txs; simp [List.filterMap_append, Event.tx?]
          have hne_rp : (RxAction.reopen == RxAction.process) = false := rfl
          rw [hos, hrxs, List.any_append]; simp [hxact, hne_rp]
        rw [hos_old', hps_old']
        rw [hcr_old'] at hnc
        exact hRows.all_syns_ws nmId hrmi.in_names inc hinc_mem hnc
      · rw [hcNew_proto, hos_new]
        refine ⟨(fun _ h => by cases h), ?_⟩
        have hps_sing : peerSyns [.received y_syn] = [segSpec] := by
          obtain ⟨-, hack_s, -, -, -, hisInit_s⟩ := canReopenTw_flags_facts hcan hfl_s
          unfold peerSyns
          simp [rxs, Event.rx?, withPrefix, withPrefixAux, y_syn, Rx.seg, dgArrival, hisInit_s, Segment.isSynAck, hack_s]
        rw [hps_sing]
        intro s1 hs1 s2 hs2
        simp only [List.mem_singleton] at hs1 hs2
        rw [hs1, hs2]
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.all_syns_ws nm (hnames_sub nm hnm) inc0 hinc0 hnc
  have hls' : ∀ nm ∈ names (toHostLog l'), Uniq.AllListenStartClean (cs' nm) := by
    intro nm named c member starts
    by_cases target : nm = nmId
    · subst target
      rw [hcs'_nm, List.mem_append, List.mem_cons, List.mem_singleton] at member
      rcases member with previous | rfl | rfl
      · exact hRows.listen_start_clean nmId hrmi.in_names c
          (by rw [hcs_eq]; exact List.mem_append_left _ previous) starts
      · have hp : cOld'.toConn.proto = inc.proto ++ [.received x_reop] := hcOld'_proto
        simp [nextStart, hp, hxact] at starts
      · have hp : cNew.toConn.proto = [.received y_syn] := hcNew_proto
        simp [nextStart, hp, y_syn] at starts
    · rw [hcs'_ne _ target] at member
      exact hRows.listen_start_clean nm (hnames_sub nm named) c member starts
  have hRows' : RowsInv mem laws config key s' cs' l' := by
    refine
      (hRows.keep (fun j g hg => by
          have hg0 := hnames_sub _ hg
          exact hg0)
      { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hcnt_f]; exact hn, hle⟩
        rows := fun j r' hsl' => by
          rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
          · refine (hRows.rows j row hslot).frame
              [.coldMask, .coldTx, .coldRx, .state, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen,
                .recvFin, .recvNext, .recvEdge, .recvLen, .tsOffset, .receiveShift, .scaling,
                .earlyLen, .activeTsOffer, .stamps] ?_ ?_
            · row_same
              case reset => rw [hrf.reset, htp02.reset]
              case closeReport => rw [hrf.reports, htp02.reports]
              case recvStorage => rw [hrf.recv_buffer, htp02.recv_buffer]
              case r2Syn => exact hrf.r2_syn_ms.trans (hRows.retrans_limits_wf j row hslot).symm
              case nextRttConfig => exact hrf.next_rtt_config.trans htp02.next_rtt_config
              case ends => exact hrf.ends_eq
              case offerTimestamps => rw [hrf.settings, htp02.settings]
            · row_rest
              case coldMaskSound => exact hrf.cold_sound
              case liveNoReset => exact fun _ => resetNone
              case liveNoCloseReport =>
                exact fun _ => by
                  rw [hrf.reports]; show row2.reports.close = conn.CloseReport.None
                  rw [htp02.reports]
                  exact hRows.live_no_close_report j row hslot (by rw [htw]; intro h; cases h)
              case estFinNone =>
                exact fun established => by rw [hrf.state] at established; cases established
              case estRecvFin =>
                exact fun established => by rw [hrf.state] at established; cases established
              case synUnaIssSync =>
                exact fun _ => ⟨fun _ => hrf.send_una.trans hrf.send_iss.symm,
                  fun _ => Or.inr (Or.inl hrf.state)⟩
              case tsOffsetSync =>
                have sameKey : s.key = key := hClk.key_eq
                rw [← sameKey]
                exact stamped.reopened hrf_reopened.state hrf_reopened.offer_of_stamps
              case receiveShiftSync =>
                exact fun _ => by
                  rw [hrf.state, hrf.agreed_scaling, hrf.agreed_recv_shift, htp02.recv_buffer,
                    hRows.rx_shift_eq j row hslot]
                  cases decoded.options.window_scale <;> rfl
              case preSyncClean =>
                rw [hrf.state]; exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
              case sendMaxLeBuf =>
                exact fun _ => by
                  rw [hrf.send_max, hrf.send_fin, hrf.send_buffer]; unfold textStart
                  rw [hrf.send_una, hrf.send_iss]; omega
          · exact hRows.rows j r' hsl0
        reopen_no_syn_data := hreop_no_data'
        all_syns_ws := hall_ws'
        listen_start_clean := hls'
        slot_wf := fun j r' hsl' => by
          rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
          · exact hslotWf_new
          · exact slotWf_other_slot (xs := [xTag]) hji
              (fun g _ => hne_nm_other j r' hji) hcs'_ne hhost_eq (hne_nm_other j r' hji)
              (hRows.slot_wf j r' hsl0)
        closed_inc_ended := ?_
        unique_tcb := fun j1 j2 r1 r2 hne hsl1 hsl2 hft1 hft2 => by
          rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨hj1, hsl10⟩ <;>
            rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨hj2, hsl20⟩
          · exact absurd rfl hne
          · rw [hrf.ends_eq]; exact hRows.unique_tcb j1 j2 row r2 hne hslot hsl20 h4t hft2
          · rw [hrf.ends_eq]; exact hRows.unique_tcb j1 j2 r1 row hne hsl10 hslot hft1 h4t
          · exact hRows.unique_tcb j1 j2 r1 r2 hne hsl10 hsl20 hft1 hft2
        reopen_saved_sync := ?_ })
    · -- `closed_inc_ended`
      intro nm hnm c0 hc0 hna'
      have hack_of_end : ended c0.proto = true →
          (tcpHostForm config.receive_bytes key).Recoverable l'
              ((tcpHostForm config.receive_bytes key).latest l') →
            AckDeadlinesOkCalls l' nm c0.agreed c0.proto ∧
            FinishedAckOkCalls l' nm c0.agreed c0.proto := fun hend hrec' =>
        closed_inc_ack_of_recoverable hR' (hreop_no_data' nm hnm)
          (hls' nm hnm) (hall_ws' nm hnm c0 hc0)
          (fun e he ta hta => by rw [hlat_l']; exact hClk'.host_time_le e he ta hta)
          hrec' hnm hc0 hend
      by_cases hnn : nm = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_cons, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl | rfl
        · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
          have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
            rintro ⟨j, r, hsl, hst, hid, hrmi0⟩
            have hrec0 := hR.1 nmId hrmi.in_names
            have hlink := hrec0.2.1; rw [hcs_eq] at hlink
            have hend0 := ended_pre_of_linked none pre inc hlink c0 hpre
            rw [hrmi0.not_ended] at hend0; cases hend0
          have hold := hRows.closed_inc_ended nmId hrmi.in_names c0 hc0_old hna0
          exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
        · have hcOld'_proj : proj (entries inc.log ++ [Entry.received x_reop m]) = cOld'.proto := by
            rw [← hcOld'_ent]; rfl
          have hend_p : ended cOld'.proto = true := by rw [← hcOld'_proj]; exact hend_old'
          refine ⟨hend_p, ⟨net', hnet_pair, ?_, ?_, ?_, fun _ => hend_p, ?_, fun _ => Or.inr hend_p,
            fun _ => hend_p, ?_, ?_⟩, hack_of_end hend_p⟩
          · rw [hcOld'_ent]; exact het_old'
          · rw [← hcOld'_proj]; exact howed_old'
          · rw [← hcOld'_proj]; exact hpab_old'
          · rw [hcOld'_ent]; exact hno_old'
          · rw [hcOld'_ent]; exact hret_old'
          · rw [hcOld'_ent]; exact hact_old'
        · exfalso; exact hna' ⟨i, c', hslot_i', (by rw [hrf.state]; intro h; cases h), hid_c',
            (by rw [hid_c'] at hrmi_new; exact hrmi_new)⟩
      · have hc0_old : c0 ∈ cs nm := by rw [hcs'_ne nm hnn] at hc0; exact hc0
        have hna0 : ¬ ActiveRowOwns mem laws s l nm c0 := by
          rintro ⟨j, r, hsl0, hst0, hid0, hrmi0⟩
          have hji : j ≠ i := by
            intro h; subst h
            obtain ⟨_, _, _, hr0⟩ := hsl0
            rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
            exact hnn hid0.symm
          exact hna' ⟨j, r, hslot_other_fwd j r hji hsl0, hst0, hid0,
            rmi_other_slot (xs := [xTag]) hnn hhost_eq hrmi0⟩
        have hold := hRows.closed_inc_ended nm (hnames_sub nm hnm) c0 hc0_old hna0
        exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
    · -- `reopen_saved_sync`
      intro j r' c0 hact' hftw'
      rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, hid_eq⟩ | ⟨hji, hne_n, hact0⟩
      · obtain ⟨hiss_lo, _, _, _, hmax_lim, _, hsend_wnd, hmax_wnd, _, _,
          hirs_lo, _, hnxt_edge, hedge, hscaled, hedge_lim, _, _, _, _, _, _, _, _, _, _, _,
          hcapacity, _⟩ := connected h4t
        have oldNotSynSent : row.state ≠ .SynSent := by rw [htw]; intro impossible; cases impossible
        have oldSnd := hrmi.snd_sync h4t (by rwa [← huna_max])
        have oldReceiveEmpty : row.recv_buffer.len = 0#usize :=
          canReopenTw_recv_empty row seg hcan
        have oldRecv := hrmi.recv_buf_bytes h4t oldNotSynSent
        have oldTextStart : textStart row = row.send.max.val := by
          unfold textStart
          rw [huna_max, Nat.max_eq_left]
          omega
        have oldSendStream : (sendStream (entries inc.log)).length =
            row.send.max.val - (row.send.iss.val + 1) - 1 := by
          obtain ⟨last, lastFin, _, beforeUna⟩ := hfin_sent
          simpa [lastFin, beforeUna, hbuf0, oldTextStart] using (hrmi.send_buf_bytes h4t).1
        have oldWritten : written (entries inc.log) = sentNew inc.agreed (entries inc.log) := by
          simpa [oldTextStart, hbuf0] using hrmi.written_eq h4t
        have oldFlags := hrmi.state_sync h4t
        rw [htw] at oldFlags
        have oldFinCalled : (entries inc.log).any TcpProtoSpec.Entry.closeCall = true :=
          (hrmi.fin_called_iff h4t).mp (hrmi.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inr htw)))))
        have oldFinSaved : ∃ at', row2.send.fin = conn.Fin.Sent at' ∧
            ourFinSeq inc.proto = some (UInt32.ofNat at'.val) ∧ at'.val < row2.send.max.val := by
          rw [htp02.send, ← huna_max]
          exact hfin_sent
        have hdl_proto : cOld'.proto.dropLast = inc.proto := by rw [hcOld'_proto]; simp
        have hdl_ent : entries cOld'.log.dropLast = entries inc.log := by
          have h1 : cOld'.log.dropLast = inc.log := by
            show (inc.carried ++ (inc.own ++ [TcpProtoSpec.Ev.entry (Entry.received x_reop m)])).dropLast =
              inc.carried ++ inc.own
            rw [← List.append_assoc]; simp
          rw [h1]
        rw [hrf.state, hrf.reopen]
        dsimp only
        obtain ⟨nagleNow, ccNow, r2Now, userTimeout, keepAlive, keepInterval, reportsNow, diffserv, ttl, _⟩ :=
          hrmi_new.settings_sync
        obtain ⟨_, _, _, _, _, _, _, _, _, oldActiveRole⟩ := hrmi.settings_sync
        have oldAgreed := hrmi.agreed_sync h4t oldNotSynSent
        have oldEcn := hrmi.ecn_sync h4t
        have oldClock : row.now.val ≤ now1.val :=
          Nat.le_trans (hClk.row_now_le j row hslot) hclk_le
        have oldPhase : phase inc.agreed inc.proto = .synchronized := by
          simpa [rowPhase, htw] using hrmi.phase_eq
        have oldSlot := hRows.slot_wf j row hslot
        obtain ⟨rs, hrs, next, fin, _, peerFin, covered, remaining, _⟩ :=
          hrmi.rcv_sync h4t oldNotSynSent
        rw [hrecv_fin] at fin peerFin
        have oldTrace : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net' 0
            inc.agreed inc.proto := het_inc.2.2.2.2.1
        have oldEvents := oldTrace.2.2.2.2.2.2.2.2.2.2
        have peerSynFound : (peerSyn inc.proto).isSome = true := by
          have found := receiveState_isSome_iff_peerSyn_of_valid oldEvents
          rw [hrs] at found
          exact found.symm
        have oldEstablished : established inc.agreed inc.proto = true := by
          simp [established, peerSynFound, oldSnd.2.2.2.1, hiss_lt_una]
        obtain ⟨congestionNow, mssLow, mssHigh, dupThreshold, dupCount, fast, inLoss,
          episode, recoveryPoint, _, _, previousLoss, _⟩ := hrmi.cong_sync h4t oldEstablished
        have congestionWf := (connected h4t).congestion_wf
        have sendKept : row2.incarnation.send = row.incarnation.send := htp02.send
        have recvKept : row2.incarnation.recv = row.incarnation.recv := htp02.recv
        have tsRecentKept : row2.incarnation.ts_recent = row.incarnation.ts_recent := htp02.ts_recent
        have recvColdKept : row2.incarnation.recv_cold = row.incarnation.recv_cold := htp02.recv_cold
        have sendColdKept : row2.incarnation.send_cold = row.incarnation.send_cold := htp02.send_cold
        have agreedKept : row2.incarnation.agreed = row.incarnation.agreed := htp02.agreed
        have ccKept : row2.incarnation.cc = row.incarnation.cc := htp02.cc
        have rttKept : row2.incarnation.rtt = row.incarnation.rtt := htp02.rtt
        have congestionKept : row2.incarnation.congestion = row.incarnation.congestion := htp02.congestion
        have lastAckSentKept : row2.incarnation.last_ack_sent = row.incarnation.last_ack_sent := htp02.last_ack_sent
        have hasRxAckWindowKept : row2.incarnation.has_rx_ack_window = row.incarnation.has_rx_ack_window := htp02.has_rx_ack_window
        have lastRxAckWindowKept : row2.incarnation.last_rx_ack_window = row.incarnation.last_rx_ack_window := htp02.last_rx_ack_window
        have openedKept : row2.incarnation.opened = row.incarnation.opened := htp02.opened
        have twAtFarKept : row2.incarnation.tw_at_far = row.incarnation.tw_at_far := htp02.tw_at_far
        have waitKept : row2.incarnation.timers.time_wait = row.incarnation.timers.time_wait := htp02.time_wait
        have eceKept : row2.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed := htp02.ecn_ece
        have cwrKept : row2.incarnation.ecn.cwr_owed = row.incarnation.ecn.cwr_owed := htp02.ecn_cwr
        have reducedKept : row2.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until := htp02.ecn_red
        have unaMax : row.incarnation.send.una = row.incarnation.send.max := huna_max
        have sendNext : row.incarnation.send.next = row.incarnation.send.una := hnxt_una
        have newSettings : r'.settings = row.settings := hrf.settings.trans htp02.settings
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          unaTime, outstandingTime, -, checksum, -, -, -, probeTime, -⟩ := connected h4t
        have retransKept : row2.incarnation.retrans = row.incarnation.retrans := htp02.retrans
        have rttConfigKept : row2.incarnation.rtt_config = row.incarnation.rtt_config := htp02.rtt_config
        have endsKept : row2.incarnation.ends = row.incarnation.ends := htp02.ends
        have sumKept : row2.incarnation.tx_base_sum = row.incarnation.tx_base_sum := htp02.tx_base_sum
        have mtuKept : row2.incarnation.tx_max_len = row.incarnation.tx_max_len := htp02.tx_max_len
        have savedWf : TcpLayerTopTimersTickSlot.SavedRestoreWf row2.incarnation r'.now.val := by
          refine ⟨rttConfigKept.trans (hNb.rtt_min_floor j row hslot).2,
            ?_, ?_, ?_, ?_, ?_, htp02.probe_clear (hrmi.tw_probe_clear htw), ?_⟩
          · rw [retransKept]
            exact hRows.retrans_limits_wf j row hslot
          · rw [endsKept, sumKept, mtuKept]
            exact checksum
          · rw [retransKept, hrf.now_eq]
            exact unaTime.trans oldClock
          · rw [htp02.outstanding_since, hrf.now_eq]
            exact outstandingTime.trans oldClock
          · rw [retransKept, hrf.now_eq]
            exact probeTime.imp id (·.trans oldClock)
          · rw [congestionKept, agreedKept]
            exact hrmi.repair_sack_sync h4t
        have hOldAgreed : cOld'.agreed = inc.agreed := rfl
        refine ⟨rfl, rfl, row2.incarnation, pre, cOld', rfl, by rw [hid_eq, hcs'_nm], ⟨rfl,
          by rw [hdl_proto]; exact oldFlags.1,
          by rw [hdl_proto]; exact hrmi.not_ended,
          by rw [hdl_proto]; exact hrmi.not_awaiting_rst,
          by rw [hdl_proto]; exact hrmi.not_pending_abort,
          by rw [hdl_ent]; exact hrmi.no_abort_call,
          by rw [hdl_proto]; exact hOldOwed,
          by rw [hdl_ent]; exact hrmi.no_pending_obl,
          by rw [hdl_ent]; exact (hrmi.live_sync h4t).1,
          ⟨net', hnet_pair, by rw [hdl_ent]; exact het_inc⟩,
          by rw [hdl_proto]; exact oldFlags.2.1,
          by rw [hdl_proto]; exact oldFlags.2.2.1,
          by rw [hdl_proto]; exact oldFlags.2.2.2,
          by rw [hdl_ent]; exact oldFinCalled,
          by rw [hdl_proto]; exact oldFinSaved,
          rfl, by rw [sendKept]; exact hiss_lo,
          by rwa [sendKept, ← unaMax],
          by
            rw [sendKept]
            have scope := (Bool.and_eq_true_iff.mp hcan).1
            simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
              decide_eq_true_eq] at scope
            have hguard := scope.1.2
            have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
            have hcycv : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
            omega,
          by rwa [sendKept],
          by rwa [sendKept],
          by rw [hdl_proto, sendKept]; exact oldSnd.1,
          by rw [hdl_proto, sendKept, ← unaMax]; exact oldSnd.2.1,
          by rw [hdl_proto, sendKept]; exact oldSnd.2.2.1,
          by rw [hdl_proto, sendKept]; exact oldSnd.2.2.2.2.1,
          by rwa [recvKept],
          by
            rw [recvKept]
            have next : row.incarnation.recv.next.val - 1 =
                row.incarnation.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
              simpa [hrecv_fin] using oldRecv.2.1
            omega,
          by rwa [recvKept],
          by rwa [recvKept],
          by rwa [recvKept, agreedKept],
          by
            rw [recvKept, hrf.recv_buffer, htp02.recv_buffer]
            exact Nat.le_trans hcapacity (Nat.sub_le ..),
          by rwa [recvKept],
          by simpa [hdl_proto, recvKept, hrecv_fin, hOldAgreed] using oldRecv.2.1,
          by simpa [hdl_proto, hdl_ent, oldReceiveEmpty, hOldAgreed] using oldRecv.1.symm,
          by simpa [hdl_ent, sendKept] using oldSendStream,
          by simpa [hdl_ent, hOldAgreed] using oldWritten,
          ?_,
          by rw [hdl_proto, hasRxAckWindowKept, lastRxAckWindowKept]; exact hrmi.rx_ack_window_sync h4t,
          by rw [hdl_proto, waitKept]; exact (hNb.time_wait_exact j row inc hact htw).1,
          by rw [hdl_proto, twAtFarKept]; exact (hNb.time_wait_exact j row inc hact htw).2,
          ?_,
          by rw [hrf.ends_eq, agreedKept]; exact oldAgreed.1,
          by rw [agreedKept]; exact oldAgreed.2.1,
          by rw [agreedKept]; exact oldAgreed.2.2.1,
          by rw [agreedKept]; exact oldAgreed.2.2.2.1,
          oldAgreed.2.2.2.2.1,
          by rw [hdl_proto, agreedKept]; exact hrmi.agreed_scaling_sync h4t oldNotSynSent,
          by rw [hdl_proto]; exact oldAgreed.2.2.2.2.2,
          by rw [hdl_ent, congestionKept]; exact congestionNow,
          by rw [congestionKept]; exact congestionWf,
          by rw [agreedKept, congestionKept]; exact mssLow,
          by rw [hrf.ends_eq, agreedKept, congestionKept]; exact mssHigh,
          by rw [hdl_ent, congestionKept]; exact dupThreshold,
          by rw [hdl_ent, congestionKept]; exact dupCount,
          by rw [hdl_ent, congestionKept]; exact fast,
          by rw [hdl_ent]; exact inLoss,
          by
            rw [hdl_ent, sendKept, congestionKept, sendColdKept]
            simpa [unaMax, hOldAgreed] using episode,
          by
            rw [hdl_ent, sendKept, congestionKept, hOldAgreed]
            simpa [unaMax] using recoveryPoint,
          by
            rw [hdl_ent, sendKept, sendColdKept, hOldAgreed, ← unaMax]
            cases read : (lossEpisode inc.agreed (entries inc.log)).2 with
            | none => exact Or.inl ⟨by simpa [rowPreviousLoss, read] using previousLoss, rfl⟩
            | some window => exact Or.inr ⟨window, rfl, by simpa [rowPreviousLoss, read] using previousLoss⟩,
          by rw [hdl_proto, agreedKept]; exact oldEcn.1,
          by rw [hdl_proto, agreedKept]; exact oldEcn.2.1,
          by rw [hdl_proto, agreedKept]; exact oldEcn.2.2.1,
          by rw [hdl_proto, eceKept]; exact oldEcn.2.2.2.1,
          by rw [hdl_proto, cwrKept]; exact oldEcn.2.2.2.2.1,
          by rw [hdl_proto, cwrKept]; exact oldEcn.2.2.2.2.2.1,
          by
            rw [hdl_ent, sendKept, reducedKept]
            exact ⟨fun reduced => ⟨oldEcn.2.2.2.2.2.2.1 (Or.inr reduced),
              (oldEcn.2.2.2.2.2.2.2.2.1 (Or.inr reduced)).imp fun _ h => ⟨h.1, h.2.2 reduced⟩⟩,
              oldEcn.2.2.2.2.2.2.2.2.2.1,
              fun g => oldEcn.2.2.2.2.2.2.2.2.2.2 (Or.inl (by rw [agreedKept] at g; exact g))⟩,
          by rw [hdl_ent, hdl_proto, sendKept, sendColdKept]; exact hrmi.urgent_sync h4t,
          by rw [rttKept]; exact (by
            have bounded := (connected h4t).estimate_bounded
            exact bounded),
          by rw [rttKept]; exact (by
            have floor := (connected h4t).rto_min
            exact floor),
          by rw [rttKept]; exact (by
            have ceiling := (connected h4t).rto_max
            exact ceiling),
          by rw [hdl_ent, rttKept]; exact (hrmi.rto_sync h4t).1,
          by rw [hdl_ent, rttKept]; exact (hrmi.rto_sync h4t).2,
          nagleNow, ccNow, r2Now, userTimeout, keepAlive, keepInterval, reportsNow, diffserv, ttl,
          by rw [hdl_ent, openedKept]; exact oldActiveRole,
          fun on => by
            simp only [hrf.ends_eq, sendColdKept]
            exact hRows.ts_offset_sync j row hslot h4t (Or.inl (by
              show row.incarnation.agreed.stamps = .On
              rw [← agreedKept]; exact on)),
          by
            rw [agreedKept]
            have shift := hRows.receive_shift_sync j row hslot h4t
            rw [htw] at shift
            cases scaling : row.agreed.scaling <;> simpa only [scaling] using shift,
          by rw [hdl_proto]; exact oldPhase,
          by
            rw [hdl_proto, hOldAgreed, oldSnd.2.2.2.1]
            simp [hiss_lt_una],
          by rw [hdl_proto, hOldAgreed]; exact hOldAcked,
          by
            rw [hdl_proto, hrf.now_eq]
            intro t ht
            rw [hrmi.sent_le_now t (Nat.le_trans oldClock ht), hrmi.sent_le_now now1.val oldClock],
          by rw [agreedKept, endsKept]; exact hrmi.receive_mss_ok h4t,
          by rw [agreedKept]; exact (by
            have shift := (connected h4t).send_shift_le
            exact shift),
          by rw [agreedKept]; exact (by
            have shift := (connected h4t).receive_shift_le
            exact shift),
          by rw [newSettings]; exact oldSlot.keep_alive_ms_ok,
          by rw [newSettings]; exact oldSlot.user_timeout_ms_ok,
          by rw [hdl_proto]; exact hRows.all_syns_ws nmId hrmi.in_names inc hinc_mem,
          by rw [hdl_proto]; exact hrmi.path_room, htp02.state,
          by rw [sendKept, unaMax],
          by rw [sendKept, sendNext, unaMax],
          by rw [recvKept]; exact hrecv_fin,
          (htp02.ack_inactive.mpr (TcpLayerTier1.timeWaitSynScope_ack_inactive hcan)).1,
          by rw [hdl_proto, recvKept]; exact (hrmi.ack_allowance_sync h4t oldNotSynSent).1,
          by rw [hdl_proto, recvKept]; exact (hrmi.ack_allowance_sync h4t oldNotSynSent).2.1,
          by rw [hdl_proto]; exact htp02.probes_le.trans (hrmi.alive_sync h4t).1,
          ?_, htp02.ends.trans hrf.ends_eq.symm, savedWf,
          fun s0 hf => by
            rw [hdl_proto] at hf
            rw [hOldAgreed, oldAgreed.2.2.2.1]
            exact (hrmi.syn_ack_ts_stamps h4t s0 hf).2,
          by rw [hdl_ent]; exact hrmi.stream_closed,
          fun rb k => by
            rw [hdl_proto, hOldAgreed, recvColdKept]
            exact hrmi.invalid_ack_sync h4t rb k⟩,
          Or.inl ⟨hrf.isn, hrf.send_max.trans hrf.send_iss.symm⟩⟩
        · rw [hdl_proto, recvKept, hOldAgreed]
          exact ⟨rs, hrs, next, fin, receiveState_queued_empty_of_finDone oldEvents hrs fin,
            peerFin, covered, remaining⟩
        · rw [hdl_proto, agreedKept, tsRecentKept, recvColdKept, sendColdKept,
              lastAckSentKept, recvKept, hrf.now_eq, hOldAgreed]
          intro stamps
          obtain ⟨present, size, recorded, perTime, atTime, after, records⟩ :=
            hrmi.ts_sync h4t stamps
          refine ⟨present oldNotSynSent, size, Nat.le_trans recorded oldClock, perTime, atTime, after, ?_⟩
          intro tc read
          obtain ⟨recent, lastAck, atTime, idle, lower, window⟩ := records tc read
          exact ⟨recent, lastAck, atTime, fun expired =>
            Nat.lt_of_lt_of_le (idle expired) (Nat.sub_le_sub_right oldClock _), lower, window⟩
        · have karnKept : row2.incarnation.karn = row.incarnation.karn := htp02.karn
          rw [karnKept]
          by_contra active
          have rawActive : row.karn.active = true := Bool.eq_true_of_not_eq_false active
          have bounds := (hrmi.karn_sync h4t).1 rawActive
          change row.incarnation.send.una.val < row.incarnation.karn.seq.val ∧
            row.incarnation.karn.seq.val ≤ row.incarnation.send.max.val ∧ _ at bounds
          rw [unaMax] at bounds
          exact (Nat.not_lt_of_ge bounds.2.1) bounds.1
      · rw [hcs'_ne _ hne_n]
        exact hRows.reopen_saved_sync j r' c0 hact0 hftw'
  -- Prove `NotBeforeInv` on `s'`, `cs'`, `l'`
  have hNb' : NotBeforeInv mem laws s' cs' l' :=
    { rto_floor := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.timers] at hne; simp [conn.Timers.NONE_eq] at hne
        · exact hNb.rto_floor j r' c0 hact0 hne
      persist_floor := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.timers] at hne; simp [conn.Timers.NONE_eq] at hne
        · exact hNb.persist_floor j r' c0 hact0 hne
      persist_at_una := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.timers] at hne; simp [conn.Timers.NONE_eq] at hne
        · exact ((hNb.persist_at_una j r' c0 hact0).clock_mono hclk_le) hne
      time_wait_exact := fun j r' c0 hact' htw' => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.state] at htw'; cases htw'
        · exact hNb.time_wait_exact j r' c0 hact0 htw'
      time_wait_only := fun j r' hsl' hne_tw => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrf.timers, hrf.tw_at_far]; exact ⟨by simp [conn.Timers.NONE_eq], rfl⟩
        · exact hNb.time_wait_only j r' hsl0 hne_tw
      user_timeout_valid := fun j r' hsl' hne_ut => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hrf.user_timeout_at hne_ut
        · exact hNb.user_timeout_valid j r' hsl0 hne_ut
      idle_positive_and_eligible := fun j r' hsl' hne_id => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrf.timers] at hne_id; simp [conn.Timers.NONE_eq] at hne_id
        · exact hNb.idle_positive_and_eligible j r' hsl0 hne_id
      idle_deadlines_exact := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · simp [hrf.timers, hrf.keep_alive_at, hrf.user_timeout_at, hrf.keep_alive_owed, hrf.idle,
            keepAliveDeadline, userTimeoutDeadline, KaOwedDue, hrf.state, hrf.send_una, hrf.send_max,
            hrf.send_iss, hrf.probes_unanswered, hrf.probe_answered, conn.Timers.NONE_eq]
        · exact hNb.idle_deadlines_exact j r' hsl0
      rtt_min_floor := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · have hnext2 := htp02.next_rtt_config.trans (hRows.next_rtt_default j row hslot)
          exact ⟨hrf.rtt_min hnext2, hrf.rtt_config hnext2⟩
        · exact hNb.rtt_min_floor j r' hsl0
      timers_wake_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrf.timers]; simp [conn.Timers.NONE_eq]
        · exact hNb.timers_wake_eq j r' hsl0 }
  -- Prove `needsAck aNew [] y_syn = false` once for `DueInv` and `OnTime`
  have hna_y : needsAck aNew [] y_syn = false := by
    unfold needsAck
    have h0 : receiveState aNew [] = none := rfl
    have h' := hrcv_new
    dsimp only [receiveState, withPrefix, withPrefixAux, List.foldl, receiveStep] at h'
    cases hra : receiveArrival aNew [] none y_syn with
    | none => rw [hra] at h'; cases h'
    | some q =>
      rw [hra] at h'
      simp only [Option.map_some, Option.some.injEq] at h'
      have hq : q.next = y_syn.seg.header.seq + 1 := congrArg ReceiveState.next h'
      rw [h0, hra]
      dsimp only
      rw [hq]
      exact le32_not_lt32_reop (by unfold le32; simp)
  -- Prove `DueInv` on `s'`, `cs'`, `l'`
  have hDue' : DueInv mem laws s' cs' l' :=
    { owed_conn_replies := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · exact Or.inl hrf.owes
        · exact hDue.owed_conn_replies j r' c0 hact0 hne
      active_open_syn_due := fun j r' c0 hact' hss hnxt => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.state] at hss; cases hss
        · exact (hDue.active_open_syn_due j r' c0 hact0 hss hnxt).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega)⟩)
      ack_deadline_armed := fun j r' c0 idx rx hact' hidx hna hnoack => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hcNew_proto] at hidx hna
          cases idx with
          | zero =>
            simp at hidx; subst hidx
            change needsAck aNew [] y_syn = true at hna
            rw [hna_y] at hna; cases hna
          | succ _ => simp at hidx
        · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed j r' c0 idx rx hact0 hidx hna hnoack
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with ha | ⟨ha, hb, hd⟩ | hc
          · exact Or.inl ha
          · exact Or.inr (Or.inl ⟨ha, hb, hd.imp TcpLayerTopRecoverable.ackDeferredBelow_append_right
              (fun h => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
          · exact Or.inr (Or.inr hc)
      unacked_rto_armed := fun j r' c0 t0 hact' heo => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hcNew_proto] at heo
          unfold earliestOutstanding at heo
          have hs0 := sndState_init_of_ourSyns_nil aNew [.received y_syn] hos_new
          rw [hs0] at heo; simp [SndState.init, le32] at heo
        · obtain ⟨h1, hdisj⟩ := hDue.unacked_rto_armed j r' c0 t0 hact0 heo
          exact ⟨h1, hdisj.imp id (fun h2 => h2.imp id (fun h3 => h3.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j r' c0 hact' hlt => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.send_una, hrf.send_max] at hlt
          exact absurd hlt (Nat.lt_irrefl _)
        · exact (hDue.unacked_retransmit_armed j r' c0 hact0 hlt).imp id
            (fun h2 => h2.imp (fun h3 => h3.clock_mono hclk_le) id)
      zwp_armed := fun j r' c0 b0 hact' hpw hbuf => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.send_buffer] at hbuf; simp at hbuf
        · obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' c0 b0 hact0 hpw hbuf
          exact ⟨fun h => (h1 h).imp id (fun h' => h'.imp id (fun hz3 => hz3.imp id (fun h'' => h''.clock_mono hclk_le))),
            fun h => (h2 h).imp id (fun h' => h'.imp id (fun h'' => h''.clock_mono hclk_le))⟩
      fin_queued_progress := fun j r' c0 hact' hfq => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.send_fin] at hfq; cases hfq
        · exact (hDue.fin_queued_progress j r' c0 hact0 hfq).imp id
            (fun h => h.imp id (fun h' => h'.imp id (fun h'' => by
              change seq.FAR.val ≤ now1.val + _
              omega)))
      fin_queued_ready := fun j r' c0 hact' hfq huna empty hfree => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.send_fin] at hfq; cases hfq
        · exact hDue.fin_queued_ready j r' c0 hact0 hfq huna empty hfree
      unsent_progress := fun j r' c0 hact' hft hns nonempty huna => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hrf.send_buffer] at nonempty; simp at nonempty
        · exact (hDue.unsent_progress j r' c0 hact0 hft hns nonempty huna).imp id
            (fun h => h.imp id (fun h' => by
              change seq.FAR.val ≤ now1.val + _
              omega))
      pending_reset_tracked := fun j r' hsl' hne => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd resetNone hne
        · exact hDue.pending_reset_tracked j r' hsl0 hne
      pending_report_pullable := fun j r' c0 hact' hnot => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hcNew_ent] at hnot; exact absurd hno_new hnot
        · exact hDue.pending_report_pullable j r' c0 hact0 hnot }
  have hIcmp' : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro ev mem time err
    simp only [es, List.mem_singleton] at mem
    subst ev
    intro impossible
    cases impossible
  have hThrottle' : HostChallengeThrottleOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' :=
    TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
  -- Prove `Kept` on `l'`, `h ++ [.below b]`
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading l' (h ++ [.below b]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hrel.kept
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨⟨cs', hR'⟩, ⟨_, hQ'.owed_match.choose_spec.1⟩,
        ⟨_, hQ'.pending_reports_match.choose_spec.1⟩, hClk'.non_decreasing, hIcmp', hThrottle'⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      congr 1
      rw [hb_eq]
      have hbl := below_transport_exact h proto dg haddr hnet hbytes
      simp only [tookBelow, List.filterMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.map_cons, List.map_nil, hbl]
      simp only [es, tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls,
        HostEv.below, Tagged.below, xTag, TcpProtoSpec.Ev.below, Rx.input, hxb, hxarr, dgArrival, m,
        hrem_a, hloc_a, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
      have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
        rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
      rw [source]
    · rw [List.flatMap_append, hab, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, xTag,
        TcpProtoSpec.Ev.above]
    · have hups : ups (h ++ [.below b]) = ups h := by simp [ups, Calls.Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes key).madeUp l' =
          (tcpHostForm config.receive_bytes key).madeUp l := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, xTag,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.below b]) = downs h := by simp [downs, Calls.Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown l' =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, xTag,
          TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key s' l' (h ++ [.below b]) :=
    { kept := hkept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hR', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hhost_eq]
        exact hrel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
      no_rtt_cleared := by
        rw [hhost_eq]
        exact hrel.no_rtt_cleared.append (NoRttClearLog.conn (by intro _ equal; cases equal))
      open_first := by
        rw [hhost_eq]
        exact hrel.open_first.append (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)) }
  -- Prove `OnTime` (unparameterized!)
  have honTime : OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← hnow1_clk]
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le hrec
    have hend_old'_p : ended (inc.proto ++ [.received x_reop]) = true := by
      have h1 : proj (entries inc.log ++ [Entry.received x_reop m]) = inc.proto ++ [.received x_reop] := by
        rw [← hcOld'_ent]; exact hcOld'_proto
      rw [← h1]; exact hend_old'
    have hold'_af := ack_and_fin_snoc_reopen_at_t (es := es)
      (hack_l nmId hrmi.in_names inc hinc_mem) (hlive_l i row inc hact) hxact hxt hend_old'_p
    refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' (le_refl _) ?_ ?_ ?_ hIcmp'
    · intro n hn c0 hc0
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_cons, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl | rfl
        · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
            (hack_l nmId hrmi.in_names c0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre))
        · rw [hcOld'_proto]; exact hold'_af.1
        · intro idx j rx hij hri hna
          rw [hcNew_proto] at hri hna
          cases idx with
          | zero =>
            simp at hri; subst hri
            change needsAck aNew [] y_syn = true at hna
            rw [hna_y] at hna; cases hna
          | succ _ => simp at hri
      · rw [hcs'_ne n hnn] at hc0
        exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_l n (hnames_sub n hn) c0 hc0)
    · intro n hn c0 hc0 hna'
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_cons, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl | rfl
        · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
          have hend0 : ended c0.proto = true := (hRows'.closed_inc_ended nmId hn c0 (by rw [hcs'_nm]; exact List.mem_append_left _ hpre) hna').1
          have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
            rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
          exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l nmId hrmi.in_names c0 hc0_old hna0)
        · rw [hcOld'_proto]; exact hold'_af.2
        · exfalso; exact hna' ⟨i, c', hslot_i', (by rw [hrf.state]; intro h; cases h), hid_c',
            (by rw [hid_c'] at hrmi_new; exact hrmi_new)⟩
      · have hc0_old : c0 ∈ cs n := by rw [hcs'_ne n hnn] at hc0; exact hc0
        have hend0 : ended c0.proto = true := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
        have hna0 : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
        exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l n (hnames_sub n hn) c0 hc0_old hna0)
    · intro j r' c0 hact' idx rx hri hna
      rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
      · rw [hcNew_proto] at hri hna
        cases idx with
        | zero =>
          simp at hri; subst hri
          change needsAck aNew [] y_syn = true at hna
          rw [hna_y] at hna; cases hna
        | succ _ => simp at hri
      · rcases hlive_l j r' c0 hact0 idx rx hri hna with
          ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
        · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt_t)
        · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
  -- Assemble `ArriveObl` (`.below` left disjunct!)
  refine ⟨s', es, harr, hrel', ⟨cs', hR', hRows', hNb', hDue', fun hold =>
    TcpLayerTopRowsInvPlusClose.recordsInv_tw_reopen hold hcnt_f hget_fne hslot hget_fi hcs_eq
      hcs'_nm hcs'_ne htw huna_max (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le)
      htp02.last_send htp02 hrf
      (by
        have handoff := TcpLayerTopRowsInvPlusClose.reopen_from_time_wait_first_handoff _ _ _ _
          (bufLaw laws) _ reopened _ _ _ _ hreop_ok
        obtain ⟨_, same⟩ := stamped.rest
        rw [same]
        exact handoff)
      (by
        have window := TcpLayerTopRowsInvPlusClose.reopen_from_time_wait_syn_window _ _ _ _
          (bufLaw laws) _ reopened _ _ _ _ hreop_ok
        obtain ⟨_, same⟩ := stamped.rest
        rw [same]
        exact window)
      rfl rfl (by
        intro z
        have zv : c'.agreed.send_mss.val = 0 := congrArg UScalar.val z
        rw [hrf.agreed_send_mss, htp02.settings] at zv
        have room' := room
        unfold reopenSendRoom at room'
        omega) (htp02.next_rtt_config.trans (hRows.next_rtt_default i row hslot))⟩, ?_, honTime⟩
  intro x hx t' ht'
  rw [List.mem_singleton] at hx; subst hx
  simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, xTag,
    TcpProtoSpec.Ev.time, Entry.time, hxt, Option.some.injEq] at ht'
  show t' = (tcpHostForm config.receive_bytes key).clock l now
  rw [← hnow1_clk]; exact ht'.symm

#print axioms TcpLayerTopCloseArriveReopen.stale_reopen_observation

end TcpLayerTopCloseArriveReopen
