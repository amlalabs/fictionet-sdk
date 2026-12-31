import TcpLayer.Effect.Arrive.SynSentTimerStep
import TcpLayer.Lemmas.Handshake.SynSent.FirstValues
import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive.Records.ArriveProcessStepRecordsOfOut
import TcpLayer.Lemmas.Handshake.SynSent.Est.Bare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Bare.Run
import TcpLayer.Lemmas.Handshake.SynSent.Est.Burst
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Host
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Handshake.SynSent.Est.NoProc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Out
import TcpLayer.Lemmas.Handshake.SynSent.Est.PreLog
import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow.SynAckProcRowOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.Records.RowRecordsSynAck
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Ten
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.UnsentEcho
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynSentResend
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.PathRetry.Unacked
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields (synAckSpecAgreed SynSentSnd)
open TcpLayerTopHandshakeSynSentCrossingArrive (crossingRx)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private theorem wire_bit (f b : U8) (k : Nat) (hb : b.val = 2 ^ k) :
    f.val.testBit k = ((f &&& b) != 0#u8) :=
  ok_inj ((TcpLayerHas.has_bit f b k hb).symm.trans
    (TcpLayerHas.has_eq f b))

private theorem localAddress_of_network {p : Pair Address} {n : Network}
    (h : network p = some n) : p.localSocket.address = n.localAddress := by
  unfold network at h
  cases hla : p.localSocket.address <;> cases hra : p.remoteSocket.address <;>
    simp [hla, hra] at h <;> subst h <;> rfl

private theorem peerSendMss_default {n : fictionet_proto_tcp.segment.Network}
    {r : fictionet_proto_tcp.segment.Network} (h : NetMatches n r) :
    TcpLayerTier1.peerSendMss r none =
      defaultSendMss (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf n)).version := by
  cases n <;> cases r <;> unfold NetMatches at h <;>
    first
      | exact False.elim h
      | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]; rfl)

variable {M Bf Rn Rw Ow : Type}

/-- A quiet SYN-SENT row whose SYN was sent takes a bare `<SYN,ACK>` that
acknowledges it (RFC 9293 section 3.10.7.3, first, second and fourth checks):
the row moves to ESTABLISHED with no reply, and the record's log takes the
processed arrival, carrying the native RTT sample (`synAckSample`), and its
reactions, read from then on under the `Agreed` the `<SYN,ACK>` fixes
(`synAckSpecAgreed`). `facts` gives the SYN-SENT row facts with the further
facts `R` (kept as the row's clock moves, `Rbump`), and `react` the reactions
from them. -/
theorem arrive_synSent_synAck_bare_records_of
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads0 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows0 : RowsInv mem laws config key cookieKey deviceMtu s cs l) (notBefore0 : NotBeforeInv deviceMtu mem laws s cs l)
    (due0 : DueInv deviceMtu mem laws s cs l) (records0 : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckBareGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes)
    (R : conn.Conn Bf Rn → Inc Msg → Prop)
    (Rbump : ∀ {r : conn.Conn Bf Rn} {inc : Inc Msg} (t : U64), r.now.val ≤ t.val → R r inc →
      R { r with now := t } inc)
    (facts : SynSentFactsAt mem laws config key cookieKey deviceMtu R) (react : SynAckBareReact deviceMtu mem laws (config.places (slotRecordId at_ row)) key cookieKey R) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b := by
  refine TcpLayerTopArriveOver.ArriveOblOver.mono
    (Rel := fun next after crossed =>
      (TcpTopRel mem laws config key cookieKey deviceMtu next after crossed ∧
        TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs next after) ∧ True)
    (fun _ _ _ kept => kept.1) ?_
  apply TcpLayerTopArriveOver.TakenOver.over
  refine TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_frame
    (Frame := fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => trivial) rel reads0
    rows0 notBefore0 due0 target ?_ (TcpLayerArriveSynMtu.ceRoute_of_row rel target
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) quiet
      (by unfold ClosingTimerInactive; rw [state]; simp))
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel reads rows notBefore due carry clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, netSel, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at netSel
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj netSel)
  rw [datagram] at data
  obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns
  obtain rfl := TcpLayerArrive.ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, atEq, textEq, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨ackSet, noRst, synSet, goodAll, ⟨v, room0, positive⟩, bareAll⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at ackSet noRst synSet
  have bare := bareAll sg segment
  obtain ⟨spec, received, header, optionsRep, _, _, _, _, _, textLen, stampsEq,
    flagSpec, specSeq, specAck, specWindow, sourcePort, destPort⟩ :=
    decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.RST 2 (by simp [arrive.RST_eq])
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.SYN 1 (by simp [arrive.SYN_eq])
  have wireUrg : spec.header.flags.urg = ((sg.flags &&& arrive.URG) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.URG 5 (by simp [arrive.URG_eq])
  have wireFin : spec.header.flags.fin = ((sg.flags &&& arrive.FIN) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.FIN 0 (by simp [arrive.FIN_eq])
  have wireEce : spec.header.flags.ece = ((sg.flags &&& arrive.ECE) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.ECE 6 (by simp [arrive.ECE_eq])
  have wireCwr : spec.header.flags.cwr = ((sg.flags &&& arrive.CWR) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.CWR 7 (by simp [arrive.CWR_eq])
  have bareParts : ((sg.flags &&& arrive.URG) != 0#u8) = false ∧ sg.text.val = 0 ∧
      ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
    have hb' := bare
    unfold TcpLayerTopHandshakeSynSentEstText.Textual at hb'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb'
    obtain ⟨⟨hu, ht⟩, hf⟩ := hb'
    refine ⟨hu, ?_, hf⟩
    have : ¬ (0 < sg.text.val) := fun hpos => ht (by scalar_tac)
    omega
  have specAckOn : spec.header.flags.ack = true := wireAck.trans ackSet
  have specRstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have specSynOn : spec.header.flags.syn = true := wireSyn.trans synSet
  have specUrgOff : spec.header.flags.urg = false := wireUrg.trans bareParts.1
  have specFinOff : spec.header.flags.fin = false := wireFin.trans bareParts.2.2
  have specDataNil : spec.data.length = 0 := by rw [← textLen]; exact bareParts.2.1
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourTuple
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pair := matched.pair_eq fourTuple
  rw [pair] at remoteAddr localAddr pairNetwork
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max (callTime effective) base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have nativeAt : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  let c : conn.Conn Bf Rn := { row with now := nativeClock }
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c
  let x : Rx := withSample (crossingRx c t (tcpOcts bytes.val)
    (dgArrival dg net spec) (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val))
    (synAckSample c sg tv)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, withSample, crossingRx, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pair, destPort, ← destEq]
      cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pair, sourcePort, ← sourceEq]
      cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).connected fourTuple
  have cycle := bound.iss_min
  have unaNext := bound.una_le_next
  have nextMax := bound.next_le_max
  have maxLimit := bound.max_lt_limit
  have shiftBound := bound.receive_shift_le
  have rttValid := bound.config_valid
  have rttBounded := bound.estimate_bounded
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  obtain ⟨rfin0, rbuf0, maxBound, shiftWanted, early0⟩ := (rows.pre_sync_clean at_ row slot).2.2 state
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [nativeAt] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot
          ⟨notTimeWait, Or.inl (fun waiting => conn.State.noConfusion (state.symm.trans waiting))⟩).2
    rw [twFar] at flag
    cases flag
  have room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact room0
  have roomAll : ∀ w, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { c with owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok w → w ≠ 0#u64 := by
    intro w hw
    have hw' : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock, owes := true }
        decoded.options.mss (core.option.Option.is_some sg.stamps) = ok w := hw
    rw [room] at hw'
    obtain rfl := TcpLayerArrive.ok_inj hw'
    exact positive
  -- The lifted ACK.
  obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  obtain ⟨good, echoRaw⟩ := Bool.or_eq_false_iff.mp (goodAll ack (by rw [← ackBits]; exact lifted))
  have echoOk : TcpEffect.echoesUnsent c sg.stamps = false := by
    change TcpEffect.echoesUnsentAt row nativeClock.val sg.stamps = false
    rw [nativeAt, stampsEq]
    exact echoRaw
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have ackVal : ack.val = row.send.iss.val + 1 := by
    have h1 : row.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
    have h2 : ack.val ≤ row.send.max.val := Nat.le_of_not_lt hgood.2
    omega
  have accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [una]
    constructor
    · show row.send.iss.val < ack.val
      omega
    · show ack.val ≤ row.send.max.val
      omega
  -- The native run.
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.take_general_synSent_synAck_bare mem laws (bufLaw laws) base
      net bytes sy ce effective decode segment notIgnored nativeFind slot state sent clockAtMax
      oldClock quietAtClock far unaLimit ackSet lifted good echoOk accepts noRst synSet room positive
      shiftBound rttValid rttBounded
      (.of_wf (rows.slot_wf at_ row slot).planning.bounds maxLimit.le)
      (rows.slot_wf at_ row slot).recv_ring.2.1 bare
  have hwf := (rows.slot_wf at_ row slot).recv_ring
  -- The SYN-SENT row facts and log facts.
  obtain ⟨fx, sackCong, rowR⟩ := facts baseRel reads rows (carry records0) slot state sent list
    matched
  have fxc : SynSentFacts c inc :=
    { ack_far := fx.ack_far, unacked_zero := fx.unacked_zero, urgent_clear := fx.urgent_clear,
      no_owed := fx.no_owed, ts_bytes_zero := fx.ts_bytes_zero,
      ts_bytes_at_le := fx.ts_bytes_at_le.trans oldClock, prev_loss_zero := fx.prev_loss_zero,
      ece_clear := fx.ece_clear, hold_clear := fx.hold_clear, early_far := fx.early_far,
      recovery :=
        TcpLayerTopRowRecovery.rowRecovery_frame fx.recovery [] (by rr_parts_by [])
          TcpLayerTopRowRecovery.RFld.all
          (fun f _ => TcpLayerTopRowRecovery.RFld.logKept_same rfl f) (by rr_fields)
      contains := fx.contains, bytes_zero := fx.bytes_zero, stamps_off := fx.stamps_off }
  have matchedC : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ prelude) (slotRecordId at_ row)
      c inc := TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have phaseEq := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
  have incMember : inc ∈ cs (slotRecordId at_ row) := by rw [list]; simp
  obtain ⟨net0, hnet0, _, traceOld⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMember
  rw [pairNetwork] at hnet0
  obtain rfl := Option.some.inj hnet0
  have eventsOld := traceOld.events_ok
  have noProc : NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  have noProcE : NoProc (proj (entries inc.log)) := noProc
  have hfin0 : ourFinSeq inc.proto = none :=
    TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none matched state sent maxBound una
      traceOld
  have hrs := TcpLayerTopHandshakeSynSentEstPreLog.receivedStream_nil_of_noProc traceOld noProcE
  have hnoCong := TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_take_none_of_noProc traceOld noProcE
  have hcn := TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_none_of_noProc traceOld noProcE
  have hnoLoss := TcpLayerTopHandshakeSynSentEstPreLog.no_lossDetected_of_noProc traceOld noProcE
  have hrp := TcpLayerTopHandshakeSynSentEstPreLog.synSent_rtoRecoveryPoint fx.recovery state sent
    maxBound una
  have hsa0 := TcpLayerTopHandshakeSynSentEstNoProc.sentAcks_nil_of_noProc _ _ _ _ eventsOld noProc
    inc.agreed
  have hs : SynSentSnd c inc :=
    TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match matchedC state sent maxBound una
  -- The native row.
  have hlt : sg.text.val < 4294967296 := by rw [bareParts.2.1]; omega
  have hfit : sg.at.val + sg.text.val ≤ bytes.length := by rw [atEq, textEq]; omega
  obtain ⟨-, irs, nxt, edge, ours, smss, cgN, rttN, kact, hf, o_recv, o_early, o_rbuf, hirsv,
      hnxtv, lower, upper, hkf, hsmss⟩ :=
    synAck_bare_after (lwB := bufLaw laws) (runsLaw laws) (c := c) state maxBound early0 rfin0
      fx.early_far hwf rttValid rttBounded ackSet lifted good echoOk accepts noRst synSet roomAll shiftBound
      hlt hfit arrival bare
  -- The processed `<SYN,ACK>`.
  have hackmod : ack.val % 4294967296 = sg.ack.val := by
    have hl : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg.ack.val := by
      obtain ⟨ack', lifted', hv⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
      rw [lifted] at lifted'
      obtain rfl := TcpLayerArrive.ok_inj lifted'
      exact hv
    rw [hl]
    have hc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have hsb : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
    exact TcpLayerTopDataProcPos.lifted_mod_eq _ _ (by rw [una]; omega) hsb
  have hackw : x.seg.header.ack = UInt32.ofNat ack.val := by
    show spec.header.ack = _
    rw [specAck]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  -- The log before the arrival, the decision and the agreement.
  have hc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hiss' : (sndState inc.agreed inc.proto).iss = some (sndState inc.agreed inc.proto).una := by
    rw [hs.iss, hs.una]
  have hnxt' : (sndState inc.agreed inc.proto).nxt = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hs.nxt, hs.una]
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, ackVal, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ]
  let net' := TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)
  have admitted : (discardsSyn x.arrival || (x.seg.header.flags.syn && net'.localGroup)) = false := by
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn : (x.seg.header.flags.syn && net'.localGroup) = false := localAdmitted
    rw [kept, unicastSyn]
    rfl
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice spec.mssValues (decoded.options.mss.map (·.val)) := by
    rw [optionsRep.mss]
    exact choice spec.mssValues
  have wsHead : decoded.options.window_scale.map (·.val) = spec.wsValues.head? := optionsRep.ws
  have tsChoice : OptionChoice spec.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice spec.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [optionsRep.ts]
    exact choice spec.tsValues
  have tsHead : decoded.options.timestamps.map TcpSegmentRfc.tsPair = spec.tsValues.head? :=
    optionsRep.ts
  have stampsSome : sg.stamps.isSome = !spec.tsValues.isEmpty := by
    rw [stampsEq, Option.isSome_map]
    have h0 := congrArg Option.isSome tsHead
    rw [Option.isSome_map] at h0
    rw [h0]
    cases spec.tsValues <;> rfl
  let a' : Agreed := synAckSpecAgreed c decoded.options.mss decoded.options.window_scale
    row.agreed.receive_shift sg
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
  have htsHead : x.seg.tsValues.head? =
      sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) := by
    show spec.tsValues.head? = _
    rw [← tsHead, stampsEq, Option.map_map]
    rfl
  have htsv : x.d.tsVal = sg.stamps.map (fun p => UInt32.ofNat p.1.val) := by
    show decoded.options.timestamps.map _ = _
    rw [stampsEq, Option.map_map]
    rfl
  have hours : ∀ o ∈ ourSyns inc.proto,
      (!o.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer c :=
    fun o member => (matched.syn_sent_syns state o member).2.1
  have htsOk : tsOkNow a' (inc.proto ++ [.received x]) =
      TcpLayerTopHandshakeSynSentEstFacts.stampedBy c sg :=
    synAck_tsOkNow (c := c) (mss := decoded.options.mss) (ws := decoded.options.window_scale)
      (shift := row.agreed.receive_shift) (seg := sg) (x := x) noProc rfl specSynOn oursNe hours
      stampsSome
  have hsndA : sndState inc.agreed inc.proto = sndState a' inc.proto :=
    sndState_agreed_noProc inc.agreed a' inc.proto noProc
  have hafterSnd := TcpLayerTopHandshakeSynSentEstLog.sndState_synAck (a := inc.agreed) (a' := a')
    (x := x) noProc rfl specAckOn hiss' hs.synAcked hnxt' hak
  have hadv : lt32 (sndState a' inc.proto).una (sndState a' (inc.proto ++ [.received x])).una =
      true := by
    rw [hafterSnd, ← hsndA]
    exact TcpLayerTopHandshakeSynSentEstKept.lt32_succ _
  have offset0 := TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair rows slot fourTuple pair
    pairNetwork ports.1 ports.2.1
  have offset : TcpLayerUser.connSynTimestampOffer c = true → c.send_cold.ts_offset.val =
      tcpTsOffset key net' x.seg.header.dstPort x.seg.header.srcPort % 4294967296 :=
    fun ho => offset0 (Or.inr ⟨state, ho⟩)
  have rttm : RttmOk net' (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) a' inc.proto x :=
    synAck_rttmOk (c := c) (a := a') (p := inc.proto) (x := x) (seg := sg) (config.receive_bytes (slotRecordId at_ row))
      key net' rfl htv offset nativeAt.symm rfl specAckOn
      specRstOff (fun hon => htsOk.trans hon) hadv htsHead htsv
  have receive : RecvOk net' (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) a' inc.proto x :=
    recvOk_synAck_rttm net' _ a' inc.proto x noProc
      (by rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' noProc]
          exact phaseEq)
      (by rw [← hsndA, hs.iss, hs.una]) (by rw [← hsndA, hs.nxt, hs.una])
      (by rw [← hsndA]; exact hak) rfl rfl rfl rfl rttm rfl rfl rfl specSynOn specRstOff
      specAckOn received admitted
      (TcpLayerTopHandshakeListenSynTrace.optionChoice_tsVal_of_decode spec _ tsChoice)
      (fun _ => (TcpLayerTopHandshakeSynSentUnsentEcho.echoesUnsent_eq_synSentUnsentEcho (x := x)
        reads rows slot list matched state sent nativeAt optionsRep.ts segment).symm.trans echoOk)
  have hinit : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true :=
    fun o member => TcpLayerTopHandshakeSynSentCrossingArrive.ourSyns_initial_of_noProc _ _ _ _
      eventsOld noProc o member
  have agreedOk : AgreedOk net'.version (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).rcvShiftWanted
      (inc.proto ++ [.received x]) a' :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_agreedOk net'.version _ c decoded.options.mss
      decoded.options.window_scale row.agreed.receive_shift sg noProc rfl specSynOn oursNe
      (fun o member => ⟨hinit o member,
        by rw [(matched.syn_sent_syns state o member).1, shiftWanted]; rfl,
        (matched.syn_sent_syns state o member).2.1⟩)
      mssChoice (peerSendMss_default reverseNetwork) wsHead (by rw [shiftWanted]; rfl) stampsSome
  have hest : established a' (inc.proto ++ [.received x]) = true :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_established inc.agreed a' noProc rfl specSynOn
      specAckOn hiss' hnxt' hak
  have hacks : acksNew a' inc.proto x = true :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_acksNew inc.agreed a' noProc rfl specAckOn hiss'
      hnxt' hak
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      a' (entries inc.log) x := by
    simp [ChallengeArrivalOk, x, withSample, crossingRx]
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    show te ≤ t
    rw [← nativeAt, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  have entryTimes : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads reads hostTimes matched.in_names inc
      incMember
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx reads matched.in_names
    incMember ⟨ports.1, ports.2.1⟩
  have hloc : m.localAddress = net'.localAddress :=
    ports.2.2.trans (localAddress_of_network pairNetwork)
  have hcap : ∀ cap, (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).maxSndWndCap = some cap →
      (sndState a' (inc.proto ++ [.received x])).maxWnd ≤ cap :=
    fun cap hcap => by simp [tcpLocalConfigOf] at hcap
  -- The reactions.
  obtain ⟨dataRtt, hdata, _⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec c.incarnation.rtt)
  obtain ⟨rtt, hobs, hrttSome, hrttNone, hkarnIdle, hcgSmss⟩ :=
    react (m := m) (a' := a') (x := x) (Rbump nativeClock oldClock rowR) matchedC state sent
      maxBound una fxc noProc traceOld pairNetwork
      (TcpLayerTopDataGeneralGoReactInputs.routes_of_rel baseRel reads list matched) ackSet lifted
      good hf rttValid rttBounded (rows.slot_wf at_ row slot).planning.bounds
      maxLimit.le
      (clockAtMax.trans_lt (Nat.max_lt.mpr
        ⟨TcpLayerStepClock.callTime_lt_far _, baseRel.clock_inv.clock_lt_far⟩)) hdata rfl rfl specAckOn specSynOn rfl hackw
      nativeAt.symm htsHead htv rfl htsOk entryTimes offset hports
  let cg := congOf after
  obtain ⟨hcgIw, hcgSl⟩ := TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
    (p := inc.proto ++ [Event.received x]) (v := cg) hf
    (fun hl => fx.recovery.syn_resent_timeout state
      (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc hinit hl)) ⟨rfl, rfl⟩
  have hurgNone : rxUrgentOffset a' inc.proto x = none := by
    unfold rxUrgentOffset rxUrgent
    rw [show x.seg.header.flags.urg = false from specUrgOff]
    rfl
  -- The log after the arrival.
  obtain ⟨traceNew, noPendNew⟩ := TcpLayerTopHandshakeSynSentEstHost.synAck_trace (hclk := TcpLayerTopHandshakeSynSentAgreedEventTrace.tsClockClause_of_bytes_zero (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key a' _ rfl fx.bytes_zero)
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m rtt cg none traceOld matched.no_pending_obl noPeer
    phaseEq matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call hnoLoss entryTimes rfl rfl rfl challenge hloc rfl hports hcap agreedOk receive
    hest hcgIw hcgSl hcgSmss hrttSome hrttNone (fun n hn => by cases hn)
    (fun _ _ uOff hu => by
      change rxUrgentOffset a' inc.proto x = some uOff at hu
      rw [hurgNone] at hu; cases hu)
  obtain ⟨htr', -⟩ :=
    TcpLayerTopHandshakeSynSentAgreed.endpointTraceUntimed_agreed_of_peerSyn_none (hclk := TcpLayerTopHandshakeSynSentAgreedEventTrace.tsClockClause_of_bytes_zero (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key a' _ rfl fx.bytes_zero)
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net' 0 tcpEndpointConfig inc.agreed a'
      inc.start.isReopened traceOld matched.no_pending_obl noPeer
  have validNew : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net' 0 a'
      (inc.proto ++ [.received x]) :=
    TcpLayerTopHandshakePreEstRxTrace.validTraceUntimed_snoc_rx (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu)
      key net' 0 a' inc.proto x htr'.2.2.2.2.1
      (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj entryTimes) matched.not_ended
      matched.not_awaiting_rst
      (by rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.pendingAbort_agreed a' inc.agreed noProc];
          exact matched.not_pending_abort)
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.lastAck_false a' noProc)
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false a' noProc) hports hcap agreedOk
      receive
  -- The new row against the new log.
  have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
  have hle : nxt.val ≤ after.recv.next.val := by
    show nxt.val ≤ after.incarnation.recv.next.val
    rw [o_recv]
  have hedge : after.recv.edge.val - nxt.val ≤ 1073741824 := by
    show after.incarnation.recv.edge.val - nxt.val ≤ _
    rw [o_recv]
    show edge.val - nxt.val ≤ _
    omega
  have hnext : after.recv.next.val = after.recv.irs.val + 1 := by
    show after.incarnation.recv.next.val = after.incarnation.recv.irs.val + 1
    rw [o_recv]
    exact hnxtv
  have hfinR : after.recv.fin = false := by
    show after.incarnation.recv.fin = false
    rw [o_recv]
    exact rfin0
  have heq : after.send.una = after.send.max := by
    show after.incarnation.send.una = after.incarnation.send.max
    rw [hf.send]
    apply UScalar.eq_of_val_eq
    show ack.val = row.send.max.val
    omega
  have htaken : x.taken = true := rfl
  have hlen : x.seg.segLen = 1 := by
    show spec.data.length + (if spec.header.flags.syn then 1 else 0) +
      (if spec.header.flags.fin then 1 else 0) = 1
    rw [specDataNil, specSynOn, specFinOff]
    rfl
  have hws : OptionChoice x.seg.wsValues (decoded.options.window_scale.map (·.val)) := by
    show OptionChoice spec.wsValues _
    rw [wsHead]
    exact choice _
  have hseqb : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hlas : UInt32.ofNat nxt.val = x.seg.header.seq + 1 := by
    show _ = spec.header.seq + 1
    rw [specSeq, hnxtv, hirsv, hc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]
    omega
  have hseqw : x.seg.header.seq = UInt32.ofNat after.recv.irs.val := by
    show spec.header.seq = UInt32.ofNat after.incarnation.recv.irs.val
    rw [o_recv, specSeq]
    show _ = UInt32.ofNat irs.val
    rw [hirsv, hc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hwin : x.seg.header.window.toNat = sg.window.val := by
    show spec.header.window.toNat = _
    rw [specWindow, UInt16.toNat_ofNat']
    have := sg.window.hBounds
    simp only [UScalar.size_def, UScalarTy.U16_numBits_eq] at this
    omega
  have hflags : x.seg.isEcnSetupSynAck =
      (((sg.flags &&& arrive.ECE) != 0#u8) && !((sg.flags &&& arrive.CWR) != 0#u8)) := by
    show (spec.header.flags.syn && spec.header.flags.ack && spec.header.flags.ece &&
      !spec.header.flags.cwr) = _
    rw [specSynOn, specAckOn, wireEce, wireCwr]
    rfl
  let es : List (CallsEv Msg) := TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
    TcpLayerTopHandshakeSynSentEstOut.synAckRest (slotRecordId at_ row) x.t rtt cg
  have hten := TcpLayerTopHandshakeSynSentEstTen.synAck_ten (l' := (l ++ prelude) ++ es)
    (rtt := rtt) (cg := cg) (urg := none) (m := m) matchedC state hs maxEq una
    fxc.ts_bytes_zero fxc.ts_bytes_at_le fx.prev_loss_zero fx.ece_clear fx.hold_clear hdata
    (notBefore.rtt_min_floor at_ row slot).2 hf ackVal hle hedge hnext hfinR hkf heq
    ⟨rfl, rfl, rfl⟩ hobs noProc fx.bytes_zero hsa0 hnoLoss hrp hcn fx.contains rfl noPendNew hest
    hacks rfl specAckOn specSynOn htaken hlen rfl rfl nativeAt.symm hws optionsRep.sp htsv hlas
    hseqw hackw hwin
    hflags
    (fun h hv => by rw [stampsSome] at h; change spec.tsValues = [] at hv; rw [hv] at h; cases h)
  have hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from sg.window).val := by
    unfold peerWindow
    simp only [show x.seg.isSyn = true from specSynOn, ↓reduceIte,
      core.convert.num.FromU64U16.from_val_eq]
    exact hwin
  obtain ⟨-, -, matchedAfter⟩ :=
    TcpLayerTopHandshakeSynSentEstBareRun.synAck_bare_run_rowMatchesInc
      (hres0 := TcpLayerTopRowSynSentResend.resend_no (row := row) ((((carry records0).records at_ row slot).last inc last).2.1.syn_sent state)
        (((carry records0).records at_ row slot).last inc last).2.1.timer_resend_cursor (((carry records0).records at_ row slot).last inc last).2.2.2.first_owed (((carry records0).records at_ row slot).last inc last).1.lost_owed state una sent
        bound.una_le_next)
      (hnext0 := bound.next_le_max) (hnoCong := hnoCong) (es := es) matchedC state
      sent maxBound una maxLimit early0 rbuf0 rfin0 fx.early_far hwf rttValid rttBounded ackSet lifted good
      echoOk accepts noRst synSet roomAll shiftBound hlt hfit arrival bare noProc phaseEq hfin0 hrs rfl
      specAckOn specUrgOff htaken hlen hackw specSeq hw specWindow.symm validNew hest fx.ack_far
      fx.unacked_zero fx.urgent_clear fx.no_owed hten
  -- The row clauses and the row-level half.
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  have traceAll : ∀ n, network inc.pair = some n →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key n 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg none) inc.start.isReopened
        (hostStaleOffer (toHostLog (l ++ prelude)) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog (l ++ prelude)) cs (slotRecordId at_ row) inc) (inc.own.any Ev.isRebuilt) :=
    fun n hn => by
      rw [pairNetwork] at hn; obtain rfl := Option.some.inj hn
      exact traceNew
  have rowClauses := TcpLayerTopHandshakeSynSentEstProcRow.synAck_procRowOk (s' := afterHost)
    reads rows notBefore slot list matched sackCong state fx.early_far fx.hold_clear oldClock ackSet lifted good
    echoOk accepts noRst synSet roomAll rfl hlt hfit arrival bare hdata hobs noProc traceAll matchedAfter
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names
    rw [list] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have out := fun est => TcpLayerTopHandshakeSynSentEstOut.synAck_procOut (values := TcpLayerTopHandshakeSynSentFirstValues.synAck_firstOf optionsRep.mss wsHead stampsSome) (complete := rows.handOffs_complete) (hsettle := by
      intro off _ act
      cases hr : rtt with
      | some r => exact ⟨r, rfl⟩
      | none =>
        exfalso
        have key := hkarnIdle hr
        change after.incarnation.agreed.stamps = .Off at off
        rw [hf.agreed, TcpLayerTopHandshakeSynSentEstFacts.synAckAgreed_stamps] at off
        dsimp only at off
        split at off
        · cases off
        · rename_i hsb
          have k0 : c.incarnation.karn.active = false := key (by simpa using hsb)
          have k1 : row.incarnation.karn.active = false := k0
          change row.incarnation.karn.active = true at act
          rw [k1] at act; cases act) (s' := afterHost)
    (t := r.clock (l ++ prelude) effective) a' reads
    matched.in_names list hstart noProc matched.not_ended (by rw [phaseEq]; decide) hostTimes rfl
    ports dispatch
    traceAll clock.symm matched.our_syns_ws.1 hf.generation hf.ends (Or.inl hf.state)
    (by
      show after.now.val = _
      rw [clock, hf.now]
      exact nativeAt)
    (TcpEffect.arrive_syn_sent_timer arrival state una bound.una_le_next bound.next_le_max).at_now
    hf.cold_deferred hf.reports
    (by
      show after.incarnation.retrans.negative_advice_owed = _
      rw [hf.retrans])
    rowClauses est
  have repEq : afterHost.reports_owed =
      (base.reports_owed || row.reports.pending || after.reports.pending) := by
    show (after.reports.pending || (row.reports.pending || base.reports_owed)) = _
    cases after.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
  have advEq : afterHost.advice_owed = base.advice_owed := by
    show (row.retrans.negative_advice_owed || base.advice_owed) = _
    cases hadv : base.advice_owed
    · rw [baseRel.host_queue.advice_owed_sound hadv at_ row slot]
      rfl
    · simp
  -- The new row's records against the new log (`rowRecords_synAck`).
  have rtoEst := (TcpLayerTopHandshakeSynSentEstFields.synAck_rto_sync (l' := l ++ prelude)
    (m := m) (cg := cg) (urg := none) matchedC state noProc hest hdata
    (notBefore.rtt_min_floor at_ row slot).2 fx.contains hobs).2
  obtain ⟨related, atTime, onTime, records⟩ :=
    TcpLayerTopRowsInvPlusProc.arrive_process_step_records_of_out (b := b)
      (hss := Or.inr ⟨(fun h0 => nomatch hf.state.symm.trans h0), (fun h0 => nomatch hf.state.symm.trans h0)⟩)
      (now := effective) baseRel reads rows notBefore due slot fourTuple list matched reading (out (fun _ => rtoEst))
      clockAtMax rfl rfl rfl rfl rfl repEq advEq rfl rfl count other atRow
      (fun rr => ⟨TcpLayerTopHandshakeSynSentEstRecords.rowRecords_synAck
        (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rr) matchedC state hs
        maxEq una noProc hf ackVal hsmss (roomAll _ hf.send_mss) rfl specAckOn specSynOn hackw hacks hflags oursNe hkarnIdle hfinR
        rtoEst,
        .of_state (by rw [show after.state = .Established from hf.state]; exact conn.State.noConfusion)⟩)
      (TcpLayerPathRetry.RowRetry.of_unacked (rows.slot_wf at_ row slot).flight fourTuple
        (le_of_eq (congrArg UScalar.val una)) (by omega) (hf.flight)
        (fun _ at_ sent _ => by
          have finEq : after.incarnation.send.fin = row.incarnation.send.fin := by rw [hf.send]
          rw [finEq] at sent
          exact (TcpLayerPathRetry.fin_unsent_of_ourFinSeq_none matched fourTuple hfin0 at_
            sent).elim)
        (fun _ _ pos low high => by
          rw [heq] at low
          omega))
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, records, trivial⟩

#print axioms arrive_synSent_synAck_bare_records_of

/-- **The bare `<SYN,ACK>` arrival.** `arrive_synSent_synAck_bare_records_of` at the
carried relation's witness. -/
theorem arrive_synSent_synAck_bare_of
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckBareGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes)
    (R : conn.Conn Bf Rn → Inc Msg → Prop)
    (Rbump : ∀ {r : conn.Conn Bf Rn} {inc : Inc Msg} (t : U64), r.now.val ≤ t.val → R r inc →
      R { r with now := t } inc)
    (facts : SynSentFactsAt mem laws config key cookieKey deviceMtu R) (react : SynAckBareReact deviceMtu mem laws (config.places (slotRecordId at_ row)) key cookieKey R) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  TcpLayerTopHandshakeSynSentEstArriveRecords.arriveObl_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_bare_records_of H.toRel reads rows notBefore due records target state
        sent quiet controls R Rbump facts react

#print axioms arrive_synSent_synAck_bare_of

end TcpLayerTopHandshakeSynSentEstArrive
