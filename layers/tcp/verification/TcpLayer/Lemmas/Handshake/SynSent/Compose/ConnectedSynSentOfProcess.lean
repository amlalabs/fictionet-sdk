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
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Compose.SynSentUnsentAckControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Compose.TakenArriveOblOfArriveOblOfSynSentEst
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.ArriveSynSentCrossing
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive.Records.ArriveSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.TakeGeneralSynSentSynAckText
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ConnectedSynSentOfRemainder
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Process.Step
import TcpLayer.Lemmas.Handshake.SynSent.Process.SynSentRemainderOf
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Abort.ArriveSynSentZeroMssSynAck
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Abort.CloseRelOfRecords
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.TakeWithCe

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopHandshakeSynSentZeroMss
open TcpLayerTopHandshakeSynSentZeroMssAbort
open TcpLayerTopHandshakeSynSentCrossingArrive
open TcpLayerTopHandshakeSynSentEstArrive
open TcpLayerTopHandshakeSynSentEstText
open TcpLayerTopHandshakeSynSentProcess
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentCompose

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- **Provable slice of `synSentUnsent`:** a non-`<RST>` `<ACK>` arriving for a
quiet unsent `SYN-SENT` row (`row.send.max ≤ row.send.iss`) with a full reset ring and `OwesPrepare`
leaves the segment offered (`.Untaken`) and advances the host and row
clocks. -/
theorem synSent_unsent_quiet_ack_arriveObl_with
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (owe : OwesPrepare (tcpTakes mem) s now)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowBumpAt mem laws config key s cs) s l h
      now (.Upward (.Transport proto dg)) := by
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  have finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
        else Tcp.take mem s net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
    intro r after take
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := r) addresses network datagram
      syns ceRead ?_ unicast
    cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using take
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have selectedFields := selected
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selectedFields
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have equivFields := equiv
  obtain ⟨_, _, _, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows, _⟩ := equivFields
  change start.clock = eff at startClock
  have startRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row start.rows slot = ok (some row) :=
    (startRows slot).trans rowRun
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, startRead⟩
  have startFind := TcpLayerTopDataTake.find_for_congr mem s start net _ _ startCount startRows _ find
  obtain ⟨_, backward, read, rowMut⟩ := laws.rows.1 start.rows slot
  rw [startRead] at read
  obtain rfl := ok_inj read
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let next : Tcp M Bf Rn Rw Ow := { start with rows := backward (some stepped) }
  obtain ⟨nextCount, nextRows⟩ := laws.rows.2.1 start.rows slot row backward rowMut stepped
  have update : SlotUpdate mem start next slot stepped := by
    refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
             deferred_mask := rfl, deferred_at := rfl, count := nextCount, other := ?_,
             at_row := ?_ }
    · intro j other
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backward (some stepped)) j = _
      rw [nextRows j, ite_eq_right other]
    · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backward (some stepped)) slot = _
      rw [nextRows slot, ite_eq_left rfl]
  have rows := hrows
  have notBefore := hnb
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected (by unfold ClosingTimerInactive; rw [state]; simp)).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected) clockLe
  have rowNow : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      rename_i notGt
      change ¬ row.now.val < eff.val at notGt
      omega
  have reportFlag : (row.reports.pending || start.reports_owed) = start.reports_owed := by
    cases h : start.reports_owed
    · have no := rel.host_queue.reports_owed_sound (reports.symm.trans h) slot row selected
      simp [no]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases h : start.advice_owed
    · have no := rel.host_queue.advice_owed_sound (advice.symm.trans h) slot row selected
      simp [no]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, next) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row backward
      rowMut wake (by rw [twFar]; simp) (by change row.state ≠ .Closed; simp [state])]
    simp only [rowNow, reportFlag, adviceFlag, stepped, next]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) :=
    TcpLayerStepClock.step_clock_at_clock mem startClock
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := wire.2.2.2.1
    rw [← wire.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  have segAdmitted : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact admitted
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have unaNext := ((rows.slot_wf slot row selected).connected tuple).una_le_next
  have := ((rows.slot_wf slot row selected).connected tuple).iss_min
  have := ((rows.slot_wf slot row selected).connected tuple).iss_le_una
  have nextMax := ((rows.slot_wf slot row selected).connected tuple).next_le_max
  have slotBounds := (rows.slot_wf slot row selected).connected tuple
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  have fullNext : next.owed_len = Slice.len ((owedLaw laws).view next.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, update.owed, update.owed_len, equiv.1, equiv.2.2.1]
    exact full
  have taken := take_general_syn_sent_unsent_ack_full mem start start next net bytes sy ce
    eff eff slot decoded sg stepped _ clockStart decode segRead segAdmitted startFind tick
    update.at_row state unaLimit unsent (by rw [flags]; exact noRst)
    (by rw [flags]; exact ackSet) ((owedLaw laws).as_ref next.owed) fullNext
  have arrive := finish .Untaken next (takeEq.trans taken)
  have control := synSent_unsent_ack_controlOnly (proto := proto) rel selected state unsent
    addresses network datagram decode segRead find (by rw [flags]; exact noRst)
    (by rw [flags]; exact ackSet)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  obtain ⟨clockRel, timing, onTime, reads1, rows1, nb1, due1⟩ := step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff event rel effVal
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ impossible => by simp [event] at impossible)
    (unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 (by simp [event]))
    (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
    (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs])
    hreads hrows hnb hdue
  obtain ⟨startRel, startRowsInv, startNb, startDue⟩ :=
    tcpTopRel_of_rowsEquiv_with equiv clockRel rows1 nb1 due1
  obtain ⟨nextRel, nextRowsInv, nextNb, nextDue⟩ :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with startRel reads1 startRowsInv startNb
      startDue startSelected update rfl rfl rowLe (by rw [startClock])
  exact ⟨.Done, next, arrive, trivial, Or.inr ⟨rfl, owe, control, [event],
    ⟨nextRel, reads1, nextRowsInv, nextNb, nextDue, update.count.trans startCount, slot, row, eff,
      selected, rowLe, fun j other => (update.other j other).trans (startRows j), update.at_row⟩,
    timing, onTime⟩⟩

theorem synSent_unsent_quiet_ack_arriveObl
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (owe : OwesPrepare (tcpTakes mem) s now)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowBump
    (synSent_unsent_quiet_ack_arriveObl_with rel owe full addresses network datagram decode unicast syns admitted find selected state unsent quiet noRst ackSet
      hreads hrows hnb hdue)

#print axioms synSent_unsent_quiet_ack_arriveObl_with

/-! ## Section 3: Unconditional zero-MSS full-reset-ring arm (`SynSentProcessGuard`) -/

/-- **Unconditional Arm 1 of `SynSentProcessGuard`:** a quiet sent `SYN-SENT`
row receiving a peer `<SYN>` or `<SYN,ACK>` (`SynSentProcessGuard`) that leaves
effective send MSS `0` while the reset ring is full (`s.owed_len = cap`) leaves
the packet offered (`.Untaken`) and advances the host and row clocks. -/
theorem arrive_synSent_zeroMss_full_reset_with
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes key).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowBumpAt mem laws config key s cs) s l h
      now (.Upward (.Transport proto dg)) := by
  obtain ⟨synSet, noRst, acceptable⟩ := proc
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  have finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
        else Tcp.take mem s net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
    intro r after take
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := r) addresses network datagram
      syns ceRead ?_ unicast
    cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using take
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have selectedFields := selected
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selectedFields
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have equivFields := equiv
  obtain ⟨owed, _, owedLen, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows, _⟩ :=
    equivFields
  change start.clock = eff at startClock
  have startRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row start.rows slot = ok (some row) :=
    (startRows slot).trans rowRun
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, startRead⟩
  have startFind := TcpLayerTopDataTake.find_for_congr mem s start net _ _ startCount startRows _ find
  obtain ⟨_, backward, read, rowMut⟩ := laws.rows.1 start.rows slot
  rw [startRead] at read
  obtain rfl := ok_inj read
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let next : Tcp M Bf Rn Rw Ow := { start with rows := backward (some stepped) }
  obtain ⟨nextCount, nextRows⟩ := laws.rows.2.1 start.rows slot row backward rowMut stepped
  have update : SlotUpdate mem start next slot stepped := by
    refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
             deferred_mask := rfl, deferred_at := rfl, count := nextCount, other := ?_,
             at_row := ?_ }
    · intro j other
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backward (some stepped)) j = _
      rw [nextRows j, ite_eq_right other]
    · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backward (some stepped)) slot = _
      rw [nextRows slot, ite_eq_left rfl]
  have rows := hrows
  have notBefore := hnb
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected (by unfold ClosingTimerInactive; rw [state]; simp)).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected) clockLe
  have rowNow : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      rename_i notGt
      change ¬ row.now.val < eff.val at notGt
      omega
  have reportFlag : (row.reports.pending || start.reports_owed) = start.reports_owed := by
    cases h : start.reports_owed
    · have no := rel.host_queue.reports_owed_sound (reports.symm.trans h) slot row selected
      simp [no]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases h : start.advice_owed
    · have no := rel.host_queue.advice_owed_sound (advice.symm.trans h) slot row selected
      simp [no]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, next) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row backward
      rowMut wake (by rw [twFar]; simp) (by change row.state ≠ .Closed; simp [state])]
    simp only [rowNow, reportFlag, adviceFlag, stepped, next]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) :=
    TcpLayerStepClock.step_clock_at_clock mem startClock
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := wire.2.2.2.1
    rw [← wire.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, wireAck, flags, _, _, _, _, stampsEq⟩ :=
    TcpLayerTopHandshakeRowSpecs.seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  have segAdmitted : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact admitted
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have unaNext := ((rows.slot_wf slot row selected).connected tuple).una_le_next
  have := ((rows.slot_wf slot row selected).connected tuple).iss_min
  have := ((rows.slot_wf slot row selected).connected tuple).iss_le_una
  have nextMax := ((rows.slot_wf slot row selected).connected tuple).next_le_max
  have slotBounds := (rows.slot_wf slot row selected).connected tuple
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
    change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
    rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
  have sgStamps : sg.stamps = decodedStamps decoded := stampsEq
  have legacyFalse : Tcp.row_would_owe_reset mem next slot sg = ok false := by
    obtain ⟨ack, lift, resetEq⟩ :=
      TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem next slot stepped sg
        update.at_row state unaLimit
    rw [wireAck] at lift
    rw [resetEq, flags, noRst]
    by_cases ackFlag : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · have hacc := acceptable ackFlag ack lift
      simp only [Bool.false_eq_true, ↓reduceIte, ackFlag]
      change ok ((((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsentAt row eff.val sg.stamps)) = ok false
      rw [time, sgStamps, hacc]
    · simp only [Bool.false_eq_true, ↓reduceIte, ackFlag]
  have zeroStepped : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss sg.stamps.isSome =
      ok 0#u64 := by
    have hst : sg.stamps.isSome = core.option.Option.is_some decoded.options.timestamps := by
      rw [stampsEq]
      cases decoded.options.timestamps <;> rfl
    rw [hst]
    exact zero
  have synFlagSpec : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true := by
    have h1 := TcpLayerArrive.has_syn sg.flags
    have hs : ((sg.flags &&& arrive.SYN) != 0#u8) = true := by rw [flags]; exact synSet
    rw [TcpLayerHas.has_eq, hs] at h1
    exact (ok_inj h1).symm
  have rstFlagSpec : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
    have h1 := TcpLayerArrive.has_rst sg.flags
    have hr : ((sg.flags &&& arrive.RST) != 0#u8) = false := by rw [flags]; exact noRst
    rw [TcpLayerHas.has_eq, hr] at h1
    exact (ok_inj h1).symm
  have coldTrue : Tcp.listen_syn_would_owe_reset mem next slot sg decoded.options.mss = ok true := by
    rw [TcpLayerTier1.syn_sent_syn_would_owe_reset_spec mem next slot stepped sg
      decoded.options.mss update.at_row state 0#u64 zeroStepped]
    simp [synFlagSpec, rstFlagSpec]
  have fullNext : next.owed_len = Slice.len ((owedLaw laws).view next.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, update.owed, update.owed_len, owed, owedLen]
    exact full
  have taken := TcpLayerTier1.take_general_reset_queue_full mem start start next net bytes sy ce
    eff eff slot decoded sg _ clockStart decode segRead segAdmitted startFind tick
    ((owedLaw laws).as_ref next.owed) fullNext false legacyFalse (fun _ => coldTrue)
  have arrive := finish .Untaken next (takeEq.trans taken)
  have control := synSent_sent_controlOnly (proto := proto) rel selected state sent
    addresses network datagram decode segRead find (by rw [flags]; exact noRst)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  obtain ⟨clockRel, timing, onTime, reads1, rows1, nb1, due1⟩ := step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff event rel effVal
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ impossible => by simp [event] at impossible)
    (unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 (by simp [event]))
    (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
    (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs])
    hreads hrows hnb hdue
  obtain ⟨startRel, startRowsInv, startNb, startDue⟩ :=
    tcpTopRel_of_rowsEquiv_with equiv clockRel rows1 nb1 due1
  obtain ⟨nextRel, nextRowsInv, nextNb, nextDue⟩ :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with startRel reads1 startRowsInv startNb
      startDue startSelected update rfl rfl rowLe (by rw [startClock])
  have owe := prepare (by rw [full]; exact rel.clock_inv.owed_cap_pos)
  exact ⟨.Done, next, arrive, trivial, Or.inr ⟨rfl, owe, control, [event],
    ⟨nextRel, reads1, nextRowsInv, nextNb, nextDue, update.count.trans startCount, slot, row, eff,
      selected, rowLe, fun j other => (update.other j other).trans (startRows j), update.at_row⟩,
    timing, onTime⟩⟩

theorem arrive_synSent_zeroMss_full_reset
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes key).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowBump
    (arrive_synSent_zeroMss_full_reset_with rel prepare addresses network datagram decode unicast syns admitted find selected state sent quiet proc zero full
      hreads hrows hnb hdue)

#print axioms arrive_synSent_zeroMss_full_reset_with

/-- Zero-duplication `TakenArriveObl` wrapper for
`TcpLayerTopHandshakeSynSentZeroMss.arrive_synSent_zeroMss_bare`. -/
theorem arrive_synSent_zeroMss_bare_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (guard : SynSentZeroBareGuard laws s row decoded)
    (stampsOff : row.agreed.stamps = .Off) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine arrive_synSent_zeroMss_bare rel target state sent quiet hpath ?_ stampsOff
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  obtain ⟨owed, owedStart, owedLen, _, _, _, _, _, _, _, _, startClock, startCount, startRows, _⟩ := equiv
  change start.clock = eff at startClock
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selected
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, (startRows slot).trans rowRun⟩
  have startFind : Tcp.find_for mem { start with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    TcpLayerTopDataTake.find_for_congr mem s { start with clock := eff } net _ _
      startCount startRows _ find
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have unaNext := ((rows.slot_wf slot row ⟨count, countRun, indexBound, rowRun⟩).connected tuple).una_le_next
  have nextMax := ((rows.slot_wf slot row ⟨count, countRun, indexBound, rowRun⟩).connected tuple).next_le_max
  have slotBounds := (rows.slot_wf slot row ⟨count, countRun, indexBound, rowRun⟩).connected tuple
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row ⟨count, countRun, indexBound, rowRun⟩ (by unfold ClosingTimerInactive; rw [state]; simp)).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row ⟨count, countRun, indexBound, rowRun⟩) clockLe
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  obtain ⟨_, receivedSwap, _, _, dataEq, _, _, _, _, textEq, stampsEq, _, _, _, _, _, _⟩ :=
    decode_received_ok_spec_facts decode segRead
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 receivedSwap dataEq textEq
    omega
  obtain ⟨noAck, noRst, synSet, zero, room⟩ := guard
  have zeroAt : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    rw [send_mss_for_frame, stampsEq, isSome_map]
    exact zero
  have geom := rel.clock_inv
  obtain ⟨after, rowsFinal, _, _, _, _, _, _, htg, hframe, hcnt, hatRow, hother, hq, _⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_zeroMss_bare
      mem laws start net bytes sy ce eff decode segRead (by rw [flags]; exact admitted)
      startFind startSelected state sent (by rw [startClock]; clock_max) rowLe wake
      (by rw [twFar]; simp) unaLimit textBound (by rw [flags]; exact noAck)
      (by rw [flags]; exact noRst) (by rw [flags]; exact synSet) zeroAt
      (by rw [owed]; exact geom.owed_cap_pos) (by rw [owed]; exact geom.owed_cap_ok)
      (by rw [owed, owedStart]; exact geom.owed_start_lt) (by rw [owed, owedLen]; exact room)
      stampsOff
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, after) := by
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := .Row slot)
      addresses network datagram syns ceRead ?_ unicast
    cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  refine takenArriveObl_of_arriveObl_of_queued_reset rel harr
    (by rw [hq.2.1, owedLen]) ?_ hobl
  intro i r ends seqNo tos hop ts_p ts_v ts_e hslot_i hreset_i
  obtain ⟨n, hn, hlt, hr⟩ := hslot_i
  by_cases hi : i = slot
  · subst hi
    have hrEq : r = row := slot_row_eq ⟨n, hn, hlt, hr⟩ ⟨count, countRun, indexBound, rowRun⟩
    subst hrEq
    refine ⟨{ r with now := eff, owes := true },
      ⟨n, by rw [hframe]; exact hcnt.trans (startCount.trans hn), hlt,
        by rw [hframe]; exact hatRow⟩, rfl, hreset_i⟩
  · refine ⟨r,
      ⟨n, by rw [hframe]; exact hcnt.trans (startCount.trans hn), hlt,
        by rw [hframe]; exact (hother i hi).trans ((startRows i).trans hr)⟩, rfl, hreset_i⟩

/-- Zero-duplication `TakenArriveObl` wrapper for
`TcpLayerTopHandshakeSynSentZeroMssAbort.arrive_synSent_zeroMss_synAck`. -/
theorem arrive_synSent_zeroMss_synAck_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (guard : SynSentZeroSynAckGuard laws s ((tcpHostForm config.receive_bytes key).clock l now) row decoded) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine arrive_synSent_zeroMss_synAck rel target state sent quiet hpath ?_
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  obtain ⟨owed, owedStart, owedLen, _, _, _, _, _, _, _, _, startClock, startCount, startRows, _⟩ := equiv
  change start.clock = eff at startClock
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selected
  have selected' : SlotSome mem s slot row := ⟨count, countRun, indexBound, rowRun⟩
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, (startRows slot).trans rowRun⟩
  have startFind : Tcp.find_for mem { start with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    TcpLayerTopDataTake.find_for_congr mem s { start with clock := eff } net _ _
      startCount startRows _ find
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have unaNext := ((rows.slot_wf slot row selected').connected tuple).una_le_next
  have nextMax := ((rows.slot_wf slot row selected').connected tuple).next_le_max
  have slotBounds := (rows.slot_wf slot row selected').connected tuple
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  have sameUna : row.send.una = row.send.iss :=
    (rows.syn_una_iss_sync slot row selected' tuple).1 (Or.inl state)
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected' (by unfold ClosingTimerInactive; rw [state]; simp)).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected') clockLe
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segRead, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  obtain ⟨_, _, _, _, _, _, _, _, _, _, stampsEq, _, _, _, _, _, _⟩ :=
    decode_received_ok_spec_facts decode segRead
  obtain ⟨ackSet, noRst, synSet, acceptable, zero, room⟩ := guard
  have zeroAt : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    rw [send_mss_for_frame, stampsEq, isSome_map]
    exact zero
  have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
    change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
    rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
  have geom := rel.clock_inv
  obtain ⟨after, closed, rowsFinal, _, _, _, _, _, _, resetRun, _, htg, hframe, hcnt, hatRow, hother, hq, _⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_zeroMss_synAck
      mem laws start net bytes sy ce eff decode segRead (by rw [flags]; exact admitted)
      startFind startSelected state sent (by rw [startClock]; clock_max) rowLe wake
      (by rw [twFar]; simp) unaLimit sameUna (by rw [flags]; exact ackSet)
      (by rw [flags]; exact noRst) (by rw [flags]; exact synSet)
      (fun ack' lift' => by
        rw [ackBits] at lift'
        change (((ack' <= row.send.iss) || (ack' > row.send.max)) ||
          TcpEffect.echoesUnsentAt row eff.val sg.stamps) = false
        rw [time, stampsEq]
        exact acceptable ack' lift') zeroAt
      (by rw [owed]; exact geom.owed_cap_pos) (by rw [owed]; exact geom.owed_cap_ok)
      (by rw [owed, owedStart]; exact geom.owed_start_lt) (by rw [owed, owedLen]; exact room)
  obtain ⟨cm, resetRun0, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := eff, owes := true }
    (by show row.state ≠ .SynReceived; rw [state]; intro h0; cases h0)
  have hclosedEq := ok_inj (resetRun.symm.trans resetRun0)
  have hclosedGen : closed.generation = row.generation := by rw [hclosedEq]
  have hclosedReset : closed.reset = row.reset := by rw [hclosedEq]
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, after) := by
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := .Row slot)
      addresses network datagram syns ceRead ?_ unicast
    cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  refine takenArriveObl_of_arriveObl_of_queued_reset rel harr
    (by rw [hq.2.1, owedLen]) ?_ hobl
  intro i r ends seqNo tos hop ts_p ts_v ts_e hslot_i hreset_i
  obtain ⟨n, hn, hlt, hr⟩ := hslot_i
  by_cases hi : i = slot
  · subst hi
    have hrEq : r = row := slot_row_eq ⟨n, hn, hlt, hr⟩ selected'
    subst hrEq
    refine ⟨closed,
      ⟨n, by rw [hframe]; exact hcnt.trans (startCount.trans hn), hlt,
        by rw [hframe]; exact hatRow⟩,
      by unfold slotRecordId; rw [hclosedGen],
      by rw [hclosedReset]; exact hreset_i⟩
  · refine ⟨r,
      ⟨n, by rw [hframe]; exact hcnt.trans (startCount.trans hn), hlt,
        by rw [hframe]; exact (hother i hi).trans ((startRows i).trans hr)⟩, rfl, hreset_i⟩

/-- Zero-duplication `TakenArriveObl` wrapper for
`TcpLayerTopHandshakeSynSentCrossingArrive.arrive_synSent_crossing`. -/
theorem arrive_synSent_crossing_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (guard : SynSentCrossingGuard mem row decoded)
    (rowOk : CrossingRowOk) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine arrive_synSent_crossing H target state sent quiet ?_ rowOk
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, startClock, startCount, startRows, _⟩ := equiv
  change start.clock = eff at startClock
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selected
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, (startRows slot).trans rowRun⟩
  have startFind : Tcp.find_for mem { start with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    TcpLayerTopDataTake.find_for_congr mem s { start with clock := eff } net _ _
      startCount startRows _ find
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have hwf := (rows.slot_wf slot row ⟨count, countRun, indexBound, rowRun⟩).connected tuple
  have unaNext := hwf.una_le_next
  have nextMax := hwf.next_le_max
  have maxLimit := hwf.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have hshift : row.agreed.receive_shift.val ≤ 14 := hwf.receive_shift_le
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row ⟨count, countRun, indexBound, rowRun⟩ (by unfold ClosingTimerInactive; rw [state]; simp)).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row ⟨count, countRun, indexBound, rowRun⟩) clockLe
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  obtain ⟨_, _, _, _, _, _, _, _, _, _, stampsEq, _, _, _, _, _, _⟩ :=
    decode_received_ok_spec_facts decode segRead
  obtain ⟨noAck, noRst, synSet, v, room0, pos⟩ := guard
  have roomAt : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [send_mss_for_frame, stampsEq, isSome_map]
    exact room0
  obtain ⟨afterRow, rowsFinal, hArrRow, htg, hcnt, hatRow, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.take_general_synSent_crossing
      mem laws start net bytes sy ce eff decode segRead (by rw [flags]; exact admitted)
      startFind startSelected state sent (by rw [startClock]; clock_max) rowLe wake
      (by rw [twFar]; simp) unaLimit (by rw [flags]; exact noAck)
      (by rw [flags]; exact noRst) (by rw [flags]; exact synSet) roomAt pos hshift
  obtain ⟨afterRow', hArrRow', hst', hgen', _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v
      (by rw [flags]; exact noAck) (by rw [flags]; exact noRst) (by rw [flags]; exact synSet)
      roomAt pos hshift
  rw [hArrRow] at hArrRow'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hArrRow')
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { start with
      clock := eff
      rows := rowsFinal
      reports_owed := afterRow.reports.pending || (row.reports.pending || start.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || start.advice_owed }
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, afterHost) := by
    refine takes_arrive_of_take_with_ce mem s afterHost now proto dg (r := .Row slot)
      addresses network datagram syns ceRead ?_ unicast
    cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  have afterSlot : SlotSome mem afterHost slot afterRow :=
    ⟨count, hcnt.trans (startCount.trans countRun), indexBound, hatRow⟩
  exact takenArriveObl_of_arriveObl_of_synSent_crossing rel
    ⟨count, countRun, indexBound, rowRun⟩ state sent harr afterSlot hst' hgen' hobl

/-- Deterministic native host step for any `<SYN,ACK>` with acceptable ACK, no
RST, and nonzero effective send MSS (`v ≠ 0#u64`), covering BOTH bare `<SYN,ACK>`
(`Textual sg = false`) and textual `<SYN,ACK>` (`Textual sg = true`): leaves slot
`slot` in `.Established` or `.CloseWait` at the same `generation`. -/
private theorem synAck_native_after_est
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn} {v : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true)
    (goodAll : ∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
      (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsentAt row ((tcpHostForm config.receive_bytes key).clock l now)
          (decodedStamps decoded)) = false)
    (room0 : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok v)
    (pos : v ≠ 0#u64)
    (facts : SynSentFactsOk) :
    ∃ (afterHost : Tcp M Bf Rn Rw Ow) (afterRow : conn.Conn Bf Rn),
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, afterHost) ∧
      SlotSome mem afterHost slot afterRow ∧
      (afterRow.state = .Established ∨ afterRow.state = .CloseWait) ∧
      afterRow.generation = row.generation := by
  have rel := H.toRel
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, startClock, startCount, startRows, _⟩ := equiv
  change start.clock = eff at startClock
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selected
  have selected' : SlotSome mem s slot row := ⟨count, countRun, indexBound, rowRun⟩
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, (startRows slot).trans rowRun⟩
  have startFind : Tcp.find_for mem { start with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    TcpLayerTopDataTake.find_for_congr mem s { start with clock := eff } net _ _
      startCount startRows _ find
  obtain ⟨cs, reads, rows, notBefore, _, records⟩ := H.witness_records
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected' tuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  have far : row.incarnation.recv_cold.early_fin = seq.FAR :=
    (facts rel reads rows records selected' state sent list matched).1.early_far
  have hwfRing := (rows.slot_wf slot row selected').recv_ring
  have hwf := (rows.slot_wf slot row selected').connected tuple
  have unaNext := hwf.una_le_next
  have nextMax := hwf.next_le_max
  have maxLimit := hwf.max_lt_limit
  have hshift := hwf.receive_shift_le
  have rttValid := hwf.config_valid
  have rttBounded := hwf.estimate_bounded
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  obtain ⟨rfin0, _, maxBound, _, early0⟩ := (rows.pre_sync_clean slot row selected').2.2 state
  have una := (rows.syn_una_iss_sync slot row selected' tuple).1 (Or.inl state)
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected' (by unfold ClosingTimerInactive; rw [state]; simp)).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected') clockLe
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segRead, _, ackBits, flags, _, _, atEq, textEq, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  obtain ⟨_, receivedSwap, _, _, dataEq, _, _, _, _, textLen, stampsEq, _, _, _, _, _, _⟩ :=
    decode_received_ok_spec_facts decode segRead
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 receivedSwap dataEq textLen
    omega
  have hfit : sg.at.val + sg.text.val ≤ bytes.length := by
    rw [atEq, textEq]; omega
  have roomAt : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [send_mss_for_frame, stampsEq, isSome_map]
    exact room0
  have roomAll : ∀ w, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok w → w ≠ 0#u64 := by
    intro w hw
    rw [roomAt] at hw
    obtain rfl := ok_inj hw
    exact pos
  have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
    change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
    rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
  obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  obtain ⟨good, echoOff⟩ := Bool.or_eq_false_iff.mp
    (goodAll ack (by rw [← ackBits]; exact lifted))
  have echoOffAt : TcpEffect.echoesUnsent { row with now := eff } sg.stamps = false := by
    change TcpEffect.echoesUnsentAt row eff.val sg.stamps = false
    rw [time, stampsEq]; exact echoOff
  have accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    have hgood := good
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
    change (¬ ack.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ack.val at hgood
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val
    rw [una]
    omega
  obtain ⟨afterRow, rowsFinal, hArrRow, htg, hcnt, hatRow, -⟩ :
      ∃ (after : conn.Conn Bf Rn) (rows_final : Rw),
        arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded.options.mss
          decoded.options.window_scale decoded.options.sack_permitted sg bytes
          row.agreed.receive_shift = ok (.None, after) ∧
        Tcp.take_general mem start net bytes sy ce eff =
          ok (.Row slot, { start with
            clock := eff
            rows := rows_final
            reports_owed := after.reports.pending || (row.reports.pending || start.reports_owed)
            advice_owed := row.retrans.negative_advice_owed || start.advice_owed }) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count start.rows ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final slot = ok (some after) ∧
        ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row start.rows j := by
    by_cases htex : Textual sg = true
    · exact TcpLayerTopHandshakeSynSentEstText.take_general_synSent_synAck_text
        mem laws (bufLaw laws) (runsLaw laws) start net bytes sy ce eff decode segRead
        (by rw [flags]; exact admitted) startFind startSelected state sent
        (by rw [startClock]; clock_max) rowLe wake (by rw [twFar]; simp) unaLimit
        (by rw [flags]; exact ackSet) lifted good echoOffAt accepts (by rw [flags]; exact noRst)
        (by rw [flags]; exact synSet) roomAt pos hshift rttValid rttBounded rfin0 early0
        far hwfRing textBound hfit htex
    · exact TcpLayerTopHandshakeSynSentEstRow.take_general_synSent_synAck_bare
        mem laws (bufLaw laws) start net bytes sy ce eff decode segRead
        (by rw [flags]; exact admitted) startFind startSelected state sent
        (by rw [startClock]; clock_max) rowLe wake (by rw [twFar]; simp) unaLimit
        (by rw [flags]; exact ackSet) lifted good echoOffAt accepts (by rw [flags]; exact noRst)
        (by rw [flags]; exact synSet) roomAt pos hshift rttValid rttBounded hwfRing.2.1
        (Bool.eq_false_iff.mpr htex)
  obtain ⟨-, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, _, _, hagree,
    hmasked, hack1, hacked, hoffered, -, -, -, -, -, hAfter⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      ack (by rw [flags]; exact ackSet) lifted good echoOffAt accepts (by rw [flags]; exact noRst)
      (by rw [flags]; exact synSet) roomAll hshift rfin0 early0 far hwfRing textBound hfit hArrRow
  obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, o_gen, _, _, _⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg row.agreed.receive_shift ack hshift lifted
      hheard hagree hmasked hack1 rfl hacked hoffered
  have hst' : afterRow.state = .Established ∨ afterRow.state = .CloseWait := by
    rcases hAfter.state with h1 | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hgen' : afterRow.generation = row.generation := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hAfter.shape
    exact o_gen
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { start with
      clock := eff
      rows := rowsFinal
      reports_owed := afterRow.reports.pending || (row.reports.pending || start.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || start.advice_owed }
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, afterHost) := by
    refine takes_arrive_of_take_with_ce mem s afterHost now proto dg (r := .Row slot)
      addresses network datagram syns ceRead ?_ unicast
    cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  have afterSlot : SlotSome mem afterHost slot afterRow :=
    ⟨count, hcnt.trans (startCount.trans countRun), indexBound, hatRow⟩
  exact ⟨afterHost, afterRow, harr, afterSlot, hst', hgen'⟩

/-- Zero-duplication `TakenArriveObl` wrapper for
`TcpLayerTopHandshakeSynSentEstArrive.arrive_synSent_synAck_bare`. -/
theorem arrive_synSent_synAck_bare_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (guard : SynSentSynAckBareGuard mem ((tcpHostForm config.receive_bytes key).clock l now) row decoded bytes)
    (facts : SynSentFactsOk)
    (react : SynAckReactOk) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine arrive_synSent_synAck_bare H target state sent quiet ?_ facts react
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ackSet, noRst, synSet, goodAll, ⟨v, room0, pos⟩, _⟩ := guard
  obtain ⟨afterHost, afterRow, harr, afterSlot, hst', hgen'⟩ :=
    synAck_native_after_est H addresses network datagram decode unicast syns admitted find
      selected state sent quiet ackSet noRst synSet goodAll room0 pos facts
  exact takenArriveObl_of_arriveObl_of_synSent_est rel selected state sent harr afterSlot
    hst' hgen' hobl

/-- Zero-duplication `TakenArriveObl` wrapper for `SynAckTextArriveOk`
(textual `<SYN,ACK>` with URG, text, or FIN). -/
theorem arrive_synSent_synAck_text_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (guard : SynSentSynAckTextGuard mem ((tcpHostForm config.receive_bytes key).clock l now) row decoded bytes)
    (facts : SynSentFactsOk)
    (text : SynAckTextArriveOk) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    refine text H target state sent quiet ?_
    intro proto' dg' src' dst' net' bytes' decoded' hb haddr' hnet' hdg' hdec'
    have hdgEq : dg' = dg := by cases hb; rfl
    subst dg'
    rw [addresses] at haddr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr')
    rw [network] at hnet'; obtain rfl := Option.some.inj (ok_inj hnet')
    rw [datagram] at hdg'; obtain rfl := ok_inj hdg'
    rw [decode] at hdec'
    have hdecEq : decoded = decoded' := by have eq := ok_inj hdec'; cases eq; rfl
    subst decoded'
    exact guard
  obtain ⟨ackSet, noRst, synSet, goodAll, ⟨v, room0, pos⟩, _⟩ := guard
  obtain ⟨afterHost, afterRow, harr, afterSlot, hst', hgen'⟩ :=
    synAck_native_after_est H addresses network datagram decode unicast syns admitted find
      selected state sent quiet ackSet noRst synSet goodAll room0 pos facts
  exact takenArriveObl_of_arriveObl_of_synSent_est rel selected state sent harr afterSlot
    hst' hgen' hobl

/-- Combined `TakenArriveObl` for any nonzero-MSS `<SYN,ACK>` (`SynSent → Established / CloseWait`),
splitting on `Textual sg` between `arrive_synSent_synAck_bare_taken` and
`arrive_synSent_synAck_text_taken`. -/
theorem arrive_synSent_synAck_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn} {v : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes key).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true)
    (room0 : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok v)
    (pos : v ≠ 0#u64) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨synSet, noRst, acceptable⟩ := proc
  by_cases bare : ∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → Textual sg = false
  · exact arrive_synSent_synAck_bare_taken H addresses network datagram decode unicast syns
      admitted find selected state sent quiet
      ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, room0, pos⟩, bare⟩ facts react
  · have textual : ∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → Textual sg = true := by
      intro sg segRead
      cases plain : Textual sg
      · exfalso
        apply bare
        intro sg' segRead'
        obtain rfl := ok_inj (segRead.symm.trans segRead')
        exact plain
      · rfl
    exact arrive_synSent_synAck_text_taken H addresses network datagram decode unicast syns
      admitted find selected state sent quiet
      ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, room0, pos⟩, textual⟩ facts text

/-! ## Section 4: Taken `SynSentProcessGuard` dispatcher, `takenEmpty`, and `connected_synSent_of_process` -/

/-- Abstract bundle of taken-arrival inputs for the 4 non-full `SynSentProcessGuard` arms. -/
structure SynSentComposeInputs
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  /-- Path MSS floor for a `SYN-SENT` row (leaves room past the 12-byte Timestamps option). -/
  pathRoom : PathRoomOk mem laws config key
  /-- Per-slot `ProcRowOk` for a crossing `<SYN>` (`SynSent → SynReceived`). -/
  crossingRowOk : CrossingRowOk
  /-- Zero-MSS `<SYN,ACK>` with room in the reset ring (`s.owed_len < cap`):
  resets the row and queues `<SEQ=SEG.ACK><CTL=RST>`. -/
  zeroMssSynAck : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR) →
    SynSentProcessGuard row ((tcpHostForm config.receive_bytes key).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) →
    ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true →
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64 →
    s.owed_len.val < ((owedLaw laws).view s.owed).length →
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))
  /-- Nonzero-MSS `<SYN,ACK>` (`SynSent → Established` / `CloseWait`). -/
  synAckEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn) (v : U64),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR) →
    SynSentProcessGuard row ((tcpHostForm config.receive_bytes key).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) →
    ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true →
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok v →
    v ≠ 0#u64 →
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))
  /-- A sent `SYN-SENT` row of a host of the carried relation has no Timestamps in use. -/
  stampsOff : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    row.agreed.stamps = .Off

/-- Constructs `SynSentComposeInputs` from the 5 canonical named inputs of
`TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process`. -/
theorem synSentComposeInputs_of_process
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk) :
    SynSentComposeInputs mem laws config key where
  pathRoom := pathRoom
  crossingRowOk := crossingOk
  zeroMssSynAck := fun _ _ _ _ _ _ _ _ _ _ H addresses network datagram decode unicast syns
      admitted find selected state sent quiet proc ackSet zero room =>
    arrive_synSent_zeroMss_synAck_taken H.toRel addresses network datagram decode unicast syns
      admitted find selected state sent quiet (pathRoom H selected state)
      ⟨ackSet, proc.2.1, proc.1, proc.2.2 ackSet, zero, room⟩
  synAckEst := fun _ _ _ _ _ _ _ _ _ _ _ rel addresses network datagram decode unicast syns
      admitted find selected state sent quiet proc ackSet room0 pos =>
    arrive_synSent_synAck_taken rel facts react text addresses network datagram decode unicast
      syns admitted find selected state sent quiet proc ackSet room0 pos
  stampsOff := fun H selected state sent =>
    TcpLayerTopHandshakeSynSentProcess.stampsOff_of_plus facts H selected state sent

/-- **4-arm taken `SynSentProcessGuard` dispatcher (non-full reset ring):**
when `s.owed_len.val < cap` (in particular when `s.owed_len.val = 0`), every
quiet sent `SYN-SENT` arrival satisfying `SynSentProcessGuard` is taken
(`TakenArriveObl`). -/
theorem arrive_synSent_process_taken_of_arms
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (inputs : SynSentComposeInputs mem laws config key)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes key).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded)) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨v, hv⟩ := send_mss_for_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps)
  by_cases hzero : v = 0#u64
  · subst hzero
    by_cases hack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · exact inputs.zeroMssSynAck proto dg src dst net bytes decoded sy slot row H
        addresses network datagram decode unicast syns admitted find selected state sent quiet
        proc hack hv hroom
    · exact arrive_synSent_zeroMss_bare_taken rel addresses network datagram decode unicast syns
        admitted find selected state sent quiet (inputs.pathRoom H selected state)
        ⟨Bool.eq_false_iff.mpr hack, proc.2.1, proc.1, hv, hroom⟩
        (inputs.stampsOff H selected state sent)
  · by_cases hack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · exact inputs.synAckEst proto dg src dst net bytes decoded sy slot row v H
        addresses network datagram decode unicast syns admitted find selected state sent quiet
        proc hack hv hzero
    · exact arrive_synSent_crossing_taken H addresses network datagram decode unicast syns
        admitted find selected state sent quiet
        ⟨Bool.eq_false_iff.mpr hack, proc.2.1, proc.1, v, hv, hzero⟩ inputs.crossingRowOk

/-- Concrete 4-arm taken `SynSentProcessGuard` dispatcher directly from the 5
canonical named inputs of `TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process`. -/
theorem arrive_synSent_process_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes key).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded)) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arrive_synSent_process_taken_of_arms H hroom
    (synSentComposeInputs_of_process pathRoom crossingOk facts react text)
    addresses network datagram decode unicast syns admitted find selected state sent quiet proc

/-- **`takenEmpty` (`SynSentDueInputs.processTakenEmptyQueue`) on a ticked host
carrying `TcpTopInvPlus`:** after a due-timer tick that leaves `after.owed_len.val = 0`, the reset ring has
room (`0 < cap`), so `arrive_synSent_process_taken` discharges the post-tick
taken continuation directly from `pathRoom`, `crossingOk`, `facts`, `react`, and
`text`. -/
theorem takenEmpty_of_process
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {now : U64} {h : List LayerEv}
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn)
    (empty : after.owed_len.val = 0)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key after l' h)
    (clock : after.clock = effNow s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem after slot current)
    (state : current.state = .SynSent)
    (_currentNow : current.now = effNow s now)
    (sent : current.send.iss.val < current.send.max.val)
    (quiet : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR))
    (process : SynSentProcessGuard current (effNow s now).val
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded)) :
    TakenArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg)) := by
  have clockEq : (tcpHostForm config.receive_bytes key).clock l' (effNow s now) =
      (effNow s now).val := by
    change max (Machines.callTime (effNow s now)) ((tcpHostForm config.receive_bytes key).latest l') = _
    rw [← H.toRel.clock_inv.clock_eq, clock]; clock_max
  have room : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
    rw [empty]; exact H.toRel.clock_inv.owed_cap_pos
  exact arrive_synSent_process_taken H room pathRoom crossingOk facts react text
    addresses network datagram decode unicast syns admitted find selected state sent
    (by rw [clockEq]; exact quiet) (by rw [clockEq]; exact process)

/-- **Top `SYN-SENT` composer (`connected_synSent_of_process`):** connects
`TcpLayerTopHandshakeSynSentFolded.connected_synSent_of_remainder` directly to
`TcpLayerTopHandshakeSynSentProcess.synSentRemainder_of` with
`prepare`/`prepareAfter` discharged from `prepareTotal`; the two post-tick
continuations are named (`SynSentAfterTickOk`). Matches `TcpLayerTopAssemblyDischarges.connected_synSent_live`'s
conclusion (unfolded `ConnectedHandshakeArrival ... .SynSent`) verbatim. -/
theorem connected_synSent_of_process
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row (effNow s now))
    (afterTick : TcpLayerTopHandshakeSynSentProcess.SynSentAfterTickOk mem laws config key s h now)
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    (stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now H.toRel pos (prepareTotal now H.toRel)
  have prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopRel mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now) :=
    fun {after _} hRel hpos =>
      TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        (effNow s now) hRel hpos (prepareTotal (effNow s now) hRel)
  exact connected_synSent_of_remainder H.toRel prepare
    (TcpLayerTopHandshakeSynSentProcess.synSentRemainder_of H prepare unsent tickInputs
      prepareAfter afterTick pathRoom crossingOk facts react text stampsOff)
    stampsOff

#print axioms synSent_unsent_quiet_ack_arriveObl
#print axioms arrive_synSent_zeroMss_bare_taken
#print axioms arrive_synSent_zeroMss_synAck_taken
#print axioms arrive_synSent_crossing_taken
#print axioms arrive_synSent_synAck_bare_taken
#print axioms arrive_synSent_synAck_text_taken
#print axioms arrive_synSent_synAck_taken
#print axioms synSentComposeInputs_of_process
#print axioms arrive_synSent_process_taken_of_arms
#print axioms arrive_synSent_process_taken
#print axioms takenEmpty_of_process
#print axioms connected_synSent_of_process

end TcpLayerTopHandshakeSynSentCompose
