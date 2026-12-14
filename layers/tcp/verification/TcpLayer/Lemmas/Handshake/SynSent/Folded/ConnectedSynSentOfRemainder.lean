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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Tier1.TakeGeneralResetQueueFull
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1 controlOnly_of_row_would_owe_reset)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentFolded

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Backpressure on an invalid ACK that needs a reset leaves the packet offered
and advances both the host and selected SYN-SENT row clocks. -/
theorem arrive_synSent_full_reset_with
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (guard : QuietSynSentFullReset laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      row decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (TcpLayerTopArriveOver.RowBumpAt mem laws config key cookieKey deviceMtu s cs) s l h
      now (.Upward (.Transport proto dg)) := by
  obtain ⟨full, sent, quiet, ackSet, noRst, badAck⟩ := guard
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  -- The SYN-SENT row reads no MTU, whatever the segment's flags.
  have route : TcpLayerArriveSynMtu.CeRoute mem s now (.Upward (.Transport proto dg)) :=
    TcpLayerArriveSynMtu.ceRoute_of_row rel
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
        syns, admitted, find, selected, rfl⟩
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) quiet
      (by unfold ClosingTimerInactive; rw [state]; simp)
  have finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
        else Tcp.take mem s net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
    intro r after take
    refine TcpLayerArriveSynMtu.takes_arrive_of_ceRoute route addresses network datagram syns ceRead
      (r := r) ?_ unicast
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
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (find.symm.trans found))
    obtain ⟨_, _, _, read⟩ := atRow
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (rowRun.symm.trans read))
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_read find rowRun (by simp [state])) wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have effEq := (Prod.mk.inj (TcpLayerArrive.ok_inj (actualClock.symm.trans clock))).1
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
  obtain rfl := TcpLayerArrive.ok_inj read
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
    have time : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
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
  have nextMax := ((rows.slot_wf slot row selected).connected tuple).next_le_max
  have slotBounds := (rows.slot_wf slot row selected).connected tuple
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  have time : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
    rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
  have sgStamps : sg.stamps = decodedStamps decoded := stampsEq
  have willReset : Tcp.row_would_owe_reset mem next slot sg = ok true := by
    obtain ⟨ack, lift, resetEq⟩ :=
      TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem next slot stepped sg
        update.at_row state unaLimit
    rw [wireAck] at lift
    rw [resetEq, flags, noRst, ackSet]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change ok ((((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row eff.val sg.stamps)) = ok true
    rw [time, sgStamps, badAck ack lift]
  have control := TcpLayerTopHandshakeSynSentDue.synSent_sent_controlOnly (proto := proto)
    rel selected state sent addresses network datagram decode segRead find
    (by rw [flags]; exact noRst)
  have fullNext : next.owed_len = Slice.len ((owedLaw laws).view next.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, update.owed, update.owed_len, owed, owedLen]
    exact full
  have notTimeWait : stepped.incarnation.state ≠ .TimeWait := by
    change row.state ≠ .TimeWait
    rw [state]
    exact conn.State.noConfusion
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem next slot net decoded.fields.source_port
    decoded.fields.destination_port sg decoded.options.mss 0#u32 stepped update.at_row notTimeWait
  have taken := TcpLayerTier1.take_general_reset_queue_full (row := stepped) (read := update.at_row) mem start start next net bytes sy ce
    eff eff slot decoded sg _ clockStart decode segRead segAdmitted startFind tick
    (TcpEffect.rowSynOffer stepped sg) none handoff
    ((owedLaw laws).as_ref next.owed) fullNext true willReset (fun impossible => by cases impossible)
  have arrive := finish .Untaken next (takeEq.trans taken)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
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

theorem arrive_synSent_full_reset
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (guard : QuietSynSentFullReset laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      row decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded)) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowBump
    (arrive_synSent_full_reset_with rel prepare addresses network datagram decode unicast syns admitted find selected state guard
      hreads hrows hnb hdue)

#print axioms arrive_synSent_full_reset_with

private theorem quiet_synSent_partition
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {time : Nat} {flags : U8} {wireAck : U32} {stamps : Option (U32 × U32)}
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR))
    (unaBound : row.send.una.val < 2 ^ 62)
    (capacity : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    QuietSynSentNonProcess laws s time row flags wireAck stamps ∨
      QuietSynSentFullReset laws s time row flags wireAck stamps ∨
      SynSentProcessGuard row time flags wireAck stamps := by
  have withoutReset (noRst : ((flags &&& arrive.RST) != 0#u8) = false)
      (acceptable : ((flags &&& arrive.ACK) != 0#u8) = true →
        ∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
          (((ack <= row.send.iss) || (ack > row.send.max)) ||
            TcpEffect.echoesUnsentAt row time stamps) = false) :
      QuietSynSentNonProcess laws s time row flags wireAck stamps ∨
        QuietSynSentFullReset laws s time row flags wireAck stamps ∨
        SynSentProcessGuard row time flags wireAck stamps := by
    by_cases syn : ((flags &&& arrive.SYN) != 0#u8) = true
    · exact Or.inr (Or.inr ⟨syn, noRst, acceptable⟩)
    · refine Or.inl ⟨sent, quiet, .dropSilent, Or.inl (Bool.eq_false_iff.mpr syn), ?_⟩
      intro ackFlag ack lift
      exact (acceptable ackFlag ack lift).trans noRst.symm
  by_cases ackSet : ((flags &&& arrive.ACK) != 0#u8) = true
  · obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una wireAck unaBound)
    have check : ∀ picked, seq.lift_seq row.send.una wireAck = ok picked →
        (((picked <= row.send.iss) || (picked > row.send.max)) ||
          TcpEffect.echoesUnsentAt row time stamps) =
        (((ack <= row.send.iss) || (ack > row.send.max)) ||
          TcpEffect.echoesUnsentAt row time stamps) := by
      intro picked cameFrom
      obtain rfl := TcpLayerArrive.ok_inj (cameFrom.symm.trans lifted)
      rfl
    by_cases bad : (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsentAt row time stamps) = true
    · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
          fun _ picked native => (check picked native).trans (bad.trans rstSet.symm)⟩
      · have reply : SynSentReplyResetGuard row time flags wireAck stamps :=
          ⟨ackSet, Bool.eq_false_iff.mpr rstSet, fun picked native => (check picked native).trans bad⟩
        by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
        · exact Or.inl ⟨sent, quiet, .replyRst, reply, room⟩
        · have full : s.owed_len.val = ((owedLaw laws).view s.owed).length :=
            Nat.le_antisymm capacity (Nat.le_of_not_gt room)
          exact Or.inr (Or.inl ⟨full, sent, quiet, reply⟩)
    · have acceptable := fun picked native => (check picked native).trans (Bool.eq_false_iff.mpr bad)
      by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .reset, ackSet, rstSet, acceptable⟩
      · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun _ => acceptable)
  · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
    · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
        fun ackFlag => False.elim (ackSet ackFlag)⟩
    · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun ackFlag => False.elim (ackSet ackFlag))

/-- SYN-SENT arrivals with an unsent SYN, due work, or a peer SYN to process. -/
def SynSentRemainder (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    (row.send.max.val ≤ row.send.iss.val ∨
      (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
        row.timers.wake < seq.FAR) ∨
      SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded)) →
    TcpEffect.V6Device net deviceMtu →
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))

/-- Select the checked SYN-SENT nonprocessing branch from the dispatcher inputs and pass the
complement, with the same source equations, to the other SYN-SENT leaves, using a host-local
`stampsOff` proof on the current state `s`. -/
theorem connected_synSent_of_remainder_stamps
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (remainder : SynSentRemainder mem laws config key cookieKey deviceMtu s l h now)
    (stampsOff : ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      row.agreed.stamps = .Off) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  classical
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state v6ev
  have continueWith := fun case => remainder proto dg src dst net bytes decoded sy slot row
    addresses network datagram decode unicast syns ignore find selected state case v6ev
  by_cases sent : row.send.iss.val < row.send.max.val
  case neg => exact continueWith (Or.inl (Nat.le_of_not_gt sent))
  by_cases due : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR
  · exact continueWith (Or.inr (Or.inl due))
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have unaNext := ((rows.slot_wf slot row selected).connected tuple).una_le_next
  have nextMax := ((rows.slot_wf slot row selected).connected tuple).next_le_max
  have limitBound := ((rows.slot_wf slot row selected).connected tuple).max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaBound : row.send.una.val < 2 ^ 62 := by rw [limit] at limitBound; omega
  rcases quiet_synSent_partition sent due unaBound rel.clock_inv.owed_len_le
      (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment)
      (stamps := decodedStamps decoded) with quiet | full | process
  · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
    have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
        syns, ignore, find, selected, rfl⟩
    obtain ⟨action, outcome⟩ := quiet.2.2
    refine arrive_synSent_quiet_of_stampsOff (outcome := action) rel target state quiet.1 quiet.2.1 ?_
      (stampsOff slot row selected state quiet.1)
    intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
    have sameDatagram : dg' = dg := by cases transport; rfl
    subst dg'
    rw [addresses] at addresses'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
    rw [network] at network'
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
    rw [datagram] at datagram'
    obtain rfl := TcpLayerArrive.ok_inj datagram'
    rw [decode] at decode'
    have sameDecode : decoded = decoded' := by
      have equal := TcpLayerArrive.ok_inj decode'
      cases equal
      rfl
    subst decoded'
    exact outcome
  · exact arrive_synSent_full_reset rel prepare addresses network datagram decode unicast syns ignore
      find selected state full
  · exact continueWith (Or.inr (Or.inr process))

/-- Select the checked SYN-SENT nonprocessing branch from the dispatcher inputs and pass the
complement, with the same source equations, to the other SYN-SENT leaves. The conclusion is
`TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival ... .SynSent`, unfolded. -/
theorem connected_synSent_of_remainder
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (remainder : SynSentRemainder mem laws config key cookieKey deviceMtu s l h now)
    (stampsOff : SynSentStampsOff mem laws config key cookieKey deviceMtu) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  connected_synSent_of_remainder_stamps rel prepare remainder
    (fun _ _ hslot hst hsent =>
      let ⟨_, hR, hRows, _, _⟩ := rel.witness
      stampsOff rel hR hRows hslot hst hsent)

#print axioms arrive_synSent_full_reset
#print axioms connected_synSent_of_remainder_stamps
#print axioms connected_synSent_of_remainder

end TcpLayerTopHandshakeSynSentFolded
