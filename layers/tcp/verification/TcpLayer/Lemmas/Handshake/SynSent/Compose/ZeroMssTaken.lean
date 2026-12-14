import TcpLayer.Lemmas.Handshake.Arrive.Base.SynSlotRoute
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynWake
import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Compose.SynSentUnsentAckControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.ArriveSynSentCrossing
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Abort.ArriveSynSentZeroMssSynAck
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Abort.CloseRelOfRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Tier1.TakeGeneralResetQueueFull
import TcpLayer.Lemmas.Cookie.Tag

/-! # `SYN-SENT` arrivals that leave the effective send MSS at zero

`arrive_synSent_zeroMss_full_reset`: a peer `<SYN>` or `<SYN,ACK>` that leaves the
effective send MSS `0` while the reset ring is full is left offered (`.Untaken`).
`arrive_synSent_zeroMss_bare_taken` and `arrive_synSent_zeroMss_synAck_taken` state
the bare and the `<SYN,ACK>` zero-MSS arms as `TakenArriveObl`. -/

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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentCompose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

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
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (TcpLayerTopArriveOver.RowBumpAt mem laws config key cookieKey deviceMtu s cs) s l h
      now (.Upward (.Transport proto dg)) := by
  obtain ⟨synSet, noRst, acceptable⟩ := proc
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  have finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
        else Tcp.take mem s net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
    intro r after take
    refine TcpLayerArriveSynMtu.takes_arrive_of_take_with_ce_syn_slot laws s after now proto dg (r := r)
      addresses network datagram syns ceRead decode synSet find selected
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) (TcpLayerArriveSynMtu.wake_of_quiet rel quiet)
      (hnb.time_wait_only slot row selected (by unfold ClosingTimerInactive; rw [state]; simp)).2 ?_
      unicast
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
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot find selected (by simp [state])) wire header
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
  have := ((rows.slot_wf slot row selected).connected tuple).iss_min
  have := ((rows.slot_wf slot row selected).connected tuple).iss_le_una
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
  have coldTrue : TcpEffect.synResetWithoutDevice mem next slot sg decoded.options.mss = ok true := by
    rw [TcpLayerTier1.syn_sent_syn_would_owe_reset_spec mem next slot stepped sg
      decoded.options.mss update.at_row state 0#u64 zeroStepped]
    simp [synFlagSpec, rstFlagSpec]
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
  have taken := TcpLayerTier1.take_general_reset_queue_full (row := stepped) (read := update.at_row)
    mem start start next net bytes sy ce
    eff eff slot decoded sg _ clockStart decode segRead segAdmitted startFind tick
    (TcpEffect.rowSynOffer stepped sg) none handoff
    ((owedLaw laws).as_ref next.owed) fullNext false legacyFalse (fun _ => coldTrue)
  have arrive := finish .Untaken next (takeEq.trans taken)
  have control := synSent_sent_controlOnly (proto := proto) rel selected state sent
    addresses network datagram decode segRead find (by rw [flags]; exact noRst)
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

theorem arrive_synSent_zeroMss_full_reset
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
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
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowBump
    (arrive_synSent_zeroMss_full_reset_with rel prepare addresses network datagram decode unicast syns admitted find selected state sent quiet proc zero full
      hreads hrows hnb hdue)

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
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (guard : SynSentZeroBareGuard laws s row decoded)
    (stampsOff : row.agreed.stamps = .Off) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  refine TcpLayerTopHandshakeSynSentZeroMss.arrive_synSent_zeroMss_bare_taken rel target state sent quiet hpath ?_ stampsOff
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
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (guard : SynSentZeroSynAckGuard laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  refine TcpLayerTopHandshakeSynSentZeroMssAbort.arrive_synSent_zeroMss_synAck_taken rel target state sent quiet hpath ?_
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

#print axioms arrive_synSent_zeroMss_full_reset_with
#print axioms arrive_synSent_zeroMss_bare_taken
#print axioms arrive_synSent_zeroMss_synAck_taken

end TcpLayerTopHandshakeSynSentCompose
