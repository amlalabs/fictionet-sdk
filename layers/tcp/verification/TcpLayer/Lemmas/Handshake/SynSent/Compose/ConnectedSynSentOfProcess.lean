import TcpLayer.Lemmas.Handshake.Arrive.Base.SynSlotRoute
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynWake
import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.SendStream
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Compose.SynSentUnsentAckControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Compose.TakenArriveOblOfArriveOblOfSynSentEst
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.ArriveSynSentCrossing
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ConnectedSynSentOfRemainder
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Process.SynSentRemainderOf
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Abort.ArriveSynSentZeroMssSynAck
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Lemmas.Handshake.SynSent.Compose.ZeroMssTaken
import TcpLayer.Lemmas.Handshake.SynSent.Compose.SynAckTaken

/-! # The connected `SYN-SENT` arrival from `SynSentProcessGuard`

`arrive_synSent_crossing_taken` states the crossing-`<SYN>` arm as `TakenArriveObl`;
`SynSentComposeInputs` gathers the arms, `arrive_synSent_process_taken` dispatches a
taken `SynSentProcessGuard` arrival, and `connected_synSent_of_process` joins it with
the unsent quiet `<ACK>` slice. -/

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
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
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
    (guard : SynSentCrossingGuard mem row decoded)
    (rowOk : (CrossingRowOk cookieKey deviceMtu)) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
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
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot find selected (by simp [state])) wire header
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
    have time : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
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
    refine TcpLayerArriveSynMtu.takes_arrive_of_take_with_ce_syn_slot laws s afterHost now proto dg (r := .Row slot)
      addresses network datagram syns ceRead decode synSet find ⟨count, countRun, indexBound, rowRun⟩
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) (TcpLayerArriveSynMtu.wake_of_quiet rel quiet)
      (notBefore.time_wait_only slot row ⟨count, countRun, indexBound, rowRun⟩
        (by unfold ClosingTimerInactive; rw [state]; simp)).2 ?_
      unicast
    cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  have afterSlot : SlotSome mem afterHost slot afterRow :=
    ⟨count, hcnt.trans (startCount.trans countRun), indexBound, hatRow⟩
  exact takenArriveObl_of_arriveObl_of_synSent_crossing rel
    ⟨count, countRun, indexBound, rowRun⟩ state sent harr afterSlot hst' hgen' hobl

/-- Abstract bundle of taken-arrival inputs for the 4 non-full `SynSentProcessGuard` arms. -/
structure SynSentComposeInputs
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  /-- Path MSS floor for a `SYN-SENT` row (leaves room past the 12-byte Timestamps option). -/
  pathRoom : PathRoomOk mem laws config key cookieKey deviceMtu
  /-- Per-slot `ProcRowOk` for a crossing `<SYN>` (`SynSent → SynReceived`). -/
  crossingRowOk : (CrossingRowOk cookieKey deviceMtu)
  /-- Zero-MSS `<SYN,ACK>` with room in the reset ring (`s.owed_len < cap`):
  resets the row and queues `<SEQ=SEG.ACK><CTL=RST>`. -/
  zeroMssSynAck : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR) →
    SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) →
    ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true →
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64 →
    s.owed_len.val < ((owedLaw laws).view s.owed).length →
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))
  /-- Nonzero-MSS `<SYN,ACK>` (`SynSent → Established` / `CloseWait`). -/
  synAckEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn) (v : U64),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR) →
    SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) →
    ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true →
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok v →
    v ≠ 0#u64 →
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))
  /-- A sent `SYN-SENT` row of a host of the carried relation has no Timestamps in use. -/
  stampsOff : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    row.agreed.stamps = .Off

/-- Constructs `SynSentComposeInputs` from the 5 canonical named inputs of
`TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process`. -/
theorem synSentComposeInputs_of_process
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (pathRoom : PathRoomOk mem laws config key cookieKey deviceMtu) (crossingOk : (CrossingRowOk cookieKey deviceMtu))
    (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu)) (text : (SynAckTextArriveOk cookieKey deviceMtu)) :
    SynSentComposeInputs mem laws config key cookieKey deviceMtu where
  pathRoom :=
  pathRoom
  crossingRowOk := crossingOk
  zeroMssSynAck := fun _ _ _ _ _ _ _ _ _ _ H addresses network datagram decode _ syns
      admitted find selected state sent quiet proc ackSet zero room =>
    arrive_synSent_zeroMss_synAck_taken H.toRel addresses network datagram decode syns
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
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (inputs : SynSentComposeInputs mem laws config key cookieKey deviceMtu)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded)) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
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
    · exact arrive_synSent_zeroMss_bare_taken rel addresses network datagram decode syns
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
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (pathRoom : PathRoomOk mem laws config key cookieKey deviceMtu) (crossingOk : (CrossingRowOk cookieKey deviceMtu))
    (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu)) (text : (SynAckTextArriveOk cookieKey deviceMtu))
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded)) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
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
    (pathRoom : PathRoomOk mem laws config key cookieKey deviceMtu) (crossingOk : (CrossingRowOk cookieKey deviceMtu))
    (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu)) (text : (SynAckTextArriveOk cookieKey deviceMtu))
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn)
    (empty : after.owed_len.val = 0)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h)
    (clock : after.clock = effNow s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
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
    TakenArriveObl mem laws config key cookieKey deviceMtu after l' h (effNow s now) (.Upward (.Transport proto dg)) := by
  have clockEq : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l' (effNow s now) =
      (effNow s now).val := by
    change max (Machines.callTime (effNow s now)) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l') = _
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
    (now : U64) (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key cookieKey deviceMtu s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)))
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs deviceMtu laws config key cs slot row (effNow s now))
    (afterTick : TcpLayerTopHandshakeSynSentProcess.SynSentAfterTickOk mem laws config key cookieKey deviceMtu s h now)
    (pathRoom : PathRoomOk mem laws config key cookieKey deviceMtu) (crossingOk : (CrossingRowOk cookieKey deviceMtu))
    (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu)) (text : (SynAckTextArriveOk cookieKey deviceMtu))
    (stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key cookieKey deviceMtu) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now) :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now H.toRel pos (prepareTotal now H.toRel)
  have prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopRel mem laws config key cookieKey deviceMtu after l' h →
      0 < after.owed_len.val → (OwesPrepare (tcpTakes mem) after (effNow s now) ∨ HeldBack (tcpTakes mem) after (effNow s now)) :=
    fun {after _} hRel hpos =>
      TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        (effNow s now) hRel hpos (prepareTotal (effNow s now) hRel)
  exact connected_synSent_of_remainder H.toRel prepare
    (TcpLayerTopHandshakeSynSentProcess.synSentRemainder_of H prepare unsent tickInputs
      prepareAfter afterTick pathRoom crossingOk facts react text stampsOff)
    stampsOff

#print axioms arrive_synSent_crossing_taken
#print axioms synSentComposeInputs_of_process
#print axioms arrive_synSent_process_taken_of_arms
#print axioms arrive_synSent_process_taken
#print axioms takenEmpty_of_process
#print axioms connected_synSent_of_process

end TcpLayerTopHandshakeSynSentCompose
