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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Compose.SynSentUnsentAckControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Compose.TakenArriveOblOfArriveOblOfSynSentEst
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive.Records.ArriveSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.TakeGeneralSynSentSynAckText
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Abort.ArriveSynSentZeroMssSynAck
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Cookie.Tag

/-! # A nonzero-MSS `<SYN,ACK>` on a `SYN-SENT` row as `TakenArriveObl`

The native host step for a `<SYN,ACK>` with an acceptable ACK, no RST and a nonzero
effective send MSS leaves the row `ESTABLISHED` or `CLOSE-WAIT`;
`arrive_synSent_synAck_taken` joins the bare and the textual arms. -/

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
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true)
    (goodAll : ∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
      (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsentAt row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          (decodedStamps decoded)) = false)
    (room0 : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok v)
    (pos : v ≠ 0#u64)
    (facts : (SynSentFactsOk cookieKey deviceMtu)) :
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
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot find selected (by simp [state])) wire header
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
    have time : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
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
  have time : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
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
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final slot =
          ok (some (TcpEffect.waitedRow after)) ∧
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
    refine TcpLayerArriveSynMtu.takes_arrive_of_take_with_ce_syn_slot laws s afterHost now proto dg (r := .Row slot)
      addresses network datagram syns ceRead decode synSet find selected'
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) (TcpLayerArriveSynMtu.wake_of_quiet rel quiet)
      (notBefore.time_wait_only slot row selected' (by unfold ClosingTimerInactive; rw [state]; simp)).2 ?_
      unicast
    cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using (takeEq.trans htg)
  have afterSlot : SlotSome mem afterHost slot (TcpEffect.waitedRow afterRow) :=
    ⟨count, hcnt.trans (startCount.trans countRun), indexBound, hatRow⟩
  exact ⟨afterHost, TcpEffect.waitedRow afterRow, harr, afterSlot, hst', hgen'⟩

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
    (guard : SynSentSynAckBareGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes)
    (facts : (SynSentFactsOk cookieKey deviceMtu))
    (react : (SynAckReactOk cookieKey deviceMtu)) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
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
    (guard : SynSentSynAckTextGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes)
    (facts : (SynSentFactsOk cookieKey deviceMtu))
    (text : (SynAckTextArriveOk cookieKey deviceMtu)) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have hobl : ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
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
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu)) (text : (SynAckTextArriveOk cookieKey deviceMtu))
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
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true)
    (room0 : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok v)
    (pos : v ≠ 0#u64) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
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

#print axioms arrive_synSent_synAck_bare_taken
#print axioms arrive_synSent_synAck_text_taken
#print axioms arrive_synSent_synAck_taken

end TcpLayerTopHandshakeSynSentCompose
