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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Host.GoTailTimeWait
import TcpLayer.Lemmas.Close.Arrive.Closing.Tw
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerArrive (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveClosingHost

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut seg_stamps_none seg_stamps_some with_state_self)

/-! ## The native CLOSING arrival -/

variable {M Bf Rn Rw Ow : Type}

/-- **The native CLOSING arrival** (RFC 9293 §3.10.7.4): on a CLOSING row
whose peer's FIN came, a segment without <RST> or <SYN>, with <ACK>, that
the receive test accepts (`rxVerd = .accept`) and whose in-range ACK is
beyond our transmitted FIN runs the decoded SACK and CE branch:
`arrive_ack_with` answers `Go` with the row in TIME-WAIT at the row's clock
(`enter_time_wait`), and the actual `arrive_row_with` answers no reply with
the row in TIME-WAIT at the row's clock. -/
theorem closing_arrive_row_timeWait
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (ends : conn.Ends)
    {a : Agreed} {p : List Event} {rs : ReceiveState} {ack : U64} {seg : Segment}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) row a p rs)
    (hcl : row.state = .Closing) (hrfin : row.recv.fin = true)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (hends : ends_of net sp dp = ok ends)
    (hsr : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hverd : TcpLayerTopDataGeneralRx.rxVerd row seg = .accept)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val)) :
    let useWith : Bool :=
      ((match row.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
        (ce && (match row.agreed.ecn with | .On => true | .Off => false))
    let sack := if useWith then decoded.options.sack
      else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len := if useWith then decoded.options.sack_len else 0#u8
    let ce' := if useWith then ce else false
    ∀ reply final,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row sg bytes sack sack_len ce' = ok (reply, final) →
      ∃ ackRow,
        arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row sg sack sack_len = ok (.Go, ackRow) ∧
        TwEntered ackRow row.now ∧
        reply = .None ∧
        arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row key decoded sg bytes net sp dp ce row.now =
            ok (.None, final) ∧
        TwEntered final row.now := by
  intro useWith sack sack_len ce' reply final run
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hB2 : row.recv.next.val < 2 ^ 62 := by have := env.next_lim; omega
  -- The verdict `.accept`: no missing TSopt, no PAWS rejection, in the window.
  have hrst_s : seg.header.flags.rst = false := by rw [hsr.flags]; exact hrst
  have hmiss : TcpLayerTopDataGeneralRx.rxMissing row seg = false := by
    cases h0 : TcpLayerTopDataGeneralRx.rxMissing row seg
    · rfl
    · simp [TcpLayerTopDataGeneralRx.rxVerd, h0] at hverd
  have hrej : TcpLayerTopDataGeneralRx.rxPawsRej row seg = false := by
    cases h0 : TcpLayerTopDataGeneralRx.rxPawsRej row seg
    · rfl
    · simp [TcpLayerTopDataGeneralRx.rxVerd, hmiss, h0] at hverd
  have hinw : TcpLayerTopDataGeneralRx.rxInWin row seg = true := by
    cases h0 : TcpLayerTopDataGeneralRx.rxInWin row seg
    · simp [TcpLayerTopDataGeneralRx.rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : TcpLayerTopDataGeneralOpenBranch.missingStamp row sg = false := by
    rw [TcpLayerTopDataGeneralRxBridge.missingStamp_eq row hsr hrst_s]; exact hmiss
  have hp' : TcpLayerTopDataGeneralOpenBranch.pawsRejects row sg = false := by
    rw [TcpLayerTopDataGeneralRxBridge.pawsRejects_eq row hsr]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok W →
      arrive.acceptable row.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
    rw [hW] at hW'
    obtain rfl := ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq row hsr env.next_lo hB2 env.wnd_le
      L W isAcc hL hWv hacc]
    exact hinw
  have hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  -- The ACK check: our FIN is acknowledged and CLOSING enters TIME-WAIT.
  have hflight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcl))))
  obtain ⟨ack', step, ackRow, hrun, hlift', -, hinr⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) row sg sack sack_len hstate env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hlift] at hlift'
  obtain rfl := ok_inj hlift'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, h16, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, h58⟩ := hinr hin
  obtain ⟨at', hsent, hat'⟩ := hfin
  obtain ⟨hgo, htwst, -, -, -, -, -, -, -, -, -, -, htwv, -, -, -, hfar⟩ :=
    (h58.2 (by simp only [hsent]; exact decide_eq_true hat')).2.1 hcl
  subst hgo
  have htw2 : TwEntered ackRow row.now :=
    ⟨htwst, h16, htwv, hfar⟩
  obtain ⟨hnone, htwF⟩ := go_tail_timeWait mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row ackRow final sg bytes sack sack_len ce' reply
    run hrst hm' hpass hsyn hack_flag hrun hacc_true htw2 h15 hrfin env.next_lim
  -- The route: `arrive_row_with` runs `arrive_open_general_with` on this branch.
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row row.now = ok row := by
    have hng : ¬ (row.now > row.now) := Nat.lt_irrefl _
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake]
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row key decoded sg bytes net sp dp ce row.now ends htick
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcl)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row decoded sg bytes ends ce row.now
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row sg
      (by rw [hcl]; exact conn.State.noConfusion))
    (Or.inl (by rw [show row.incarnation.state = .Closing from hcl]; exact conn.State.noConfusion))
    (by rw [show row.incarnation.state = .Closing from hcl]; exact conn.State.noConfusion)
  change _ = arrive.Conn.arrive_open_general_with _ _ _ _ row sg bytes sack sack_len ce' at hroute
  refine ⟨ackRow, hrun, htw2, hnone, ?_, htwF⟩
  rw [hrow, hroute, run, hnone]

#print axioms closing_arrive_row_timeWait

/-- **CLOSING -> TIME-WAIT through the actual take path** (RFC 9293
§3.10.7.4). A CLOSING row `row` in slot `i` matching its record's last log
`inc`, at the host clock with no timer due; the
decoded segment selects it, carries <ACK> but no <RST> or <SYN>, is accepted
(`rxVerd = .accept`) and its in-range ACK is beyond our transmitted FIN; the
arrival `x` at the row's clock acknowledges our FIN in the protocol log.
Then `Tcp.take_general` answers `.Row i` with the host whose slot `i` holds a
row in TIME-WAIT at the row's clock; the log after the arrival is in
TIME-WAIT (not CLOSING, not LAST-ACK) with its anchor at the arrival, and the
written row meets `NotBeforeInv.time_wait_exact` against it. -/
theorem closing_take_general_timeWait
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {ack : U64} {seg : Segment} {x : Rx}
    (hslot : SlotSome mem s i row)
    (hmatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto rs)
    (hcl : row.state = .Closing)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (row.now, { s with clock := row.now }))
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (hsr : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hverd : TcpLayerTopDataGeneralRx.rxVerd row seg = .accept)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val))
    (hxt : x.t = row.now.val)
    (hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true) :
    let useWith : Bool :=
      ((match row.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
        (ce && (match row.agreed.ecn with | .On => true | .Off => false))
    let sack := if useWith then decoded.options.sack
      else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len := if useWith then decoded.options.sack_len else 0#u8
    let ce' := if useWith then ce else false
    ∀ reply final,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row sg bytes sack sack_len ce' = ok (reply, final) →
    ∃ rows_final,
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := row.now
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      TwEntered final row.now ∧
      timeWait inc.agreed (inc.proto ++ [.received x]) = true ∧
      closing inc.agreed (inc.proto ++ [.received x]) = false ∧
      lastAck inc.agreed (inc.proto ++ [.received x]) = false ∧
      twAnchor inc.agreed (inc.proto ++ [.received x]) = x.t ∧
      final.timers.time_wait.val =
        min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
      final.tw_at_far =
        decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val) := by
  intro useWith sack sack_len ce' reply final run
  have hrfin := closing_recv_fin hmatch hcl
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨_, -, -, -, harr, htwF⟩ := closing_arrive_row_timeWait laws row s.key decoded sg
    bytes net decoded.fields.source_port decoded.fields.destination_port ce ends env hcl hrfin
    hwake hends hsr hrst hsyn hack_flag hverd hlift hin hfin reply final run
  obtain ⟨rows_final, htake, hcount, hrow, hother⟩ := take_general_closing_row mem laws s net
    bytes sy ce now hdec hseg hign hfind hslot hcl hclk hwake htw harr
      ⟨by rw [htwF.state]; exact conn.State.noConfusion, by rw [htwF.state]; exact conn.State.noConfusion⟩
  have hclosing := TcpLayerTopCloseArriveClosingTw.closing_of_row hmatch hcl
  obtain ⟨htw1, hcl1, hla1, hanc, htwv, hfar⟩ :=
    TcpLayerTopCloseArriveClosingTw.closing_ack_timeWait inc.agreed inc.proto x row final
      hclosing hofa hxt htwF.time_wait htwF.tw_at_far
  exact ⟨rows_final, htake, hcount, hrow, hother, htwF, htw1, hcl1, hla1, hanc, htwv, hfar⟩

#print axioms closing_take_general_timeWait

/-- **The native CLOSING arrival whose ACK does not cover our FIN** (RFC
9293 §3.10.7.4, CLOSING STATE, "otherwise, ignore the segment"): the same
arrival as `closing_arrive_row_timeWait`, but the in-range ACK is not beyond
our transmitted FIN. `arrive_ack_with` answers `Go` with the row still
CLOSING, and the actual `arrive_row_with` answers no reply with the row still
CLOSING (the `Go` tail takes no text after the peer's FIN). -/
theorem closing_arrive_row_stay
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (ends : conn.Ends)
    {a : Agreed} {p : List Event} {rs : ReceiveState} {ack : U64} {seg : Segment}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) row a p rs)
    (hcl : row.state = .Closing) (hrfin : row.recv.fin = true)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (hends : ends_of net sp dp = ok ends)
    (hsr : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hverd : TcpLayerTopDataGeneralRx.rxVerd row seg = .accept)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hnfa : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      (if row.send.una.val < ack.val then ack.val else row.send.una.val) ≤ at'.val) :
    let useWith : Bool :=
      ((match row.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
        (ce && (match row.agreed.ecn with | .On => true | .Off => false))
    let sack := if useWith then decoded.options.sack
      else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len := if useWith then decoded.options.sack_len else 0#u8
    let ce' := if useWith then ce else false
    ∀ reply final,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row sg bytes sack sack_len ce' = ok (reply, final) →
      ∃ ackRow,
        arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row sg sack sack_len = ok (.Go, ackRow) ∧
        ackRow.state = .Closing ∧
        reply = .None ∧
        arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row key decoded sg bytes net sp dp ce row.now =
            ok (.None, final) ∧
        final.state = .Closing := by
  intro useWith sack sack_len ce' reply final run
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hB2 : row.recv.next.val < 2 ^ 62 := by have := env.next_lim; omega
  -- The verdict `.accept`: no missing TSopt, no PAWS rejection, in the window.
  have hrst_s : seg.header.flags.rst = false := by rw [hsr.flags]; exact hrst
  have hmiss : TcpLayerTopDataGeneralRx.rxMissing row seg = false := by
    cases h0 : TcpLayerTopDataGeneralRx.rxMissing row seg
    · rfl
    · simp [TcpLayerTopDataGeneralRx.rxVerd, h0] at hverd
  have hrej : TcpLayerTopDataGeneralRx.rxPawsRej row seg = false := by
    cases h0 : TcpLayerTopDataGeneralRx.rxPawsRej row seg
    · rfl
    · simp [TcpLayerTopDataGeneralRx.rxVerd, hmiss, h0] at hverd
  have hinw : TcpLayerTopDataGeneralRx.rxInWin row seg = true := by
    cases h0 : TcpLayerTopDataGeneralRx.rxInWin row seg
    · simp [TcpLayerTopDataGeneralRx.rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : TcpLayerTopDataGeneralOpenBranch.missingStamp row sg = false := by
    rw [TcpLayerTopDataGeneralRxBridge.missingStamp_eq row hsr hrst_s]; exact hmiss
  have hp' : TcpLayerTopDataGeneralOpenBranch.pawsRejects row sg = false := by
    rw [TcpLayerTopDataGeneralRxBridge.pawsRejects_eq row hsr]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok W →
      arrive.acceptable row.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
    rw [hW] at hW'
    obtain rfl := ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq row hsr env.next_lo hB2 env.wnd_le
      L W isAcc hL hWv hacc]
    exact hinw
  have hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  -- The ACK check: our FIN is not acknowledged and the row stays CLOSING.
  have hflight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcl))))
  obtain ⟨ack', step, ackRow, hrun, hlift', -, hinr⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) row sg sack sack_len hstate env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hlift] at hlift'
  obtain rfl := ok_inj hlift'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, h58⟩ := hinr hin
  obtain ⟨hgo, hst2, -⟩ : step = .Go ∧ ackRow.state = row.state ∧ _ := by
    cases hf : row.send.fin with
    | Sent at' =>
      exact h58.1 (by simp only [hf]; exact decide_eq_false (Nat.not_lt.mpr (hnfa at' hf)))
    | None => exact h58.1 (by simp only [hf])
    | Queued => exact h58.1 (by simp only [hf])
  subst hgo
  have hcl2 : ackRow.state = .Closing := hst2.trans hcl
  obtain ⟨hnone, hclF⟩ := go_tail_closing mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row ackRow final sg bytes sack sack_len ce' reply
    run hrst hm' hpass hsyn hack_flag hrun hacc_true hcl2 h15 hrfin env.next_lim
  -- The route: `arrive_row_with` runs `arrive_open_general_with` on this branch.
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row row.now = ok row := by
    have hng : ¬ (row.now > row.now) := Nat.lt_irrefl _
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake]
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row key decoded sg bytes net sp dp ce row.now ends htick
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcl)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row decoded sg bytes ends ce row.now
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row sg
      (by rw [hcl]; exact conn.State.noConfusion))
    (Or.inl (by rw [show row.incarnation.state = .Closing from hcl]; exact conn.State.noConfusion))
    (by rw [show row.incarnation.state = .Closing from hcl]; exact conn.State.noConfusion)
  change _ = arrive.Conn.arrive_open_general_with _ _ _ _ row sg bytes sack sack_len ce' at hroute
  refine ⟨ackRow, hrun, hcl2, hnone, ?_, hclF⟩
  rw [hrow, hroute, run, hnone]

#print axioms closing_arrive_row_stay

/-- The selected CLOSING row whose arrival's ACK does not cover our FIN is
written back still CLOSING by the actual `Tcp.take_general`. -/
theorem closing_take_general_stay
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {ack : U64} {seg : Segment}
    (hslot : SlotSome mem s i row)
    (hmatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto rs)
    (hcl : row.state = .Closing)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (row.now, { s with clock := row.now }))
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (hsr : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hverd : TcpLayerTopDataGeneralRx.rxVerd row seg = .accept)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hnfa : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      (if row.send.una.val < ack.val then ack.val else row.send.una.val) ≤ at'.val) :
    let useWith : Bool :=
      ((match row.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
        (ce && (match row.agreed.ecn with | .On => true | .Off => false))
    let sack := if useWith then decoded.options.sack
      else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len := if useWith then decoded.options.sack_len else 0#u8
    let ce' := if useWith then ce else false
    ∀ reply final,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row sg bytes sack sack_len ce' = ok (reply, final) →
    ∃ rows_final,
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := row.now
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      final.state = .Closing := by
  intro useWith sack sack_len ce' reply final run
  have hrfin := closing_recv_fin hmatch hcl
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨_, -, -, -, harr, hclF⟩ := closing_arrive_row_stay laws row s.key decoded sg
    bytes net decoded.fields.source_port decoded.fields.destination_port ce ends env hcl hrfin
    hwake hends hsr hrst hsyn hack_flag hverd hlift hin hnfa reply final run
  obtain ⟨rows_final, htake, hcount, hrow, hother⟩ := take_general_closing_row mem laws s net
    bytes sy ce now hdec hseg hign hfind hslot hcl hclk hwake htw harr
      ⟨by rw [hclF]; exact conn.State.noConfusion, by rw [hclF]; exact conn.State.noConfusion⟩
  exact ⟨rows_final, htake, hcount, hrow, hother, hclF⟩

#print axioms closing_take_general_stay

end TcpLayerTopCloseArriveClosingHost
