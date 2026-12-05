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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveReopen

/-! ## Named wrapper over `reopen_from_time_wait_spec` -/

theorem reopen_facts_of_ok {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    ReopenNativeFacts lwB c c' decoded seg ends now := by
  obtain ⟨actual, selected, facts⟩ :=
    reopen_from_time_wait_frame_spec iR iM eR eM lwB c decoded seg ends now
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact facts

private theorem arrive_row_with_reopen_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (row0 row1 : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (net : fictionet_proto_tcp.segment.Network)
    (ce : Bool) (now1 : U64)
    (htw0 : row0.state = .TimeWait)
    (htp1 : TwPreserved row0 row1 now1)
    (hka1 : row1.keep_alive_at = seq.FAR)
    (hntw1 : isTimeWaitDue row1 now1 = false)
    (hnidl1 : ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val))
    (hidle1 : row1.timers.idle = row1.user_timeout_at)
    (unarmed : row1.timers.retransmit = seq.FAR)
    (room : 0 <
      min (TcpLayerTier1.peerSendMss row0.ends.network decoded.options.mss)
        (TcpLayerTier1.ownMss row0.ends.network) -
      (if row0.settings.offer_timestamps && seg.stamps.isSome then 12 else 0))
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row0.ends)
    (hcan : canReopenTw row0 seg = true) :
    ∃ row2 c',
      TwPreserved row0 row2 now1 ∧
      arrive_row_with iR iM eR eM row1 key decoded seg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce now1 = ok (arrive.Reply.None, c') ∧
      arrive.Conn.reopen_from_time_wait iR iM eR eM row2 decoded seg row0.ends now1 = ok c' := by
  obtain ⟨row1b, hrun1b, htp1b, hntw1b⟩ :=
    tick_live_time_wait_before_arrival iR iM eR eM row1 now1 htp1.state hka1
      hntw1 hnidl1 hidle1 unarmed
  have htp02 : TwPreserved row0 row1b now1 := htp1.trans htp1b
  have hcan2 := htp02.can_reopen htw0 seg hcan
  obtain ⟨c', hreop_ok, facts⟩ :=
    reopen_from_time_wait_spec iR iM eR eM lwB row1b decoded seg row0.ends now1
  have usable : c'.incarnation.agreed.send_mss ≠ 0#u64 := by
    intro noRoom
    have zero : c'.agreed.send_mss.val = 0 := congrArg UScalar.val noRoom
    rw [facts.agreed_send_mss, htp02.settings] at zero
    omega
  refine ⟨row1b, c', htp02, ?_, hreop_ok⟩
  rw [arrive_row_with_time_wait_reduce iR iM eR eM row1 row1b key decoded seg bytes net
    row0.ends ce now1 htp1.now htp1b.state hntw1b hends hrun1b]
  exact arrive_open_with_reopen_accepts iR iM eR eM row1b c' decoded seg bytes
    row0.ends ce now1 hcan2 hreop_ok usable

private theorem arrive_open_with_reopen_no_room {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ce : Bool) (now : U64)
    (admitted : canReopenTw row seg = true)
    (state : row.state = .TimeWait) (live : isTimeWaitDue row now = false)
    (zero : min (TcpLayerTier1.peerSendMss row.ends.network decoded.options.mss)
        (TcpLayerTier1.ownMss row.ends.network) -
      (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) = 0)
    (reply : arrive.Reply) (reset : arrive.reset_for seg = ok reply) :
    ∃ final, arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes row.ends ce now =
        ok (reply, final) ∧
      final.incarnation.state = .TimeWait ∧
      final.incarnation.ends = row.incarnation.ends ∧ final.settings = row.settings ∧
      ∃ tentative mask, ReopenNativeFacts lwB row tentative decoded seg row.ends now ∧
        final = { TcpLayerTopTimersTickRto.timeWaitRestoreRow tentative row.incarnation with
          incarnation.cold_mask := mask, changed := true } ∧
        ColdMaskSound { TcpLayerTopTimersTickRto.timeWaitRestoreRow tentative row.incarnation with
          incarnation.cold_mask := mask } ∧
        (mask.val &&& conn.COLD_DEFERRED.val) =
          (tentative.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (mask.val &&& conn.COLD_LIMITED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  obtain ⟨tentative, selected, facts⟩ :=
    reopen_from_time_wait_spec iR iM eR eM lwB row decoded seg row.ends now
  have empty : tentative.incarnation.agreed.send_mss = 0#u64 := by
    apply UScalar.eq_of_val_eq
    change tentative.incarnation.agreed.send_mss.val = 0
    rwa [facts.agreed_send_mss]
  have savedLive : TcpLayerTier1.restoredTimeWaitState row.incarnation tentative.now = .TimeWait := by
    rw [facts.now_eq, TcpLayerTier1.restoredTimeWaitState, ite_eq_right]
    intro expired
    have due := (isTimeWaitDue_eq_true_iff row now).mpr ⟨state, expired.imp And.symm id⟩
    rw [live] at due
    cases due
  obtain ⟨mask, reopened, sound, deferred, lim⟩ :=
    arrive_open_with_reopen_zero_mss iR iM eR eM row tentative decoded seg bytes row.ends ce now
      admitted selected facts.state savedLive empty
  let final := { TcpLayerTopTimersTickRto.timeWaitRestoreRow tentative row.incarnation with
    incarnation.cold_mask := mask, changed := true }
  refine ⟨final, ?_, rfl, rfl, facts.settings, tentative, mask, facts, rfl, sound, deferred, lim⟩
  · rw [reopened, reset, bind_ok]

private theorem arrive_row_with_reopen_retained {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (row : conn.Conn B E) (key : Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (net : fictionet_proto_tcp.segment.Network)
    (ce : Bool) (now : U64) (time : row.now = now) (tw : row.incarnation.state = .TimeWait)
    (keepAlive : row.keep_alive_at = seq.FAR)
    (live : isTimeWaitDue row now = false)
    (notIdle : ¬ (row.timers.idle.val < seq.FAR.val ∧ row.timers.idle.val ≤ now.val))
    (idle : row.timers.idle = row.user_timeout_at)
    (unarmed : row.timers.retransmit = seq.FAR)
    (ends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends)
    (reply : arrive.Reply)
    (branch : (reopenTwScope row seg = true ∧ canReopenTw row seg = false ∧ reply = .None) ∨
      (canReopenTw row seg = true ∧ arrive.reset_for seg = ok reply ∧
        min (TcpLayerTier1.peerSendMss row.ends.network decoded.options.mss)
            (TcpLayerTier1.ownMss row.ends.network) -
          (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) = 0)) :
    ∃ final, arrive_row_with iR iM eR eM row key decoded seg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce now = ok (reply, final) ∧
      final.incarnation.state = .TimeWait ∧
      final.incarnation.ends = row.incarnation.ends ∧ final.settings = row.settings ∧
      (canReopenTw row seg = false → TwPreserved row final now) ∧
      (canReopenTw row seg = true → ∃ live tentative mask,
        TwPreserved row live now ∧
        ReopenNativeFacts lwB live tentative decoded seg live.ends now ∧
        final = { TcpLayerTopTimersTickRto.timeWaitRestoreRow tentative live.incarnation with
          incarnation.cold_mask := mask, changed := true } ∧
        ColdMaskSound { TcpLayerTopTimersTickRto.timeWaitRestoreRow tentative live.incarnation with
          incarnation.cold_mask := mask } ∧
        (mask.val &&& conn.COLD_DEFERRED.val) =
          (tentative.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (mask.val &&& conn.COLD_LIMITED.val) = (live.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)) := by
  obtain ⟨stepped, tick, kept, notDue⟩ :=
    tick_live_time_wait_before_arrival iR iM eR eM row now tw keepAlive live notIdle idle unarmed
  rw [arrive_row_with_time_wait_reduce iR iM eR eM row stepped key decoded seg bytes net
    row.ends ce now time kept.state notDue ends tick]
  rcases branch with ⟨scope, stale, rfl⟩ | ⟨fresh, reset, zero⟩
  · have scope' := (kept.reopen_scope_eq tw seg).trans scope
    have stale' := kept.cannot_reopen tw seg stale
    refine ⟨stepped, arrive_open_with_stale_spec iR iM eR eM stepped decoded seg bytes row.ends
      ce now scope' stale', kept.state, kept.ends, kept.settings, (fun _ => kept), ?_⟩
    intro fresh
    rw [stale] at fresh
    cases fresh
  · have admitted := kept.can_reopen tw seg fresh
    have zero' : min (TcpLayerTier1.peerSendMss stepped.ends.network decoded.options.mss)
        (TcpLayerTier1.ownMss stepped.ends.network) -
      (if stepped.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) = 0 := by
      simpa only [kept.settings, kept.ends] using zero
    obtain ⟨final, arrived, state, restoredEnds, settings, tentative, mask, reads, restored, sound,
      deferred, lim⟩ :=
      arrive_open_with_reopen_no_room iR iM eR eM lwB stepped decoded seg bytes ce now admitted kept.state notDue zero'
        reply reset
    rw [kept.ends] at arrived
    exact ⟨final, arrived, state, restoredEnds.trans kept.ends, settings.trans kept.settings,
      (fun stale => by rw [fresh] at stale; cases stale),
      fun _ => ⟨stepped, tentative, mask, kept, reads, restored, sound, deferred, lim⟩⟩

variable {M Bf Rn Rw Ow : Type}

theorem take_general_reopen_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (rows' : Rw) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hsame : SameRows mem rows' s.rows)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hign : syn_ignored seg.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (htw : row.state = conn.State.TimeWait)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val))
    (hka_far : row.keep_alive_at = seq.FAR)
    (hidle_eq : row.timers.idle = row.user_timeout_at)
    (unarmed : row.incarnation.timers.retransmit = seq.FAR)
    (room : 0 <
      min (TcpLayerTier1.peerSendMss row.ends.network decoded.options.mss)
        (TcpLayerTier1.ownMss row.ends.network) -
      (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0))
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.retrans.negative_advice_owed = true → s.advice_owed = true)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends)
    (hcan : canReopenTw row seg = true) :
    ∃ row2 c' rows_final,
      TwPreserved row row2 now1 ∧
      arrive.Conn.reopen_from_time_wait
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded seg row.ends now1 = ok c' ∧
      Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes syns ce now1 =
        ok (.Row i, { s with clock := now1, rows := rows_final }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some c') ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  have hsc1 : Tcp.step_clock mem s1 now1 = ok (now1, s1) :=
    TcpLayerStepClock.step_clock_at_clock mem rfl
  have hfind1 : Tcp.find_for mem s1 net decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem (s2 := s) hsame net _ _ hfind
  have hrow1_get : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows i = ok (some row) := by
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' i = ok (some row)
    rw [hsame.2 i]; exact hrow
  have hnot_idl : ¬ (row.timers.idle.val < seq.FAR.val ∧ row.timers.idle.val ≤ now1.val) := by
    rw [hidle_eq]; exact hnot_ut
  obtain ⟨row1, rows1, htick, htp1, hka1, hut1, hidle1, hntw1, hnidl1, farRto1, _, hcnt1, hget1_i, hget1_ne, _⟩ :=
    tick_row_for_take_timeWait_live_spec mem laws s1 i row now1 hrow1_get htw hnow hnot_tw
      hnot_idl hidle_eq hka_far unarmed hrep_sound hadv_sound
  obtain ⟨o1, back1, ho1, hrm1⟩ := laws.rows.1 rows1 i
  rw [hget1_i] at ho1; obtain rfl := Result.ok_injective ho1
  obtain ⟨row2, c', htp02, harr_rw, hreop_ok⟩ :=
    arrive_row_with_reopen_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row1 s.key decoded seg bytes net ce now1 htw htp1 hka1 hntw1 hnidl1
      (hidle1.trans (hidle_eq.trans hut1.symm)) (farRto1 unarmed) room hends hcan
  have hrf := reopen_facts_of_ok
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) hreop_ok
  have htx_tos : conn.Conn.tx_tos
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c' 0#u64 0#u64 arrive.RST = ok (c'.settings.tos &&& 252#u8) :=
    tx_tos_rst_spec _ _ _ _ c'
  obtain ⟨hcnt2, hupd2⟩ := laws.rows.2.1 rows1 i row1 back1 hrm1 c'
  have hrep_eq : c'.reports.pending = row.reports.pending := by
    simp only [hrf.reports]; exact congrArg conn.Reports.pending htp02.reports
  have hstate1 : row1.incarnation.state = .TimeWait := htp1.state
  have hrow_state : ({ row1 with incarnation.state := .TimeWait } : conn.Conn Bf Rn) = row1 := by
    rw [← hstate1]
  have hwo_false : Tcp.row_would_owe_reset mem { s1 with rows := rows1 } i seg = ok false := by
    have hcl : IsClosingState row1.state ∨ IsOpenDataState row1.state :=
      Or.inl (by change IsClosingState row1.incarnation.state; rw [hstate1]; trivial)
    exact row_would_owe_reset_phase3_spec mem _ i row1 seg hget1_i hcl
  have notSynSent : row1.incarnation.state ≠ .SynSent := by
    rw [hstate1]
    exact conn.State.noConfusion
  have listener : Tcp.listen_syn_would_owe_reset mem { s1 with rows := rows1 }
      i seg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec _ _ _ _ _ _ hget1_i notSynSent]
    have allowance : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
        synHdrSize (row1.settings.offer_timestamps && seg.stamps.isSome))) = false := by
      cases mss : decoded.options.mss with
      | none => rfl
      | some value =>
        have roomLive :
            0 < min value.val (TcpLayerTier1.ownMss row1.ends.network) -
              (if row1.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) := by
          simpa only [htp1.ends, htp1.settings, mss, TcpLayerTier1.peerSendMss] using room
        unfold synHdrSize
        cases stamps : (row1.settings.offer_timestamps && seg.stamps.isSome) <;>
          simp [stamps] at roomLive ⊢ <;> omega
    simp [allowance]
  have postState : c'.incarnation.state = .SynReceived := hrf.state
  have stableSettings : ({ c' with settings := c'.settings } : conn.Conn Bf Rn) = c' := by
    cases c'; rfl
  obtain ⟨present, echo, hstamps⟩ : ∃ present echo,
      (match seg.stamps with
       | none => (ok (none, false, 0#u32) : Result (Option (U32 × U32) × Bool × U32))
       | some p => let (v, _) := p; ok (seg.stamps, true, v)) =
        ok (seg.stamps, present, echo) := by
    cases hst : seg.stamps with
    | none => exact ⟨false, 0#u32, rfl⟩
    | some p => exact ⟨true, p.1, rfl⟩
  have hseg_stamps : ({ seg with stamps := seg.stamps } : arrive.Seg) = seg := rfl
  refine ⟨row2, c', back1 (some c'), htp02, hreop_ok, ?_,
    hcnt2.trans (hcnt1.trans hsame.1),
    by simpa using hupd2 i,
    fun j hj => by rw [hupd2 j]; simp only [hj, ↓reduceIte]; rw [hget1_ne j hj]; exact hsame.2 j⟩
  unfold Tcp.take_general
  rw [hsc1, bind_ok]; simp only [uncurry_apply_pair]
  rw [hdec, bind_ok]; dsimp only
  rw [hseg, bind_ok, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine (congrArg (fun timestamps => Std.bind timestamps _) hstamps).trans ?_
  rw [bind_ok]
  simp only [uncurry_apply_pair, hseg_stamps, hfind1, htick, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [(owedLaw laws).as_ref, bind_ok]
  by_cases hfull : s.owed_len = Slice.len ((owedLaw laws).view s.owed) <;>
    simp only [s1, hfull] at hwo_false listener ⊢ <;>
    simp only [hfull, ↓reduceIte, hwo_false, Bool.false_and, Bool.false_eq_true,
      bind_ok, uncurry_apply_pair, hrm1, hstate1, hrow_state, harr_rw, postState, htx_tos, reset_tsval_spec, listener, stableSettings] <;>
    by_cases hreported : c'.reports.pending = true
  all_goals
    first
    | have hs_ro : s.reports_owed = true := hrep_sound (hrep_eq ▸ hreported)
      simp only [hreported, hs_ro, ↓reduceIte, bind_ok, s1]
    | simp only [hreported, Bool.false_eq_true, ↓reduceIte, bind_ok, s1]

private theorem take_general_time_wait_writeback
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s step : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (slot : Usize) (row final : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (ends : conn.Ends) (reply : arrive.Reply)
    (clock : Tcp.step_clock mem s now = ok (now, s))
    (read : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags syns net = ok false)
    (found : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem s slot now = ok (false, step))
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut step.rows slot = ok (some row, back))
    (initial : row.incarnation.state = .TimeWait) (restored : final.incarnation.state = .TimeWait)
    (endRead : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (queue : step.owed_len = Slice.len ((owedLaw laws).view step.owed) →
      Tcp.row_would_owe_reset mem step slot seg = ok false ∧
      Tcp.listen_syn_would_owe_reset mem step slot seg decoded.options.mss = ok false)
    (arrived : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row step.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now = ok (reply, final)) :
    let written := { step with
      rows := back (some final)
      reports_owed := final.reports.pending || step.reports_owed }
    Tcp.take_general mem s net bytes syns ce now =
      (match reply with
      | .None => ok (.Row slot, written)
      | _ => do
        let after ← Tcp.owe_with_ts mem written ends reply (final.settings.tos &&& 252#u8)
          final.settings.hop_limit seg.stamps.isSome (negotiatedResetTimestampValue final) ((seg.stamps.map (·.1)).getD 0#u32)
        ok (.Row slot, after)) := by
  have initialFrame : ({ row with incarnation.state := .TimeWait } : conn.Conn Bf Rn) = row := by
    rw [← initial]
  have finalFrame : ({ final with settings := final.settings } : conn.Conn Bf Rn) = final := by
    cases final; rfl
  have resetTos := tx_tos_rst_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst final
  unfold Tcp.take_general
  rw [clock, bind_ok]
  simp only [uncurry_apply_pair]
  rw [read, bind_ok]
  dsimp only
  rw [segment, bind_ok, admitted, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases stamps : seg.stamps
  case' some pair => cases pair
  all_goals
    have frame (o : Option (U32 × U32)) (read : seg.stamps = o) :
        ({ seg with stamps := o } : arrive.Seg) = seg := by rw [← read]
    simp only [bind_ok, uncurry_apply_pair, frame _ stamps, found, tick,
      Bool.false_eq_true, ↓reduceIte]
    rw [(owedLaw laws).as_ref, bind_ok]
    by_cases full : step.owed_len = Slice.len ((owedLaw laws).view step.owed) <;>
      first
      | have legacy := (queue full).1
        have opening := (queue full).2
        simp only [full, ↓reduceIte, legacy, opening, bind_ok, Bool.false_eq_true]
      | simp only [full, ↓reduceIte]
    all_goals
      simp only [bind_ok, mutate, uncurry_apply_pair, initial, initialFrame, arrived,
        restored, Bool.false_eq_true, ↓reduceIte, resetTos, reset_tsval_spec, finalFrame]
      cases reply <;> cases reports : final.reports.pending <;>
        simp [endRead, bind_ok, reports, stamps, uncurry_apply_pair]

theorem take_general_reopen_retained
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (rows : Rw) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (same : SameRows mem rows s.rows)
    (read : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags syns net = ok false)
    (found : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (get : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row))
    (tw : row.incarnation.state = .TimeWait) (time : row.now.val ≤ now.val)
    (live : isTimeWaitDue row now = false)
    (notIdle : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now.val))
    (keepAlive : row.keep_alive_at = seq.FAR)
    (idle : row.timers.idle = row.user_timeout_at)
    (unarmed : row.incarnation.timers.retransmit = seq.FAR)
    (reports : row.reports.pending = true → s.reports_owed = true)
    (advice : row.retrans.negative_advice_owed = true → s.advice_owed = true)
    (ends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends)
    (reply : arrive.Reply)
    (branch : (reopenTwScope row seg = true ∧ canReopenTw row seg = false ∧ reply = .None) ∨
      (canReopenTw row seg = true ∧ arrive.reset_for seg = ok reply ∧
        min (TcpLayerTier1.peerSendMss row.ends.network decoded.options.mss)
            (TcpLayerTier1.ownMss row.ends.network) -
          (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) = 0 ∧
        s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed))) :
    ∃ final finalRows,
      final.incarnation.state = .TimeWait ∧ final.incarnation.ends = row.incarnation.ends ∧
      final.settings = row.settings ∧
      (canReopenTw row seg = false → TwPreserved row final now) ∧
      (canReopenTw row seg = true → ∃ live tentative mask,
        TwPreserved row live now ∧
        ReopenNativeFacts (bufLaw laws) live tentative decoded seg live.ends now ∧
        final = { TcpLayerTopTimersTickRto.timeWaitRestoreRow tentative live.incarnation with
          incarnation.cold_mask := mask, changed := true } ∧
        ColdMaskSound { TcpLayerTopTimersTickRto.timeWaitRestoreRow tentative live.incarnation with
          incarnation.cold_mask := mask } ∧
        (mask.val &&& conn.COLD_DEFERRED.val) =
          (tentative.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (mask.val &&& conn.COLD_LIMITED.val) = (live.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count finalRows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row finalRows slot = ok (some final) ∧
      (∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row finalRows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      let written := { s with
        clock := now, rows := finalRows, reports_owed := final.reports.pending || s.reports_owed }
      Tcp.take_general mem { s with clock := now, rows := rows } net bytes syns ce now =
        (match reply with
        | .None => ok (.Row slot, written)
        | _ => do
          let after ← Tcp.owe_with_ts mem written row.ends reply (final.settings.tos &&& 252#u8)
            final.settings.hop_limit seg.stamps.isSome (negotiatedResetTimestampValue final) ((seg.stamps.map (·.1)).getD 0#u32)
          ok (.Row slot, after)) := by
  let started : Tcp M Bf Rn Rw Ow := { s with clock := now, rows := rows }
  have clock : Tcp.step_clock mem started now = ok (now, started) :=
    TcpLayerStepClock.step_clock_at_clock mem rfl
  have selected : Tcp.find_for mem started net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) := find_for_congr_ok mem (s2 := s) same net _ _ found
  have initial : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row started.rows slot = ok (some row) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows slot = ok (some row)
    exact (same.2 slot).trans get
  have notIdleTimer : ¬ (row.timers.idle.val < seq.FAR.val ∧ row.timers.idle.val ≤ now.val) := by
    rwa [idle]
  obtain ⟨ticked, tickedRows, tick, kept, ka, timeout, idleTimer, stillLive, idleFuture, farNext, _,
    countTicked, getTicked, getOther, _⟩ :=
    tick_row_for_take_timeWait_live_spec mem laws started slot row now initial tw time live
      notIdleTimer idle keepAlive unarmed reports advice
  let step : Tcp M Bf Rn Rw Ow := { started with rows := tickedRows }
  obtain ⟨observed, put, getSame, mutate⟩ := laws.rows.1 tickedRows slot
  rw [getTicked] at getSame
  obtain rfl := Result.ok_injective getSame
  have transferred :
      (reopenTwScope ticked seg = true ∧ canReopenTw ticked seg = false ∧ reply = .None) ∨
      (canReopenTw ticked seg = true ∧ arrive.reset_for seg = ok reply ∧
        min (TcpLayerTier1.peerSendMss ticked.ends.network decoded.options.mss)
            (TcpLayerTier1.ownMss ticked.ends.network) -
          (if ticked.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) = 0) := by
    rw [kept.reopen_scope_eq tw seg, kept.reopen_eq tw seg, kept.ends, kept.settings]
    exact branch.elim Or.inl (fun h => Or.inr ⟨h.1, h.2.1, h.2.2.1⟩)
  have tickedEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ticked.ends := by
    rwa [kept.ends]
  obtain ⟨final, received, state, restoredEnds, settings, stillQuiet, rollback⟩ := arrive_row_with_reopen_retained
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) ticked step.key decoded seg bytes net ce now kept.now kept.state ka
    stillLive idleFuture (idleTimer.trans (idle.trans timeout.symm)) (farNext unarmed) tickedEnds reply transferred
  have tickedState : ticked.incarnation.state = .TimeWait := kept.state
  have queue (full : step.owed_len = Slice.len ((owedLaw laws).view step.owed)) :
      Tcp.row_would_owe_reset mem step slot seg = ok false ∧
      Tcp.listen_syn_would_owe_reset mem step slot seg decoded.options.mss = ok false := by
    rcases branch with ⟨_, stale, _⟩ | ⟨_, _, _, room⟩
    · have closing : IsClosingState ticked.state := by
        change IsClosingState ticked.incarnation.state
        rw [tickedState]
        trivial
      refine ⟨row_would_owe_reset_phase3_spec mem step slot ticked seg getTicked (.inl closing), ?_⟩
      have staleNative : (TcpLayerTier1.timeWaitSynScope ticked seg &&
          TcpLayerTier1.timeWaitSynFresh ticked seg) = false :=
        kept.cannot_reopen tw seg stale
      have notSynSent : ticked.incarnation.state ≠ .SynSent := by
        rw [tickedState]
        exact conn.State.noConfusion
      rw [TcpLayerTier1.opening_syn_would_owe_reset_spec _ _ _ _ _ _ getTicked notSynSent,
        tickedState, staleNative]
      simp
    · exact False.elim (room full)
  obtain ⟨countFinal, atFinal⟩ := laws.rows.2.1 tickedRows slot ticked put mutate final
  refine ⟨final, put (some final), state, restoredEnds.trans kept.ends, settings.trans kept.settings,
    ?_, ?_, countFinal.trans (countTicked.trans same.1), by simpa using atFinal slot, ?_, ?_⟩
  · intro stale
    exact kept.trans (stillQuiet (kept.cannot_reopen tw seg stale))
  · intro fresh
    obtain ⟨live, tentative, mask, liveFrame, readback, restored, sound, deferred, lim⟩ :=
      rollback (kept.can_reopen tw seg fresh)
    exact ⟨live, tentative, mask, kept.trans liveFrame, readback, restored, sound, deferred, lim⟩
  · intro j different
    rw [atFinal j, ite_eq_right different]
    exact (getOther j different).trans (same.2 j)
  · have written := take_general_time_wait_writeback mem laws started step net bytes syns ce now decoded seg
      slot ticked final put row.ends reply clock read segment admitted selected tick mutate tickedState
      state ends queue received
    cases reply <;> exact written

/-! ## Section 3: `RowMatchesInc` and `SlotWf` on the reopened `SynReceived` row -/

theorem reopen_timestamp_state
    {B E : Type} {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write}
    {row reopened : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (opened : ReopenNativeFacts lwB row reopened decoded seg ends now)
    (a : Agreed) (y : Rx) (segment : Segment)
    (nowRead : y.t = now.val)
    (syn : y.seg.isSyn = true) (processed : y.d.action = .process)
    (chosen : y.d.tsVal = (segment.tsValues.map (·.1)).head?)
    (rep : TcpSegmentRfc.Rep decoded.options segment.options)
    (stampRead : seg.stamps = decoded.options.timestamps.map (fun ts => (ts.value, ts.echo)))
    (next : UInt32.ofNat reopened.recv.next.val = y.seg.header.seq + 1)
    (negotiated : reopened.agreed.stamps = .On) :
    (tsState a [.received y]).isSome = true ∧
      reopened.send_cold.ts_bytes = 0#u32 ∧ reopened.send_cold.ts_bytes_at = 0#u64 ∧
      ∀ tc, tsState a [.received y] = some tc →
        tc.st.tsRecent = UInt32.ofNat reopened.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat reopened.last_ack_sent.val ∧
        tc.lastRecordMs = reopened.recv_cold.ts_recent_at.val ∧
        tc.st.tsRecentValid = true ∧
        reopened.last_ack_sent.val ≤ reopened.recv.next.val ∧
        reopened.recv.edge.val - reopened.last_ack_sent.val ≤ 1073741824 := by
  obtain ⟨value, echo, stamps, recent, recorded, sentBytes, sentAt, ack, edge⟩ :=
    opened.timestamp_observation negotiated
  have headSeen : segment.tsValues.head? = seg.stamps.map (fun pair =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val)) := by
    rw [tsValues_eq_filterMap, ← rep.ts, stampRead]
    cases decoded.options.timestamps <;> rfl
  have tsVal : y.d.tsVal = some (UInt32.ofNat value.val) := by
    rw [chosen, List.head?_map, headSeen, stamps]
    rfl
  have current : tsState a [.received y] = some
      { st := { tsRecent := UInt32.ofNat value.val, tsRecentValid := true, lastAckSent := y.seg.header.seq + 1 }
        lastSegmentMs := y.t
        lastRecordMs := y.t } := by
    simp [tsState, withPrefix, withPrefixAux, tsStep, rxEffect, peerSyn, rxs, Event.rx?,
      tsInitFrom, syn, processed, tsVal]
  refine ⟨by rw [current]; rfl, sentBytes, sentAt, ?_⟩
  intro tc readState
  rw [current, Option.some.injEq] at readState
  subst tc
  exact ⟨by rw [recent], by rw [ack, next], by rw [recorded, nowRead], rfl,
    by rw [ack], edge⟩

theorem slotWf_reopen_new
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
    {cs cs' : Nat → List (Inc Msg)} {i : Usize} {row row2 c' : conn.Conn Bf Rn}
    {inc cNew : Inc Msg} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {now1 : U64}
    (hRows : RowsInv mem laws config key s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = .TimeWait)
    (htp02 : TwPreserved row row2 now1)
    (hreop_ok : arrive.Conn.reopen_from_time_wait
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 decoded seg row.ends now1 = ok c')
    (hlast' : (cs' (slotRecordId i c')).getLast? = some cNew)
    (hrmi' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c' cNew) :
    SlotWf laws config cs' l' i c' := by
  have hslot := hact.1
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf0 := hRows.slot_wf i row hslot
  have hrbuf0 := hwf0.recv_ring
  have hsbuf0 := hwf0.send_ring
  have hrcap0 := hwf0.recv_storage
  have hscap0 := hwf0.send_storage
  have hre0 := hwf0.early_rows
  have hsk0 := hwf0.sacked_rows
  have ackDelay := hwf0.ack_delay_le
  have keepAlive := hwf0.keep_alive_ms_ok
  have timeout := hwf0.user_timeout_ms_ok
  have h4t0 := hwf0.connected
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, _, _, _, hgen0⟩ :=
    h4t0 h4t
  have hrf := reopen_facts_of_ok
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) hreop_ok
  have hrbuf_eq : row2.recv_buffer = row.recv_buffer := htp02.recv_buffer
  have hsbuf_eq : row2.send_buffer = row.send_buffer := htp02.send_buffer
  have hrearly_eq : row2.early = row.early := htp02.early
  have hsacked_eq : row2.sacked = row.sacked := htp02.sacked
  have settings : c'.settings = row.settings := hrf.settings.trans htp02.settings
  have hwin_lt : seg.window.val < 65536 := seg.window.hBounds
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrf.recv_buffer, hrbuf_eq]; exact ringWf_clear hrbuf0
  · rw [hrf.send_buffer, hsbuf_eq]; exact ringWf_clear hsbuf0
  · rw [hrf.recv_buffer, hrbuf_eq]; exact hrcap0
  · rw [hrf.send_buffer, hsbuf_eq]; exact hscap0
  · rw [hrf.recv_early, hrearly_eq]; exact hre0
  · rw [hrf.sacked, hsacked_eq]; exact hsk0
  · unfold TcpLayerSackInv.SackBoardInv
    rw [hrf.sacked]
    exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row2.sacked _ _ _ rfl
  · rw [hrf.recv_early]
    exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row2.early _ _ _ rfl
  · change c'.settings.ack_delay_ms.val ≤ 200
    rwa [settings]
  · rw [hrf.challenge]
    simp [conn.ChallengeLimit.DEFAULT]
  · have same : c'.keep_alive_ms = row.keep_alive_ms := congrArg conn.Settings.keep_alive_ms settings
    rw [same]
    exact keepAlive
  · have same : c'.user_timeout_ms = row.user_timeout_ms := congrArg conn.Settings.user_timeout_ms settings
    rw [same]
    exact timeout
  · change c'.incarnation.idle = .Off ↔
      c'.settings.keep_alive_ms = seq.FAR ∧ c'.settings.user_timeout_ms = seq.FAR
    have idleState : c'.incarnation.idle = reopenIdle row2.settings := hrf.idle
    rw [idleState, hrf.settings]
    unfold reopenIdle
    let a := row2.settings.keep_alive_ms
    let b := row2.settings.user_timeout_ms
    change (if a &&& b = seq.FAR then conn.Idle.Off else conn.Idle.On) =
      conn.Idle.Off ↔ a = seq.FAR ∧ b = seq.FAR
    have farBits : seq.FAR.bv = BitVec.allOnes 64 := by
      simp [seq.FAR, core.num.U64.MAX]
      decide
    by_cases allBits : a &&& b = seq.FAR
    · simp only [allBits, ↓reduceIte, true_iff]
      have bits : a.bv &&& b.bv = BitVec.allOnes 64 := (congrArg UScalar.bv allBits).trans farBits
      -- Every bit of a &&& b is set, so every bit of a and of b is set.
      have left : a.bv = BitVec.allOnes 64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hbit := congrArg (fun v => v.getLsbD i) bits
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi, decide_true,
          Bool.and_eq_true] at hbit ⊢
        exact hbit.1
      have right : b.bv = BitVec.allOnes 64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hbit := congrArg (fun v => v.getLsbD i) bits
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi, decide_true,
          Bool.and_eq_true] at hbit ⊢
        exact hbit.2
      exact ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat (left.trans farBits.symm)),
        UScalar.eq_of_val_eq (congrArg BitVec.toNat (right.trans farBits.symm))⟩
    · rw [ite_eq_right allBits]
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨left, right⟩
        exfalso
        apply allBits
        rw [left, right]
        apply UScalar.eq_of_val_eq
        simp only [UScalar.val_and, Nat.and_self]
  · intro h; rw [hrf.state] at h; cases h
  · intro h; rw [hrf.state] at h; cases h
  · intro _
    have hsndsh_le : c'.agreed.send_shift.val ≤ 14 := by
      rw [hrf.agreed_send_shift]
      cases decoded.options.window_scale with
      | none => decide
      | some w => exact Nat.min_le_right _ _
    have hedge_diff' : c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 := by
      have := hrf.edge_diff; omega
    refine ⟨by rw [hrf.send_iss], by rw [hrf.send_iss, hrf.send_una], by rw [hrf.send_una, hrf.send_next],
      by rw [hrf.send_next, hrf.send_max], by rw [hrf.send_max, hcyc, hlim]; omega,
      ⟨by rw [hrf.send_max, hrf.send_una, hrf.send_fin]; simp only [finRoom]; omega,
        by apply sendCeil_of_cycle; unfold sendEnd textStart; rw [hrf.send_iss, hrf.send_una, hrf.send_buffer, hrf.send_fin]
           simp [seq.CYCLE, seq.LIMIT]⟩, by rw [hrf.send_window]; omega,
      by rw [hrf.send_max_window]; omega,
      hsndsh_le, hrf.agreed_recv_shift_le,
      by rw [hrf.recv_irs]; omega, by rw [hrf.recv_irs, hrf.recv_next]; omega, hrf.edge_ge,
      hedge_diff', hrf.edge_scaled, hrf.edge_lim, hrf.rtt_cfg_valid, hrf.rtt_bounded, hrf.rto_ge, hrf.rto_le,
      by rw [hrf.keep_alive_from, hrf.now_eq], by rw [hrf.una_since, hrf.now_eq],
      by rw [hrf.outstanding_since, hrf.now_eq], by rw [hrf.last_heard, hrf.now_eq],
      hrf.tx_ok, hrf.cg_wf,
      (fun _ h => by rw [hrf.send_fin] at h; cases h),
      by simpa [hrf.recv_buffer] using hrf.edge_capacity,
      Or.inl hrf.probe_since,
      cNew, hlast', hrmi', by rw [hrf.generation, htp02.generation]; exact hgen0⟩

end TcpLayerTopCloseArriveReopen
