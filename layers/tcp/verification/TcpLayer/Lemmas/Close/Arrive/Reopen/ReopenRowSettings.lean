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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.ReopenCarriedTransport
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.TxTos

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveReopen

/-! # Phase 3 (close): RFC 6191 §2 `TIME-WAIT` reopen arrival (`arrive_phase3_reopen`)

Proves `ArriveObl mem laws config key s l h now b` for any Phase 3 arrival on a
live `TimeWait` row (`isTimeWaitDue = false`, `user_timeout_at` not due) whose
incoming initial `<SYN>` satisfies `canReopenTw row seg = true`:
1. `ReopenFacts`: named-projection wrapper over `reopen_from_time_wait_spec`.
2. `arrive_row_with_reopen_spec` & `take_general_reopen_spec`: executes
   `Tcp.take_with_ce` → `Tcp.take_general` (both `owed_len = cap` and
   `owed_len ≠ cap` branches, via `row_would_owe_reset_phase3_spec` = `ok false`
   from `timeWait_send_clean`) → `tick_row_for_take` → `arrive_row_with` →
   `reopen_from_time_wait` → `tx_tos` → `ok (.Row i, s')`.
3. `reopen_recvOk_old` & `reopen_recvOk_agreedOk_new`: discharges `RecvOk` on
   the closing `x_reop` (`action = .reopen`) and `RecvOk` + `AgreedOk` on the
   fresh `y_syn` (`action = .process`).
4. `rmi_reopen_new` & `slotWf_reopen_new`: proves `RowMatchesInc` and `SlotWf`
   for the reopened `SynReceived` row `c'` against `cNew`.
5. `arrive_phase3_reopen`: assembles `Kept`, `ClockInv`, `HostQueueInv`,
   `HostReads` (via `hostReads_snoc_reopen`), `RowsInv` (including
   `reopen_saved_sync` and `closed_inc_ended`), `NotBeforeInv`, `DueInv`, `At`,
   and unparameterized `OnTime` (via `TcpLayerTopRecoverable`).
-/

theorem no_owed_replies_of_reopen {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc) (tw : row.state = .TimeWait)
    (seg : arrive.Seg) (can : canReopenTw row seg = true)
    (sent : row.send.iss.val < row.send.next.val) :
    owedReplies inc.agreed inc.proto = [] := by
  have four : HasFourTuple row.state := by rw [tw]; trivial
  have quiet := (reopen_ack_inactive seg can).1
  cases read : owedReplies inc.agreed inc.proto with
  | nil => rfl
  | cons head tail =>
    have member : head ∈ owedReplies inc.agreed inc.proto := by rw [read]; exact List.mem_cons_self ..
    rcases matched.owed_sync four head member with ⟨_, _, owed, _⟩ | ⟨_, owed, -⟩ | ⟨_, equal⟩
    · rw [quiet] at owed; cases owed
    · rw [quiet] at owed; cases owed
    · rw [equal] at sent; omega

variable {M Bf Rn Rw Ow : Type}

theorem reopen_all_acks_sent
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (dueInv : DueInv mem laws s cs l) (active : ActiveRowInc mem laws s cs l i row inc)
    (seg : arrive.Seg) (can : canReopenTw row seg = true) :
    ∀ idx rx, inc.proto[idx]? = some (.received rx) →
    needsAck inc.agreed (inc.proto.take idx) rx = true →
    ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
      acksRx inc.agreed (inc.proto.take idx) rx tx = true := by
  intro idx rx read needs
  by_contra missing
  have noAck : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
    intro k tx after sent
    cases accepted : acksRx inc.agreed (inc.proto.take idx) rx tx
    · rfl
    · exact False.elim (missing ⟨k, tx, after, sent, accepted⟩)
  obtain ⟨quiet, unarmed⟩ := reopen_ack_inactive seg can
  have due := (dueInv.ack_deadline_armed i row inc idx rx active read needs noAck).2.2.2
  simp [quiet, unarmed] at due

/-! ## Section 1: `arrive_row_with` and `Tcp.take_general` execution for `TIME-WAIT` reopen -/

theorem tick_live_time_wait_before_arrival {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row1 : conn.Conn B E) (now1 : U64)
    (htw1 : row1.state = .TimeWait)
    (hka1 : row1.keep_alive_at = seq.FAR)
    (hntw1 : isTimeWaitDue row1 now1 = false)
    (hnidl1 : ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val))
    (hidle1 : row1.timers.idle = row1.user_timeout_at)
    (unarmed : row1.timers.retransmit = seq.FAR) :
    ∃ row1b,
      (if decide (row1.timers.wake.val < seq.FAR.val ∧ row1.timers.wake.val ≤ now1.val) = true
       then output.Conn.tick iR iM eR eM { row1 with now := now1 } now1
       else ok { row1 with now := now1 }) = ok row1b ∧
      TwPreserved row1 row1b now1 ∧
      isTimeWaitDue row1b now1 = false := by
  by_cases hw : row1.timers.wake.val < seq.FAR.val ∧ row1.timers.wake.val ≤ now1.val
  · simp only [hw, decide_true, ↓reduceIte]
    obtain ⟨r1b, hr1b, htp1b, -, -, -, hntw1b, -⟩ :=
      tick_timeWait_live_spec iR iM eR eM row1 now1 htw1 hntw1 hnidl1 hidle1 hka1 unarmed
    exact ⟨r1b, hr1b, htp1b, hntw1b⟩
  · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨{ row1 with now := now1 }, rfl,
      ⟨htw1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl, rfl⟩, hntw1⟩

theorem tx_tos_rst_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.tx_tos iR iM eR eM c 0#u64 0#u64 arrive.RST =
      ok (c.settings.tos &&& 252#u8) := by
  rewrite [conn.Conn.tx_tos_eq]
  cases c.incarnation.agreed.ecn with
  | Off => simp [bind_ok]
  | On =>
    have hbit : (arrive.RST &&& (arrive.SYN ||| arrive.RST) != 0#u8) = true := by
      rewrite [arrive.SYN_eq, arrive.RST_eq]; decide
    simp [bind_ok, lift, hbit]

theorem take_general_reopen_reset_queue_full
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
    (zero : min (TcpLayerTier1.peerSendMss row.ends.network decoded.options.mss)
        (TcpLayerTier1.ownMss row.ends.network) -
      (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) = 0)
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.retrans.negative_advice_owed = true → s.advice_owed = true)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (hcan : canReopenTw row seg = true) :
    ∃ row1 rows1,
      Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes syns ce now1 =
        ok (.Untaken, { s with clock := now1, rows := rows1 }) ∧
      TwPreserved row row1 now1 ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows1 =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows1 i = ok (some row1) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows1 j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows' i = ok (some row, back) ∧
        rows1 = back (some row1) ∧
        TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row1 := by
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
  obtain ⟨row1, rows1, htick, htp1, _, _, _, _, _, _, _, hcnt1, hget1_i, hget1_ne, tickRun⟩ :=
    tick_row_for_take_timeWait_live_spec mem laws s1 i row now1 hrow1_get htw hnow hnot_tw
      hnot_idl hidle_eq hka_far unarmed hrep_sound hadv_sound
  let stepped : Tcp M Bf Rn Rw Ow := { s1 with rows := rows1 }
  have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row stepped.rows i =
      ok (some row1) := hget1_i
  have tw : row1.incarnation.state = .TimeWait := htp1.state
  have legacy : Tcp.row_would_owe_reset mem stepped i seg = ok false := by
    have closing : IsClosingState row1.state := by
      change IsClosingState row1.incarnation.state
      rw [tw]
      trivial
    exact row_would_owe_reset_phase3_spec mem stepped i row1 seg selected (.inl closing)
  have admitted := htp1.can_reopen htw seg hcan
  have scope := (Bool.and_eq_true_iff.mp admitted).1
  simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
    Bool.not_eq_true'] at scope
  obtain ⟨⟨⟨flagSyn, _⟩, flagRst⟩, _⟩ := scope.2
  have localRoom : 12 < TcpLayerTier1.ownMss row1.ends.network := by
    cases row1.ends.network <;> simp [TcpLayerTier1.ownMss, conn.MSS_V4_eq, conn.MSS_V6_eq]
  have noRoom : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row1.settings.offer_timestamps && seg.stamps.isSome))) = true := by
    have zeroLive : min (TcpLayerTier1.peerSendMss row1.ends.network decoded.options.mss)
        (TcpLayerTier1.ownMss row1.ends.network) -
      (if row1.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) = 0 := by
      simpa only [htp1.settings, htp1.ends] using zero
    cases mss : decoded.options.mss with
    | none =>
      have defaultRoom : 12 < TcpLayerTier1.peerSendMss row1.ends.network none := by
        cases row1.ends.network <;>
          simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]
      rw [mss] at zeroLive
      split at zeroLive <;> omega
    | some value =>
      rw [mss] at zeroLive
      change min value.val (TcpLayerTier1.ownMss row1.ends.network) - _ = 0 at zeroLive
      unfold synHdrSize
      cases stamps : (row1.settings.offer_timestamps && seg.stamps.isSome) <;>
        simp [stamps] at zeroLive ⊢ <;> omega
  have fresh : (TcpLayerTier1.timeWaitSynScope row1 seg &&
      TcpLayerTier1.timeWaitSynFresh row1 seg) = true := admitted
  have notSynSent : row1.incarnation.state ≠ .SynSent := by
    rw [tw]
    exact conn.State.noConfusion
  have guarded : Tcp.listen_syn_would_owe_reset mem stepped i seg decoded.options.mss = ok true := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec _ _ _ _ _ _ selected notSynSent, flagSyn, flagRst,
      noRoom, tw, fresh]
    rfl
  have raw := TcpLayerTier1.take_general_reset_queue_full mem s1 s1 stepped net bytes syns ce
    now1 now1 i decoded seg ((owedLaw laws).view s.owed) hsc1 hdec hseg hign hfind1 htick
    (by exact (owedLaw laws).as_ref s.owed) full false legacy (fun _ => guarded)
  exact ⟨row1, rows1, raw, htp1, hcnt1.trans hsame.1, hget1_i,
    (fun j other => (hget1_ne j other).trans (hsame.2 j)), tickRun⟩

/-! ## Section 2: RFC `RecvOk` and `AgreedOk` witnesses for `x_reop` and `y_syn` -/

theorem optionChoice_head_map {α : Type} (l : List α) :
    OptionChoice l l.head? := by
  cases l with
  | nil => trivial
  | cons h t => exact List.mem_cons_self ..

theorem reopenTwScope_flags_facts {B E : Type} {row : conn.Conn B E}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment}
    (hscope : reopenTwScope row seg = true)
    (hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val) :
    segSpec.header.flags.syn = true ∧
    segSpec.header.flags.ack = false ∧
    segSpec.header.flags.rst = false ∧
    segSpec.header.flags.fin = false ∧
    segSpec.isSyn = true ∧
    segSpec.isInitialSyn = true := by
  have scope := hscope
  simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
    Bool.not_eq_true'] at scope
  obtain ⟨⟨⟨hsyn, hack⟩, hrst⟩, hfin⟩ := scope.2
  have hs : segSpec.header.flags.syn = true := by simpa only [hfl] using hsyn
  have ha : segSpec.header.flags.ack = false := by simpa only [hfl] using hack
  have hr : segSpec.header.flags.rst = false := by simpa only [hfl] using hrst
  have hf : segSpec.header.flags.fin = false := by simpa only [hfl] using hfin
  refine ⟨hs, ha, hr, hf, hs, ?_⟩
  simp [Segment.isInitialSyn, hs, ha]

theorem canReopenTw_flags_facts {B E : Type} {row : conn.Conn B E}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment}
    (hcan : canReopenTw row seg = true)
    (hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val) :
    segSpec.header.flags.syn = true ∧
    segSpec.header.flags.ack = false ∧
    segSpec.header.flags.rst = false ∧
    segSpec.header.flags.fin = false ∧
    segSpec.isSyn = true ∧
    segSpec.isInitialSyn = true :=
  reopenTwScope_flags_facts (Bool.and_eq_true_iff.mp hcan).1 hfl

/-- A reset segment cannot reopen a TIME-WAIT row. -/
theorem reopenTwScope_false_of_rst {B E : Type} (row : conn.Conn B E) (seg : arrive.Seg)
    (rst : ((seg.flags &&& arrive.RST) != 0#u8) = true) : reopenTwScope row seg = false := by
  have bit := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerHas.has_eq] at bit
  have flag : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = true :=
    (Result.ok_injective bit).symm.trans rst
  simp [reopenTwScope, TcpLayerTier1.timeWaitSynScope, flag]

theorem tsValues_eq_filterMap (s : TcpProtoSpec.Segment) :
    s.tsValues = s.options.filterMap TcpSegmentRfc.tsOf := rfl

private theorem mssValues_eq_filterMap (s : TcpProtoSpec.Segment) :
    s.mssValues = s.options.filterMap TcpSegmentRfc.mssOf := rfl

theorem le32_not_lt32_reop {a b : UInt32} (h : le32 a b = true) : lt32 b a = false := by
  rw [← TcpProtoSpec.SerialEquivalence.le32_eq] at h
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.le32 at h
  unfold TcpProtoSpec.Before.lt32 at h ⊢
  cases heq : (a == b) with
  | true =>
    have hab : a = b := beq_iff_eq.mp heq
    subst hab; simp [UInt32.sub_self]
  | false =>
    simp only [heq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    have hadd : (b - a) + (a - b) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [UInt32.toBitVec_add, UInt32.toBitVec_sub, BitVec.toNat_add, BitVec.toNat_sub]
      have h0 : (0 : UInt32).toBitVec.toNat = 0 := by decide
      rw [h0]
      have := a.toBitVec.isLt; have := b.toBitVec.isLt; omega
    have htn := congrArg UInt32.toNat hadd
    rw [UInt32.toNat_add] at htn
    change ((b - a).toNat + (a - b).toNat) % 2 ^ 32 = 0 at htn
    have h1 := (b - a).toBitVec.isLt
    have h2 := (a - b).toBitVec.isLt
    have hgt : ¬ (a - b).toNat < 2 ^ 31 := by omega
    simp only [hgt, decide_false, Bool.and_false]

/-- Construct the fresh reopened `Agreed` parameters `aNew` and `y_syn : Rx`
and prove `RecvOk` + `AgreedOk`. -/
theorem reopen_recvOk_agreedOk_new {config : memory.Config} {key : Std.Array U8 32#usize}
    {B E : Type} {row : conn.Conn B E}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segSpec : TcpProtoSpec.Segment} {now1 : U64}
    (hrec_net : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hfl_eq : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val)
    (hdis_f : discardsSyn (dgArrival dg net segSpec) = false)
    (hloc_f : (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (hcan : canReopenTw row seg = true) :
    let net' := netSwap (TcpSegmentRfc.netOf net)
    let aNew : Agreed :=
      { sendMss := (decoded.options.mss.map (·.val)).getD (defaultSendMss net'.version)
        rcvShift := if decoded.options.window_scale.isSome then tcpShiftFor config.receive_bytes.val else 0
        sndShift := (decoded.options.window_scale.map (fun s => min s.val 14)).getD 0
        tsOk := row.settings.offer_timestamps && !segSpec.tsValues.isEmpty
        pawsEnabled := true }
    let y_syn : Rx :=
      { t := now1.val
        bytes := tcpOcts bytes.val
        arrival := dgArrival dg net segSpec
        d :=
          { rcvNxt := 0, rcvWnd := 0, inWindow := true,
            tsVal := (segSpec.tsValues.map (·.1)).head?, invalidate := false,
            rstEcho := none, verdict := .accept, action := .process, queued := [],
            rttSampleTicks := none, ceHonored := false, timestampOffer := row.settings.offer_timestamps,
            reopen := true } }
    RecvOk net' (tcpLocalConfigOf config.receive_bytes key) aNew [] y_syn ∧
    AgreedOk net'.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted [.received y_syn] aNew := by
  intro net' aNew y_syn
  obtain ⟨hsyn, hack, hrst, hfin, hisSyn, hisInit⟩ := canReopenTw_flags_facts hcan hfl_eq
  constructor
  · refine ⟨hrec_net, by simp [y_syn, Rx.seg, dgArrival, hrst], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hhs : isHandshakeSyn [] y_syn = true := by
        unfold isHandshakeSyn; simp [peerSyns, rxs, withPrefix, withPrefixAux, y_syn, Rx.seg, dgArrival, hrst, hisInit]
      rw [hhs]; simp only [↓reduceIte]; exact optionChoice_head_map _
    · left; unfold rxEffect; simp [peerSyn, rxs, y_syn, Rx.seg, dgArrival, hisSyn]
    · unfold InvalidateOk; simp [tsState, withPrefix, withPrefixAux, y_syn]
    · unfold ReceiveQueueOk; cases receiveArrival aNew [] (receiveState aNew []) y_syn <;> simp [y_syn]
    · unfold RttmOk; trivial
    · have hguard_f : (discardsSyn y_syn.arrival || (y_syn.seg.header.flags.syn && net'.localGroup)) = false := by
        change (discardsSyn (dgArrival dg net segSpec) || (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
        rw [hdis_f, hloc_f]; rfl
      rw [hguard_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold ActionOk
      simp [phase, established, peerSyn, rxs, ourSyns, txs, hack, hsyn, hrst, hisInit, y_syn, Rx.seg, dgArrival]
    · intro h; cases h
    · intro _; simp [y_syn, Rx.seg, dgArrival, hisSyn]
    · intro h; simp [synced, phase, established, peerSyn, rxs, ourSyns, txs] at h
  · refine ⟨?_, ?_⟩
    · intro ps hps
      have hps_eq : ps = y_syn := by
        simp only [peerSyn, rxs, List.filterMap, Event.rx?, List.find?] at hps
        have hy_syn : y_syn.seg.isSyn = true := hisSyn
        have hy_act : (y_syn.d.action == .process) = true := rfl
        simp only [hy_syn, hy_act, Bool.and_self, Option.some.injEq] at hps
        exact hps.symm
      subst hps_eq
      refine ⟨hisSyn, ?_⟩
      have hm_eq := hrep.mss
      rw [← mssValues_eq_filterMap] at hm_eq
      change match segSpec.mssValues with | [] => aNew.sendMss = defaultSendMss net'.version | vs => aNew.sendMss ∈ vs
      dsimp only [aNew]
      cases hm : decoded.options.mss with
      | none =>
        rw [hm] at hm_eq
        cases hmv : segSpec.mssValues with
        | nil => rfl
        | cons _ _ => rw [hmv] at hm_eq; simp at hm_eq
      | some m =>
        rw [hm] at hm_eq
        cases hmv : segSpec.mssValues with
        | nil => rw [hmv] at hm_eq; simp at hm_eq
        | cons v vs =>
          rw [hmv] at hm_eq
          simp only [Option.map_some, List.head?_cons, Option.some.injEq] at hm_eq
          simp [hm_eq]
    · intro hhs
      unfold handshakeSeen at hhs
      simp [ourSyns, txs, Event.tx?] at hhs

theorem reopen_row_settings
    {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {recordId : Nat} {old : Inc Msg}
    {row live reopened : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (matched : RowMatchesInc lwB lwE l recordId row old)
    (kept : TwPreserved row live now)
    (opened : ReopenNativeFacts lwB live reopened decoded seg ends now)
    (y : Rx) (more : RecvMore) :
    let tr := entries (reopenCarried old.log y more)
    nagleOn tcpEndpointConfig tr =
      (match reopened.nagle with | .On => true | .Off => false) ∧
    cubicOn tr =
      (match reopened.settings.algorithm with | .Cubic => true | .Reno => false) ∧
    r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) =
      (if reopened.settings.r2_ms = seq.FAR then none else
        some (.timeoutsAndElapsed 4 reopened.settings.r2_ms.val)) ∧
    userTimeoutNow tr =
      (if reopened.user_timeout_ms = seq.FAR then none else some reopened.user_timeout_ms.val) ∧
    (keepAliveNow tcpEndpointConfig tr).1 = (reopened.keep_alive_ms != seq.FAR) ∧
    (reopened.keep_alive_ms ≠ seq.FAR →
      (keepAliveNow tcpEndpointConfig tr).2 = reopened.keep_alive_ms.val) ∧
    reportsOn tcpEndpointConfig tr =
      (match reopened.settings.reports with | .On => true | .Off => false) ∧
    diffservNow tcpEndpointConfig tr = reopened.tos.val / 4 ∧
    ttlNow tcpEndpointConfig tr =
      (match reopened.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
    openedPassively tr =
      (match reopened.opened with | .Passive => true | .Active => false) := by
  dsimp only
  have settings := opened.settings.trans kept.settings
  have defaultsRead :
      Settings.read {} (entries (reopenCarried old.log y more)) =
        Settings.read {} (entries old.log) :=
    reopenCarried_read {} old.log y more
  have configuredRead :
      settingsNow tcpEndpointConfig (entries (reopenCarried old.log y more)) =
        settingsNow tcpEndpointConfig (entries old.log) :=
    reopenCarried_read _ old.log y more
  change reopened.settings = row.settings at settings
  obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, ds, ttl, _⟩ := matched.settings_sync
  have nagleSame : reopened.nagle = row.nagle := congrArg conn.Settings.nagle settings
  have timeoutSame : reopened.user_timeout_ms = row.user_timeout_ms :=
    congrArg conn.Settings.user_timeout_ms settings
  have keepSame : reopened.keep_alive_ms = row.keep_alive_ms :=
    congrArg conn.Settings.keep_alive_ms settings
  have tosSame : reopened.tos = row.tos := congrArg conn.Settings.tos settings
  have hopSame : reopened.hop_limit = row.hop_limit := congrArg conn.Settings.hop_limit settings
  rw [nagleSame, timeoutSame, keepSame, tosSame, hopSame, settings, opened.opened]
  refine ⟨(congrArg Settings.nagle configuredRead).trans nagle,
    (congrArg Settings.cubic defaultsRead).trans cubic, ?_,
    (congrArg Settings.userTimeout defaultsRead).trans timeout, ?_, ?_,
    (congrArg Settings.reports configuredRead).trans reports,
    (congrArg Settings.diffserv configuredRead).trans ds,
    (congrArg Settings.ttl configuredRead).trans ttl,
    (reopenCarried_calls old.log y more).2.1⟩
  · exact (congrArg (fun settings => r2AboveR1 tcpEndpointConfig.r1 settings.r2)
      configuredRead).trans r2
  · exact (congrArg (fun settings => settings.keepAlive.1) configuredRead).trans keepOn
  · intro enabled
    exact (congrArg (fun settings => settings.keepAlive.2) configuredRead).trans (keepMs enabled)

/-- The log a TIME-WAIT reopen carries (the old settings calls and the new `<SYN>`) records no
congestion window reduction (RFC 3168 section 6.1.2): settings calls and a receive are none of
the reduction entries `lastReductionOffset` scans for. -/
theorem reopenCarried_lastReductionOffset {M : Type} (a : Agreed) (old : List (Ev M))
    (y : Rx) (m : RecvMore) :
    lastReductionOffset a (entries (reopenCarried old y m)) = none := by
  rw [reopenCarried_entries, TcpLayerTopCloseArriveTwRfc.lastReductionOffset_snoc_received]
  have settingsOnly : ∀ q : List (Entry M), (∀ e ∈ q, e.setting = true) →
      lastReductionOffset a q = none := by
    intro q hq
    induction q using List.reverseRecOn with
    | nil => rfl
    | append_singleton q e ih =>
      have he : e.setting = true := hq e (by simp)
      unfold lastReductionOffset
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      cases e with
      | user t c => exact ih (fun x hx => hq x (List.mem_append_left _ hx))
      | _ => simp [Entry.setting] at he
  exact settingsOnly _ (fun e he => (List.mem_filter.mp he).2)

/-! ## Section 4: `OnTime` helper for closing `TIME-WAIT` with `.received x_reop` -/

theorem ack_and_fin_snoc_reopen_at_t
    {l es : List (CallsEv Msg)} {nm : Nat} {a : Agreed} {p : List Event} {x_reop : Rx} {t : Nat}
    (hack0 : AckDeadlinesOkCalls l nm a p)
    (hlive0 : ∀ idx r, p[idx]? = some (.received r) → needsAck a (p.take idx) r = true →
      (∃ k tx, idx < k ∧ p[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r) ∧
        acksRx a (p.take idx) r tx = true) ∨
      t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r)
    (hx_reop : x_reop.d.action = .reopen)
    (hx_t : x_reop.t = t)
    (hend : ended (p ++ [.received x_reop]) = true) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ [.received x_reop]) ∧
    FinishedAckOkCalls (l ++ es) nm a (p ++ [.received x_reop]) := by
  have htake_lt : ∀ i, i < p.length → (p ++ [Event.received x_reop]).take i = p.take i := fun i hi => by
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
  have hna_x : needsAck a p x_reop = false := by
    unfold needsAck Rx.taken; simp [hx_reop]
  have hrx_in_p : ∀ i r, (p ++ [Event.received x_reop])[i]? = some (Event.received r) →
      needsAck a ((p ++ [Event.received x_reop]).take i) r = true →
      i < p.length ∧ p[i]? = some (Event.received r) := by
    intro i r hi hna
    by_cases hlt : i < p.length
    · rw [List.getElem?_append_left hlt] at hi; exact ⟨hlt, hi⟩
    · have hge : p.length ≤ i := by omega
      rw [List.getElem?_append_right hge] at hi
      have hi_eq : i = p.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      subst hi_eq
      simp at hi; subst hi
      rw [List.take_append_of_le_length (le_refl _), List.take_length, hna_x] at hna
      cases hna
  have hack' : AckDeadlinesOkCalls (l ++ es) nm a (p ++ [.received x_reop]) := by
    intro i j r hij hri hna ⟨ej, hej, hge⟩
    obtain ⟨hi_lt, hri0⟩ := hrx_in_p i r hri hna
    rw [htake_lt i hi_lt] at hna ⊢
    by_cases hj_lt : j < p.length
    · rw [List.getElem?_append_left hj_lt] at hej
      rcases hack0 i j r hij hri0 hna ⟨ej, hej, hge⟩ with ⟨k, tx, hik, hkj, hkp, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hkp, hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · rw [List.getElem?_append_right (by omega)] at hej
      have hj_eq : j = p.length := by
        have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
      subst hj_eq; simp at hej; subst hej
      have hej_t : (Event.received x_reop).time = t := hx_t
      rw [hej_t] at hge
      rcases hlive0 i r hri0 hna with ⟨k, tx, hik, hkp, htime, hacks⟩ | hlt_t | hdef
      · have hk_lt : k < p.length := (List.getElem?_eq_some_iff.mp hkp).1
        rcases htime with hkt | hdef
        · exact Or.inl ⟨k, tx, hik, by omega, by rw [List.getElem?_append_left hk_lt]; exact hkp, hkt, hacks⟩
        · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
      · omega
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
  have hfin' : FinishedAckOkCalls (l ++ es) nm a (p ++ [.received x_reop]) := by
    intro i r hri hna
    obtain ⟨hi_lt, hri0⟩ := hrx_in_p i r hri hna
    rw [htake_lt i hi_lt] at hna ⊢
    have hkl : (p ++ [Event.received x_reop])[p.length]? = some (.received x_reop) := by simp
    have htake_all : (p ++ [Event.received x_reop]).take (p.length + 1) = p ++ [.received x_reop] :=
      List.take_of_length_le (by simp)
    rcases hlive0 i r hri0 hna with ⟨m, tx, him, hmp, htime, hacks⟩ | hlt_t | hdef
    · have hm_lt : m < p.length := (List.getElem?_eq_some_iff.mp hmp).1
      exact Or.inl ⟨m, tx, him, by rw [List.getElem?_append_left hm_lt]; exact hmp,
        htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
    · exact Or.inr ⟨p.length, .received x_reop, hi_lt, hkl, Or.inl (by show x_reop.t < r.t + ackDelayMs; omega),
        by rw [htake_all]; exact hend⟩
    · exact Or.inr ⟨p.length, .received x_reop, hi_lt, hkl,
        Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef), by rw [htake_all]; exact hend⟩
  exact ⟨hack', hfin'⟩

/-! ## Section 5: Main theorem `arrive_phase3_reopen` -/

/-- **Phase 3 (`arrive_close_fin`), RFC 6191 §2 `TIME-WAIT` reopen case:**
When a decoded, non-ignored `Transport` segment targets a live `TimeWait` row
(`isTimeWaitDue = false`, `user_timeout_at` not due) and satisfies
`canReopenTw row seg = true`, proves `ArriveObl` (unparameterized `TcpTopRel`,
`Kept`, `At`, and `OnTime`). -/
def ReopenInput (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (b : Bl) (slot : Usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) : Prop :=
  ∃ proto dg src dst net bytes syns,
    b = .Upward (.Transport proto dg) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
    network_of src dst = ok (some net) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
    arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
    syns_of dg = ok syns ∧ syn_ignored decoded.fields.flags syns net = ok false ∧
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot)

/-- TCP data octets available in the opening segment after option overhead. -/
def reopenSendRoom {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) : Nat :=
  min (TcpLayerTier1.peerSendMss row.ends.network decoded.options.mss)
      (TcpLayerTier1.ownMss row.ends.network) -
    (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0)

/-- Zero native send room comes from the MSS option of the received SYN, with
timestamp overhead determined by the row's current offer. -/
theorem reopen_noSendRoom {B E : Type} {row : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segment : TcpProtoSpec.Segment}
    (options : TcpSegmentRfc.Rep decoded.options segment.options)
    (stamps : seg.stamps = decoded.options.timestamps.map (fun ts => (ts.value, ts.echo)))
    (zero : reopenSendRoom row decoded seg = 0) :
    noSendRoom (tsUsedWith row.settings.offer_timestamps segment) segment = true := by
  have stampRead := options.ts
  rw [← tsValues_eq_filterMap] at stampRead
  have haveStamp : (!segment.tsValues.isEmpty) = seg.stamps.isSome := by
    rw [stamps]
    cases a : segment.tsValues <;> cases b : decoded.options.timestamps <;>
      simp [a, b] at stampRead ⊢
  have optionRead := options.mss
  rw [← mssValues_eq_filterMap] at optionRead
  have localRoom : 12 < TcpLayerTier1.ownMss row.ends.network := by
    cases row.ends.network <;> simp [TcpLayerTier1.ownMss, conn.MSS_V4_eq, conn.MSS_V6_eq]
  unfold reopenSendRoom at zero
  unfold noSendRoom tsUsedWith synHdrSize
  rw [haveStamp]
  cases offered : (row.settings.offer_timestamps && seg.stamps.isSome)
  all_goals
    cases mss : decoded.options.mss with
    | none =>
      have defaultRoom : 12 < TcpLayerTier1.peerSendMss row.ends.network none := by
        cases row.ends.network <;>
          simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]
      rw [mss] at zero
      simp only [offered, Bool.false_eq_true, ↓reduceIte] at zero
      omega
    | some m =>
      rw [mss] at optionRead zero
      change min m.val (TcpLayerTier1.ownMss row.ends.network) - _ = 0 at zero
      cases values : segment.mssValues with
      | nil => simp [values] at optionRead
      | cons n tail =>
        have head : m.val = n := by simpa only [Option.map_some, values, List.head?_cons, Option.some.injEq] using optionRead
        simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
        left
        simp only [offered, Bool.false_eq_true, ↓reduceIte] at zero ⊢
        omega

/-- Select the live TIME-WAIT arm from the decoded reopen guard, SYN freshness
and effective send room. -/
theorem timeWait_reopen_cases
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {P : Prop}
    (target : TargetsRow mem s b i row hasFin)
    (stay : (∀ decoded seg, ReopenInput mem s b i decoded seg → reopenTwScope row seg = false) → P)
    (stale : (∀ decoded seg, ReopenInput mem s b i decoded seg →
        reopenTwScope row seg = true ∧ TcpLayerTier1.timeWaitSynFresh row seg = false) → P)
    (noRoom : (∀ decoded seg, ReopenInput mem s b i decoded seg →
        canReopenTw row seg = true ∧ reopenSendRoom row decoded seg = 0) → P)
    (reopen : (∀ decoded seg, ReopenInput mem s b i decoded seg →
        canReopenTw row seg = true ∧ 0 < reopenSendRoom row decoded seg) → P) : P := by
  have witness := target
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, _, arrival, addr, network, octets,
    decode, _, _, _, _, _⟩ := witness
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨seg, readSeg, _⟩ := seg_of_spec decoded bytes offset
  have sameInput (otherDecoded : fictionet_proto_tcp.segment.Decoded) (otherSeg : arrive.Seg)
      (other : ReopenInput mem s b i otherDecoded otherSeg) :
      otherDecoded = decoded ∧ otherSeg = seg := by
    obtain ⟨proto', dg', src', dst', net', bytes', syns', arrival', addr', network', octets',
      decode', readSeg', _⟩ := other
    rw [arrival] at arrival'
    cases arrival'
    rw [addr] at addr'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addr')
    rw [network] at network'
    obtain rfl := Option.some.inj (Result.ok_injective network')
    rw [octets] at octets'
    obtain rfl := Result.ok_injective octets'
    rw [decode] at decode'
    have matched := Result.ok_injective decode'
    cases matched
    rw [readSeg] at readSeg'
    exact ⟨rfl, (Result.ok_injective readSeg').symm⟩
  by_cases scope : reopenTwScope row seg = true
  · cases fresh : TcpLayerTier1.timeWaitSynFresh row seg
    · apply stale
      intro otherDecoded otherSeg other
      obtain ⟨_, rfl⟩ := sameInput otherDecoded otherSeg other
      exact ⟨scope, fresh⟩
    · have can : canReopenTw row seg = true := Bool.and_eq_true_iff.mpr ⟨scope, fresh⟩
      by_cases room : reopenSendRoom row decoded seg = 0
      · apply noRoom
        intro otherDecoded otherSeg other
        obtain ⟨rfl, rfl⟩ := sameInput otherDecoded otherSeg other
        exact ⟨can, room⟩
      · apply reopen
        intro otherDecoded otherSeg other
        obtain ⟨rfl, rfl⟩ := sameInput otherDecoded otherSeg other
        exact ⟨can, Nat.pos_of_ne_zero room⟩
  · apply stay
    intro otherDecoded otherSeg other
    obtain ⟨_, rfl⟩ := sameInput otherDecoded otherSeg other
    exact Bool.eq_false_iff.mpr scope

end TcpLayerTopCloseArriveReopen
