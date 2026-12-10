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
import TcpLayer.Lemmas.Tier1.TakeGeneralResetQueueFull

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

/-! # Phase 3 (close): shared facts for a SYN reaching a TIME-WAIT row -/

variable {M Bf Rn Rw Ow : Type}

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
      TwPreserved.with_clock now1 row1.owes htw1, hntw1⟩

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

end TcpLayerTopCloseArriveReopen
