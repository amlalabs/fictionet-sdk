import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.RtoMs

/-! # TcpLayerTopCloseArriveAckSyncSpec: held and ECE deadlines, advancing timers and Karn kept through arrive_ack_with -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSyncSpec

section SyncAck
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A full advancing ACK with an active hold retains the post-sample deadline
comparison through window bookkeeping and the final row transition. -/
theorem arrive_ack_with_full_held_deadline
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E) (established : c.state = .Established)
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack.val) (full : ack = c.send.max)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result))
    (hold : ((((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((seg.flags &&& arrive.ECE) != 0#u8)) = false) ∧ c.ecn.timer_hold = true) ∨
      result.ecn.timer_hold = true) :
    (core.num.U64.saturating_add result.now (TcpEffect.rtoMs result)).val ≤ result.timers.retransmit.val := by
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by rw [established]; intro h; cases h
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩
    rw [same] at synAcked
    exact Nat.lt_irrefl _ synAcked
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  obtain ⟨step, actual, accepted, _, _, _, _, _, _, _, _, _, deadline, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      (Or.inl established) hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max
      hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  have selected := run.symm.trans ((wrapper notInitial).trans accepted)
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  exact deadline established advancing full hold

#print axioms arrive_ack_with_full_held_deadline

theorem arrive_ack_with_full_ece_deadline
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E) (established : c.state = .Established)
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack.val) (full : ack = c.send.max)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result))
    (_ece : ((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((seg.flags &&& arrive.ECE) != 0#u8)) = true)
    (hold : result.ecn.timer_hold = true) :
    (core.num.U64.saturating_add result.now (TcpEffect.rtoMs result)).val ≤ result.timers.retransmit.val :=
  arrive_ack_with_full_held_deadline iR iM eR eM lwB lwE c seg sack sack_len ack hir
    hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
    hvalid hbound hflight_usize result established synAcked advancing full lifted run (Or.inr hold)

#print axioms arrive_ack_with_full_ece_deadline

/-- The accepted ACK that advances SND.UNA on an ESTABLISHED row: what `accept_ack` leaves in
the retransmission clocks (`AckAdvancingTimers`): SND.UNA's time, the probe time and the
outstanding time kept or set (cleared for the probe time), the retransmission timer off, at
least now plus the post-sample RTO, or the RFC 3168 hold timer kept on a full ACK without
ECN-Echo; the idle deadlines kept when idle is off; the TIME-WAIT reopen flag cleared. -/
theorem arrive_ack_with_advancing_timers
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E) (established : c.state = .Established)
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result)) :
    AckAdvancingTimers c result ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((seg.flags &&& arrive.ECE) != 0#u8)) := by
  have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨by omega, hack_le⟩
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by rw [established]; intro h; cases h
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩
    rw [same] at synAcked
    exact Nat.lt_irrefl _ synAcked
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  obtain ⟨step, actual, accepted, _, _, _, _, _, _, _, _, _, _, timers, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      (Or.inl established) hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max
      hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  have selected := run.symm.trans ((wrapper notInitial).trans accepted)
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  exact timers established advancing

#print axioms arrive_ack_with_advancing_timers

/-- **The Karn marker an advancing ACK does not cover stays active** (RFC 6298 section 3):
on a synchronized row with Timestamps off, `arrive_ack_with` answering `Go` for
an ACK below the timed segment's end leaves an active marker active. -/
theorem arrive_ack_with_karn_kept
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result)) :
    AckKarnKept c result ack := by
  have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨by omega, hack_le⟩
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩
    rw [same] at synAcked
    exact Nat.lt_irrefl _ synAcked
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  obtain ⟨step, actual, accepted, _, _, _, _, _, _, _, _, _, _, _, _, _, kept, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge
      huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  have selected := run.symm.trans ((wrapper notInitial).trans accepted)
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  exact kept advancing

#print axioms arrive_ack_with_karn_kept

/-- **The Karn marker an ACK of our SYN does not cover stays** (RFC 6298 section 3): the
same as `arrive_ack_with_karn_kept` when SND.UNA = ISS, where `arrive_ack_with` first runs
`ack_of_syn`, which writes only the send window and the cold mask, and then `accept_ack`
(`TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec`). -/
theorem arrive_ack_with_karn_kept_syn
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack pos : U64)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (synEdge : c.send.una = c.send.iss)
    (advancing : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok pos)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result)) :
    AckKarnKept c result ack := by
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨_, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  obtain ⟨wnd, hwnd, -⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
  obtain ⟨cm, -, -, hcms1, hrun⟩ := initial ⟨synEdge, advancing⟩ wnd pos hpos hwnd
  obtain ⟨step, actual, accepted, _, _, _, _, _, _, _, _, _, _, _, _, _, kept, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE
      { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with
        window := wnd, wl1 := pos, wl2 := ack,
        max_window := if wnd > c.incarnation.send.max_window then wnd
          else c.incarnation.send.max_window } }
      seg sack sack_len ack ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hack_le⟩
      hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
      huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  have selected := run.symm.trans (hrun.trans accepted)
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  exact kept advancing

#print axioms arrive_ack_with_karn_kept_syn

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec
