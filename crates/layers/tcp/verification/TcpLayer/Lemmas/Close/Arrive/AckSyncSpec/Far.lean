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
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Core
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Conn.TimersNone

/-! # TcpLayerTopCloseArriveAckSyncSpec: the retransmit deadline at FAR -/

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

/-- `seq.FAR` is the largest `u64`. -/
private theorem eq_far_of_le {x : U64} (h : seq.FAR.val ≤ x.val) : x = seq.FAR := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hx : x.val < 2 ^ 64 := by have := x.hBounds; simpa using this
  exact UScalar.eq_of_val_eq (by omega)

/-- `now.saturating_add(d)` at `now = seq.FAR` is `seq.FAR`. -/
private theorem saturating_add_far (d : U64) :
    core.num.U64.saturating_add seq.FAR d = seq.FAR := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  apply eq_far_of_le
  rw [core.num.U64.saturating_add_val_eq, hmax, hfar]
  omega

/-- The user timeout and retry origins and, at the clock's last value, the retransmission deadline from the ACK
stage's row through `after_ack`: the stage keeps both origins or sets them to the clock, and arms
only `now.saturating_add(rto)` (`seq.FAR` at `now = seq.FAR`), keeps the old deadline on an ACK of
nothing new, or on an ACK of everything sets the end of the ECN hold; `after_ack` keeps both or stops the timer. -/
private theorem ack_timers_of_stage {c r c' : conn.Conn B E} {step : arrive.Step}
    {ack : U64}
    (nonadv : ¬ c.send.una.val < ack.val →
      (r.timers.retransmit = c.timers.retransmit ∨
        r.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
      StallClocks c.now c.retrans r.retrans)
    (adv : c.send.una.val < ack.val → AdvanceUnaTimers c r ack)
    (after : arrive.Conn.after_ack iR iM eR eM r = ok (step, c')) :
    StallClocks c.now c.retrans c'.retrans ∧
    (c.now = seq.FAR → c'.timers.retransmit = seq.FAR ∨
      (¬ c.send.una.val < ack.val ∧ c'.timers.retransmit = c.timers.retransmit) ∨
      (c.send.una.val < ack.val ∧ ack = c.send.max ∧ c.ecn.timer_hold = true ∧
        c'.timers.retransmit = c.ecn.hold_end)) := by
  have since : StallClocks c.now c.retrans r.retrans := by
    by_cases a : c.send.una.val < ack.val
    · exact ⟨Or.inr (adv a).1.1, (adv a).1.2⟩
    · exact (nonadv a).2
  have stage (far : c.now = seq.FAR) : r.timers.retransmit = seq.FAR ∨
      (¬ c.send.una.val < ack.val ∧ r.timers.retransmit = c.timers.retransmit) ∨
      (c.send.una.val < ack.val ∧ ack = c.send.max ∧ c.ecn.timer_hold = true ∧
        r.timers.retransmit = c.ecn.hold_end) := by
    by_cases a : c.send.una.val < ack.val
    · rcases (adv a).2.2.2.1 with h | h | ⟨full, held, -, h⟩
      · exact Or.inl h
      · left
        rw [far, saturating_add_far] at h
        exact eq_far_of_le h
      · exact Or.inr (Or.inr ⟨a, full, held, h⟩)
    · rcases (nonadv a).1 with h | h
      · exact Or.inr (Or.inl ⟨a, h⟩)
      · left; rw [h, far, saturating_add_far]
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM r
  rw [after] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match r.send.fin with | .Sent at' => r.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : r.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : r.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨since, stage⟩
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨since, stage⟩
    · by_cases isClosing : r.state = .Closing
      · obtain ⟨_, tm, same, retransmit, _⟩ := closing isClosing
        rw [same]; exact ⟨since, fun _ => Or.inl retransmit⟩
      · by_cases isLast : r.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]; exact ⟨since, fun _ => Or.inl (by change conn.Timers.NONE.retransmit = seq.FAR; rewrite [conn.Timers.NONE_eq]; rfl)⟩
        · rw [(other isWait isClosing isLast).2]
          exact ⟨since, stage⟩
  · rw [(normal fin).2]
    exact ⟨since, stage⟩

/-- **The user timeout and retry origins and the retransmission deadline after an in-range ACK at the clock's
last value** (RFC 6298 section 5.3; arrive.rs `advance_una_inner`, `zwp_acked`,
`handle_ece`, `after_ack`). `arrive_ack_with` keeps both origins or sets them to the clock. At
`now = seq.FAR` every deadline the ACK stage arms, `now.saturating_add(rto)`, is `seq.FAR`, so
the deadline after it is `seq.FAR`, the old one when the ACK acknowledges nothing new, or the end
of the ECN hold when it acknowledges everything (`SEG.ACK = SND.MAX`) under that hold. A partial
ACK leaves `seq.FAR`. -/
theorem arrive_ack_with_retransmit_at_far
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (inRange : TcpEffect.AckInside c ack)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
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
    {step : arrive.Step} {c' : conn.Conn B E}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c')) :
    StallClocks c.now c.retrans c'.retrans ∧
    (c.now = seq.FAR → c'.timers.retransmit = seq.FAR ∨
      (¬ c.send.una.val < ack.val ∧ c'.timers.retransmit = c.timers.retransmit) ∨
      (c.send.una.val < ack.val ∧ ack = c.send.max ∧ c.ecn.timer_hold = true ∧
        c'.timers.retransmit = c.ecn.hold_end)) := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have inside := inRange
  have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨Nat.le_trans (TcpEffect.window_low_le_ackLow c) inRange.low, inRange.high⟩
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack lifted inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpEffect.offered_by_val iR iM eR eM c seg hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1
      omega
    obtain ⟨step', c'', r, ⟨acc, -, -, -, -, -, -, -, -, -, -, nonadv, -, -, -, adv, -⟩, after, -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.send wnd pos ack with max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf ⟨flightWf.bounds, flightWf.beforeSyn⟩ hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans (hrun.trans acc)))
    exact ack_timers_of_stage iR iM eR eM (fun a => ⟨(nonadv a).2.2.2.1.1, (nonadv a).2.2.2.2.1⟩)
      (fun a => (adv a).1) after
  · obtain ⟨step', c'', r, ⟨acc, -, -, -, -, -, -, -, -, -, -, nonadv, -, -, -, adv, -⟩, after, -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans ((wrapper synAck).trans acc)))
    exact ack_timers_of_stage iR iM eR eM (fun a => ⟨(nonadv a).2.2.2.1.1, (nonadv a).2.2.2.2.1⟩)
      (fun a => (adv a).1) after

#print axioms arrive_ack_with_retransmit_at_far

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec
