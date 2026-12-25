import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Window
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.DuplicateEpoch
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.SameAckEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Conn.RtoMs

/-! # TcpLayerTopDataGeneralGoSameAckFields: the processed row's ECN state on the same-ACK slice -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

section Row
open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoHost
open TcpLayerSackInv (RunsInv)
open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem tailEcnCe_cwr (c : conn.Conn B E) (sg : arrive.Seg) (ce : Bool) :
    (tailEcnCe c sg ce).cwr_owed = c.ecn.cwr_owed ∧
    (tailEcnCe c sg ce).reduced_until = c.ecn.reduced_until ∧
    (tailEcnCe c sg ce).timer_hold = c.ecn.timer_hold ∧
    (tailEcnCe c sg ce).ece_owed =
      (if (ce && ecnOn c) = true then true
       else if (ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) := by
  unfold tailEcnCe tailEcn
  by_cases h1 : (ce && ecnOn c) = true <;>
    by_cases h2 : (ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true <;>
    simp [h1, h2]

/-- The receive tail leaves the end of the hold alone. -/
theorem tailEcnCe_hold_end (c : conn.Conn B E) (sg : arrive.Seg) (ce : Bool) :
    (tailEcnCe c sg ce).hold_end = c.ecn.hold_end := by
  unfold tailEcnCe tailEcn
  split <;> split <;> rfl

/-- The ECN state and retransmission timer after the ACK check's `handle_ece`
step (RFC 3168 section 6.1.2), on the row `s1` that `same_ack_ecn_walk` reads
after the SACK step: it keeps the old row's ECN state, timers, congestion
state, SND.UNA, SND.MAX, clock and RTT state. -/
theorem same_ack_handle_ece {c s1 s2 : conn.Conn B E} {sg : arrive.Seg} {ece : Bool}
    (e1ecn : s1.ecn = c.ecn) (e1tim : s1.timers = c.timers) (e1cong : s1.congestion = c.congestion)
    (e1una : s1.send.una = c.send.una) (e1max : s1.send.max = c.send.max)
    (e1fin : s1.send.fin = c.send.fin) (e1now : s1.now = c.now)
    (e1rtt : s1.rtt = c.rtt) (e1iss : s1.send.iss = c.send.iss)
    (hecev : (ecnOn c && ((sg.flags &&& arrive.ECE) != 0#u8)) = ece)
    (hcall : ece = true → arrive.Conn.handle_ece iR iM eR eM s1 = ok s2)
    (hskip : ece = false → s2 = s1) :
  (eceCut c sg → s2.ecn.cwr_owed = true ∧
      s2.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) ∧
    (¬ eceCut c sg → s2.ecn = c.ecn ∧ s2.timers.retransmit = c.timers.retransmit) ∧
    s2.ecn.ece_owed = c.ecn.ece_owed ∧
    (c.ecn.timer_hold = true → s2.ecn.timer_hold = true) ∧
    (s2.ecn.timer_hold = true → c.ecn.timer_hold = true ∨
      (eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val)) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
      s2.ecn.timer_hold = true ∧
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val ≤
        s2.timers.retransmit.val ∧
      (c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false →
        s2.timers.retransmit =
          core.num.U64.saturating_add c.now (TcpEffect.rtoMs c))) := by
  -- `handle_ece` on `s1`
  have hrto : TcpEffect.rtoMs s1 = TcpEffect.rtoMs c := by
    unfold TcpEffect.rtoMs; rw [show s1.incarnation.rtt = c.incarnation.rtt from e1rtt]
  have hguard1 : (s1.send.una.val = s1.send.iss.val ∨ s1.send.una.val < s1.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd s1.send).val ≤ s1.ecn.reduced_until.val) ↔ eceGuard c := by
    unfold eceGuard
    rw [e1una, e1iss, e1ecn, TcpLayerTier1.eceDataEnd_congr e1fin e1max]
  have hece_c : eceBlock c sg = ece := hecev
  cases hb : ece
  · have hs := hskip hb
    subst hs
    have hnc : ¬ eceCut c sg := fun hc => by
      have := hece_c.symm.trans hc.1; rw [hb] at this; cases this
    refine ⟨fun hc => absurd hc hnc, fun _ => ⟨e1ecn, by rw [e1tim]⟩, by rw [e1ecn],
      fun h => by rw [e1ecn]; exact h, fun h => Or.inl (by rw [← e1ecn]; exact h),
      fun hc => absurd hc hnc⟩
  · have hh := hcall hb
    obtain ⟨rg, rc, rsame⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM s1 s2 hh
    obtain ⟨ho1, ho2, ho3⟩ := TcpLayerTopCloseArriveAckSpec.handle_ece_hold hh
    have hbc : eceBlock c sg = true := by rw [hece_c, hb]
    refine ⟨fun hc => ?_, fun hnc => ?_, by rw [ho1, e1ecn], fun h => ho2 (by rw [e1ecn]; exact h),
      fun h => ?_, fun hc hfl1 => ?_⟩
    · have hng : ¬ (s1.send.una.val < s1.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd s1.send).val ≤ s1.ecn.reduced_until.val) := fun g =>
        hc.2 (hguard1.mp (Or.inr g))
      have hne : s1.incarnation.send.una ≠ s1.incarnation.send.iss := fun e =>
        hc.2 (hguard1.mp (Or.inl (congrArg UScalar.val e)))
      obtain ⟨r1, r2, -⟩ := rc hne
        (Nat.le_of_not_gt fun h => hng (Or.inl h))
        (Nat.lt_of_not_ge fun h => hng (Or.inr h))
      exact ⟨r1, r2.trans (TcpLayerTier1.eceDataEnd_congr e1fin e1max)⟩
    · have hg : eceGuard c := by
        by_contra hng; exact hnc ⟨hbc, hng⟩
      have := (hguard1.mpr hg).elim (fun e => rsame (UScalar.eq_of_val_eq e)) rg
      subst this
      exact ⟨e1ecn, by rw [e1tim]⟩
    · by_cases hA : s1.send.una.val = s1.send.iss.val
      · have hs := rsame (UScalar.eq_of_val_eq hA)
        rw [hs] at h
        exact Or.inl (by rw [← e1ecn]; exact h)
      rcases ho3 h with h1 | ⟨hng, hcw⟩
      · exact Or.inl (by rw [← e1ecn]; exact h1)
      · exact Or.inr ⟨⟨hbc, fun g => (hguard1.mpr g).elim hA hng⟩, by rw [← e1cong]; exact hcw⟩
    · have hng : ¬ (s1.send.una.val < s1.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd s1.send).val ≤ s1.ecn.reduced_until.val) := fun g =>
        hc.2 (hguard1.mp (Or.inr g))
      have hne : s1.incarnation.send.una ≠ s1.incarnation.send.iss := fun e =>
        hc.2 (hguard1.mp (Or.inl (congrArg UScalar.val e)))
      obtain ⟨-, -, hfloor, -⟩ := rc hne
        (Nat.le_of_not_gt fun h => hng (Or.inl h))
        (Nat.lt_of_not_ge fun h => hng (Or.inr h))
      obtain ⟨hhold, rto, hrto1, hset, hkeep⟩ := hfloor
        (by rw [show s1.incarnation.congestion = c.congestion from e1cong]; exact hfl1)
      rw [TcpEffect.rto_ms_eq] at hrto1
      have hrv := (TcpLayerArrive.ok_inj hrto1).symm
      rw [hrv, hrto, e1now] at hset hkeep
      rw [show s1.incarnation.timers = c.incarnation.timers from e1tim,
        show s1.incarnation.ecn = c.incarnation.ecn from e1ecn] at hset hkeep
      refine ⟨hhold, ?_, fun hfar => (hset (Or.inl hfar)).1⟩
      by_cases start : c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false
      · rw [(hset (Or.inl start)).1]
      · by_cases later : (core.num.U64.saturating_add c.now
            (TcpEffect.rtoMs c)).val > c.timers.retransmit.val
        · rw [(hset (Or.inr later)).1]
        · have running : c.timers.retransmit ≠ seq.FAR ∨ c.ecn.timer_hold = true := by
            by_cases far : c.timers.retransmit = seq.FAR
            · right
              cases held : c.ecn.timer_hold with
              | false => exact (start ⟨far, held⟩).elim
              | true => rfl
            · exact Or.inl far
          have bound := Nat.le_of_not_gt later
          have kept := hkeep running bound
          show _ ≤ s2.incarnation.timers.retransmit.val
          rw [kept]; exact bound

#print axioms same_ack_handle_ece

/-- Without a cut (`eceCut`), `handle_ece` (skipped, or its guard in force) keeps the congestion
state the SACK step left, which is the old row's. -/
theorem same_ack_handle_ece_cong {c s1 s2 : conn.Conn B E} {sg : arrive.Seg} {ece : Bool}
    (e1ecn : s1.ecn = c.ecn) (e1cong : s1.congestion = c.congestion)
    (e1una : s1.send.una = c.send.una) (e1max : s1.send.max = c.send.max)
    (e1fin : s1.send.fin = c.send.fin) (e1iss : s1.send.iss = c.send.iss)
    (hecev : (ecnOn c && ((sg.flags &&& arrive.ECE) != 0#u8)) = ece)
    (hcall : ece = true → arrive.Conn.handle_ece iR iM eR eM s1 = ok s2)
    (hskip : ece = false → s2 = s1) (hnc : ¬ eceCut c sg) :
    s2.congestion = c.congestion := by
  have hguard1 : (s1.send.una.val = s1.send.iss.val ∨ s1.send.una.val < s1.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd s1.send).val ≤ s1.ecn.reduced_until.val) ↔ eceGuard c := by
    unfold eceGuard
    rw [e1una, e1iss, e1ecn, TcpLayerTier1.eceDataEnd_congr e1fin e1max]
  have hece_c : eceBlock c sg = ece := hecev
  cases hb : ece
  · rw [hskip hb]; exact e1cong
  · obtain ⟨rg, -, rsame⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM s1 s2 (hcall hb)
    have hbc : eceBlock c sg = true := by rw [hece_c, hb]
    have hg : eceGuard c := by
      by_contra hng; exact hnc ⟨hbc, hng⟩
    rw [(hguard1.mpr hg).elim (fun e => rsame (UScalar.eq_of_val_eq e)) rg]; exact e1cong

#print axioms same_ack_handle_ece_cong

/-- `same_ack_ecn_row` for any receive tail that keeps the send state, the agreement and
the retransmission timer of the row `c2` the ACK check left and takes the tail's ECN
steps (`tailEcnCe`); `c2` stays ESTABLISHED. -/
theorem same_ack_ecn_row_tail (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hseg : SegRel sg x.seg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (vsend : c'.send = c2.send) (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit)
    (est2 : c2.state = c.state) :
    c'.agreed = c.agreed ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
    c'.send.fin = c.send.fin ∧ c2.state = c.state ∧
    c'.ecn.ece_owed =
      (if (ce && ecnOn c) = true then true
       else if (ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) ∧
    (eceCut c sg → c'.ecn.cwr_owed = true ∧
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val ∧
      c'.ecn.reduced_until.val ≤ c.send.max.val) ∧
    (¬ eceCut c sg → ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      c2.congestion.recovery = c.congestion.recovery →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .On →
      c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
    ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .Off →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.ecn.timer_hold = true → c.ecn.timer_hold = true ∨
      (eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val)) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val ≤
        c'.timers.retransmit.val ∧
      (c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false →
        c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c))) ∧
    (c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
    (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
    (¬ eceCut c sg → c'.timers.retransmit = c.timers.retransmit) ∧
    (c2.congestion.recovery ≠ c.congestion.recovery →
      ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      c2.congestion.recovery = .Fast ∧
      (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
      (c.agreed.ecn = .Off →
        c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until)) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨tc1, tc2, tc3, tc4⟩ := tailEcnCe_cwr c2 sg ce
  rw [← tecn] at tc1 tc2 tc3 tc4
  -- the ACK check's row
  obtain ⟨position, lifted, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : TcpEffect.AckInside c position :=
    TcpEffect.AckInside.of_out outside (fun h => by cases h)
  have noAdvance : ¬ c.send.una.val < position.val := Nat.not_lt.mpr unadvanced
  have inRangeFacts := inside range
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have agr2 := inRangeFacts.agreed_kept
  have ece2 := inRangeFacts.ece_owed_kept
  have afterFin := inRangeFacts.fin_transition
  have finKept : c2.send.fin = c.send.fin := by
    have notClosing : c.state ≠ .Closing := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
    have notLast : c.state ≠ .LastAck := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
    simp only [noAdvance, ↓reduceIte] at afterFin
    obtain ⟨ordinary, acknowledged⟩ := afterFin
    by_cases finAcked : (match c.send.fin with
        | .Sent at' => decide (c.send.una.val > at'.val)
        | _ => false) = true
    · have notFinWait : c.state ≠ .FinWait1 := by
        refine hkf1.not_finWait1 lifted noAdvance ?_
        unfold TcpLayerTopDataGeneralGoTakesText.finAckedBy
        simp only [noAdvance, ↓reduceIte]
        exact finAcked
      exact ((acknowledged finAcked).2.2.2 notFinWait notClosing notLast).2.2.2.2.1
    · exact (ordinary (Bool.eq_false_iff.mpr finAcked)).2.2.2.2.1
  simp only [noAdvance, ↓reduceIte] at una2
  have hsame : c'.send.una = c.send.una := by rw [vsend, una2]
  obtain ⟨rt1, _⟩ := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit_tail lwB lwE env hgo hest hkf1
    vsend sameTimer hsame
  -- the walk
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt,
      ⟨e1agr, e1iss⟩, hecev, hcall, hskip, hframe, s2una, s2max, s2has, s2last, s2agr, hdup0, hnodup0, hk30, heldMono,
      hentryE, -⟩ :=
    same_ack_ecn_walk lwE env.sacked hlim env.cong (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo lifted unadvanced
  have hk3 : EcnKeep s3 c2 ∨ EcnEntry s3 c2 := (hk30.imp_left (Or.imp_left And.left)).resolve_right fun hcl => by
    exact absurd hcl.1 (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closing hest)
  have fmss := hframe.mss_kept
  have frec := hframe.recover_kept
  have frecov := hframe.recovery_kept
  have fdup := hframe.duplicate_acks_kept
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have h2 := same_ack_handle_ece (iR := iR) (iM := iM) (eR := eR) (eM := eM) (sg := sg)
    e1ecn e1tim e1cong e1una e1max e1fin e1now e1rtt e1iss hecev hcall hskip
  obtain ⟨c21, c22, c23, c24, c25, c26⟩ := h2
  -- `duplicate` on `s2`
  have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [fmss]; exact env.cong.1
  have hguard2 : (s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una) ↔
      DuplicateFirstGuard c sg.window := by
    unfold DuplicateFirstGuard TcpLayerTopCloseArriveCcSpec.DupFirstGuard
    rw [s2has, s2last, frecov, fdup, frec, s2una]
  have h3 : s3.timers.retransmit = s2.timers.retransmit ∧ s3.ecn.timer_hold = s2.ecn.timer_hold ∧
      (¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → s3.ecn = s2.ecn) ∧
      ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .On →
        s3.ecn.cwr_owed = true ∧ s3.ecn.reduced_until = c.send.max) ∧
      ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .Off → s3.ecn = s2.ecn) := by
    by_cases duplicate : position = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · obtain ⟨hAck, quietTest⟩ := duplicate
      obtain ⟨d1, d2, -, -, -, d6, d7⟩ := duplicate_ecn hmss2 (hdup0 hAck quietTest)
      refine ⟨d1, d2, fun hnf => d6 (fun hh hl hg => hnf ⟨same.mpr hAck, quietTest.1,
          quietTest.2.2.1, hguard2.mp ⟨hh, hl, hg⟩, quietTest.2.2.2, quietTest.2.1⟩),
        fun hf hon => ?_, fun hf hoff => ?_⟩
      · obtain ⟨g1, g2, g3⟩ := hguard2.mpr hf.2.2.2.1
        obtain ⟨d71, -⟩ := d7 g1 g2 g3
        rw [s2max] at d71
        exact d71 (by rw [s2agr]; exact hon)
      · obtain ⟨g1, g2, g3⟩ := hguard2.mpr hf.2.2.2.1
        exact (d7 g1 g2 g3).2 (by rw [s2agr]; exact hoff)
    · have quiet := hnodup0 (fun hAck test => duplicate ⟨hAck, test⟩)
      have noFirst : ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) := by
        rintro ⟨hAck, first⟩
        exact duplicate ⟨same.mp hAck, first.1, first.2.2.2.2, first.2.1, first.2.2.2.1⟩
      subst s3
      exact ⟨rfl, rfl, fun _ => rfl, fun hf => (noFirst hf).elim, fun hf => (noFirst hf).elim⟩
  obtain ⟨d31, d32, d33, d34, d35⟩ := h3
  -- a SACK entry (RFC 6675 section 5) after the duplicate stage: not on the third
  -- duplicate ACK, whose row is already in fast recovery
  have hentry : EcnEntry s3 c2 →
      ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) ∧
      s3.send.max = c.send.max ∧ s3.agreed.ecn = c.agreed.ecn ∧ s3.ecn = s2.ecn ∧
      s3.congestion.recovery = c.congestion.recovery := by
    intro ent
    by_cases duplicate : position = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · obtain ⟨hAck, quietTest⟩ := duplicate
      have run := hdup0 hAck quietTest
      obtain ⟨-, -, -, -, d5, d6, -⟩ := duplicate_ecn hmss2 run
      by_cases g : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una
      · have fast := (TcpLayerTopDataGeneralGoSameAckCong.duplicate_first_cold hmss2 g.1 g.2.1 g.2.2
          run).2.2.2.2.2.1
        rw [ent.2.2.2.1] at fast
        cases fast
      · have noFirst : ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) :=
          fun hf => g (hguard2.mpr hf.2.2.2.1)
        have rf := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss2 run
        have hframe3 : s3.congestion.recovery = s2.congestion.recovery ∧ s3.send = s2.send := by
          by_cases moved : s2.has_rx_ack_window = false ∨ s2.last_rx_ack_window ≠ sg.window
          · obtain ⟨-, e, -, -, fr⟩ := rf.1 moved
            exact ⟨congrArg (·.recovery) e, fr.1⟩
          · have heard : s2.has_rx_ack_window = true := by
              cases hh : s2.has_rx_ack_window
              · exact absurd (Or.inl hh) moved
              · rfl
            have lastW : s2.last_rx_ack_window = sg.window := by
              by_contra hne
              exact moved (Or.inr hne)
            obtain ⟨dq, -, fr⟩ := rf.2 heard lastW (fun hg => g ⟨heard, lastW, hg⟩)
            exact ⟨congrArg (·.recovery) dq.1, fr.1⟩
        exact ⟨noFirst, (congrArg (·.max) hframe3.2).trans s2max,
          (congrArg (·.ecn) d5).trans s2agr, d6 (fun hh hl hg => g ⟨hh, hl, hg⟩),
          hframe3.1.trans frecov⟩
    · have quiet := hnodup0 (fun hAck test => duplicate ⟨hAck, test⟩)
      have noFirst : ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) := by
        rintro ⟨hAck, first⟩
        exact duplicate ⟨same.mp hAck, first.1, first.2.2.2.2, first.2.1, first.2.2.2.1⟩
      subst s3
      exact ⟨noFirst, s2max, s2agr, rfl, frecov⟩
  -- outside the third duplicate ACK the duplicate stage keeps the recovery state
  have hs3rec : ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      s3.congestion.recovery = c.congestion.recovery := by
    intro hnf
    by_cases duplicate : position = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · obtain ⟨hAck, quietTest⟩ := duplicate
      have run := hdup0 hAck quietTest
      by_cases g : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una
      · exact absurd ⟨same.mpr hAck, quietTest.1, quietTest.2.2.1, hguard2.mp g,
          quietTest.2.2.2, quietTest.2.1⟩ hnf
      · have rf := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss2 run
        by_cases moved : s2.has_rx_ack_window = false ∨ s2.last_rx_ack_window ≠ sg.window
        · obtain ⟨-, e, -, -, -⟩ := rf.1 moved
          exact (congrArg (·.recovery) e).trans frecov
        · have heard : s2.has_rx_ack_window = true := by
            cases hh : s2.has_rx_ack_window
            · exact absurd (Or.inl hh) moved
            · rfl
          have lastW : s2.last_rx_ack_window = sg.window := by
            by_contra hne
            exact moved (Or.inr hne)
          obtain ⟨dq, -, -⟩ := rf.2 heard lastW (fun hg => g ⟨heard, lastW, hg⟩)
          exact (congrArg (·.recovery) dq.1).trans frecov
    · have quiet := hnodup0 (fun hAck test => duplicate ⟨hAck, test⟩)
      subst s3
      exact frecov
  have k32 : c2.timers.retransmit = s3.timers.retransmit := by
    rcases hk3 with k | k
    · exact k.2.1
    · exact k.2.1
  have khold : c2.ecn.timer_hold = s3.ecn.timer_hold := by
    rcases hk3 with k | k
    · rw [k.1]
    · rw [k.1]
      unfold TcpLayerArrive.sackEntryEcn
      split <;> rfl
  have hc2 : c2.ecn = s3.ecn ∨ (c2.congestion.recovery ≠ c.congestion.recovery ∧
      c.agreed.ecn = .On ∧
      ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) ∧
      c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = c.send.max) := by
    rcases hk3 with k | k
    · exact Or.inl k.1
    · obtain ⟨nf, smax, sagr, -, srec⟩ := hentry k
      obtain ⟨ke, -, -, knone, kfast⟩ := k
      cases hon : c.agreed.ecn with
      | Off =>
        left
        rw [ke, sagr, hon]
        try rfl
      | On =>
        right
        refine ⟨?_, rfl, nf, ?_, ?_⟩
        · rw [kfast, ← srec, knone]
          intro h
          cases h
        · rw [ke, sagr, hon]
          try rfl
        · rw [ke, sagr, hon, smax]
          try rfl
  -- the processed row
  have hret : c'.timers.retransmit = s2.timers.retransmit := by rw [sameTimer, k32, d31]
  have hhold : c'.ecn.timer_hold = s2.ecn.timer_hold := by rw [tc3, khold, d32]
  refine ⟨tagr.trans agr2, hsame, by rw [vsend, max2], by rw [vsend, finKept],
    est2, ?_, fun hc => ?_,
    fun hnc hnf hrec => ?_, fun hf hon => ?_, fun hf hoff => ?_, fun h => ?_, fun h => ?_,
    fun hc hcw => ?_, rt1, (fun held => by rw [hret]; exact heldMono held), fun hnc => ?_,
    fun hrc hnf => ?_⟩
  · rw [tc4, ece2]
    have hon : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [agr2]
    rw [hon, agr2]
  · rcases hc2 with k31 | ⟨-, -, -, ho, hr⟩
    · by_cases hF : (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg)
      · by_cases hon : c.agreed.ecn = .On
        · obtain ⟨a1, a2⟩ := d34 hF hon
          rw [tc1, tc2, k31, a2]
          exact ⟨a1, TcpLayerTier1.eceDataEnd_le_max c.send, Nat.le_refl _⟩
        · have hoff : c.agreed.ecn = .Off := by cases h : c.agreed.ecn <;> simp_all
          have := hc.1
          unfold eceBlock ecnOn at this
          rw [hoff] at this; simp at this
      · obtain ⟨owed, marker⟩ := c21 hc
        rw [tc1, tc2, k31, d33 hF, marker]
        exact ⟨owed, Nat.le_refl _, TcpLayerTier1.eceDataEnd_le_max c.send⟩
    · rw [tc1, tc2, hr]
      exact ⟨ho, TcpLayerTier1.eceDataEnd_le_max c.send, Nat.le_refl _⟩
  · rcases hc2 with k31 | ⟨hrc, -⟩
    · rw [tc1, tc2, k31, d33 hnf, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · exact absurd hrec hrc
  · rcases hc2 with k31 | ⟨-, -, nf, -⟩
    · obtain ⟨a1, a2⟩ := d34 hf hon
      rw [tc1, tc2, k31]; exact ⟨a1, a2⟩
    · exact absurd hf nf
  · rcases hc2 with k31 | ⟨-, -, nf, -⟩
    · have hnc : ¬ eceCut c sg := by
        intro hc; have := hc.1; unfold eceBlock ecnOn at this; rw [hoff] at this; simp at this
      rw [tc1, tc2, k31, d35 hf hoff, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · exact absurd hf nf
  · rw [hhold]; exact c24 h
  · rw [hhold] at h; exact c25 h
  · obtain ⟨a1, a2, a3⟩ := c26 hc hcw
    exact ⟨by rw [hhold]; exact a1, by rw [hret]; exact a2, fun hfar => by rw [hret]; exact a3 hfar⟩
  · rw [hret]; exact (c22 hnc).2
  · -- the SACK entry (RFC 6675 section 5): fast recovery, with ECN on its marker (CWR owed,
    -- `reduced_until` at SND.MAX, RFC 3168 section 6.1.2), with ECN off the ECN state kept
    have hent : EcnEntry s3 c2 :=
      hentryE (by rw [est2]; exact hest.ne_timeWait) (fun h => hrc (h.trans (hs3rec hnf)))
    obtain ⟨-, smax, sagr, -, -⟩ := hentry hent
    obtain ⟨ke, -, -, -, kfast⟩ := hent
    refine ⟨kfast, fun hon => ?_, fun hoff => ?_⟩
    · rw [tc1, tc2, ke, sagr, hon, smax]
      exact ⟨rfl, rfl⟩
    · have hnc : ¬ eceCut c sg := by
        intro hc; have := hc.1; unfold eceBlock ecnOn at this; rw [hoff] at this; simp at this
      rcases hc2 with k31 | ⟨-, hon, -⟩
      · rw [tc1, tc2, k31, d33 hnf, (c22 hnc).1]; exact ⟨rfl, rfl⟩
      · rw [hoff] at hon; cases hon

#print axioms same_ack_ecn_row_tail

/-- The processed row's ECN state and retransmission timer on the same-ACK
slice, read from the translated ACK check and receive tail: the agreement is
kept; `ece_owed` takes the tail's `<CWR>` and CE steps; `cwr_owed` and
`reduced_until = SND.MAX` are set by a `handle_ece` cut or a fast retransmit
with ECN on, and kept otherwise; the timer hold is never cleared and is set
only by a cut at one segment, which also arms the retransmission timer at
now + RTO unless it already runs later. -/
theorem same_ack_ecn_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false) :
    c'.agreed = c.agreed ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
    c'.send.fin = c.send.fin ∧ c'.state = c.state ∧
    c'.ecn.ece_owed =
      (if (ce && ecnOn c) = true then true
       else if (ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) ∧
    (eceCut c sg → c'.ecn.cwr_owed = true ∧
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val ∧
      c'.ecn.reduced_until.val ≤ c.send.max.val) ∧
    (¬ eceCut c sg → ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      c2.congestion.recovery = c.congestion.recovery →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .On →
      c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
    ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .Off →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.ecn.timer_hold = true → c.ecn.timer_hold = true ∨
      (eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val)) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val ≤
        c'.timers.retransmit.val ∧
      (c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false →
        c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c))) ∧
    (c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
    (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
    (¬ eceCut c sg → c'.timers.retransmit = c.timers.retransmit) ∧
    (c2.congestion.recovery ≠ c.congestion.recovery →
      ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      c2.congestion.recovery = .Fast ∧
      (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
      (c.agreed.ecn = .Off →
        c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until)) := by
  -- the receive tail
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, -, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have est2' : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state lwB lwE env hest hgo posLift).trans
      (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩ :=
    same_ack_ecn_row_tail (x := x) lwB lwE env hseg hgo hest hkf1 hnoadv vsend tagr tecn sameTimer est2'
  exact ⟨r1, r2, r3, r4, vstate.trans r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩

#print axioms same_ack_ecn_row

/-- The same-ACK slice keeps ISS: the receive tail keeps the ACK check's send
state (`vsend`), and the ACK check keeps ISS. -/
theorem same_ack_iss_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hseg : SegRel sg x.seg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (vsend : c'.send = c2.send) :
    c'.send.iss = c.send.iss := by
  obtain ⟨position, lifted, unadvanced, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : TcpEffect.AckInside c position :=
    TcpEffect.AckInside.of_out outside (fun h => by cases h)
  have iss2 := (inside range).iss_kept
  rw [vsend, iss2]

#print axioms same_ack_iss_kept

end Row

end TcpLayerTopDataGeneralGoSameAckFields
