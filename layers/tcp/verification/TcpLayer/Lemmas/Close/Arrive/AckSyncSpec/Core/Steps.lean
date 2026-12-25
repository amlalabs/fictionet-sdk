import FictionetLayerTcp
import StorageLaws
import TcpLayer.Lemmas.Row.Edge.Taken
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StallClocks
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AdvancingAckStageTimers
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Duplicate.DuplicateTotalCapSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Arrive.ResendIntoClosed
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveSyncSpec
open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSyncSpec

/-- Flight bounds and the actual ACK receipt before and after FIN settlement. -/
structure AcceptAckFlightPost {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before row after : conn.Conn B E) (ack : U64) : Prop where
  rowFlight : PlanningFlightWf law row
  afterFin : PlanningFlightWf law after
  acknowledgement : ∃ acknowledged : conn.Conn B E,
    AckStageFlightPost law before acknowledged ack ∧ row.flight = acknowledged.flight
  /-- Output owed stays owed: `advance_una_inner` and `record_window` only set `owes`. -/
  owed : before.owes = true → row.owes = true

/-- The data octets an acceptable ACK takes are fewer than `2 ^ usize::BITS`. -/
theorem acked_octets_lt {fin : conn.Fin} {una top ack iss : U64} (high : ack.val ≤ top.val)
    (fits : top.val - una.val < 2 ^ UScalarTy.Usize.numBits) :
    min ack.val (match fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max una.val (iss.val + 1) < 2 ^ UScalarTy.Usize.numBits :=
  (Nat.sub_le_sub_right (Nat.min_le_left _ _) _).trans_lt
    ((Nat.sub_le_sub_left (Nat.le_max_left _ _) _).trans_lt
      ((Nat.sub_le_sub_right high _).trans_lt fits))

/-- The ACK stage only sets `owes` (`Conn::advance_una_inner` when `Flight::acknowledge` asks
for output). -/
theorem AckStageFlightPost.owed {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E} {ack : U64}
    (post : AckStageFlightPost law before after ack) (owed : before.owes = true) :
    after.owes = true := by
  have changes := post.changes
  split at changes
  · obtain ⟨pending, -, owes⟩ := changes
    rw [owes]
    split
    · rfl
    · exact owed
  · rw [changes.2]
    exact owed

/-- Preparing the first ACK can change the advertised window and mask without
changing the inputs the flight acknowledgement reads. -/
theorem AcceptAckFlightPost.of_before_reads {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before prepared row after : conn.Conn B E} {ack : U64}
    (post : AcceptAckFlightPost law prepared row after ack)
    (flight : prepared.flight = before.flight) (una : prepared.send.una = before.send.una)
    (owed : prepared.owes = before.owes) :
    AcceptAckFlightPost law before row after ack := by
  obtain ⟨acknowledged, stage, tracked⟩ := post.acknowledgement
  refine ⟨post.rowFlight, post.afterFin, ⟨acknowledged, ⟨stage.wf, ?_⟩, tracked⟩,
    fun before => post.owed (owed.trans before)⟩
  simpa only [flight, una, owed] using stage.changes

section SyncAckSteps
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem accept_ack_step4_take_window
    (c self2 self3 : conn.Conn B E) (seg : arrive.Seg) (ack offered : U64)
    (hir2 : ack.val ≤ c.send.max.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hoff_eq : offered.val = TcpEffect.offeredWindow c.agreed.send_shift seg)
    (hu2 : self2.send.una = c.send.una)
    (h3_rcv : self3.recv = c.recv)
    (h3_max : self3.send.max = c.send.max)
    (h3_win : self3.send.window = c.send.window)
    (h3_wl1 : self3.send.wl1 = c.send.wl1)
    (h3_wl2 : self3.send.wl2 = c.send.wl2)
    (h3_taken : TcpLayerEdge.Same c.send self3.send) :
    let s3_rx : conn.Conn B E := { self3 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window }
    let row4 (w4 wl1_4 wl2_4 tk4 ed4 : U64) (cm4 : U8) (pa4 : conn.Answered) (os4 : U64) (ret4 : conn.RetransLimits)
        (owes4 : Bool) (tm4 : conn.Timers) : conn.Conn B E := { s3_rx with
      owes := owes4
      incarnation.send := { self3.send with window := w4, wl1 := wl1_4, wl2 := wl2_4, taken := tk4, edge := ed4 }
      incarnation.cold_mask := cm4, incarnation.probe_answered := pa4, incarnation.outstanding_since := os4, incarnation.retrans := ret4, incarnation.timers := tm4 }
    ∃ (w4 wl1_4 wl2_4 tk4 ed4 : U64) (cm4 : U8) (pa4 : conn.Answered) (os4 : U64)
      (ret4 : conn.RetransLimits) (owes4 : Bool),
      (∃ tm4 : conn.Timers, (if (self2.send.una <= ack) && (ack <= self3.send.max) then do
        let position ← seq.lift_seq self3.recv.next seg.seq
        arrive.Conn.take_window iR iM eR eM s3_rx position self2.send.una ack offered
       else ok s3_rx) =
      ok (row4 w4 wl1_4 wl2_4 tk4 ed4 cm4 pa4 os4 ret4 owes4 tm4) ∧
      TimersWaited self3 (row4 w4 wl1_4 wl2_4 tk4 ed4 cm4 pa4 os4 ret4 owes4 tm4)) ∧
      (c.send.una.val ≤ ack.val →
        ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
          ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
            w4.val = TcpEffect.offeredWindow c.agreed.send_shift seg ∧ wl1_4 = pos ∧ wl2_4 = ack ∧
              TcpLayerEdge.Took c.send { self3.send with taken := tk4, edge := ed4 } ack
                (TcpEffect.offeredWindow c.agreed.send_shift seg)) ∧
          ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
            w4.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
              else c.send.window.val - (ack.val - c.send.una.val)) ∧
            wl1_4 = c.send.wl1 ∧ wl2_4 = c.send.wl2 ∧
              TcpLayerEdge.Left c.send { self3.send with taken := tk4, edge := ed4 } ack
                (TcpEffect.offeredWindow c.agreed.send_shift seg))) ∧
      (ack.val < c.send.una.val → w4 = c.send.window ∧ wl1_4 = c.send.wl1 ∧ wl2_4 = c.send.wl2 ∧
        TcpLayerEdge.Same c.send { self3.send with taken := tk4, edge := ed4 }) ∧
      ((cm4 = self3.cold_mask ∧ pa4 = self3.probe_answered ∧ os4 = self3.outstanding_since ∧
          ∃ since : U64, ret4 = { self3.retrans with una_since := since }) ∨
        (w4 = 0#u64 ∧
          (cm4.val &&& conn.COLD_DEFERRED.val) = (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          ret4.r2_syn_ms = self3.retrans.r2_syn_ms ∧ ret4.probe_seen = self3.retrans.probe_seen ∧
          ret4.negative_advice_owed = self3.retrans.negative_advice_owed ∧
          (ret4.r1_advised = true → self3.retrans.r1_advised = true) ∧
          (pa4 = self3.probe_answered ∨
            (pa4 = conn.Answered.Yes ∧ self3.retrans.probe_seen = true)))) ∧
      (¬ self3.send.iss.val < self3.send.una.val →
        ret4.retry_since = self3.retrans.retry_since ∧
        ret4.r1_advised = self3.retrans.r1_advised ∧ os4 = self3.outstanding_since ∧
        ret4.retransmissions = self3.retrans.retransmissions) ∧
      StallClocks self3.now self3.retrans ret4 ∧
      (ret4.retransmissions = self3.retrans.retransmissions ∨ ret4.retransmissions = 0#u8) ∧
      (self3.owes = true → owes4 = true) := by
  intro s3_rx row4
  have raised : (TcpEffect.offeredEdge s3_rx ack offered).val =
      max c.send.edge.val (min U64.max (ack.val + TcpEffect.offeredWindow c.agreed.send_shift seg)) := by
    rw [TcpEffect.offeredEdge_val, hoff_eq]
    exact congrArg (fun edge : U64 => max edge.val _) h3_taken.2
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  -- the last steps of `take_window` on a row that the window update left with the timers as they were
  have waits {run : Result (conn.Conn B E)} {taken : conn.Conn B E}
      (_ : run = ok (TcpEffect.waitedRow (TcpEffect.closedSince s3_rx taken)))
      (timers : self3.timers = taken.timers) :
      TimersWaited self3 (TcpEffect.waitedRow (TcpEffect.closedSince s3_rx taken)) :=
    (TimersWaited.of_waited _).frame timers rfl rfl rfl rfl rfl rfl
  have closes {run : Result (conn.Conn B E)} {taken : conn.Conn B E}
      (_ : run = ok (TcpEffect.waitedRow (TcpEffect.closedSince s3_rx taken)))
      (now : taken.now = self3.now) (clocks : StallClocks self3.now self3.retrans taken.retrans) :
      StallClocks self3.now self3.retrans (TcpEffect.closedSince s3_rx taken).retrans :=
    clocks.trans (now ▸ .of_closed s3_rx taken)
  by_cases huw : (self2.send.una <= ack) && (ack <= self3.send.max)
  · obtain ⟨i2, hi2, _⟩ := ok_of_spec (lift_seq_spec self3.recv.next seg.seq (by rw [h3_rcv]; omega))
    have hle : c.send.una.val ≤ ack.val := by
      have h := huw; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rw [← hu2]; exact h.1
    have hi2' : seq.lift_seq c.recv.next seg.seq = ok i2 := by rw [← h3_rcv]; exact hi2
    have taken := show (if (self2.send.una <= ack) && (ack <= self3.send.max) then do
        let position ← seq.lift_seq self3.recv.next seg.seq
        arrive.Conn.take_window iR iM eR eM s3_rx position self2.send.una ack offered
       else ok s3_rx) = arrive.Conn.take_window iR iM eR eM s3_rx i2 self2.send.una ack offered by
      simp only [huw, ↓reduceIte, hi2, bind_ok]
    have hwl1 : s3_rx.send.wl1 = c.send.wl1 := h3_wl1
    have hwl2 : s3_rx.send.wl2 = c.send.wl2 := h3_wl2
    have hua : self2.send.una.val ≤ ack.val := by rw [hu2]; exact hle
    obtain ⟨c4, hup, hc4⟩ := record_window_spec iR iM eR eM s3_rx i2 ack offered
    dsimp only at hc4
    obtain ⟨hkept, hshr⟩ := take_window_spec iR iM eR eM s3_rx c4 i2 self2.send.una ack offered hua hup
    by_cases hnew : (TcpProtoSpec.lt32 (UInt32.ofNat s3_rx.send.wl1.val) (UInt32.ofNat i2.val) ||
        (decide (UInt32.ofNat s3_rx.send.wl1.val = UInt32.ofNat i2.val) &&
         TcpProtoSpec.le32 (UInt32.ofNat s3_rx.send.wl2.val) (UInt32.ofNat ack.val))) = true
    · simp only [hnew, ↓reduceIte] at hc4
      subst hc4
      have hk := hkept ⟨rfl, rfl⟩
      refine ⟨offered, i2, ack, offered, TcpEffect.offeredEdge s3_rx ack offered, self3.cold_mask, self3.probe_answered, self3.outstanding_since,
        { self3.retrans with una_since := _ },
        (if offered > s3_rx.incarnation.send.window then
          (if s3_rx.flight.retry_end != 0#u64 then true else s3_rx.owes) else s3_rx.owes),
        ⟨_, taken.trans hk, waits hk rfl⟩,
        fun _ => ⟨i2, hi2', fun _ => ⟨hoff_eq, rfl, rfl, hoff_eq, raised⟩, fun hf => ?_⟩,
        fun h => absurd hle (by omega), Or.inl ⟨rfl, rfl, rfl, _, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
          closes hk rfl (.refl _ _), Or.inl rfl,
          fun owed => by split <;> (try split) <;> first | rfl | exact owed⟩
      rw [hwl1, hwl2] at hnew
      rw [hnew] at hf; cases hf
    · simp only [hnew, Bool.false_eq_true, ↓reduceIte] at hc4
      subst hc4
      rw [hwl1, hwl2] at hnew
      have hnotT : ∀ (h : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat i2.val) ||
          (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat i2.val) &&
           TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true), False :=
        fun h => hnew h
      by_cases hk : s3_rx.send.wl1 = i2 ∧ s3_rx.send.wl2 = ack
      · have hkc : c.send.wl1 = i2 ∧ c.send.wl2 = ack := ⟨hwl1 ▸ hk.1, hwl2 ▸ hk.2⟩
        refine ⟨self3.send.window, self3.send.wl1, self3.send.wl2, self3.send.taken, TcpEffect.offeredEdge s3_rx ack offered, self3.cold_mask,
          self3.probe_answered, self3.outstanding_since, { self3.retrans with una_since := _ }, self3.owes,
          ⟨_, taken.trans (hkept hk), waits (hkept hk) rfl⟩,
          fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
            fun _ => ⟨by simp only [hkc.1, hkc.2, and_self, ↓reduceIte]; rw [h3_win], h3_wl1, h3_wl2, h3_taken.1, raised⟩⟩,
          fun h => absurd hle (by omega), Or.inl ⟨rfl, rfl, rfl, _, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
          (closes (hkept hk) rfl (.refl _ _) :), Or.inl rfl, id⟩
      · have hkc : ¬ (c.send.wl1 = i2 ∧ c.send.wl2 = ack) := fun h => hk ⟨hwl1 ▸ h.1, hwl2 ▸ h.2⟩
        obtain ⟨w, hwv, hnz, hz⟩ := hshr hk
        have hwv' : w.val = c.send.window.val - (ack.val - c.send.una.val) := by
          rw [hwv, hu2]; rw [show s3_rx.send.window = c.send.window from h3_win]
        by_cases hw0 : w.val = 0
        · by_cases acked : self3.send.iss.val < self3.send.una.val
          · obtain ⟨cm, hzwp, hdef, -⟩ :=
              zwp_acked_spec iR iM eR eM { s3_rx with incarnation.send := { s3_rx.send with
                window := w, edge := TcpEffect.offeredEdge s3_rx ack offered } } acked
            refine ⟨w, self3.send.wl1, self3.send.wl2, self3.send.taken, TcpEffect.offeredEdge s3_rx ack offered, cm,
              (if self3.retrans.probe_seen then conn.Answered.Yes else self3.probe_answered),
              self3.now,
              { self3.retrans with
                una_since := _,
                retry_since := self3.now,
                probe_since := seq.FAR,
                retransmissions := 0#u8,
                r1_advised := false }, self3.owes,
              ⟨_, taken.trans (hz hw0 _ hzwp), waits (hz hw0 _ hzwp) rfl⟩,
              fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                fun _ => ⟨by simp only [hkc, ↓reduceIte]; exact hwv', h3_wl1, h3_wl2, h3_taken.1, raised⟩⟩,
              fun h => absurd hle (by omega),
              Or.inr ⟨UScalar.eq_of_val_eq (by rw [hw0]; rfl), hdef, rfl, rfl, rfl,
                (fun h => by cases h), ?_⟩, fun h => (h acked).elim,
              closes (hz hw0 _ hzwp) rfl (.of_zwp _), Or.inr rfl, id⟩
            cases hs : self3.retrans.probe_seen
            · exact Or.inl (by simp [hs])
            · exact Or.inr ⟨by simp [hs], rfl⟩
          · obtain ⟨cm, hzwp, hdef, -⟩ :=
              zwp_acked_before_syn_ack iR iM eR eM
                { s3_rx with incarnation.send := { s3_rx.send with
                window := w, edge := TcpEffect.offeredEdge s3_rx ack offered } }
                (Nat.le_of_not_gt acked)
            refine ⟨w, self3.send.wl1, self3.send.wl2, self3.send.taken, TcpEffect.offeredEdge s3_rx ack offered, cm, self3.probe_answered,
              self3.outstanding_since, { self3.retrans with una_since := _, probe_since := seq.FAR }, self3.owes,
              ⟨_, taken.trans (hz hw0 _ hzwp), waits (hz hw0 _ hzwp) rfl⟩,
              fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                fun _ => ⟨by simp only [hkc, ↓reduceIte]; exact hwv', h3_wl1, h3_wl2, h3_taken.1, raised⟩⟩,
              fun h => absurd hle (by omega),
              Or.inr ⟨UScalar.eq_of_val_eq (by rw [hw0]; rfl), hdef, rfl, rfl, rfl, id, Or.inl rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
              closes (hz hw0 _ hzwp) rfl (.refl _ _), Or.inl rfl, id⟩
        · refine ⟨w, self3.send.wl1, self3.send.wl2, self3.send.taken, TcpEffect.offeredEdge s3_rx ack offered, self3.cold_mask,
            self3.probe_answered, self3.outstanding_since, { self3.retrans with una_since := _ }, self3.owes,
            ⟨_, taken.trans (hnz hw0), waits (hnz hw0) rfl⟩,
            fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
              fun _ => ⟨by simp only [hkc, ↓reduceIte]; exact hwv', h3_wl1, h3_wl2, h3_taken.1, raised⟩⟩,
            fun h => absurd hle (by omega), Or.inl ⟨rfl, rfl, rfl, _, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
            closes (hnz hw0) rfl (.refl _ _), Or.inl rfl, id⟩
  · have hnot : ¬ c.send.una.val ≤ ack.val := by
      intro hle
      apply huw
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hm : ack.val ≤ self3.send.max.val := by rw [h3_max]; exact hir2
      rw [hu2]
      exact ⟨hle, hm⟩
    exact ⟨self3.send.window, self3.send.wl1, self3.send.wl2, self3.send.taken, self3.send.edge, self3.cold_mask,
      self3.probe_answered, self3.outstanding_since, self3.retrans, self3.owes,
      ⟨self3.timers, by simp only [huw, Bool.false_eq_true, ↓reduceIte]; rfl, .of_eq rfl⟩,
      fun h => absurd h hnot, fun _ => ⟨h3_win, h3_wl1, h3_wl2, h3_taken⟩, Or.inl ⟨rfl, rfl, rfl, _, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      .refl _ _, Or.inl rfl, id⟩

theorem accept_ack_step5_zwp_acked
    (c self3 : conn.Conn B E) (seg : arrive.Seg)
    (w4 wl1_4 wl2_4 tk4 ed4 : U64) (cm4 : U8) (pa4 : conn.Answered) (os4 : U64)
    (ret4 : conn.RetransLimits) (owes4 : Bool) (tm4 : conn.Timers)
    (h3_cms : ColdMaskSound self3)
    (h3_def : (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (h3_now : self3.now = c.now)
    (h3_r2sm : self3.retrans.r2_syn_ms = c.retrans.r2_syn_ms)
    (h3_ps : self3.retrans.probe_seen = c.retrans.probe_seen)
    (h3_nao : self3.retrans.negative_advice_owed = c.retrans.negative_advice_owed)
    (h4_zwp : (cm4 = self3.cold_mask ∧ pa4 = self3.probe_answered ∧ os4 = self3.outstanding_since ∧
        ∃ since : U64, ret4 = { self3.retrans with una_since := since }) ∨
      (w4 = 0#u64 ∧
        (cm4.val &&& conn.COLD_DEFERRED.val) = (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ret4.r2_syn_ms = self3.retrans.r2_syn_ms ∧ ret4.probe_seen = self3.retrans.probe_seen ∧
        ret4.negative_advice_owed = self3.retrans.negative_advice_owed ∧
        (ret4.r1_advised = true → self3.retrans.r1_advised = true) ∧
        (pa4 = self3.probe_answered ∨
          (pa4 = conn.Answered.Yes ∧ self3.retrans.probe_seen = true))))
    (ret4_before_syn : ¬ self3.send.iss.val < self3.send.una.val →
      ret4.retry_since = self3.retrans.retry_since ∧
      ret4.r1_advised = self3.retrans.r1_advised ∧ os4 = self3.outstanding_since ∧
      ret4.retransmissions = self3.retrans.retransmissions)
    (clocks4 : StallClocks self3.now self3.retrans ret4) :
    let s3_rx : conn.Conn B E := { self3 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window }
    let self4 : conn.Conn B E := TcpEffect.resendIntoClosed { s3_rx with
      owes := owes4,
      incarnation.send := { self3.send with window := w4, wl1 := wl1_4, wl2 := wl2_4, taken := tk4, edge := ed4 },
      incarnation.cold_mask := cm4, incarnation.probe_answered := pa4, incarnation.outstanding_since := os4, incarnation.retrans := ret4, incarnation.timers := tm4 }
    ∃ (cm5 : U8) (pa5 : conn.Answered) (os5 : U64) (ret5 : conn.RetransLimits),
      (if (self3.send.window = 0#u64) || (self4.send.window = 0#u64) then
        alive.Conn.zwp_acked iR iM eR eM self4
       else ok self4) =
      ok { self4 with incarnation.cold_mask := cm5, incarnation.probe_answered := pa5, incarnation.outstanding_since := os5, incarnation.retrans := ret5 } ∧
      (cm5.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { self4 with incarnation.cold_mask := cm5, incarnation.probe_answered := pa5, incarnation.outstanding_since := os5, incarnation.retrans := ret5 } ∧
      ret5.r2_syn_ms = c.retrans.r2_syn_ms ∧ ret5.probe_seen = c.retrans.probe_seen ∧
      ret5.negative_advice_owed = c.retrans.negative_advice_owed ∧
      StallClocks c.now self3.retrans ret5 ∧
      (ret5.probe_since = self3.retrans.probe_since ∨ ret5.probe_since = seq.FAR) ∧
      (os5 = self3.outstanding_since ∨ os5 = c.now) ∧
      (ret5.r1_advised = true → self3.retrans.r1_advised = true) ∧
      ((self3.send.window = 0#u64 ∨ w4 = 0#u64) → ret5.probe_since = seq.FAR) ∧
      (pa5 = self3.probe_answered ∨ (pa5 = conn.Answered.Yes ∧ c.retrans.probe_seen = true)) ∧
      (self4.send.iss.val < self4.send.una.val →
        w4 = 0#u64 → c.retrans.probe_seen = true → pa5 = conn.Answered.Yes) ∧
      (let probe := self4.send.iss.val < self4.send.una.val ∧
          (self3.send.window = 0#u64 ∨ w4 = 0#u64)
       (probe → ret5.retry_since = c.now ∧ ret5.retransmissions = 0#u8 ∧
         ret5.r1_advised = false) ∧
       (¬ probe → ret5.retry_since = self3.retrans.retry_since ∧
         ret5.retransmissions = self3.retrans.retransmissions)) := by
  intro s3_rx self4
  rw [h3_now] at clocks4
  have hpa4 : pa4 = self3.probe_answered ∨
      (pa4 = conn.Answered.Yes ∧ c.retrans.probe_seen = true) := by
    rcases h4_zwp with ⟨-, h, -⟩ | ⟨-, -, -, -, -, -, h⟩
    · exact Or.inl h
    · exact h.imp id (fun ⟨yes, seen⟩ => ⟨yes, h3_ps.symm.trans seen⟩)
  have hdef4 : (cm4.val &&& conn.COLD_DEFERRED.val) =
      (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rcases h4_zwp with ⟨h, -⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  have hret4 : ret4.r2_syn_ms = c.retrans.r2_syn_ms ∧ ret4.probe_seen = c.retrans.probe_seen ∧
      ret4.negative_advice_owed = c.retrans.negative_advice_owed := by
    rcases h4_zwp with ⟨-, -, -, h⟩ | ⟨-, -, syn, seen, advice, -⟩
    · obtain ⟨_, rfl⟩ := h; exact ⟨h3_r2sm, h3_ps, h3_nao⟩
    · exact ⟨syn.trans h3_r2sm, seen.trans h3_ps, advice.trans h3_nao⟩
  by_cases hz : (self3.send.window = 0#u64) || (self4.send.window = 0#u64)
  · by_cases acked : self4.send.iss.val < self4.send.una.val
    · obtain ⟨cm5, hzwp, hdef5, hcms5⟩ := zwp_acked_spec iR iM eR eM self4 acked
      refine ⟨cm5,
        (if self4.retrans.probe_seen then conn.Answered.Yes else self4.probe_answered),
        self4.now,
        (TcpEffect.zwpAckedAfterSyn self4).retrans, (ite_eq_left hz).trans hzwp, hdef5.trans (hdef4.trans h3_def), hcms5,
        hret4.1, hret4.2.1, hret4.2.2, clocks4.trans (h3_now ▸ StallClocks.of_zwp self4),
        Or.inr rfl, Or.inr h3_now,
        (fun h => by cases h), fun _ => rfl, ?_, ?_, ?_⟩
      · have hseen4 : self4.retrans.probe_seen = c.retrans.probe_seen := hret4.2.1
        cases hc : c.retrans.probe_seen
        · rw [hseen4, hc]
          rcases hpa4 with h | ⟨-, h⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact Or.inl h
          · rw [hc] at h; cases h
        · rw [hseen4, hc]
          exact Or.inr ⟨by simp, rfl⟩
      · intro _ _ hs
        have hseen4 : self4.retrans.probe_seen = c.retrans.probe_seen := hret4.2.1
        rw [hseen4, hs]
        simp
      · have zero : self3.send.window = 0#u64 ∨ w4 = 0#u64 := by
          have either := hz
          simp only [Bool.or_eq_true, decide_eq_true_eq] at either
          exact either
        exact ⟨fun _ => ⟨h3_now, rfl, rfl⟩, fun noProbe => (noProbe ⟨acked, zero⟩).elim⟩
    · obtain ⟨cm5, hzwp, hdef5, hcms5⟩ :=
        zwp_acked_before_syn_ack iR iM eR eM self4 (Nat.le_of_not_gt acked)
      obtain ⟨retryKept, r1Kept, osKept, countKept⟩ := ret4_before_syn acked
      exact ⟨cm5, pa4, os4, { ret4 with probe_since := seq.FAR },
        (ite_eq_left hz).trans hzwp,
        hdef5.trans (hdef4.trans h3_def), hcms5, hret4.1, hret4.2.1, hret4.2.2,
        clocks4, Or.inr rfl, Or.inl osKept,
        by change ret4.r1_advised = true → _; rw [r1Kept]; exact id,
        fun _ => rfl, hpa4, fun h => (acked h).elim,
        ⟨fun probe => (acked probe.1).elim, fun _ => ⟨retryKept, countKept⟩⟩⟩
  · have either := hz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at either
    have hw4_nz : self4.send.window ≠ 0#u64 := either.2
    rcases h4_zwp with ⟨e1, e2, e3, since, e4⟩ | ⟨hw0, -⟩
    · subst e1 e2 e3 e4
      have hcms4 : ColdMaskSound self4 :=
        coldMaskSound_of_window_nz h3_cms rfl rfl rfl rfl rfl rfl rfl rfl
          (fun h => absurd h hw4_nz) rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨self3.cold_mask, self3.probe_answered, self4.outstanding_since, self4.retrans, ite_eq_right hz,
        h3_def, hcms4, h3_r2sm, h3_ps, h3_nao, clocks4, Or.inl rfl, Or.inl rfl,
        id, fun h => h.elim (absurd · either.1) (absurd · either.2),
        Or.inl rfl, fun _ h => absurd h hw4_nz,
        ⟨fun probe => probe.2.elim (absurd · either.1) (absurd · either.2),
          fun _ => ⟨rfl, rfl⟩⟩⟩
    · exact absurd hw0 hw4_nz

theorem accept_ack_step6_arm_idle (self5 : conn.Conn B E) :
    ∃ (b5 : Bool) (tm6 : conn.Timers) (ka6 ut6 : U64),
      alive.Conn.idle_on iR iM eR eM self5 = ok b5 ∧
      (if b5 then alive.Conn.arm_idle iR iM eR eM self5 else ok self5) =
      ok { self5 with incarnation.timers := tm6, incarnation.keep_alive_at := ka6, incarnation.user_timeout_at := ut6 } ∧
      tm6.persist = self5.timers.persist ∧ tm6.ack = self5.timers.ack ∧
      tm6.time_wait = self5.timers.time_wait ∧
      (tm6.wake.val = min tm6.retransmit.val
        (min tm6.ack.val (min tm6.time_wait.val (min tm6.persist.val tm6.idle.val))) ∨
       tm6 = self5.timers) ∧
      tm6.retransmit = self5.timers.retransmit ∧
      (self5.idle = .Off →
        tm6 = self5.timers ∧ ka6 = self5.keep_alive_at ∧ ut6 = self5.user_timeout_at) ∧
      (self5.idle = .On →
        ka6 = keepAliveVal self5 ∧ ut6 = userTimeoutVal self5 ∧
        tm6.idle.val = min (keepAliveVal self5).val (userTimeoutVal self5).val) := by
  have hion : alive.Conn.idle_on iR iM eR eM self5 =
      ok (match self5.idle with | .Off => false | .On => true) := by
    rw [TcpLayerIdleOn.idle_on_eq]; rfl
  cases hb : (match self5.idle with | .Off => false | .On => true) with
  | false =>
    rw [hb] at hion
    exact ⟨false, self5.timers, self5.keep_alive_at, self5.user_timeout_at,
      hion, (by simp only [Bool.false_eq_true, ↓reduceIte]), rfl, rfl, rfl, Or.inr rfl,
      rfl, (fun _ => ⟨rfl, rfl, rfl⟩), (fun hon => by rw [hon] at hb; cases hb)⟩
  | true =>
    rw [hb] at hion
    obtain ⟨idl, w, harm, hidl, hw⟩ := arm_idle_general_spec iR iM eR eM self5
    exact ⟨true, { self5.timers with idle := idl, wake := w }, keepAliveVal self5, userTimeoutVal self5,
      hion, (by simp only [↓reduceIte, harm]), rfl, rfl, rfl, Or.inl hw,
      rfl, (fun hoff => by rw [hoff] at hb; cases hb), fun _ => ⟨rfl, rfl, hidl⟩⟩

end SyncAckSteps

end TcpLayerTopCloseArriveAckSyncSpec
