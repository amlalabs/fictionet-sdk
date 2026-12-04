import TcpLayer.Lemmas.Handshake.SynSent.Est.Row
import TcpLayer.Lemmas.NewReno
/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the row the native steps leave

`TcpLayerTopHandshakeSynSentEstRow.arrive_syn_sent_synAck_steps` splits the
acceptable-ACK branch of `arrive.Conn.arrive_syn_sent` (RFC 9293 section
3.10.7.3, fourth check) into `heard`, `agree`, the ECN agreement,
`refresh_cold_mask`, `syn_acked` and `offer_window`. This module gives the
row those steps leave, field by field:

* `agree_synSent_shape`: `agree` on a SYN-SENT row as one record update
  (the receive MSS, the window shifts and scaling, Timestamps with TS.Recent,
  the time it was recorded and Karn's flag, SACK, the send MSS, and the
  congestion state `Congestion.opened` gives, with one SMSS of window after
  a retransmitted SYN, RFC 5681 section 3.1).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstFacts

/-- The Timestamps outcome of `agree`: TS.Recent, the Timestamps option, Karn's
flag and the receive cold fields. With a Timestamps offer of ours and a TSopt
on the segment, Timestamps are on, TS.Recent is SEG.TSval, recorded now, and
Karn's measurement stops (RFC 7323 sections 3.2 and 4.1). -/
def agreeTs {B E : Type} (offer : Bool) (x : conn.Conn B E) (stamps : Option (U32 × U32)) :
    U32 × conn.Stamps × conn.KarnRtt × conn.RecvCold :=
  if offer then
    match stamps with
    | none => (x.incarnation.ts_recent, .Off, x.incarnation.karn, x.incarnation.recv_cold)
    | some (value, _) =>
      (value, .On, { x.incarnation.karn with active := false },
        { x.incarnation.recv_cold with ts_recent_at := x.now })
  else (x.incarnation.ts_recent, .Off, x.incarnation.karn, x.incarnation.recv_cold)

/-- The repair mode `agree` opens the congestion state with. -/
def repairOf (sack : fictionet_proto_tcp.segment.Permitted) : congestion.Repair :=
  match sack with
  | .Yes => .Sack
  | .No => .Partial

/-- The SACK option `agree` sets from SACK-permitted (RFC 2018 section 2). -/
def sackOf (sack : fictionet_proto_tcp.segment.Permitted) : conn.Sack :=
  match sack with
  | .Yes => .On
  | .No => .Off

theorem ite_ecn_stamps (p : Prop) [Decidable p] (a : conn.Agreed) :
    (if p then { a with ecn := conn.Ecn.On } else a).stamps = a.stamps := by
  split <;> rfl

theorem synAckAgreed_stamps (a : conn.Agreed) (e : conn.Ecn) (f : U8) :
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).stamps = a.stamps := by
  unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
  exact ite_ecn_stamps _ a

/-- The window-scale outcome of `agree`: send shift, receive shift, scaling. -/
def agreeWs (ws : Option U8) (shift : U8) : U8 × U8 × conn.Scaling :=
  match ws with
  | none => (0#u8, 0#u8, .Off)
  | some sh => (if sh > 14#u8 then 14#u8 else sh, shift, .On)

/-- `agree` on a SYN-SENT row as one record update. -/
theorem agree_synSent_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (mss : Option U16) (ws : Option U8) (stamps : Option (U32 × U32))
    (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8) (r : conn.Conn B E)
    (offer : Bool)
    (hst : x.incarnation.state = .SynSent)
    (hoff : TcpLayerUser.connSynTimestampOffer x = offer)
    (h : arrive.Conn.agree bR bM eR eM x mss ws stamps sack shift = ok r) :
    ∃ (ours smss : U64) (cg : congestion.Congestion) (mask : U8),
      arrive.Conn.receive_mss bR bM eR eM x = ok ours ∧
      arrive.Conn.send_mss_for bR bM eR eM x mss stamps.isSome = ok smss ∧
      congestion.Congestion.opened smss x.incarnation.send.iss (repairOf sack) = ok cg ∧
      r = { x with incarnation := { x.incarnation with
        ts_recent := (agreeTs offer x stamps).1,
        agreed := { x.incarnation.agreed with
          send_mss := smss,
          receive_mss := ours,
          send_shift := (agreeWs ws shift).1,
          receive_shift := (agreeWs ws shift).2.1,
          stamps := (agreeTs offer x stamps).2.1,
          scaling := (agreeWs ws shift).2.2,
          sack := sackOf sack },
        congestion := (match x.incarnation.congestion.recovery with
          | .Timeout => { cg with cwnd := smss }
          | _ => cg),
        karn := (agreeTs offer x stamps).2.2.1,
        recv_cold := (agreeTs offer x stamps).2.2.2,
        cold_mask := mask } } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (x.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (mask.val &&& conn.COLD_LIMITED.val) = (x.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  unfold arrive.Conn.agree at h
  obtain ⟨ours, hours, h⟩ := bind_ok_inv h
  obtain ⟨⟨i, i1, s⟩, hws, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [TcpLayerUser.syn_timestamp_offer_readback, bind_ok] at h
  obtain ⟨⟨i2, s1, kr, rc, stamps1⟩, hts, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨repair, hrep, h⟩ := bind_ok_inv h
  obtain ⟨⟨s3, b4⟩, hs3, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  obtain ⟨cg1, hcg1, h⟩ := bind_ok_inv h
  obtain ⟨mask, hmask, hmaskd, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_stored_bits bR bM eR eM _
  have hmaskl := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ mask hmask
  rw [hmask] at h
  obtain rfl := ok_inj h
  rw [hst] at hs3
  simp only [ok.injEq, Prod.mk.injEq] at hs3
  obtain ⟨hs3a, rfl⟩ := hs3
  rw [← hst] at hs3a
  subst hs3a
  subst hoff
  have hts' : (i2, s1, kr, rc) = agreeTs (TcpLayerUser.connSynTimestampOffer x) x stamps ∧
      stamps1 = stamps := by
    unfold agreeTs
    split at hts
    · rename_i hoff
      have hoff' : TcpLayerUser.connSynTimestampOffer x = true := hoff
      simp only [hoff', ↓reduceIte]
      cases hs : stamps with
      | none =>
        rw [hs] at hts
        simp only [ok.injEq, Prod.mk.injEq] at hts
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hts
        exact ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨v, e⟩
        rw [hs] at hts
        dsimp only at hts
        have h' := ok_inj hts
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
        exact ⟨rfl, rfl⟩
    · rename_i hoff
      have hoff' : ¬ TcpLayerUser.connSynTimestampOffer x = true := hoff
      simp only [hoff']
      simp only [ok.injEq, Prod.mk.injEq] at hts
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hts
      exact ⟨rfl, rfl⟩
  obtain ⟨hts1, rfl⟩ := hts'
  have hws' : (i, i1, s) = agreeWs ws shift := by
    unfold agreeWs
    cases ws with
    | none => simp only [ok.injEq] at hws; exact hws.symm
    | some sh =>
      dsimp only at hws
      obtain ⟨i4, hi4, hws⟩ := bind_ok_inv hws
      simp only [ok.injEq] at hws
      rw [← hws]
      split at hi4 <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;>
        rw [ok_inj hi4]
  have hsack : s2 = sackOf sack := by
    unfold sackOf
    cases sack <;> simp only [ok.injEq] at hb1 <;> subst hb1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs2 <;> exact hs2.symm
  have hrepair : repair = repairOf sack := by
    unfold repairOf
    cases sack <;> simp only [ok.injEq] at hb3 <;> subst hb3 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrep <;> exact hrep.symm
  rw [hrepair] at hcg
  have hcg1' : cg1 = (match x.incarnation.congestion.recovery with
      | .Timeout => { cg with cwnd := i3 }
      | _ => cg) := by
    cases hr : x.incarnation.congestion.recovery <;> rw [hr] at hb5 <;>
      simp only [ok.injEq] at hb5 <;> subst hb5 <;>
      simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcg1 <;>
      exact hcg1.symm
  refine ⟨ours, i3, cg, mask, hours, ?_, hcg, ?_, hmaskd, hmaskl⟩
  · unfold arrive.Conn.send_mss_for arrive.Conn.receive_mss at hi3 ⊢
    exact hi3
  · rw [← hts1, ← hws']
    simp only [hsack, hcg1']

#print axioms agree_synSent_shape

/-- The row `heard` leaves: unchanged while the idle timers are off; with them
on, the keep-alive bookkeeping restarts at `now` and `arm_idle` runs. -/
def HeardShape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (now : U64) (r : conn.Conn B E) : Prop :=
  match x.incarnation.idle with
  | .Off => r = x
  | .On => alive.Conn.arm_idle bR bM eR eM
      { x with incarnation := { x.incarnation with
          keep_alive_owed := conn.KeepAlive.No, probes_unanswered := 0#u8,
          last_heard := now, keep_alive_from := now } } = ok r

theorem heard_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (now : U64) (r : conn.Conn B E)
    (h : alive.Conn.heard bR bM eR eM x now = ok r) : HeardShape bR bM eR eM x now r := by
  unfold alive.Conn.heard alive.Conn.idle_on at h
  unfold HeardShape
  cases hi : x.incarnation.idle <;> rw [hi] at h <;>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  · exact (ok_inj h).symm
  · exact h

/-- `heard` keeps our Timestamps offer (it touches only the idle bookkeeping). -/
theorem heard_offer {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (now : U64) (r : conn.Conn B E)
    (h : alive.Conn.heard bR bM eR eM x now = ok r) :
    TcpLayerUser.connSynTimestampOffer r = TcpLayerUser.connSynTimestampOffer x := by
  have hs := heard_shape bR bM eR eM x now r h
  unfold HeardShape at hs
  split at hs
  · subst hs; rfl
  · obtain ⟨ka, ut, idle1, w, harm, -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM
      { x with incarnation := { x.incarnation with
          keep_alive_owed := conn.KeepAlive.No, probes_unanswered := 0#u8,
          last_heard := now, keep_alive_from := now } }
    rw [harm] at hs
    obtain rfl := ok_inj hs
    rfl

private theorem or_iw_deferred (x : U8) :
    ((x ||| conn.COLD_IW).val &&& conn.COLD_DEFERRED.val) = (x.val &&& conn.COLD_DEFERRED.val) := by
  have h8 : conn.COLD_IW.val = 8 := by unfold conn.COLD_IW; decide
  have h4 : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  simp only [UScalar.val_or, h8, h4]
  rw [Nat.and_or_distrib_right, show (8 : Nat) &&& 4 = 0 by decide, Nat.or_zero]

private theorem or_iw_limited (x : U8) :
    ((x ||| conn.COLD_IW).val &&& conn.COLD_LIMITED.val) = (x.val &&& conn.COLD_LIMITED.val) := by
  have h8 : conn.COLD_IW.val = 8 := by unfold conn.COLD_IW; decide
  have h16 : conn.COLD_LIMITED.val = 16 := by unfold conn.COLD_LIMITED; decide
  simp only [UScalar.val_or, h8, h16]
  rw [Nat.and_or_distrib_right, show (8 : Nat) &&& 16 = 0 by decide, Nat.or_zero]

private theorem or_iw_iw (x : U8) :
    ((x ||| conn.COLD_IW).val &&& conn.COLD_IW.val) = conn.COLD_IW.val := by
  rw [UScalar.val_or]
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases conn.COLD_IW.val.testBit bit <;> simp

/-- `arm_idle` as one record update, with the deadlines it sets. -/
theorem arm_idle_result {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (y r : conn.Conn B E) (h : alive.Conn.arm_idle bR bM eR eM y = ok r) :
    ∃ ka ut idle1 w : U64,
      r = { y with incarnation.timers := { y.incarnation.timers with idle := idle1, wake := w },
                   incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } ∧
      idle1.val = min ka.val ut.val ∧
      w.val = min y.incarnation.timers.retransmit.val (min y.incarnation.timers.persist.val
                (min y.incarnation.timers.time_wait.val (min y.incarnation.timers.ack.val idle1.val))) ∧
      ka.val = keepAliveDeadline y ∧
      ((y.incarnation.probe_answered = .Yes → y.incarnation.send.iss.val ≤ y.incarnation.send.una.val) →
        ut.val = userTimeoutDeadline y) := by
  obtain ⟨ka, ut, idle1, w, harm, hidle, hw, -, hka, hut⟩ :=
    TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM y
  rw [harm] at h
  exact ⟨ka, ut, idle1, w, (ok_inj h).symm, hidle, hw, hka, hut⟩

/-- The estimator `sample_from_ack` leaves is bounded. -/
theorem sample_from_ack_bounded {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x r : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config x.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp x.incarnation.rtt).Bounded)
    (h : arrive.Conn.sample_from_ack bR bM eR eM x stamps ack = ok r) :
    (RttProofs.tcp r.incarnation.rtt).Bounded := by
  obtain ⟨rtt', m, kact, h2, hb, -⟩ :=
    TcpLayerTopCloseArriveAckSpec.sample_from_ack_total_spec bR bM eR eM x stamps ack hvalid hbnd
  rw [h2] at h
  obtain rfl := ok_inj h
  exact hb

/-- The row `syn_acked` leaves when nothing past SND.UNA is outstanding: the
estimator in its data phase with the ACK's RTT sample (RFC 6298 section 2,
RFC 7323 section 4.1), the retransmission count and R1 advice cleared and no
probe running, the initial-window bit set, the retransmission timer stopped
(RFC 6298 section 5.2), and `arm_idle` run while the idle timers are on. -/
def SynAckedShape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (seg : arrive.Seg) (r : conn.Conn B E) : Prop :=
  ∃ (dataRtt rtt' : fictionet_core.rtt.Tcp) (minRtt : Option U64) (kact : Bool) (m : U8) (w : U64),
    fictionet_core.rtt.Tcp.begin_data x.incarnation.rtt = ok dataRtt ∧
    (x.incarnation.agreed.stamps = .On → kact = false) ∧
    (kact = true →
      x.incarnation.karn.active = true ∧ x.incarnation.send.una.val < x.incarnation.karn.seq.val) ∧
    arrive.Conn.sample_from_ack bR bM eR eM
        { x with incarnation := { x.incarnation with rtt := dataRtt } } seg.stamps
        x.incarnation.send.una =
      ok { x with incarnation := { x.incarnation with
        rtt := rtt',
        min_rtt_sample := minRtt,
        karn := { x.incarnation.karn with active := kact } } } ∧
    conn.Conn.refresh_cold_mask bR bM eR eM
        { x with incarnation := { x.incarnation with
          rtt := rtt',
          min_rtt_sample := minRtt,
          karn := { x.incarnation.karn with active := kact },
          cold_mask := x.incarnation.cold_mask ||| conn.COLD_IW,
          retrans := { x.incarnation.retrans with
            probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false } } } =
      ok { x with incarnation := { x.incarnation with
          rtt := rtt',
          min_rtt_sample := minRtt,
          karn := { x.incarnation.karn with active := kact },
          cold_mask := m,
          retrans := { x.incarnation.retrans with
            probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false } } } ∧
    (m.val &&& conn.COLD_DEFERRED.val) = (x.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (m.val &&& conn.COLD_IW.val) = conn.COLD_IW.val ∧
    w.val = min seq.FAR.val (min x.incarnation.timers.persist.val
      (min x.incarnation.timers.time_wait.val
        (min x.incarnation.timers.ack.val x.incarnation.timers.idle.val))) ∧
    let y : conn.Conn B E := { x with incarnation := { x.incarnation with
      rtt := rtt',
      min_rtt_sample := minRtt,
      karn := { x.incarnation.karn with active := kact },
      cold_mask := m,
      retrans := { x.incarnation.retrans with
        probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false },
      timers := { x.incarnation.timers with retransmit := seq.FAR, wake := w } } }
    match x.incarnation.idle with
    | .Off => r = y
    | .On => alive.Conn.arm_idle bR bM eR eM y = ok r

theorem syn_acked_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (seg : arrive.Seg) (r : conn.Conn B E)
    (hmax : x.incarnation.send.max.val ≤ x.incarnation.send.una.val)
    (h : arrive.Conn.syn_acked bR bM eR eM x seg = ok r) : SynAckedShape bR bM eR eM x seg r := by
  unfold arrive.Conn.syn_acked at h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have hs1' := hs1
  obtain ⟨rtt', minRtt, kact, hs1run, hkon, hkk⟩ :
      ∃ (rtt' : fictionet_core.rtt.Tcp) (minRtt : Option U64) (kact : Bool),
      s1 = { x with incarnation := { x.incarnation with
        rtt := rtt',
        min_rtt_sample := minRtt,
        karn := { x.incarnation.karn with active := kact } } } ∧
      (x.incarnation.agreed.stamps = .On → kact = false) ∧
      (kact = true →
        x.incarnation.karn.active = true ∧ x.incarnation.send.una.val < x.incarnation.karn.seq.val) := by
    unfold arrive.Conn.sample_from_ack at hs1
    obtain ⟨⟨st, on⟩, hp, hs1⟩ := bind_ok_inv hs1
    have hsv : st = x.incarnation.agreed.stamps := by
      cases hst : x.incarnation.agreed.stamps <;> rw [hst] at hp <;>
        simp only [ok.injEq, Prod.mk.injEq] at hp <;> exact hp.1.symm
    subst hsv
    simp only [uncurry_apply_pair] at hs1
    have hon : x.incarnation.agreed.stamps = .On → on = true := by
      intro hst
      rw [hst] at hp
      simp only [ok.injEq, Prod.mk.injEq] at hp
      exact hp.2.symm
    cases on
    · have hoff : x.incarnation.agreed.stamps = .On → False := fun hst => by
        have := hon hst; cases this
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      split at hs1
      · unfold arrive.Conn.sample_karn at hs1
        split at hs1
        · exact ⟨t, x.incarnation.min_rtt_sample, false, (ok_inj hs1).symm, fun _ => rfl, fun h => by cases h⟩
        · obtain ⟨rt, minRtt, hrow⟩ := TcpLayerArrive.observe_rtt_result bR bM eR eM _ _ _ hs1
          exact ⟨rt, minRtt, false, hrow, fun _ => rfl, fun h => by cases h⟩
      · rename_i hc
        refine ⟨t, x.incarnation.min_rtt_sample, x.incarnation.karn.active, (ok_inj hs1).symm, fun h => (hoff h).elim,
          fun hk => ⟨hk, ?_⟩⟩
        have hc' : ¬ (x.incarnation.karn.seq.val ≤ x.incarnation.send.una.val) := by
          intro hle
          apply hc
          simp only [hk, Bool.true_and, decide_eq_true_eq]
          exact hle
        omega
    · simp only [↓reduceIte] at hs1
      cases hsg : seg.stamps with
      | none =>
        rw [hsg] at hs1; dsimp only at hs1
        exact ⟨t, x.incarnation.min_rtt_sample, false, (ok_inj hs1).symm, fun _ => rfl, fun h => by cases h⟩
      | some p =>
        rcases p with ⟨_, echo⟩
        rw [hsg] at hs1; simp only at hs1
        unfold arrive.Conn.sample at hs1
        simp only [lift, bind_ok] at hs1
        obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
        split at hs1
        · exact ⟨t, x.incarnation.min_rtt_sample, false, (ok_inj hs1).symm, fun _ => rfl, fun h => by cases h⟩
        · obtain ⟨rt, minRtt, hrow⟩ := TcpLayerArrive.observe_rtt_result bR bM eR eM _ _ _ hs1
          exact ⟨rt, minRtt, false, hrow, fun _ => rfl, fun h => by cases h⟩
  subst hs1run
  simp only [lift, bind_ok] at h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨m, hm, hmd, hmiw⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_stored_bits bR bM eR eM _
  rw [hm] at hs2
  obtain rfl := ok_inj hs2
  have hge : x.incarnation.send.una ≥ x.incarnation.send.max := hmax
  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
  simp only [hge, ↓reduceIte] at hs3
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopHandshakeSynSentSpecs.set_retransmit_spec bR bM eR eM _ seq.FAR
  rw [hw] at hs3
  obtain rfl := ok_inj hs3
  refine ⟨t, rtt', minRtt, kact, m, w, ht, hkon, hkk, hs1', hm, hmd.trans (or_iw_deferred _), hmiw.trans (or_iw_iw _),
    hwv, ?_⟩
  unfold alive.Conn.idle_on at h
  cases hi : x.incarnation.idle <;> rw [hi] at h <;>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h <;> dsimp only
  · rw [hi]; exact (ok_inj h).symm
  · rw [hi]; exact h

#print axioms syn_acked_shape

/-- Whether `agree` turns Timestamps on: our SYN offered them and the
segment carries a TSopt (RFC 7323 section 3.2). -/
def stampedBy {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome

/-- The row a SYN-SENT `<SYN,ACK>` with an acceptable ACK leaves before its
text, against the SYN-SENT row `c`: every field but the receive side
(`recv`, `recv_buffer`, `early`, `recv_cold.consumed`), which
`synAck_offered_facts` and the text step give. `ours`, `smss`, `cg`, `rtt`
and `kact` are the receive MSS, the send MSS, the opened congestion state,
the estimator after the ACK's sample and Karn's flag after it. -/
structure SynAckRowFacts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (shift : U8)
    (ack irs nxt : U64) (ours smss : U64) (cg : congestion.Congestion)
    (rtt : fictionet_core.rtt.Tcp) (kact : Bool) (row : conn.Conn B E) : Prop where
  receive_mss : arrive.Conn.receive_mss bR bM eR eM c = ok ours
  send_mss : arrive.Conn.send_mss_for bR bM eR eM c mss seg.stamps.isSome = ok smss
  opened : congestion.Congestion.opened smss c.incarnation.send.iss (repairOf sack) = ok cg
  state : row.incarnation.state = .Established
  send : row.incarnation.send = { c.incarnation.send with
    una := ack,
    next := (if c.incarnation.send.next < ack then ack else c.incarnation.send.next),
    window := core.convert.num.FromU64U16.from seg.window,
    wl1 := irs,
    wl2 := ack,
    max_window := core.convert.num.FromU64U16.from seg.window }
  has_rx_ack_window : row.incarnation.has_rx_ack_window = true
  last_rx_ack_window : row.incarnation.last_rx_ack_window = seg.window
  last_ack_sent : row.incarnation.last_ack_sent = nxt
  agreed : row.incarnation.agreed = TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
    { c.incarnation.agreed with
      send_mss := smss,
      receive_mss := ours,
      send_shift := (agreeWs ws shift).1,
      receive_shift := (agreeWs ws shift).2.1,
      stamps := if stampedBy c seg then .On else .Off,
      scaling := (agreeWs ws shift).2.2,
      sack := sackOf sack }
    c.incarnation.ecn.enabled seg.flags
  ts_recent : row.incarnation.ts_recent =
    (if stampedBy c seg then (seg.stamps.map Prod.fst).getD c.incarnation.ts_recent
     else c.incarnation.ts_recent)
  ts_recent_at : row.incarnation.recv_cold.ts_recent_at =
    (if stampedBy c seg then c.now else c.incarnation.recv_cold.ts_recent_at)
  recv_cold_rest : { row.incarnation.recv_cold with
      consumed := c.incarnation.recv_cold.consumed,
      ts_recent_at := c.incarnation.recv_cold.ts_recent_at } = c.incarnation.recv_cold
  congestion : row.incarnation.congestion =
    (match c.incarnation.congestion.recovery with
     | .Timeout => { cg with cwnd := smss }
     | _ => cg)
  karn : row.incarnation.karn = { c.incarnation.karn with active := kact }
  karn_stamps : stampedBy c seg = true → kact = false
  /-- Karn's marker stays on only when it was on and is past SEG.ACK
  (`sample_from_ack` clears it once SEG.ACK reaches it). -/
  karn_kept : kact = true →
    c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val
  rtt : row.incarnation.rtt = rtt
  rtt_bounded : (RttProofs.tcp row.incarnation.rtt).Bounded
  retrans : row.incarnation.retrans = { c.incarnation.retrans with
    probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false }
  retransmit : row.incarnation.timers.retransmit = seq.FAR
  persist : row.incarnation.timers.persist = c.incarnation.timers.persist
  time_wait : row.incarnation.timers.time_wait = c.incarnation.timers.time_wait
  ack_timer : row.incarnation.timers.ack = c.incarnation.timers.ack
  wake : row.incarnation.timers.wake.val = min seq.FAR.val (min row.incarnation.timers.persist.val
    (min row.incarnation.timers.time_wait.val
      (min row.incarnation.timers.ack.val row.incarnation.timers.idle.val)))
  idle_off : c.incarnation.idle = .Off →
    row.incarnation.last_heard = c.incarnation.last_heard ∧
    row.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
    row.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
    row.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
    row.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
    row.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
    row.incarnation.timers.idle = c.incarnation.timers.idle
  idle_on : c.incarnation.idle = .On →
    row.incarnation.last_heard = c.now ∧
    row.incarnation.probes_unanswered = 0#u8 ∧
    row.incarnation.keep_alive_owed = .No ∧
    row.incarnation.keep_alive_from = c.now ∧
    row.incarnation.timers.idle.val =
      min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
    row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
    ((row.incarnation.probe_answered = .Yes →
        row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) →
      row.incarnation.user_timeout_at.val = userTimeoutDeadline row)
  cold_deferred : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold_iw : (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) = conn.COLD_IW.val
  cold_limited : (row.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) =
    (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)
  ack_owed : row.incarnation.ack_owed = true
  owes : row.owes = true
  changed : row.changed = true
  now : row.now = c.now
  settings : row.settings = c.settings
  bound : row.bound = c.bound
  generation : row.generation = c.generation
  reset : row.reset = c.reset
  reports : row.reports = c.reports
  reopen : row.reopen = c.reopen
  sacked : row.sacked = c.sacked
  send_buffer : row.send_buffer = c.send_buffer
  ends : row.incarnation.ends = c.incarnation.ends
  tx_base_sum : row.incarnation.tx_base_sum = c.incarnation.tx_base_sum
  tx_max_len : row.incarnation.tx_max_len = c.incarnation.tx_max_len
  opened_by : row.incarnation.opened = c.incarnation.opened
  isn : row.incarnation.isn = c.incarnation.isn
  probe_answered : row.incarnation.probe_answered = c.incarnation.probe_answered
  outstanding_since : row.incarnation.outstanding_since = c.incarnation.outstanding_since
  soft_error : row.incarnation.soft_error = c.incarnation.soft_error
  challenge : row.incarnation.challenge = c.incarnation.challenge
  ecn : row.incarnation.ecn = c.incarnation.ecn
  send_cold : row.incarnation.send_cold = c.incarnation.send_cold
  cc : row.incarnation.cc = c.incarnation.cc
  tw_at_far : row.incarnation.tw_at_far = c.incarnation.tw_at_far
  rtt_config : row.incarnation.rtt_config = c.incarnation.rtt_config
  resend : row.incarnation.resend = c.incarnation.resend
  last_send : row.incarnation.last_send = c.incarnation.last_send
  idle : row.incarnation.idle = c.incarnation.idle
  /-- The ACK's RTT sample (`syn_acked`'s `sample_from_ack`, RFC 6298 section
  3, RFC 7323 section 4.1) runs on the row after `agree`: the estimator in its
  data phase, Timestamps as agreed, Karn's marker as `agree` leaves it, SND.UNA
  at SEG.ACK, the clock and the TSval offset as they were, and leaves the
  row's estimator. -/
  sample_run : ∃ (pre : conn.Conn B E) (kact' : Bool),
    arrive.Conn.sample_from_ack bR bM eR eM pre seg.stamps ack =
      ok { pre with incarnation := { pre.incarnation with
        rtt := row.incarnation.rtt, min_rtt_sample := row.incarnation.min_rtt_sample,
        karn := { pre.incarnation.karn with active := kact' } } } ∧
    (∀ dr, fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dr → pre.incarnation.rtt = dr) ∧
    pre.incarnation.rtt_config = c.incarnation.rtt_config ∧
    pre.now = c.now ∧
    pre.incarnation.agreed.stamps = (if stampedBy c seg then .On else .Off) ∧
    pre.incarnation.karn.seq = c.incarnation.karn.seq ∧
    pre.incarnation.karn.sent_at = c.incarnation.karn.sent_at ∧
    pre.incarnation.karn.active = (c.incarnation.karn.active && !stampedBy c seg) ∧
    pre.incarnation.send_cold = c.incarnation.send_cold

/-- SACK repair on the newly established row follows the peer's SACK permission. -/
theorem SynAckRowFacts.repair_sack_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c row : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool}
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg rtt kact row) :
    row.congestion.repair = .Sack → row.agreed.sack = .On := by
  have mode : row.congestion.repair = cg.repair := by
    change row.incarnation.congestion.repair = _
    rw [h.congestion]
    cases c.incarnation.congestion.recovery <;> rfl
  have agreed : row.agreed.sack = sackOf sack := by
    change row.incarnation.agreed.sack = _
    rw [h.agreed]
    unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
    exact (apply_ite conn.Agreed.sack _ _ _).trans (ite_self _)
  rw [mode, agreed, (TcpLayerNewReno.opened_rfc _ _ _ _ h.opened).2]
  cases sack <;> simp [repairOf, sackOf]

theorem agreeTs_stamps {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.1 =
      (if (offer && stamps.isSome) then .On else .Off) := by
  unfold agreeTs
  cases offer <;> cases stamps <;> rfl

theorem agreeTs_ts {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).1 =
      (if (offer && stamps.isSome)
       then (stamps.map Prod.fst).getD x.incarnation.ts_recent else x.incarnation.ts_recent) := by
  unfold agreeTs
  cases offer <;> cases stamps <;> rfl

theorem agreeTs_karn {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) (k : Bool) :
    { (agreeTs offer x stamps).2.2.1 with active := k } = { x.incarnation.karn with active := k } := by
  unfold agreeTs
  cases offer <;> cases stamps <;> rfl

theorem agreeTs_karn_active {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.2.1.active =
      (x.incarnation.karn.active && !(offer && stamps.isSome)) := by
  unfold agreeTs
  rcases stamps with _ | ⟨_, _⟩ <;> cases offer <;> simp

theorem agreeTs_karn_seq {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.2.1.seq = x.incarnation.karn.seq := by
  unfold agreeTs
  rcases stamps with _ | ⟨_, _⟩ <;> cases offer <;> rfl

theorem agreeTs_karn_sent_at {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.2.1.sent_at = x.incarnation.karn.sent_at := by
  unfold agreeTs
  rcases stamps with _ | ⟨_, _⟩ <;> cases offer <;> rfl

theorem agreeTs_recent_at {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.2.2 =
      (if (offer && stamps.isSome)
       then { x.incarnation.recv_cold with ts_recent_at := x.now } else x.incarnation.recv_cold) := by
  unfold agreeTs
  cases offer <;> cases stamps <;> rfl

open TcpLayerTopHandshakeSynSentEstRow in
/-- `SynAckRowFacts` and `ColdMaskSound` of the row the steps of
`arrive_syn_sent_synAck_steps` leave before the segment's text, for a
SYN-SENT row whose SYN is the only octet sent (`SND.NXT <= ISS + 1`): the
acceptable ACK then acknowledges everything outstanding. -/
theorem synAck_offered_rowFacts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8) (ack : U64)
    {heardRow agreedRow masked acked offered : conn.Conn B E} {irs nxt ack1 next : U64}
    (hst : c.incarnation.state = .SynSent)
    (hmax1 : c.incarnation.send.max.val ≤ c.incarnation.send.iss.val + 1)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (shiftOk : shift.val ≤ 14)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hheard : alive.Conn.heard bR bM eR eM { c with owes := true } c.now = ok heardRow)
    (hagree : arrive.Conn.agree bR bM eR eM
        { heardRow with
          incarnation :=
            { heardRow.incarnation with
              last_ack_sent := nxt,
              recv := { heardRow.incarnation.recv with
                next := nxt, edge := nxt, irs := irs, urgent := nxt },
              recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } }
        mss ws seg.stamps sack_perm shift = ok agreedRow)
    (hmasked : conn.Conn.refresh_cold_mask bR bM eR eM
        { agreedRow with
          incarnation :=
            { agreedRow.incarnation with
              agreed := synAckAgreed agreedRow.incarnation.agreed
                agreedRow.incarnation.ecn.enabled seg.flags } } = ok masked)
    (hack1 : seq.lift_seq masked.incarnation.send.una seg.ack = ok ack1)
    (hnext : next = (if masked.incarnation.send.next < ack1 then ack1
      else masked.incarnation.send.next))
    (hacked : arrive.Conn.syn_acked bR bM eR eM
        { masked with
          incarnation :=
            { masked.incarnation with
              state := conn.State.Established,
              has_rx_ack_window := true,
              last_rx_ack_window := seg.window,
              send := { masked.incarnation.send with
                una := ack1,
                next := next,
                window := core.convert.num.FromU64U16.from seg.window,
                wl1 := masked.incarnation.recv.irs,
                wl2 := ack1,
                max_window := core.convert.num.FromU64U16.from seg.window } } } seg = ok acked)
    (hoffered : arrive.Conn.offer_window bR bM eR eM
        { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true } =
        ok offered) :
    ∃ (ours smss : U64) (cg : congestion.Congestion) (rtt : fictionet_core.rtt.Tcp) (kact : Bool),
      SynAckRowFacts bR bM eR eM c mss ws sack_perm seg shift ack irs nxt ours smss cg rtt kact
        offered ∧
      ColdMaskSound offered := by
  have base := synAck_offered_facts bR bM eR eM c mss ws sack_perm seg shift ack shiftOk lifted
    hheard hagree hmasked hack1 hnext hacked hoffered
  obtain ⟨hackeq, -, b_st, b_send, -, b_ackow, b_ch, b_owes, b_hrx, b_lrx, b_agreed, -, -, -,
    b_ends, -, -, b_sbuf, b_gen, b_bound, b_reset, b_reports⟩ := base
  subst hackeq
  have hgt : c.incarnation.send.iss.val < ack1.val := by
    have := good
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
    exact Nat.lt_of_not_le this.1
  have hmaxack : c.incarnation.send.max.val ≤ ack1.val := by omega
  have hheardShape := heard_shape bR bM eR eM _ _ _ hheard
  have k0 := heard_kept bR bM eR eM _ _ _ hheard
  have hPst : ({ heardRow with
          incarnation :=
            { heardRow.incarnation with
              last_ack_sent := nxt,
              recv := { heardRow.incarnation.recv with
                next := nxt, edge := nxt, irs := irs, urgent := nxt },
              recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } } :
        conn.Conn B E).incarnation.state = .SynSent := k0.state.trans hst
  have hoffH := heard_offer bR bM eR eM _ _ _ hheard
  obtain ⟨ours, smss, cg, m1, hours, hsmss, hcg, hAeq, hm1d, hm1l⟩ :=
    agree_synSent_shape bR bM eR eM _ mss ws seg.stamps sack_perm shift _
      (TcpLayerUser.connSynTimestampOffer c) hPst (by exact hoffH) hagree
  rw [hAeq] at hmasked b_agreed
  obtain ⟨m2, hm2, hm2d, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_stored_bits bR bM eR eM _
  have hm2l := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ m2 hm2
  rw [hm2] at hmasked
  obtain rfl := ok_inj hmasked
  subst hnext
  have hXmax : heardRow.incarnation.send.max.val ≤ ack1.val := by
    rw [k0.send]; exact hmaxack
  obtain ⟨dataRtt, rtt', minRtt, kact, m, w, hbd, hkon, hkk, hsamp, hrefresh, hmd, hmiw, hw, hfinal⟩ :=
    syn_acked_shape bR bM eR eM _ seg _ hXmax hacked
  obtain ⟨edge, rfl⟩ := offer_window_shape bR bM eR eM _ _ hoffered
  have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hrefresh).2
  have hml := (TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ m hrefresh).trans
    (or_iw_limited _)
  have hdata : (RttProofs.tcp dataRtt).Bounded := by
    obtain ⟨rtt1, hbd1, hbdv⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec heardRow.incarnation.rtt)
    have hbd : fictionet_core.rtt.Tcp.begin_data heardRow.incarnation.rtt = ok dataRtt := hbd
    rw [hbd1] at hbd
    obtain rfl := ok_inj hbd
    rw [hbdv]
    have hrtt : heardRow.incarnation.rtt = c.incarnation.rtt :=
      (TcpLayerTopHandshakeSynSentEstRow.heard_rtt bR bM eR eM _ _ _ hheard).1
    rw [hrtt]
    exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp c.incarnation.rtt) hbnd
  have hvalidH : (RttProofs.config heardRow.incarnation.rtt_config).Valid := by
    rw [(TcpLayerTopHandshakeSynSentEstRow.heard_rtt bR bM eR eM _ _ _ hheard).2]; exact hvalid
  have hrtt2 : (RttProofs.tcp rtt').Bounded :=
    sample_from_ack_bounded bR bM eR eM _ _ _ _ (by exact hvalidH) (by exact hdata) hsamp
  have hdataC : ∀ dr, fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dr → dataRtt = dr :=
    fun dr hdr => by
      have hb : fictionet_core.rtt.Tcp.begin_data heardRow.incarnation.rtt = ok dataRtt := hbd
      rw [(TcpLayerTopHandshakeSynSentEstRow.heard_rtt bR bM eR eM _ _ _ hheard).1, hdr] at hb
      exact (ok_inj hb).symm
  cases hi : c.incarnation.idle with
  | Off =>
    have hH : heardRow = { c with owes := true } := by
      unfold HeardShape at hheardShape
      simp only [hi] at hheardShape
      exact hheardShape
    subst hH
    simp only [hi] at hfinal
    subst hfinal
    refine ⟨ours, smss, cg, rtt', kact,
      { receive_mss := by unfold arrive.Conn.receive_mss at hours ⊢; exact hours
        send_mss := by unfold arrive.Conn.send_mss_for at hsmss ⊢; exact hsmss
        opened := hcg
        state := b_st
        send := b_send
        has_rx_ack_window := b_hrx
        last_rx_ack_window := b_lrx
        last_ack_sent := rfl
        agreed := by rw [b_agreed, agreeTs_stamps]; rfl
        ts_recent := by dsimp only; rw [agreeTs_ts]; rfl
        ts_recent_at := by
          dsimp only; rw [agreeTs_recent_at]; unfold stampedBy
          cases (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;> rfl
        recv_cold_rest := by
          dsimp only; rw [agreeTs_recent_at]
          cases (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;> rfl
        congestion := rfl
        karn := by dsimp only; exact agreeTs_karn _ _ _ _
        karn_stamps := fun hb => hkon (by
          unfold stampedBy at hb
          simp only [synAckAgreed_stamps, agreeTs_stamps, hb, ↓reduceIte])
        karn_kept := fun hk => by
          obtain ⟨h1, h2⟩ := hkk hk
          simp only [agreeTs_karn_active, agreeTs_karn_seq, Bool.and_eq_true] at h1 h2
          exact ⟨h1.1, h2⟩
        rtt := rfl
        rtt_bounded := hrtt2
        retrans := rfl
        retransmit := rfl
        persist := rfl
        time_wait := rfl
        ack_timer := rfl
        cold_deferred := hmd.trans (hm2d.trans hm1d)
        cold_limited := hml.trans (hm2l.trans hm1l)
        cold_iw := hmiw
        ack_owed := b_ackow
        owes := b_owes
        changed := b_ch
        now := rfl
        settings := rfl
        bound := b_bound
        generation := b_gen
        reset := b_reset
        reports := b_reports
        reopen := rfl
        sacked := rfl
        send_buffer := b_sbuf
        ends := b_ends
        tx_base_sum := rfl
        tx_max_len := rfl
        opened_by := rfl
        isn := rfl
        probe_answered := rfl
        outstanding_since := rfl
        soft_error := rfl
        challenge := rfl
        ecn := rfl
        send_cold := rfl
        cc := rfl
        tw_at_far := rfl
        rtt_config := rfl
        resend := rfl
        last_send := rfl
        idle := hi.symm
        wake := hw
        idle_off := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        idle_on := fun h => by rw [hi] at h; cases h
        sample_run := ⟨_, kact, hsamp, hdataC, by rfl, by rfl,
          by unfold stampedBy; simp only [synAckAgreed_stamps, agreeTs_stamps],
          agreeTs_karn_seq _ _ _, agreeTs_karn_sent_at _ _ _, agreeTs_karn_active _ _ _, rfl⟩ },
          hsound⟩
  | On =>
    have hH := hheardShape
    unfold HeardShape at hH
    simp only [hi] at hH
    obtain ⟨ka0, ut0, idle0, w0, rfl, -, -, -, -⟩ := arm_idle_result bR bM eR eM _ _ hH
    simp only at hfinal
    obtain ⟨ka, ut, idle1, w1, rfl, hidle1, hw1, hka, hut⟩ := arm_idle_result bR bM eR eM _ _ hfinal
    refine ⟨ours, smss, cg, rtt', kact,
      { receive_mss := by unfold arrive.Conn.receive_mss at hours ⊢; exact hours
        send_mss := by unfold arrive.Conn.send_mss_for at hsmss ⊢; exact hsmss
        opened := hcg
        state := b_st
        send := b_send
        has_rx_ack_window := b_hrx
        last_rx_ack_window := b_lrx
        last_ack_sent := rfl
        agreed := by rw [b_agreed, agreeTs_stamps]; rfl
        ts_recent := by dsimp only; rw [agreeTs_ts]; rfl
        ts_recent_at := by
          dsimp only; rw [agreeTs_recent_at]; unfold stampedBy
          cases (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;> rfl
        recv_cold_rest := by
          dsimp only; rw [agreeTs_recent_at]
          cases (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;> rfl
        congestion := rfl
        karn := by dsimp only; exact agreeTs_karn _ _ _ _
        karn_stamps := fun hb => hkon (by
          unfold stampedBy at hb
          simp only [synAckAgreed_stamps, agreeTs_stamps, hb, ↓reduceIte])
        karn_kept := fun hk => by
          obtain ⟨h1, h2⟩ := hkk hk
          simp only [agreeTs_karn_active, agreeTs_karn_seq, Bool.and_eq_true] at h1 h2
          exact ⟨h1.1, h2⟩
        rtt := rfl
        rtt_bounded := hrtt2
        retrans := rfl
        retransmit := rfl
        persist := rfl
        time_wait := rfl
        ack_timer := rfl
        cold_deferred := hmd.trans (hm2d.trans hm1d)
        cold_limited := hml.trans (hm2l.trans hm1l)
        cold_iw := hmiw
        ack_owed := b_ackow
        owes := b_owes
        changed := b_ch
        now := rfl
        settings := rfl
        bound := b_bound
        generation := b_gen
        reset := b_reset
        reports := b_reports
        reopen := rfl
        sacked := rfl
        send_buffer := b_sbuf
        ends := b_ends
        tx_base_sum := rfl
        tx_max_len := rfl
        opened_by := rfl
        isn := rfl
        probe_answered := rfl
        outstanding_since := rfl
        soft_error := rfl
        challenge := rfl
        ecn := rfl
        send_cold := rfl
        cc := rfl
        tw_at_far := rfl
        rtt_config := rfl
        resend := rfl
        last_send := rfl
        idle := hi.symm
        wake := hw1
        idle_off := fun h => by rw [hi] at h; cases h
        idle_on := fun _ => ⟨rfl, rfl, rfl, rfl, hidle1, hka, hut⟩
        sample_run := ⟨_, kact, hsamp, hdataC, by rfl, by rfl,
          by unfold stampedBy; simp only [synAckAgreed_stamps, agreeTs_stamps],
          agreeTs_karn_seq _ _ _, agreeTs_karn_sent_at _ _ _, agreeTs_karn_active _ _ _, rfl⟩ },
          hsound⟩

#print axioms synAck_offered_rowFacts

end TcpLayerTopHandshakeSynSentEstFacts
