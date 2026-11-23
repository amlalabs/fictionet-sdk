import TcpLayerCongestion
import TcpLayerCubic
import TcpProtoSpec.NewReno

/-! # NewReno and equation (2) against `rfc/tcp` (RFC 6582, RFC 5681 §3.1)

The congestion steps of `layers/tcp/src/congestion.rs` and the fast recovery
ACK of `layers/tcp/src/arrive.rs`, proved against `TcpProtoSpec.NewReno`:

* `opened_rfc`: `Congestion::opened` sets `recover` to the ISS (RFC 6582
  §3.2 step 1).
* `new_ack_rfc`: `new_ack` outside fast recovery grows cwnd by RFC 5681
  equation (2), per ACK in slow start and, in congestion avoidance, once per
  `round_end` round (no raise while SND.UNA is below the SND.NXT of the last
  raise); in fast recovery it answers a full or partial acknowledgment
  (RFC 6582 §3.2 step 3).
* `conn_recovery_ack_rfc`: the connection's fast recovery ACK
  (`Conn::recovery_ack`) owes the retransmission of the first
  unacknowledged segment exactly on a partial acknowledgment.
* `duplicate_ack_newreno_rfc`, `cubic_duplicate_ack_newreno_rfc`: the third
  duplicate ACK enters fast retransmit only when it covers more than
  `recover` (RFC 6582 §3.2 step 2), for Reno and for CUBIC.
* `cubic_new_ack_newreno_rfc`: CUBIC's ACK in fast recovery, full or
  partial (RFC 6582 §3.2 step 3).
* `timeout_newreno_rfc`, `cubic_timeout_newreno_rfc`: a retransmission
  timeout records the highest sequence number transmitted in `recover` and
  ends fast recovery (RFC 6582 §3.2 step 4). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerNewReno

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerCongestion (add_ok_val min64_val sub0_val mul_ok_val loss_threshold_rfc covers_val)

local notation "nr⟦" c "⟧" =>
  ({ cwnd := (congestion.Congestion.cwnd c).val,
     ssthresh := (congestion.Congestion.ssthresh c).val,
     smss := (congestion.Congestion.mss c).val,
     recover := (congestion.Congestion.recover c).val,
     fastRecovery := match congestion.Congestion.recovery c with
       | .Fast => true
       | _ => false } : TcpProtoSpec.NewReno.State)

/-- RFC 6582 §3.2 step 1: `Congestion::opened mss iss` starts with
`recover` at the ISS, outside fast recovery. -/
theorem opened_rfc (mss iss : U64) (c : congestion.Congestion)
    (h : congestion.Congestion.opened mss iss = ok c) :
    TcpProtoSpec.NewReno.InitOk iss.val nr⟦c⟧ := by
  unfold congestion.Congestion.opened congestion.Congestion.new at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  obtain ⟨_, _, ho⟩ := bind_ok_inv ho
  obtain ⟨_, _, ho⟩ := bind_ok_inv ho
  rw [← ok_inj h, ← ok_inj ho]
  exact ⟨rfl, rfl⟩

/-- RFC 6582 §3.2 step 3, the shared step: an ACK of `bytes` new octets up
to `ack` in fast recovery is full (`recover < ack`: cwnd to ssthresh,
option (2), fast recovery ends) or partial (cwnd deflated by `bytes`, SMSS
added back when `bytes` is at least SMSS, fast recovery stays, and the
first unacknowledged segment is owed again). -/
theorem recovery_ack_rfc (c c' : congestion.Congestion) (bytes ack : U64) (flight : Nat)
    (hfast : c.recovery = .Fast)
    (h : congestion.recovery_ack c bytes ack = ok c') :
    TcpProtoSpec.NewReno.RecoveryAckOk nr⟦c⟧ ack.val bytes.val flight
      (match c'.recovery with | .Fast => true | _ => false) nr⟦c'⟧ ∧
    c'.mss = c.mss ∧ c'.duplicate_acks.val = 0 := by
  unfold congestion.recovery_ack at h
  unfold TcpProtoSpec.NewReno.RecoveryAckOk TcpProtoSpec.NewReno.FullAckOk
    TcpProtoSpec.NewReno.PartialAckOk
  split at h
  · rename_i hgt
    have hgt' : c.recover.val < ack.val := hgt
    rw [← ok_inj h]
    simp [hgt']
  · rename_i hng
    have hng' : ¬ c.recover.val < ack.val := hng
    obtain ⟨back, hback, h⟩ := bind_ok_inv h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    have hiv := sub0_val hi
    have hadd := add_ok_val hi1
    have hb : back.val = if c.mss.val ≤ bytes.val then c.mss.val else 0 := by
      split at hback
      · rename_i hge
        have hge' : c.mss.val ≤ bytes.val := hge
        rw [← ok_inj hback]
        simp [hge']
      · rename_i hlt
        have hlt' : ¬ c.mss.val ≤ bytes.val := hlt
        rw [← ok_inj hback]
        simp [hlt']
    have key : i1.val = c.cwnd.val - bytes.val + (if c.mss.val ≤ bytes.val then c.mss.val else 0) := by
      rw [hadd, hiv, hb]
    simp [hng', hfast, key]

/-- RFC 5681 §3.1 equation (2) and RFC 6582 §3.2 step 3: `new_ack` for an
ACK that moves SND.UNA from `una` to `ack`, acknowledging `bytes` octets,
with SND.NXT at `next`.

* In fast recovery it is `TcpProtoSpec.NewReno.RecoveryAckOk` (full or
  partial).
* Otherwise fast recovery is not running after it, ssthresh and `recover`
  stay, an ACK of no octets leaves cwnd, slow start (`cwnd < ssthresh`)
  grows cwnd by equation (2) on every ACK, and congestion avoidance grows it
  by equation (2) once per round: while `una` is below `round_end` (SND.NXT
  at the last raise) cwnd stays, and a raise moves `round_end` to `next`. -/
theorem new_ack_rfc (c c' : congestion.Congestion) (bytes una ack next : U64)
    (h : congestion.new_ack c bytes una ack next = ok c') :
    (c.recovery = .Fast → ∀ flight : Nat,
      TcpProtoSpec.NewReno.RecoveryAckOk nr⟦c⟧ ack.val bytes.val flight
        (match c'.recovery with | .Fast => true | _ => false) nr⟦c'⟧) ∧
    (c.recovery ≠ .Fast →
      c'.recovery = .None ∧ c'.duplicate_acks.val = 0 ∧ c'.ssthresh = c.ssthresh ∧
      c'.recover = c.recover ∧ c'.mss = c.mss ∧
      (bytes.val = 0 → c'.cwnd = c.cwnd) ∧
      (0 < bytes.val → c.cwnd.val < c.ssthresh.val →
        TcpProtoSpec.NewReno.Equation2Ok c.cwnd.val bytes.val c.mss.val c'.cwnd.val) ∧
      (0 < bytes.val → c.ssthresh.val ≤ c.cwnd.val →
        (una.val < c.round_end.val → c'.cwnd = c.cwnd ∧ c'.round_end = c.round_end) ∧
        (c.round_end.val ≤ una.val →
          TcpProtoSpec.NewReno.Equation2Ok c.cwnd.val bytes.val c.mss.val c'.cwnd.val ∧
          c'.round_end = next))) := by
  unfold congestion.new_ack at h
  cases hr : c.recovery with
  | Fast =>
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    refine ⟨fun _ flight => ?_, fun hnf => absurd rfl hnf⟩
    have hc : ({ c with recovery := congestion.Recovery.Fast } : congestion.Congestion) = c := by
      rw [← hr]
    rw [hc] at h
    exact (recovery_ack_rfc c c' bytes ack flight hr h).1
  | None | Timeout =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨(fun hf => nomatch hf), fun _ => ?_⟩
    have hcc : ∀ r', c.recovery = r' → ({ c with recovery := r' } : congestion.Congestion) = c := by
      intro r' hr'; rw [← hr']
    rw [hcc _ hr] at h
    unfold congestion.open_ack at h
    unfold TcpProtoSpec.NewReno.Equation2Ok TcpProtoSpec.NewReno.equation2
    split at h
    · rename_i h0
      have h0' : bytes.val = 0 := by rw [h0]; rfl
      rw [← ok_inj h]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun hp => by omega, fun hp => by omega⟩
    · rename_i h0
      have h0' : bytes.val ≠ 0 := fun hz => h0 (UScalar.eq_of_val_eq (by rw [hz]; rfl))
      split at h
      · rename_i hss
        have hss' : c.cwnd.val < c.ssthresh.val := hss
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        rw [← ok_inj h]
        have hmin := min64_val hi
        have hadd := add_ok_val hi1
        refine ⟨rfl, rfl, rfl, rfl, rfl, fun hz => absurd hz h0', fun _ _ => ?_,
          fun _ hle => absurd hss' (by omega)⟩
        show i1.val = c.cwnd.val + min bytes.val c.mss.val
        omega
      · rename_i hss
        have hss' : ¬ c.cwnd.val < c.ssthresh.val := hss
        split at h
        · rename_i hlt
          have hlt' : una.val < c.round_end.val := hlt
          rw [← ok_inj h]
          refine ⟨rfl, rfl, rfl, rfl, rfl, fun hz => absurd hz h0', fun _ hl => absurd hl hss',
            fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun hge => absurd hlt' (by omega)⟩⟩
        · rename_i hlt
          have hlt' : ¬ una.val < c.round_end.val := hlt
          obtain ⟨i, hi, h⟩ := bind_ok_inv h
          obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          rw [← ok_inj h]
          have hmin := min64_val hi
          have hadd := add_ok_val hi1
          refine ⟨rfl, rfl, rfl, rfl, rfl, fun hz => absurd hz h0', fun _ hl => absurd hl hss',
            fun _ _ => ⟨fun hl => absurd hl hlt', fun _ => ⟨?_, rfl⟩⟩⟩
          show i1.val = c.cwnd.val + min bytes.val c.mss.val
          omega

section Conn

variable {B : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))

/-- RFC 6582 §3.2 step 3 on the connection: an ACK in fast recovery
(`Conn::recovery_ack`) is `TcpProtoSpec.NewReno.RecoveryAckOk`, where the
retransmission is owed exactly when fast recovery goes on: a partial
acknowledgment makes the next segment out the first unacknowledged one
(`resend = First`, "retransmit the first unacknowledged segment"), and a
full one leaves what was owed. -/
theorem conn_recovery_ack_rfc (x d : conn.Conn B) (acked ack : U64) (flight : Nat)
    (hfast : x.congestion.recovery = .Fast)
    (h : arrive.Conn.recovery_ack iR iM x acked ack = ok d) :
    TcpProtoSpec.NewReno.RecoveryAckOk nr⟦x.congestion⟧ ack.val acked.val flight
      (match d.congestion.recovery with | .Fast => true | _ => false) nr⟦d.congestion⟧ ∧
    (d.congestion.recovery = .Fast → d.resend = .First) ∧
    (d.congestion.recovery ≠ .Fast → d.resend = x.resend) := by
  unfold arrive.Conn.recovery_ack at h
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  have hspec := (recovery_ack_rfc x.congestion c acked ack flight hfast hc).1
  have hcc : ∀ r', c.recovery = r' → ({ c with recovery := r' } : congestion.Congestion) = c := by
    intro r' hr'; rw [← hr']
  cases hcr : c.recovery with
  | Fast =>
    simp only [hcr, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    rw [hcc _ hcr] at h
    unfold arrive.Conn.partial_ack at h
    rw [← ok_inj h]
    refine ⟨by simpa [hcr] using hspec, fun _ => rfl, fun hn => absurd hcr hn⟩
  | None | Timeout =>
    simp only [hcr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    rw [hcc _ hcr] at h
    rw [← ok_inj h]
    refine ⟨by simpa [hcr] using hspec, fun hf => ?_, fun _ => rfl⟩
    exact absurd (hcr.symm.trans hf) (by simp)

end Conn

/-- RFC 6582 §3.2 step 2 for Reno: the third duplicate ACK, with SND.UNA at
`una` and SND.NXT at `next`, enters fast retransmit (`Resend::First`) and
sets `recover` to `next - 1`, the highest sequence number transmitted, only
when `una` covers more than `recover`. Otherwise fast retransmit is not
entered, and ssthresh only falls to equation (4) of `flight` and cwnd to
ssthresh plus three segments when they are above them (RFC 5681 §3.2
steps 2 and 3). -/
theorem duplicate_ack_newreno_rfc (c c' : congestion.Congestion) (r : conn.Resend)
    (flight una next : U64)
    (hnf : c.recovery ≠ .Fast) (h3 : c.duplicate_acks.val + 1 = 3)
    (h : congestion.duplicate_ack c flight una next = ok (c', r)) :
    TcpProtoSpec.NewReno.ThirdDupAckOk nr⟦c⟧ una.val (next.val - 1)
      (match (generalizing := false) r with | .First => true | .No => false) nr⟦c'⟧ ∧
    (¬ TcpProtoSpec.NewReno.covers una.val c.recover.val →
      c'.ssthresh.val = min c.ssthresh.val (TcpProtoSpec.lossThreshold flight.val c.mss.val) ∧
      c'.cwnd.val = min c.cwnd.val (c'.ssthresh.val + 3 * c.mss.val)) := by
  unfold congestion.duplicate_ack at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv : i.val = c.duplicate_acks.val + 1 := add_ok_val hi
  have hi3 : i = 3#u64 := UScalar.eq_of_val_eq (by rw [hiv, h3]; rfl)
  have hfb : (match c.recovery with | .Fast => true | _ => false) = false := by
    cases hr : c.recovery <;> simp_all
  cases hr : c.recovery with
  | Fast => exact absurd hr hnf
  | None | Timeout =>
    simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte, hi3] at h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    have hcv := covers_val hs1
    unfold TcpProtoSpec.NewReno.ThirdDupAckOk
    cases s1
    · have hcov' : ¬ una.val - 1 > c.recover.val := fun hl => absurd (hcv.mpr hl) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1; subst e2
      unfold congestion.held at hc1
      obtain ⟨th, hth, hc1⟩ := bind_ok_inv hc1
      obtain ⟨j1, hj1, hc1⟩ := bind_ok_inv hc1
      obtain ⟨j2, hj2, hc1⟩ := bind_ok_inv hc1
      obtain ⟨j3, hj3, hc1⟩ := bind_ok_inv hc1
      obtain ⟨j4, hj4, hc1⟩ := bind_ok_inv hc1
      have e3 := ok_inj hc1
      subst e3
      have hthv := loss_threshold_rfc flight c.mss th hth
      have hj1v := min64_val hj1
      have hj2v := mul_ok_val hj2
      have hj3v := add_ok_val hj3
      have hj4v := min64_val hj4
      have h3v : (3#u64 : U64).val = 3 := rfl
      rw [h3v] at hj2v
      dsimp only at hthv hj1v hj2v hj3v hj4v
      have hcovP : ¬ TcpProtoSpec.NewReno.covers una.val c.recover.val := hcov'
      refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
      · rw [ite_eq_right hcovP]
        exact ⟨rfl, rfl, rfl, by show j1.val ≤ c.ssthresh.val; omega,
          by show j4.val ≤ c.cwnd.val; omega⟩
      · show j1.val = min c.ssthresh.val (TcpProtoSpec.lossThreshold flight.val c.mss.val)
        rw [hj1v, hthv]
      · show j4.val = min c.cwnd.val (j1.val + 3 * c.mss.val)
        omega
    · have hcov' : una.val - 1 > c.recover.val := hcv.mp rfl
      simp only [↓reduceIte] at h
      obtain ⟨th, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨i3, hi3', h⟩ := bind_ok_inv h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1; subst e2
      have hi3v := sub0_val hi3'
      have hcovP : TcpProtoSpec.NewReno.covers una.val c.recover.val := hcov'
      refine ⟨?_, fun hn => absurd hcovP hn⟩
      rw [ite_eq_left hcovP]
      exact ⟨by show i3.val = next.val - 1; exact hi3v, rfl, rfl⟩

/-- RFC 6582 §3.2 step 4 for Reno: after `timeout` with SND.NXT at `next`,
`recover` is `next - 1`, the highest sequence number transmitted, and fast
recovery has ended. -/
theorem timeout_newreno_rfc (c c' : congestion.Congestion) (flight next : U64)
    (h : congestion.timeout c flight next = ok c') :
    TcpProtoSpec.NewReno.TimeoutOk (next.val - 1) nr⟦c'⟧ := by
  unfold congestion.timeout at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨sub0_val hi, rfl⟩

/-- RFC 6582 §3.2 step 2 for CUBIC: the third duplicate ACK enters fast
retransmit (`Resend::First`) and sets `recover` to `next - 1` only when
`una` covers more than `recover`; otherwise cwnd, ssthresh, fast recovery
and the CUBIC state stay as they were. -/
theorem cubic_duplicate_ack_newreno_rfc (c c' : congestion.Congestion)
    (cb cb' : congestion.Cubic) (r : conn.Resend) (flight una next : U64)
    (hnf : c.recovery ≠ .Fast) (h3 : c.duplicate_acks.val + 1 = 3)
    (h : congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', r)) :
    TcpProtoSpec.NewReno.ThirdDupAckOk nr⟦c⟧ una.val (next.val - 1)
      (match (generalizing := false) r with | .First => true | .No => false) nr⟦c'⟧ ∧
    (¬ TcpProtoSpec.NewReno.covers una.val c.recover.val →
      c'.cwnd = c.cwnd ∧ c'.ssthresh = c.ssthresh ∧ cb' = cb) := by
  unfold congestion.cubic_duplicate_ack at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv : i.val = c.duplicate_acks.val + 1 := add_ok_val hi
  have hi3 : i = 3#u64 := UScalar.eq_of_val_eq (by rw [hiv, h3]; rfl)
  cases hr : c.recovery with
  | Fast => exact absurd hr hnf
  | None | Timeout =>
    simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte, hi3] at h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    have hcv := covers_val hs1
    unfold TcpProtoSpec.NewReno.ThirdDupAckOk
    cases s1
    · have hcov' : ¬ una.val - 1 > c.recover.val := fun hl => absurd (hcv.mpr hl) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨e1, e23⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨e2, e3⟩ := Prod.mk.inj e23
      subst e1; subst e2; subst e3
      have hcovP : ¬ TcpProtoSpec.NewReno.covers una.val c.recover.val := hcov'
      refine ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
      rw [ite_eq_right hcovP]
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
    · have hcov' : una.val - 1 > c.recover.val := hcv.mp rfl
      simp only [↓reduceIte] at h
      obtain ⟨⟨red, cbo⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
      obtain ⟨e1, e23⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨e2, e3⟩ := Prod.mk.inj e23
      subst e1; subst e2; subst e3
      have hi5v := sub0_val hi5
      have hcovP : TcpProtoSpec.NewReno.covers una.val c.recover.val := hcov'
      refine ⟨?_, fun hn => absurd hcovP hn⟩
      rw [ite_eq_left hcovP]
      exact ⟨by show i5.val = next.val - 1; exact hi5v, rfl, rfl⟩

/-- RFC 6582 §3.2 step 3 for CUBIC: `cubic_new_ack` in fast recovery is
`TcpProtoSpec.NewReno.RecoveryAckOk` for the ACK up to `ack` of `acked`
octets, and ends the CUBIC epoch. -/
theorem cubic_new_ack_newreno_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool) (flight : Nat)
    (hfast : c.recovery = .Fast)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb')) :
    TcpProtoSpec.NewReno.RecoveryAckOk nr⟦c⟧ ack.val acked.val flight
      (match c'.recovery with | .Fast => true | _ => false) nr⟦c'⟧ ∧
    cb'.epoch_active = false := by
  unfold congestion.cubic_new_ack at h
  simp only [hfast, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
  obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
  obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
  subst e1; subst e2
  have hc : ({ c with recovery := congestion.Recovery.Fast } : congestion.Congestion) = c := by
    rw [← hfast]
  rw [hc] at hc2
  exact ⟨(recovery_ack_rfc c c2 acked ack flight hfast hc2).1, rfl⟩

/-- RFC 6582 §3.2 step 4 for CUBIC: after `cubic_timeout` with SND.NXT at
`next`, `recover` is `next - 1` and fast recovery has ended. -/
theorem cubic_timeout_newreno_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight next : U64)
    (h : congestion.cubic_timeout c cb flight next = ok (c', cb')) :
    TcpProtoSpec.NewReno.TimeoutOk (next.val - 1) nr⟦c'⟧ := by
  unfold congestion.cubic_timeout at h
  cases hr : c.recovery with
  | Timeout =>
    simp only [hr, bind_ok, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj h)
    subst e1
    exact ⟨sub0_val hi, rfl⟩
  | None | Fast =>
    simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨o, cbo⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj h)
    subst e1
    exact ⟨sub0_val hi, rfl⟩

#print axioms opened_rfc
#print axioms recovery_ack_rfc
#print axioms new_ack_rfc
#print axioms conn_recovery_ack_rfc
#print axioms duplicate_ack_newreno_rfc
#print axioms timeout_newreno_rfc
#print axioms cubic_duplicate_ack_newreno_rfc
#print axioms cubic_new_ack_newreno_rfc
#print axioms cubic_timeout_newreno_rfc

end TcpLayerNewReno
