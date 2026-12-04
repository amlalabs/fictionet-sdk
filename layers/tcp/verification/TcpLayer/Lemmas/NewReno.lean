import TcpLayer.Lemmas.Congestion
import TcpLayer.Lemmas.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery

/-! # NewReno and equation (2) against `rfc/tcp` (RFC 6582, RFC 5681 §3.1)

The congestion steps of `layers/tcp/src/congestion.rs` and the fast recovery
ACK of `layers/tcp/src/arrive.rs`, proved against `TcpProtoSpec.NewReno`:

* `opened_rfc`: `Congestion::opened` sets `recover` to the ISS (RFC 6582
  §3.2 step 1) and `repair` to its argument.
* `recovery_ack_full_rfc`: a full acknowledgment in fast recovery (RFC 6582
  §3.2 step 3), with or without SACK.
* `recovery_ack_rfc`: without SACK (`Repair::Partial`; RFC 6582 §1: "TCP
  connections that are unable to use the TCP Selective Acknowledgment
  (SACK) option"), an ACK in fast recovery is a full or a partial
  acknowledgment of RFC 6582 §3.2 step 3.
* `recovery_ack_sack_rfc`: with SACK (`Repair::Sack`, RFC 6675), a partial
  acknowledgment adds SMSS to cwnd and changes nothing else but the
  duplicate ACK count.
* `sack_window_rfc`, `sack_window_room`, `sack_window_room_rfc`:
  `sack_window` holds cwnd to ssthresh plus the octets of the flight that
  are not in the pipe, so a segment that fits under that cwnd fits under
  RFC 6675 §5 step (C) (`TcpProtoSpec.SackRecovery.RoomOk`).
* `new_ack_rfc`, `new_ack_full_rfc`, `new_ack_sack_rfc`: `new_ack` outside
  fast recovery grows cwnd by RFC 5681 equation (2), per ACK in slow start
  and, in congestion avoidance, once per `round_end` round (no raise while
  SND.UNA is below the SND.NXT of the last raise); in fast recovery it is
  `recovery_ack`.
* `conn_recovery_ack_rfc`, `conn_recovery_ack_full_rfc`,
  `conn_recovery_ack_sack_rfc`: the connection's fast recovery ACK
  (`Conn::recovery_ack`). A full acknowledgment owes no retransmission.
  Without SACK a partial one owes the first unacknowledged segment and
  stops the RTT sample; with SACK it is `Conn::sack_recovery` on the state
  after `recovery_ack`.
* `duplicate_ack_newreno_rfc`, `cubic_duplicate_ack_newreno_rfc`: the third
  duplicate ACK enters fast retransmit only when it covers more than
  `recover` (RFC 6582 §3.2 step 2), for Reno and for CUBIC.
* `cubic_new_ack_fast`, `cubic_new_ack_newreno_rfc`,
  `cubic_new_ack_full_newreno_rfc`, `cubic_new_ack_sack_newreno_rfc`:
  CUBIC's ACK in fast recovery is `recovery_ack` and ends the CUBIC epoch.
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

private theorem sat_add_ok_val {a b c : U64}
    (h : lift (core.num.U64.saturating_add a b) = ok c) :
    c.val = min (UScalar.max .U64) (a.val + b.val) := by
  have heq := ok_inj h
  rw [← heq, core.num.U64.saturating_add_val_eq]

local notation "nr⟦" c "⟧" =>
  ({ cwnd := (congestion.Congestion.cwnd c).val,
     ssthresh := (congestion.Congestion.ssthresh c).val,
     smss := (congestion.Congestion.mss c).val,
     recover := (congestion.Congestion.recover c).val,
     fastRecovery := match congestion.Congestion.recovery c with
       | .Fast => true
       | _ => false } : TcpProtoSpec.NewReno.State)

/-- RFC 6582 §3.2 step 1: `Congestion::opened mss iss repair` starts with
`recover` at the ISS, outside fast recovery, and repairs loss as `repair`
says. -/
theorem opened_rfc (mss iss : U64) (repair : congestion.Repair) (c : congestion.Congestion)
    (h : congestion.Congestion.opened mss iss repair = ok c) :
    TcpProtoSpec.NewReno.InitOk iss.val nr⟦c⟧ ∧ c.repair = repair := by
  unfold congestion.Congestion.opened congestion.Congestion.new at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  obtain ⟨_, _, ho⟩ := bind_ok_inv ho
  obtain ⟨_, _, ho⟩ := bind_ok_inv ho
  rw [← ok_inj h, ← ok_inj ho]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- RFC 6582 §3.2 step 3, full acknowledgments, with or without SACK: an
ACK up to `ack` past `recover` sets cwnd to ssthresh (option (2)) and ends
fast recovery; SMSS and `repair` stay and the duplicate ACK count is zero. -/
theorem recovery_ack_full_rfc (c c' : congestion.Congestion) (bytes ack : U64) (flight : Nat)
    (hfull : c.recover.val < ack.val)
    (h : congestion.recovery_ack c bytes ack = ok c') :
    TcpProtoSpec.NewReno.FullAckOk nr⟦c⟧ flight nr⟦c'⟧ ∧ c'.recovery = .None ∧
    c'.mss = c.mss ∧ c'.repair = c.repair ∧ c'.duplicate_acks.val = 0 := by
  unfold congestion.recovery_ack at h
  unfold TcpProtoSpec.NewReno.FullAckOk
  split at h
  · rw [← ok_inj h]
    exact ⟨⟨Or.inr rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  · rename_i hng
    exact absurd hfull hng

/-- RFC 6582 §3.2 step 3, the shared step, without SACK (`Repair::Partial`;
RFC 6582 §1: "this document applies to TCP connections that are unable to
use the TCP Selective Acknowledgment (SACK) option"): an ACK of `bytes` new
octets up to `ack` in fast recovery is full (`recover < ack`: cwnd to
ssthresh, option (2), fast recovery ends) or partial (cwnd deflated by
`bytes`, SMSS added back when `bytes` is at least SMSS, fast recovery
stays, and the first unacknowledged segment is owed again). -/
theorem recovery_ack_rfc (c c' : congestion.Congestion) (bytes ack : U64) (flight : Nat)
    (hfast : c.recovery = .Fast) (hrepair : c.repair = .Partial)
    (h : congestion.recovery_ack c bytes ack = ok c') :
    TcpProtoSpec.NewReno.RecoveryAckOk nr⟦c⟧ ack.val bytes.val flight
      (match c'.recovery with | .Fast => true | _ => false) nr⟦c'⟧ ∧
    c'.mss = c.mss ∧ c'.duplicate_acks.val = 0 ∧ c'.repair = c.repair := by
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
    simp only [hrepair, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨back, hback, h⟩ := bind_ok_inv h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    have hiv := sub0_val hi
    have hadd := sat_add_ok_val hi1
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
    have hcwnd_le : c.cwnd.val ≤ U64.max := by scalar_tac
    have hmss_le : c.mss.val ≤ U64.max := by scalar_tac
    have key : i1.val = c.cwnd.val - bytes.val + (if c.mss.val ≤ bytes.val then c.mss.val else 0) := by
      rw [hadd, hiv, hb]
      by_cases hmb : c.mss.val ≤ bytes.val <;> simp [hmb] <;> omega
    simp [hng', hfast, key, hrepair]

/-- With SACK (`Repair::Sack`, RFC 6675), an ACK of new data up to `ack`
that does not pass `recover` (a partial acknowledgment) adds SMSS to cwnd
(RFC 5681 §3.1: "MUST NOT increment cwnd by more than SMSS bytes"), sets
the duplicate ACK count to zero, and leaves every other field: ssthresh,
`recover`, SMSS, `repair`, the recovery state and `round_end`. The full
acknowledgment is `recovery_ack_full_rfc`. -/
theorem recovery_ack_sack_rfc (c c' : congestion.Congestion) (bytes ack : U64)
    (hrepair : c.repair = .Sack) (hpartial : ¬ c.recover.val < ack.val)
    (h : congestion.recovery_ack c bytes ack = ok c') :
    c'.cwnd.val = min (min (UScalar.max .U64) (c.cwnd.val + c.mss.val)) 1073725440 ∧
    c'.ssthresh = c.ssthresh ∧
    c'.recover = c.recover ∧ c'.mss = c.mss ∧ c'.repair = c.repair ∧
    c'.recovery = c.recovery ∧ c'.duplicate_acks.val = 0 ∧ c'.round_end = c.round_end := by
  unfold congestion.recovery_ack at h
  split at h
  · rename_i hgt
    exact absurd hgt hpartial
  · simp only [hrepair, bind_ok, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨lw, hlw, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    have hlw0 : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
      unfold congestion.LARGEST_WINDOW; rfl
    rw [hlw0] at hlw
    have hlwv : lw.val = 1073725440 := by rw [← ok_inj hlw]; rfl
    refine ⟨?_, rfl, rfl, rfl, hrepair.symm, rfl, rfl, rfl⟩
    show i2.val = _
    rw [min64_val hi2, sat_add_ok_val hi, hlwv]

/-- `sack_window c flight pipe` sets cwnd to the smaller of cwnd and
ssthresh plus the octets of `flight` that are not in `pipe`, and changes
no other field. -/
theorem sack_window_rfc (c c' : congestion.Congestion) (flight pipe : U64)
    (h : congestion.sack_window c flight pipe = ok c') :
    c'.cwnd.val = min c.cwnd.val (c.ssthresh.val + (flight.val - pipe.val)) ∧
    c' = { c with cwnd := c'.cwnd } := by
  unfold congestion.sack_window at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  have h1 := sub0_val hi
  have h2 := sat_add_ok_val hi1
  have h3 := min64_val hi2
  have hcwnd_le : c.cwnd.val ≤ UScalar.max .U64 := by scalar_tac
  exact ⟨by show i2.val = _; rw [h3, h2, h1]; omega, rfl⟩

/-- Under the cwnd of `sack_window`, `n` more octets past the flight fit
only when the pipe plus `n` is within ssthresh. -/
theorem sack_window_room (c c' : congestion.Congestion) (flight pipe : U64) (n : Nat)
    (h : congestion.sack_window c flight pipe = ok c')
    (hpipe : pipe.val ≤ flight.val) (hfit : flight.val + n ≤ c'.cwnd.val) :
    pipe.val + n ≤ c.ssthresh.val := by
  have hw := (sack_window_rfc c c' flight pipe h).1
  omega

/-- RFC 6675 §5 step (C), "If cwnd - pipe >= 1 SMSS", with the cwnd of its
step (4.2), which is ssthresh: under the cwnd of `sack_window`, a segment
of `smss` octets past the flight fits only when
`TcpProtoSpec.SackRecovery.RoomOk` holds. -/
theorem sack_window_room_rfc (c c' : congestion.Congestion) (flight pipe : U64) (smss : Nat)
    (h : congestion.sack_window c flight pipe = ok c')
    (hpipe : pipe.val ≤ flight.val) (hfit : flight.val + smss ≤ c'.cwnd.val) :
    TcpProtoSpec.SackRecovery.RoomOk c.ssthresh.val pipe.val smss := by
  have hw := sack_window_room c c' flight pipe smss h hpipe hfit
  unfold TcpProtoSpec.SackRecovery.RoomOk
  omega

/-- In fast recovery `new_ack` is `recovery_ack`. -/
theorem new_ack_fast (c : congestion.Congestion) (bytes una ack next : U64)
    (hfast : c.recovery = .Fast) :
    congestion.new_ack c bytes una ack next = congestion.recovery_ack c bytes ack := by
  unfold congestion.new_ack
  simp only [hfast, bind_ok, uncurry_apply_pair, ↓reduceIte]
  have hc : ({ c with recovery := congestion.Recovery.Fast } : congestion.Congestion) = c := by
    rw [← hfast]
  rw [hc]

/-- RFC 6582 §3.2 step 3 for `new_ack`, full acknowledgments, with or
without SACK (`recovery_ack_full_rfc`). -/
theorem new_ack_full_rfc (c c' : congestion.Congestion) (bytes una ack next : U64)
    (flight : Nat) (hfast : c.recovery = .Fast) (hfull : c.recover.val < ack.val)
    (h : congestion.new_ack c bytes una ack next = ok c') :
    TcpProtoSpec.NewReno.FullAckOk nr⟦c⟧ flight nr⟦c'⟧ ∧ c'.recovery = .None ∧
    c'.mss = c.mss ∧ c'.repair = c.repair ∧ c'.duplicate_acks.val = 0 := by
  rw [new_ack_fast c bytes una ack next hfast] at h
  exact recovery_ack_full_rfc c c' bytes ack flight hfull h

/-- `new_ack` in fast recovery with SACK, on a partial acknowledgment
(`recovery_ack_sack_rfc`). -/
theorem new_ack_sack_rfc (c c' : congestion.Congestion) (bytes una ack next : U64)
    (hfast : c.recovery = .Fast) (hrepair : c.repair = .Sack)
    (hpartial : ¬ c.recover.val < ack.val)
    (h : congestion.new_ack c bytes una ack next = ok c') :
    c'.cwnd.val = min (min (UScalar.max .U64) (c.cwnd.val + c.mss.val)) 1073725440 ∧
    c'.ssthresh = c.ssthresh ∧
    c'.recover = c.recover ∧ c'.mss = c.mss ∧ c'.repair = c.repair ∧
    c'.recovery = .Fast ∧ c'.duplicate_acks.val = 0 ∧ c'.round_end = c.round_end := by
  rw [new_ack_fast c bytes una ack next hfast] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    recovery_ack_sack_rfc c c' bytes ack hrepair hpartial h
  exact ⟨h1, h2, h3, h4, h5, h6.trans hfast, h7, h8⟩

/-- RFC 5681 §3.1 equation (2) and RFC 6582 §3.2 step 3: `new_ack` for an
ACK that moves SND.UNA from `una` to `ack`, acknowledging `bytes` octets,
with SND.NXT at `next`.

* In fast recovery without SACK (`Repair::Partial`) it is
  `TcpProtoSpec.NewReno.RecoveryAckOk` (full or partial). The full
  acknowledgment with SACK is `new_ack_full_rfc`, the partial one
  `new_ack_sack_rfc`.
* Otherwise fast recovery is not running after it, ssthresh and `recover`
  stay, an ACK of no octets leaves cwnd, slow start (`cwnd < ssthresh`)
  grows cwnd by equation (2) on every ACK, and congestion avoidance grows it
  by equation (2) once per round: while `una` is below `round_end` (SND.NXT
  at the last raise) cwnd stays, and a raise moves `round_end` to `next`.
  Growth stops at the largest advertised window, 65535 * 2^14 octets (RFC
  5681 §3.1 bounds each increase from above; Linux caps with
  `snd_cwnd_clamp`). -/
theorem new_ack_rfc (c c' : congestion.Congestion) (bytes una ack next : U64)
    (hno : c.cwnd.val + min bytes.val c.mss.val ≤ UScalar.max .U64)
    (h : congestion.new_ack c bytes una ack next = ok c') :
    (c.recovery = .Fast → c.repair = .Partial → ∀ flight : Nat,
      TcpProtoSpec.NewReno.RecoveryAckOk nr⟦c⟧ ack.val bytes.val flight
        (match c'.recovery with | .Fast => true | _ => false) nr⟦c'⟧) ∧
    (c.recovery ≠ .Fast →
      c'.recovery = .None ∧ c'.duplicate_acks.val = 0 ∧ c'.ssthresh = c.ssthresh ∧
      c'.recover = c.recover ∧ c'.mss = c.mss ∧ c'.repair = c.repair ∧
      (bytes.val = 0 → c'.cwnd = c.cwnd) ∧
      (0 < bytes.val → c.cwnd.val < c.ssthresh.val →
        c'.cwnd.val =
          min (TcpProtoSpec.NewReno.equation2 c.cwnd.val bytes.val c.mss.val) 1073725440) ∧
      (0 < bytes.val → c.ssthresh.val ≤ c.cwnd.val →
        (una.val < c.round_end.val → c'.cwnd = c.cwnd ∧ c'.round_end = c.round_end) ∧
        (c.round_end.val ≤ una.val →
          c'.cwnd.val =
            min (TcpProtoSpec.NewReno.equation2 c.cwnd.val bytes.val c.mss.val) 1073725440 ∧
          c'.round_end = next))) := by
  unfold congestion.new_ack at h
  cases hr : c.recovery with
  | Fast =>
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    refine ⟨fun _ hp flight => ?_, fun hnf => absurd rfl hnf⟩
    have hc : ({ c with recovery := congestion.Recovery.Fast } : congestion.Congestion) = c := by
      rw [← hr]
    rw [hc] at h
    exact (recovery_ack_rfc c c' bytes ack flight hr hp h).1
  | None | Timeout =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨(fun hf => nomatch hf), fun _ => ?_⟩
    have hcc : ∀ r', c.recovery = r' → ({ c with recovery := r' } : congestion.Congestion) = c := by
      intro r' hr'; rw [← hr']
    rw [hcc _ hr] at h
    unfold congestion.open_ack at h
    unfold TcpProtoSpec.NewReno.equation2
    have hlw : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
      unfold congestion.LARGEST_WINDOW; rfl
    split at h
    · rename_i h0
      have h0' : bytes.val = 0 := by rw [h0]; rfl
      rw [← ok_inj h]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun hp => by omega, fun hp => by omega⟩
    · rename_i h0
      have h0' : bytes.val ≠ 0 := fun hz => h0 (UScalar.eq_of_val_eq (by rw [hz]; rfl))
      split at h
      · rename_i hss
        have hss' : c.cwnd.val < c.ssthresh.val := hss
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        rw [hlw, bind_ok] at h
        obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
        rw [← ok_inj h]
        have hmin := min64_val hi
        have hadd := sat_add_ok_val hi1
        have hcap := min64_val hi3
        have hlwv : (1073725440#u64 : U64).val = 1073725440 := rfl
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hz => absurd hz h0', fun _ _ => ?_,
          fun _ hle => absurd hss' (by omega)⟩
        show i3.val = min (c.cwnd.val + min bytes.val c.mss.val) 1073725440
        omega
      · rename_i hss
        have hss' : ¬ c.cwnd.val < c.ssthresh.val := hss
        split at h
        · rename_i hlt
          have hlt' : una.val < c.round_end.val := hlt
          rw [← ok_inj h]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hz => absurd hz h0', fun _ hl => absurd hl hss',
            fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun hge => absurd hlt' (by omega)⟩⟩
        · rename_i hlt
          have hlt' : ¬ una.val < c.round_end.val := hlt
          obtain ⟨i, hi, h⟩ := bind_ok_inv h
          obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          rw [hlw, bind_ok] at h
          obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
          rw [← ok_inj h]
          have hmin := min64_val hi
          have hadd := sat_add_ok_val hi1
          have hcap := min64_val hi3
          have hlwv : (1073725440#u64 : U64).val = 1073725440 := rfl
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hz => absurd hz h0', fun _ hl => absurd hl hss',
            fun _ _ => ⟨fun hl => absurd hl hlt', fun _ => ⟨?_, rfl⟩⟩⟩
          show i3.val = min (c.cwnd.val + min bytes.val c.mss.val) 1073725440
          omega

section Conn

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- RFC 6582 §3.2 step 3 on the connection without SACK
(`Repair::Partial`): an ACK in fast recovery (`Conn::recovery_ack`) is
`TcpProtoSpec.NewReno.RecoveryAckOk`, where the retransmission is owed
exactly when fast recovery goes on: a partial acknowledgment makes the next
segment out the first unacknowledged one (`resend = First`, "retransmit the
first unacknowledged segment") and leaves the RTT sample as it was (`karn`
unchanged: the hole is not resent yet, and sending it again clears the
sample, RFC 6298 section 3), and a full one owes none (`resend = No`). -/
theorem conn_recovery_ack_rfc (x d : conn.Conn B E) (acked ack : U64) (flight : Nat)
    (hfast : x.incarnation.congestion.recovery = .Fast) (hrepair : x.incarnation.congestion.repair = .Partial)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    TcpProtoSpec.NewReno.RecoveryAckOk nr⟦x.incarnation.congestion⟧ ack.val acked.val flight
      (match d.incarnation.congestion.recovery with | .Fast => true | _ => false) nr⟦d.incarnation.congestion⟧ ∧
    (d.incarnation.congestion.recovery = .Fast →
      d.incarnation.resend = (if x.incarnation.send.una >= x.incarnation.send_cold.rxt then .First else .No) ∧
      d.incarnation.karn = x.incarnation.karn) ∧
    (d.incarnation.congestion.recovery ≠ .Fast → d.incarnation.resend = .No) := by
  obtain ⟨_, c, d1, _, hc, hd1, hnp, hp⟩ := TcpLayerArrive.recovery_ack_steps iR iM eR eM x d acked ack h
  obtain ⟨hspec, -, -, hrep⟩ :=
    recovery_ack_rfc x.incarnation.congestion c acked ack flight hfast hrepair hc
  obtain ⟨h1, h2, -⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM _ d1 hd1
  have hfields : nr⟦d.incarnation.congestion⟧ = nr⟦d1.incarnation.congestion⟧ ∧ d.incarnation.congestion.recovery = d1.incarnation.congestion.recovery ∧
      d.incarnation.resend = d1.incarnation.resend ∧ d.incarnation.karn = d1.incarnation.karn := by
    by_cases hgt : x.incarnation.congestion.recover.val < ack.val
    · obtain ⟨_, _, hd⟩ := hp hgt; rw [hd]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [hnp hgt]; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2]
  cases hcr : c.recovery with
  | Fast =>
    have e := h2 hcr (hrep.trans hrepair)
    subst e
    exact ⟨by simpa [hcr] using hspec, fun _ => ⟨rfl, rfl⟩, fun hn => absurd hcr hn⟩
  | None | Timeout =>
    have e := h1 (fun hf : c.recovery = .Fast => by rw [hcr] at hf; cases hf)
    subst e
    refine ⟨by simpa [hcr] using hspec, fun hf => ?_, fun _ => rfl⟩
    exact absurd (hcr.symm.trans hf) (by simp)

/-- RFC 6582 §3.2 step 3 on the connection, full acknowledgments, with or
without SACK: `Conn::recovery_ack` for an ACK past `recover` changes only
the congestion state, by `congestion.recovery_ack` (`FullAckOk`, fast
recovery ends), `resend` to `No`, and cold loss-window / recovery counters
(`send_cold` / `cold_mask`). -/
theorem conn_recovery_ack_full_rfc (x d : conn.Conn B E) (acked ack : U64) (flight : Nat)
    (hfull : x.incarnation.congestion.recover.val < ack.val)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    TcpProtoSpec.NewReno.FullAckOk nr⟦x.incarnation.congestion⟧ flight nr⟦d.incarnation.congestion⟧ ∧
    d.incarnation.congestion.recovery = .None ∧ d.incarnation.resend = .No ∧
    ∃ c mask endEst, congestion.recovery_ack x.incarnation.congestion acked ack = ok c ∧
      d = { x with
        incarnation.resend := .No,
        incarnation.congestion := { c with round_end := x.incarnation.send.max },
        incarnation.cold_mask := mask,
        incarnation.send_cold :=
          { x.incarnation.send_cold with
            prev_loss_start := ack, prev_loss_end := endEst,
            sack_resent := 0#u64, ep_seg_budget := 0#u64,
            ep_seg_sent := 0#u64 } } := by
  obtain ⟨_, c, d1, _, hc, hd1, _, hp⟩ := TcpLayerArrive.recovery_ack_steps iR iM eR eM x d acked ack h
  obtain ⟨hspec, hnone, -⟩ := recovery_ack_full_rfc x.incarnation.congestion c acked ack flight hfull hc
  obtain ⟨h1, -, -⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM _ d1 hd1
  have e := h1 (fun hf : c.recovery = .Fast => by rw [hnone] at hf; cases hf)
  subst e
  obtain ⟨mask, endEst, hd⟩ := hp hfull
  rw [hd]
  exact ⟨hspec, hnone, rfl, c, mask, endEst, hc, rfl⟩

/-- On the connection with SACK (`Repair::Sack`, RFC 6675): a partial
acknowledgment in fast recovery is `Conn::sack_recovery` applied to the
state after `congestion.recovery_ack` (`recovery_ack_sack_rfc`) and any
per-round segment-budget reset. -/
theorem conn_recovery_ack_sack_rfc (x d : conn.Conn B E) (acked ack : U64)
    (hfast : x.incarnation.congestion.recovery = .Fast) (hrepair : x.incarnation.congestion.repair = .Sack)
    (hpartial : ¬ x.incarnation.congestion.recover.val < ack.val)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    ∃ epSent c,
      arrive.Conn.ep_round_ack iR iM eR eM x ack =
        ok { x with incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := epSent } } ∧
      congestion.recovery_ack x.incarnation.congestion acked ack = ok c ∧
      arrive.Conn.sack_recovery iR iM eR eM
        { x with incarnation.congestion := c, incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := epSent } } = ok d := by
  obtain ⟨epSent, c, d1, epRun, hc, hd1, hnp, _⟩ := TcpLayerArrive.recovery_ack_steps iR iM eR eM x d acked ack h
  rw [hnp hpartial]
  obtain ⟨-, -, -, -, hrep, hrec, -⟩ :=
    recovery_ack_sack_rfc x.incarnation.congestion c acked ack hrepair hpartial hc
  obtain ⟨-, -, h3⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM _ d1 hd1
  exact ⟨epSent, c, epRun, hc, h3 (hrec.trans hfast) (hrep.trans hrepair)⟩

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
      (match (generalizing := false) r with | .First => true | _ => false) nr⟦c'⟧ ∧
    (¬ TcpProtoSpec.NewReno.covers una.val c.recover.val →
      c'.ssthresh = c.ssthresh ∧ c'.cwnd = c.cwnd) ∧
    (r = .First ∨ r = .No) := by
  unfold congestion.duplicate_ack at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have h4m : (4#u64).val ≤ UScalar.max .U64 := by scalar_tac
  have h4v : (4#u64).val = 4 := rfl
  have hiv : i.val = c.duplicate_acks.val + 1 := by
    have hs := sat_add_ok_val hi
    have h1v : (1#u64).val = 1 := rfl
    omega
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
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1; subst e2
      have hcovP : ¬ TcpProtoSpec.NewReno.covers una.val c.recover.val := hcov'
      refine ⟨?_, fun _ => ⟨rfl, rfl⟩, Or.inr rfl⟩
      rw [ite_eq_right hcovP]
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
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
      refine ⟨?_, fun hn => absurd hcovP hn, Or.inl rfl⟩
      rw [ite_eq_left hcovP]
      exact ⟨by show i3.val = next.val - 1; exact hi3v, rfl, rfl⟩

/-- RFC 6582 §3.2 step 4 for Reno: after `timeout` with SND.NXT at `next`,
`recover` is `next - 1`, the highest sequence number transmitted, and fast
recovery has ended. -/
theorem timeout_newreno_rfc (c c' : congestion.Congestion) (flight next : U64)
    (resent : Bool) (h : congestion.timeout c flight next resent = ok c') :
    TcpProtoSpec.NewReno.TimeoutOk (next.val - 1) nr⟦c'⟧ := by
  unfold congestion.timeout at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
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
      (match (generalizing := false) r with | .First => true | _ => false) nr⟦c'⟧ ∧
    (¬ TcpProtoSpec.NewReno.covers una.val c.recover.val →
      c'.cwnd = c.cwnd ∧ c'.ssthresh = c.ssthresh ∧ cb' = cb) ∧
    (r = .First ∨ r = .No) := by
  unfold congestion.cubic_duplicate_ack at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have h4m : (4#u64).val ≤ UScalar.max .U64 := by scalar_tac
  have h4v : (4#u64).val = 4 := rfl
  have hiv : i.val = c.duplicate_acks.val + 1 := by
    have hs := sat_add_ok_val hi
    have h1v : (1#u64).val = 1 := rfl
    omega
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
      refine ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩, Or.inr rfl⟩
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
      refine ⟨?_, fun hn => absurd hcovP hn, Or.inl rfl⟩
      rw [ite_eq_left hcovP]
      exact ⟨by show i5.val = next.val - 1; exact hi5v, rfl, rfl⟩

/-- CUBIC's ACK in fast recovery is `recovery_ack` on the congestion state,
and ends the CUBIC epoch. -/
theorem cubic_new_ack_fast (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool)
    (hfast : c.recovery = .Fast)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb')) :
    congestion.recovery_ack c acked ack = ok c' ∧ cb' = { cb with epoch_active := false } := by
  unfold congestion.cubic_new_ack at h
  simp only [hfast, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
  obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
  obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
  subst e1; subst e2
  have hc : ({ c with recovery := congestion.Recovery.Fast } : congestion.Congestion) = c := by
    rw [← hfast]
  rw [hc] at hc2
  exact ⟨hc2, rfl⟩

/-- RFC 6582 §3.2 step 3 for CUBIC without SACK (`Repair::Partial`):
`cubic_new_ack` in fast recovery is `TcpProtoSpec.NewReno.RecoveryAckOk`
for the ACK up to `ack` of `acked` octets, and ends the CUBIC epoch. -/
theorem cubic_new_ack_newreno_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool) (flight : Nat)
    (hfast : c.recovery = .Fast) (hrepair : c.repair = .Partial)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb')) :
    TcpProtoSpec.NewReno.RecoveryAckOk nr⟦c⟧ ack.val acked.val flight
      (match c'.recovery with | .Fast => true | _ => false) nr⟦c'⟧ ∧
    cb'.epoch_active = false := by
  obtain ⟨hc2, e⟩ := cubic_new_ack_fast c c' cb cb' acked ack rtt_ms now app_limited hfast h
  subst e
  exact ⟨(recovery_ack_rfc c c' acked ack flight hfast hrepair hc2).1, rfl⟩

/-- RFC 6582 §3.2 step 3 for CUBIC, full acknowledgments, with or without
SACK: `cubic_new_ack` in fast recovery for an ACK past `recover` is
`TcpProtoSpec.NewReno.FullAckOk`, ends fast recovery and the CUBIC epoch. -/
theorem cubic_new_ack_full_newreno_rfc (c c' : congestion.Congestion)
    (cb cb' : congestion.Cubic) (acked ack rtt_ms now : U64) (app_limited : Bool)
    (flight : Nat) (hfast : c.recovery = .Fast) (hfull : c.recover.val < ack.val)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb')) :
    TcpProtoSpec.NewReno.FullAckOk nr⟦c⟧ flight nr⟦c'⟧ ∧ c'.recovery = .None ∧
    c'.mss = c.mss ∧ c'.repair = c.repair ∧ c'.duplicate_acks.val = 0 ∧
    cb'.epoch_active = false := by
  obtain ⟨hc2, e⟩ := cubic_new_ack_fast c c' cb cb' acked ack rtt_ms now app_limited hfast h
  subst e
  obtain ⟨h1, h2, h3, h4, h5⟩ := recovery_ack_full_rfc c c' acked ack flight hfull hc2
  exact ⟨h1, h2, h3, h4, h5, rfl⟩

/-- CUBIC in fast recovery with SACK (`Repair::Sack`, RFC 6675), on a
partial acknowledgment: cwnd rises by SMSS, the duplicate ACK count is
zero, the CUBIC epoch ends, and nothing else in the congestion state
changes (`recovery_ack_sack_rfc`). -/
theorem cubic_new_ack_sack_newreno_rfc (c c' : congestion.Congestion)
    (cb cb' : congestion.Cubic) (acked ack rtt_ms now : U64) (app_limited : Bool)
    (hfast : c.recovery = .Fast) (hrepair : c.repair = .Sack)
    (hpartial : ¬ c.recover.val < ack.val)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb')) :
    c'.cwnd.val = min (min (UScalar.max .U64) (c.cwnd.val + c.mss.val)) 1073725440 ∧
    c'.ssthresh = c.ssthresh ∧
    c'.recover = c.recover ∧ c'.mss = c.mss ∧ c'.repair = c.repair ∧
    c'.recovery = .Fast ∧ c'.duplicate_acks.val = 0 ∧ c'.round_end = c.round_end ∧
    cb' = { cb with epoch_active := false } := by
  obtain ⟨hc2, e⟩ := cubic_new_ack_fast c c' cb cb' acked ack rtt_ms now app_limited hfast h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    recovery_ack_sack_rfc c c' acked ack hrepair hpartial hc2
  exact ⟨h1, h2, h3, h4, h5, h6.trans hfast, h7, h8, e⟩

/-- RFC 6582 §3.2 step 4 for CUBIC: after `cubic_timeout` with SND.NXT at
`next`, `recover` is `next - 1` and fast recovery has ended. -/
theorem cubic_timeout_newreno_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight next : U64) (resent : Bool)
    (h : congestion.cubic_timeout c cb flight next resent = ok (c', cb')) :
    TcpProtoSpec.NewReno.TimeoutOk (next.val - 1) nr⟦c'⟧ := by
  unfold congestion.cubic_timeout at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj h)
  subst e1
  exact ⟨sub0_val hi, rfl⟩

#print axioms opened_rfc
#print axioms recovery_ack_full_rfc
#print axioms recovery_ack_rfc
#print axioms recovery_ack_sack_rfc
#print axioms sack_window_rfc
#print axioms sack_window_room
#print axioms sack_window_room_rfc
#print axioms new_ack_fast
#print axioms new_ack_rfc
#print axioms new_ack_full_rfc
#print axioms new_ack_sack_rfc
#print axioms conn_recovery_ack_rfc
#print axioms conn_recovery_ack_full_rfc
#print axioms conn_recovery_ack_sack_rfc
#print axioms duplicate_ack_newreno_rfc
#print axioms timeout_newreno_rfc
#print axioms cubic_duplicate_ack_newreno_rfc
#print axioms cubic_new_ack_fast
#print axioms cubic_new_ack_newreno_rfc
#print axioms cubic_new_ack_full_newreno_rfc
#print axioms cubic_new_ack_sack_newreno_rfc
#print axioms cubic_timeout_newreno_rfc

end TcpLayerNewReno
