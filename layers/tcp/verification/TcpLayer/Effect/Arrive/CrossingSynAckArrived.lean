import FictionetLayerTcp.Groups.arrive_Conn_crossing_syn_ack_arrived
import Library

/-! # `Conn::crossing_syn_ack_arrived`, the one place proofs read it

`Conn::crossing_syn_ack_arrived self seg` marks a crossing `SYN,ACK` as
arrived (`Crossing::Arrived`) when `self` is in `SYN-RECEIVED` awaiting a
crossing (`Crossing::Awaited`), `seg.seq` matches the wire form of `RCV.IRS`,
and `seg.ack` lifted from `SND.ISS` falls in `(SND.ISS, SND.MAX]`. Otherwise
the row is left unchanged.

`crossing_syn_ack_arrived_effect` states a run as
`CrossingSynAckArrivedRun`. This is the only file that unfolds
`arrive.Conn.crossing_syn_ack_arrived`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with `send_cold.crossing` marked `Crossing.Arrived`. -/
def crossingArrived (self : conn.Conn B E) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      send_cold := { self.incarnation.send_cold with crossing := conn.Crossing.Arrived } } }

/-- What a run of `arrive.Conn.crossing_syn_ack_arrived` produces. -/
inductive CrossingSynAckArrivedRun (self : conn.Conn B E) (seg : arrive.Seg) :
    conn.Conn B E → Prop
  /-- Not in `SYN-RECEIVED`: row unchanged. -/
  | not_syn_received (not_syn_received : self.incarnation.state ≠ conn.State.SynReceived) :
      CrossingSynAckArrivedRun self seg self
  /-- In `SYN-RECEIVED`, but crossing is not `Awaited`: row unchanged. -/
  | not_awaited (state : self.incarnation.state = conn.State.SynReceived)
      (not_awaited : self.incarnation.send_cold.crossing ≠ conn.Crossing.Awaited) :
      CrossingSynAckArrivedRun self seg self
  /-- Segment sequence number does not match `wire RCV.IRS`: row unchanged. -/
  | wrong_seq {irs : U32} (state : self.incarnation.state = conn.State.SynReceived)
      (awaited : self.incarnation.send_cold.crossing = conn.Crossing.Awaited)
      (wire_ok : seq.wire self.incarnation.recv.irs = ok irs)
      (neq : seg.seq ≠ irs) :
      CrossingSynAckArrivedRun self seg self
  /-- Lifted acknowledgment is at or below `SND.ISS`: row unchanged. -/
  | ack_not_above_iss {ack : U64} (state : self.incarnation.state = conn.State.SynReceived)
      (awaited : self.incarnation.send_cold.crossing = conn.Crossing.Awaited)
      (wire_ok : seq.wire self.incarnation.recv.irs = ok seg.seq)
      (lift_ok : seq.lift_seq self.incarnation.send.iss seg.ack = ok ack)
      (le_iss : ack ≤ self.incarnation.send.iss) :
      CrossingSynAckArrivedRun self seg self
  /-- Lifted acknowledgment is above `SND.MAX`: row unchanged. -/
  | ack_above_max {ack : U64} (state : self.incarnation.state = conn.State.SynReceived)
      (awaited : self.incarnation.send_cold.crossing = conn.Crossing.Awaited)
      (wire_ok : seq.wire self.incarnation.recv.irs = ok seg.seq)
      (lift_ok : seq.lift_seq self.incarnation.send.iss seg.ack = ok ack)
      (gt_iss : self.incarnation.send.iss < ack)
      (gt_max : self.incarnation.send.max < ack) :
      CrossingSynAckArrivedRun self seg self
  /-- Crossing `SYN,ACK` matches `RCV.IRS` and acknowledges `(SND.ISS, SND.MAX]`:
  `send_cold.crossing` becomes `Crossing.Arrived`. -/
  | arrived {ack : U64} (state : self.incarnation.state = conn.State.SynReceived)
      (awaited : self.incarnation.send_cold.crossing = conn.Crossing.Awaited)
      (wire_ok : seq.wire self.incarnation.recv.irs = ok seg.seq)
      (lift_ok : seq.lift_seq self.incarnation.send.iss seg.ack = ok ack)
      (gt_iss : self.incarnation.send.iss < ack)
      (le_max : ack ≤ self.incarnation.send.max) :
      CrossingSynAckArrivedRun self seg (crossingArrived self)

/-- Every run of `arrive.Conn.crossing_syn_ack_arrived` produces the same row. -/
theorem CrossingSynAckArrivedRun.det {self : conn.Conn B E} {seg : arrive.Seg}
    {out1 out2 : conn.Conn B E}
    (h1 : CrossingSynAckArrivedRun self seg out1)
    (h2 : CrossingSynAckArrivedRun self seg out2) : out1 = out2 := by
  match h1 with
  | .not_syn_received (not_syn_received := hnot1) =>
    match h2 with
    | .arrived (state := hstate2) .. => exact absurd hstate2 hnot1
    | .not_syn_received .. => rfl
    | .not_awaited .. => rfl
    | .wrong_seq .. => rfl
    | .ack_not_above_iss .. => rfl
    | .ack_above_max .. => rfl
  | .not_awaited (not_awaited := hnot1) .. =>
    match h2 with
    | .arrived (awaited := hawaited2) .. => exact absurd hawaited2 hnot1
    | .not_syn_received .. => rfl
    | .not_awaited .. => rfl
    | .wrong_seq .. => rfl
    | .ack_not_above_iss .. => rfl
    | .ack_above_max .. => rfl
  | .wrong_seq (wire_ok := hwire1) (neq := hneq1) .. =>
    match h2 with
    | .arrived (wire_ok := hwire2) .. =>
      exact absurd (Library.ok_inj (hwire2.symm.trans hwire1)) hneq1
    | .not_syn_received .. => rfl
    | .not_awaited .. => rfl
    | .wrong_seq .. => rfl
    | .ack_not_above_iss .. => rfl
    | .ack_above_max .. => rfl
  | .ack_not_above_iss (lift_ok := hlift1) (le_iss := hlow1) .. =>
    match h2 with
    | .arrived (lift_ok := hlift2) (gt_iss := hgt_iss2) .. =>
      cases Library.ok_inj (hlift1.symm.trans hlift2)
      exact absurd hlow1 (not_le_of_gt hgt_iss2)
    | .not_syn_received .. => rfl
    | .not_awaited .. => rfl
    | .wrong_seq .. => rfl
    | .ack_not_above_iss .. => rfl
    | .ack_above_max .. => rfl
  | .ack_above_max (lift_ok := hlift1) (gt_max := hgt_max1) .. =>
    match h2 with
    | .arrived (lift_ok := hlift2) (le_max := hle_max2) .. =>
      cases Library.ok_inj (hlift1.symm.trans hlift2)
      exact absurd hgt_max1 (not_lt_of_ge hle_max2)
    | .not_syn_received .. => rfl
    | .not_awaited .. => rfl
    | .wrong_seq .. => rfl
    | .ack_not_above_iss .. => rfl
    | .ack_above_max .. => rfl
  | .arrived (state := hstate1) (awaited := hawaited1) (wire_ok := hwire1)
      (lift_ok := hlift1) (gt_iss := hgt_iss1) (le_max := hle_max1) =>
    match h2 with
    | .not_syn_received (not_syn_received := hnot2) => exact absurd hstate1 hnot2
    | .not_awaited (not_awaited := hnot2) .. => exact absurd hawaited1 hnot2
    | .wrong_seq (wire_ok := hwire2) (neq := hneq2) .. =>
      exact absurd (Library.ok_inj (hwire1.symm.trans hwire2)) hneq2
    | .ack_not_above_iss (lift_ok := hlift2) (le_iss := hlow2) .. =>
      cases Library.ok_inj (hlift1.symm.trans hlift2)
      exact absurd hlow2 (not_le_of_gt hgt_iss1)
    | .ack_above_max (lift_ok := hlift2) (gt_max := hgt_max2) .. =>
      cases Library.ok_inj (hlift1.symm.trans hlift2)
      exact absurd hgt_max2 (not_lt_of_ge hle_max1)
    | .arrived .. => rfl

theorem crossing_syn_ack_arrived_to_run {self out : conn.Conn B E} {seg : arrive.Seg}
    (h : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self seg = ok out) :
    CrossingSynAckArrivedRun self seg out := by
  unfold arrive.Conn.crossing_syn_ack_arrived at h
  cases hs : self.incarnation.state
  case SynReceived =>
    simp only [hs, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    cases hc : self.incarnation.send_cold.crossing
    case Awaited =>
      simp only [hc, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
      obtain ⟨irs, hwire, h⟩ := Library.bind_ok_inv h
      by_cases hseq : seg.seq = irs
      · subst irs
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨ack, hlift, h⟩ := Library.bind_ok_inv h
        by_cases hlow : ack ≤ self.incarnation.send.iss
        · simp only [hlow, ↓reduceIte] at h
          rw [← hs, ← hc] at h
          have hout : out = self := (Library.ok_inj h).symm
          rw [hout]
          exact .ack_not_above_iss hs hc hwire hlift hlow
        · simp only [hlow, ↓reduceIte] at h
          by_cases hhigh : self.incarnation.send.max < ack
          · simp only [gt_iff_lt, hhigh, ↓reduceIte] at h
            rw [← hs, ← hc] at h
            have hout : out = self := (Library.ok_inj h).symm
            rw [hout]
            exact .ack_above_max hs hc hwire hlift (lt_of_not_ge hlow) hhigh
          · simp only [gt_iff_lt, hhigh, ↓reduceIte] at h
            rw [← hs] at h
            have hout : out = crossingArrived self := (Library.ok_inj h).symm
            rw [hout]
            exact .arrived hs hc hwire hlift (lt_of_not_ge hlow) (le_of_not_gt hhigh)
      · have hne : (seg.seq != irs) = true := bne_iff_ne.mpr hseq
        simp only [hne, ↓reduceIte] at h
        rw [← hs, ← hc] at h
        have hout : out = self := (Library.ok_inj h).symm
        rw [hout]
        exact .wrong_seq hs hc hwire hseq
    all_goals
      simp only [hc, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      rw [← hs, ← hc] at h
      have hout : out = self := (Library.ok_inj h).symm
      rw [hout]
      exact .not_awaited hs (by simp [hc])
  all_goals
    simp only [hs, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    rw [← hs] at h
    have hout : out = self := (Library.ok_inj h).symm
    rw [hout]
    exact .not_syn_received (by simp [hs])

theorem crossing_syn_ack_arrived_of_run {self out : conn.Conn B E} {seg : arrive.Seg}
    (run : CrossingSynAckArrivedRun self seg out) :
    arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self seg = ok out := by
  unfold arrive.Conn.crossing_syn_ack_arrived
  cases run with
  | not_syn_received hnot =>
    cases hs : self.incarnation.state
    case SynReceived => exact absurd hs hnot
    all_goals
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [← hs]
  | not_awaited hstate hnot =>
    simp only [hstate, bind_ok, uncurry_apply_pair, ↓reduceIte]
    cases hc : self.incarnation.send_cold.crossing
    case Awaited => exact absurd hc hnot
    all_goals
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [← hstate, ← hc]
  | @wrong_seq irs hstate hawaited hwire hneq =>
    have hne : (seg.seq != irs) = true := bne_iff_ne.mpr hneq
    simp only [hstate, hawaited, hwire, hne, bind_ok, uncurry_apply_pair, ↓reduceIte]
    rw [← hstate, ← hawaited]
  | ack_not_above_iss hstate hawaited hwire hlift hlow =>
    simp only [hstate, hawaited, hwire, hlift, hlow, bind_ok, uncurry_apply_pair,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [← hstate, ← hawaited]
  | @ack_above_max ack hstate hawaited hwire hlift hgt_iss hgt_max =>
    have hnot_low : ¬ (ack ≤ self.incarnation.send.iss) := not_le_of_gt hgt_iss
    simp only [hstate, hawaited, hwire, hlift, hnot_low, gt_iff_lt, hgt_max, bind_ok,
      uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [← hstate, ← hawaited]
  | @arrived ack hstate hawaited hwire hlift hgt_iss hle_max =>
    have hnot_low : ¬ (ack ≤ self.incarnation.send.iss) := not_le_of_gt hgt_iss
    have hnot_high : ¬ (self.incarnation.send.max < ack) := not_lt_of_ge hle_max
    simp only [hstate, hawaited, hwire, hlift, hnot_low, gt_iff_lt, hnot_high, bind_ok,
      uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, crossingArrived]

/-- `arrive.Conn.crossing_syn_ack_arrived` succeeds with `out` iff
`CrossingSynAckArrivedRun` holds. -/
theorem crossing_syn_ack_arrived_effect (self : conn.Conn B E) (seg : arrive.Seg)
    (out : conn.Conn B E) :
    arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self seg = ok out ↔
      CrossingSynAckArrivedRun self seg out :=
  ⟨crossing_syn_ack_arrived_to_run iR iM eR eM, crossing_syn_ack_arrived_of_run iR iM eR eM⟩

/-- Outside `SYN-RECEIVED`, `crossing_syn_ack_arrived` leaves the row unchanged. -/
theorem crossing_syn_ack_arrived_not_syn_received_eq (self : conn.Conn B E) (seg : arrive.Seg)
    (hnot : self.incarnation.state ≠ conn.State.SynReceived) :
    arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self seg = ok self :=
  crossing_syn_ack_arrived_of_run iR iM eR eM (.not_syn_received hnot)

/-- When `send_cold.crossing` is not `Awaited`, `crossing_syn_ack_arrived` leaves
the row unchanged. -/
theorem crossing_syn_ack_arrived_not_awaited_eq (self : conn.Conn B E) (seg : arrive.Seg)
    (hstate : self.incarnation.state = conn.State.SynReceived)
    (hnot : self.incarnation.send_cold.crossing ≠ conn.Crossing.Awaited) :
    arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self seg = ok self :=
  crossing_syn_ack_arrived_of_run iR iM eR eM (.not_awaited hstate hnot)

/-- A matching crossing `SYN,ACK` marks `send_cold.crossing` as `Crossing.Arrived`. -/
theorem crossing_syn_ack_arrived_arrived_eq (self : conn.Conn B E) (seg : arrive.Seg)
    {ack : U64} (hstate : self.incarnation.state = conn.State.SynReceived)
    (hawaited : self.incarnation.send_cold.crossing = conn.Crossing.Awaited)
    (hwire : seq.wire self.incarnation.recv.irs = ok seg.seq)
    (hlift : seq.lift_seq self.incarnation.send.iss seg.ack = ok ack)
    (hgt_iss : self.incarnation.send.iss < ack)
    (hle_max : ack ≤ self.incarnation.send.max) :
    arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self seg = ok (crossingArrived self) :=
  crossing_syn_ack_arrived_of_run iR iM eR eM
    (.arrived hstate hawaited hwire hlift hgt_iss hle_max)

end TcpEffect
