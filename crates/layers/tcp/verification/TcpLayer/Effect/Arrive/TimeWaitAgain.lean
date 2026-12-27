import FictionetLayerTcp.Groups.arrive_Conn_time_wait_again
import TcpLayer.Effect.Arrive.Has
import Library

/-! # `Conn::time_wait_again`, the one place proofs read it

`Conn::time_wait_again self flags sequence text` restarts the 2 MSL `TIME-WAIT`
timer when a retransmitted FIN arrives in `TIME-WAIT` (RFC 9293 section
3.10.7.4):

- `skip`: not in `TIME-WAIT`, FIN clear, SYN set, or `recv.fin` false -> `self`.
- `not_at_next`: eligible, and `lift_seq recv.next sequence + text + 1 ≠ recv.next` -> `self`.
- `restarted`: eligible, and `lift_seq recv.next sequence + text + 1 = recv.next` ->
  `conn.Conn.enter_time_wait self self.now`.

`time_wait_again_effect` states a run as `TimeWaitAgainRun`. This is the only
file that unfolds `arrive.Conn.time_wait_again`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.time_wait_again` produces. -/
inductive TimeWaitAgainRun (self : conn.Conn B E) (flags : U8) (sequence : U32) (text : Usize) :
    conn.Conn B E → Prop
  /-- Not in `TIME-WAIT`, FIN clear, SYN set, or `recv.fin` false: row unchanged. -/
  | skip
      (not_again : ¬ (self.incarnation.state = conn.State.TimeWait ∧
        (flags &&& arrive.FIN) ≠ 0#u8 ∧
        (flags &&& arrive.SYN) = 0#u8 ∧
        self.incarnation.recv.fin = true)) :
      TimeWaitAgainRun self flags sequence text self
  /-- Eligible, but the segment's end sequence does not match `RCV.NXT`: row unchanged. -/
  | not_at_next {pos fin_at fin_end : U64}
      (is_time_wait : self.incarnation.state = conn.State.TimeWait)
      (has_fin : (flags &&& arrive.FIN) ≠ 0#u8)
      (no_syn : (flags &&& arrive.SYN) = 0#u8)
      (recv_fin : self.incarnation.recv.fin = true)
      (lift_ok : seq.lift_seq self.incarnation.recv.next sequence = ok pos)
      (add_text_ok : pos + UScalar.cast .U64 text = ok fin_at)
      (add_fin_ok : fin_at + 1#u64 = ok fin_end)
      (not_next : fin_end ≠ self.incarnation.recv.next) :
      TimeWaitAgainRun self flags sequence text self
  /-- Retransmitted FIN ends at `RCV.NXT`: restarts `TIME-WAIT` at `self.now`. -/
  | restarted {pos fin_at : U64} {out : conn.Conn B E}
      (is_time_wait : self.incarnation.state = conn.State.TimeWait)
      (has_fin : (flags &&& arrive.FIN) ≠ 0#u8)
      (no_syn : (flags &&& arrive.SYN) = 0#u8)
      (recv_fin : self.incarnation.recv.fin = true)
      (lift_ok : seq.lift_seq self.incarnation.recv.next sequence = ok pos)
      (add_text_ok : pos + UScalar.cast .U64 text = ok fin_at)
      (add_fin_ok : fin_at + 1#u64 = ok self.incarnation.recv.next)
      (enter_ok : conn.Conn.enter_time_wait iR iM eR eM self self.now = ok out) :
      TimeWaitAgainRun self flags sequence text out

/-- Every run of `arrive.Conn.time_wait_again` produces the same connection. -/
theorem TimeWaitAgainRun.det {self out1 out2 : conn.Conn B E} {flags : U8}
    {sequence : U32} {text : Usize}
    (h1 : TimeWaitAgainRun iR iM eR eM self flags sequence text out1)
    (h2 : TimeWaitAgainRun iR iM eR eM self flags sequence text out2) :
    out1 = out2 := by
  match h1 with
  | .skip (not_again := hna1) =>
    match h2 with
    | .skip .. => rfl
    | .not_at_next (is_time_wait := htw) (has_fin := hfin) (no_syn := hsyn)
        (recv_fin := hrf) .. =>
      exact absurd ⟨htw, hfin, hsyn, hrf⟩ hna1
    | .restarted (is_time_wait := htw) (has_fin := hfin) (no_syn := hsyn)
        (recv_fin := hrf) .. =>
      exact absurd ⟨htw, hfin, hsyn, hrf⟩ hna1
  | .not_at_next (is_time_wait := htw1) (has_fin := hfin1) (no_syn := hsyn1)
      (recv_fin := hrf1) (lift_ok := hl1) (add_text_ok := hat1)
      (add_fin_ok := haf1) (not_next := hne1) =>
    match h2 with
    | .skip (not_again := hna2) =>
      exact absurd ⟨htw1, hfin1, hsyn1, hrf1⟩ hna2
    | .not_at_next .. => rfl
    | .restarted (lift_ok := hl2) (add_text_ok := hat2) (add_fin_ok := haf2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (hat1.symm.trans hat2)
      exact absurd (Library.ok_inj (haf1.symm.trans haf2)) hne1
  | .restarted (is_time_wait := htw1) (has_fin := hfin1) (no_syn := hsyn1)
      (recv_fin := hrf1) (lift_ok := hl1) (add_text_ok := hat1)
      (add_fin_ok := haf1) (enter_ok := hen1) =>
    match h2 with
    | .skip (not_again := hna2) =>
      exact absurd ⟨htw1, hfin1, hsyn1, hrf1⟩ hna2
    | .not_at_next (lift_ok := hl2) (add_text_ok := hat2)
        (add_fin_ok := haf2) (not_next := hne2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (hat1.symm.trans hat2)
      exact absurd (Library.ok_inj (haf2.symm.trans haf1)) hne2
    | .restarted (enter_ok := hen2) .. =>
      exact Library.ok_inj (hen1.symm.trans hen2)

private def isTimeWait : conn.State → Bool
  | .TimeWait => true
  | _ => false

private theorem isTimeWait_eq_true_iff (s : conn.State) :
    isTimeWait s = true ↔ s = conn.State.TimeWait := by
  cases s <;> simp [isTimeWait]

private theorem state_eta (self : conn.Conn B E) :
    ({ self with incarnation := { self.incarnation with state := self.incarnation.state } } :
      conn.Conn B E) = self := rfl

private def againGuard (self : conn.Conn B E) (flags : U8) : Bool :=
  ((isTimeWait self.incarnation.state && ((flags &&& arrive.FIN) != 0#u8)) &&
    (¬ ((flags &&& arrive.SYN) != 0#u8))) && self.incarnation.recv.fin

private theorem againGuard_eq_true_iff (self : conn.Conn B E) (flags : U8) :
    againGuard self flags = true ↔
      self.incarnation.state = conn.State.TimeWait ∧
        (flags &&& arrive.FIN) ≠ 0#u8 ∧
        (flags &&& arrive.SYN) = 0#u8 ∧
        self.incarnation.recv.fin = true := by
  unfold againGuard
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true]
  simp only [isTimeWait_eq_true_iff, bne_iff_ne, bne_eq_false_iff_eq, and_assoc]

private theorem againGuard_eq_false_iff (self : conn.Conn B E) (flags : U8) :
    againGuard self flags = false ↔
      ¬ (self.incarnation.state = conn.State.TimeWait ∧
        (flags &&& arrive.FIN) ≠ 0#u8 ∧
        (flags &&& arrive.SYN) = 0#u8 ∧
        self.incarnation.recv.fin = true) := by
  rw [Bool.eq_false_iff, ne_eq, againGuard_eq_true_iff]

private theorem time_wait_again_body (self : conn.Conn B E) (flags : U8)
    (sequence : U32) (text : Usize) :
    arrive.Conn.time_wait_again iR iM eR eM self flags sequence text =
      if againGuard self flags then
        do
          let i ← seq.lift_seq self.incarnation.recv.next sequence
          let fin_at ← i + UScalar.cast .U64 text
          let i2 ← fin_at + 1#u64
          if i2 = self.incarnation.recv.next
          then conn.Conn.enter_time_wait iR iM eR eM self self.now
          else ok self
      else ok self := by
  unfold arrive.Conn.time_wait_again againGuard
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (self.incarnation.state, isTimeWait self.incarnation.state))).trans ?_
  · cases self.incarnation.state <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair, state_eta]
  rw [TcpLayerHas.has_eq, bind_ok, TcpLayerHas.has_eq, bind_ok]
  simp only [lift, bind_ok]

theorem time_wait_again_to_run {self out : conn.Conn B E} {flags : U8}
    {sequence : U32} {text : Usize}
    (h : arrive.Conn.time_wait_again iR iM eR eM self flags sequence text = ok out) :
    TimeWaitAgainRun iR iM eR eM self flags sequence text out := by
  rw [time_wait_again_body] at h
  cases hguard : againGuard self flags
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .skip ((againGuard_eq_false_iff self flags).mp hguard)
  · simp only [hguard, ↓reduceIte] at h
    obtain ⟨hst, hfin, hsyn, hrf⟩ := (againGuard_eq_true_iff self flags).mp hguard
    obtain ⟨pos, hpos, h⟩ := Library.bind_ok_inv h
    obtain ⟨fin_at, hfin_at, h⟩ := Library.bind_ok_inv h
    obtain ⟨fin_end, hfin_end, h⟩ := Library.bind_ok_inv h
    by_cases hnext : fin_end = self.incarnation.recv.next
    · simp only [hnext, ↓reduceIte] at h
      subst hnext
      exact .restarted hst hfin hsyn hrf hpos hfin_at hfin_end h
    · simp only [hnext, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .not_at_next hst hfin hsyn hrf hpos hfin_at hfin_end hnext

theorem time_wait_again_of_run {self out : conn.Conn B E} {flags : U8}
    {sequence : U32} {text : Usize}
    (run : TimeWaitAgainRun iR iM eR eM self flags sequence text out) :
    arrive.Conn.time_wait_again iR iM eR eM self flags sequence text = ok out := by
  rw [time_wait_again_body]
  cases run with
  | skip not_again =>
    have hguard : againGuard self flags = false :=
      (againGuard_eq_false_iff self flags).mpr not_again
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
  | not_at_next is_time_wait has_fin no_syn recv_fin lift_ok add_text_ok add_fin_ok not_next =>
    have hguard : againGuard self flags = true :=
      (againGuard_eq_true_iff self flags).mpr ⟨is_time_wait, has_fin, no_syn, recv_fin⟩
    simp only [hguard, ↓reduceIte, lift_ok, bind_ok, add_text_ok, add_fin_ok]
    rw [ite_eq_right not_next]
  | restarted is_time_wait has_fin no_syn recv_fin lift_ok add_text_ok add_fin_ok enter_ok =>
    have hguard : againGuard self flags = true :=
      (againGuard_eq_true_iff self flags).mpr ⟨is_time_wait, has_fin, no_syn, recv_fin⟩
    simp only [hguard, ↓reduceIte, lift_ok, bind_ok, add_text_ok, add_fin_ok]
    exact enter_ok

/-- `arrive.Conn.time_wait_again` succeeds with `out` iff `TimeWaitAgainRun` holds. -/
theorem time_wait_again_effect (self : conn.Conn B E) (flags : U8)
    (sequence : U32) (text : Usize) (out : conn.Conn B E) :
    arrive.Conn.time_wait_again iR iM eR eM self flags sequence text = ok out ↔
      TimeWaitAgainRun iR iM eR eM self flags sequence text out :=
  ⟨time_wait_again_to_run iR iM eR eM, time_wait_again_of_run iR iM eR eM⟩

/-- When any guard condition fails, `arrive.Conn.time_wait_again` leaves `self` unchanged. -/
theorem time_wait_again_skip_eq (self : conn.Conn B E) (flags : U8)
    (sequence : U32) (text : Usize)
    (not_again : ¬ (self.incarnation.state = conn.State.TimeWait ∧
      (flags &&& arrive.FIN) ≠ 0#u8 ∧
      (flags &&& arrive.SYN) = 0#u8 ∧
      self.incarnation.recv.fin = true)) :
    arrive.Conn.time_wait_again iR iM eR eM self flags sequence text = ok self :=
  (time_wait_again_effect iR iM eR eM self flags sequence text self).mpr (.skip not_again)

/-- Outside `TIME-WAIT`, `arrive.Conn.time_wait_again` leaves `self` unchanged. -/
theorem time_wait_again_not_time_wait_eq (self : conn.Conn B E) (flags : U8)
    (sequence : U32) (text : Usize)
    (not_tw : self.incarnation.state ≠ conn.State.TimeWait) :
    arrive.Conn.time_wait_again iR iM eR eM self flags sequence text = ok self :=
  time_wait_again_skip_eq iR iM eR eM self flags sequence text fun ⟨htw, _, _, _⟩ => not_tw htw

end TcpEffect
