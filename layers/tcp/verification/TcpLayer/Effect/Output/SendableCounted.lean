import FictionetLayerTcp.Groups.output_Conn_sendable_counted
import Library

/-! # `Conn::sendable_counted`, the one place proofs read it

`sendable_counted` runs `sendable_unsent`, computes the initial-window segment
cap (`1` when `cwnd ≤ mss` outside timeout recovery, otherwise
`initial_window_segments mss`), and caps `text` at `seq.sub0 max next` when
`una = iss + 1` outside fast recovery with `iw_sent ≥ segments`.

`sendable_counted_effect` states both outcomes as `SendableCountedRun`. This is
the only file that unfolds `output.Conn.sendable_counted`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Initial-window segment count condition in `sendable_counted`. -/
def sendableSingleIwSeg (self : conn.Conn B E) : Bool :=
  decide (self.incarnation.congestion.cwnd ≤ self.incarnation.congestion.mss) &&
    !(match self.incarnation.congestion.recovery with | .Timeout => true | _ => false)

/-- Initial-window cap guard in `sendable_counted`. -/
def sendableIwCapGuard (self : conn.Conn B E) (iss1 segments : U64) : Bool :=
  (decide (self.incarnation.send.una = iss1) &&
    !(match self.incarnation.congestion.recovery with | .Fast => true | _ => false)) &&
    decide (self.incarnation.send_cold.iw_sent ≥ segments)

/-- What a run of `sendable_counted` answers. -/
inductive SendableCountedRun (self : conn.Conn B E) (unsent mss : U64) : U64 → Prop
  | capped {text segments iss1 rem out : U64}
      (text_ok : output.Conn.sendable_unsent iR iM eR eM self unsent mss = ok text)
      (seg_ok : (if sendableSingleIwSeg self then ok 1#u64
        else congestion.initial_window_segments self.incarnation.congestion.mss) = ok segments)
      (iss1_ok : self.incarnation.send.iss + 1#u64 = ok iss1)
      (cap_guard : sendableIwCapGuard self iss1 segments = true)
      (rem_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.next = ok rem)
      (min_ok : seq.min64 text rem = ok out) :
      SendableCountedRun self unsent mss out
  | uncapped {text segments iss1 : U64}
      (text_ok : output.Conn.sendable_unsent iR iM eR eM self unsent mss = ok text)
      (seg_ok : (if sendableSingleIwSeg self then ok 1#u64
        else congestion.initial_window_segments self.incarnation.congestion.mss) = ok segments)
      (iss1_ok : self.incarnation.send.iss + 1#u64 = ok iss1)
      (no_cap : sendableIwCapGuard self iss1 segments = false) :
      SendableCountedRun self unsent mss text

/-- `SendableCountedRun` is deterministic. -/
theorem SendableCountedRun.det {self : conn.Conn B E} {unsent mss r1 r2 : U64}
    (h1 : SendableCountedRun iR iM eR eM self unsent mss r1)
    (h2 : SendableCountedRun iR iM eR eM self unsent mss r2) : r1 = r2 := by
  match h1, h2 with
  | .capped (text_ok := ht1) (rem_ok := hr1) (min_ok := hm1) ..,
    .capped (text_ok := ht2) (rem_ok := hr2) (min_ok := hm2) .. =>
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hm1, Result.ok.injEq] at hm2; exact hm2
  | .capped (seg_ok := hs1) (iss1_ok := hi1) (cap_guard := hc) ..,
    .uncapped (seg_ok := hs2) (iss1_ok := hi2) (no_cap := hnc) ..
  | .uncapped (seg_ok := hs2) (iss1_ok := hi2) (no_cap := hnc) ..,
    .capped (seg_ok := hs1) (iss1_ok := hi1) (cap_guard := hc) .. =>
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    rw [hi1, Result.ok.injEq] at hi2; subst hi2
    rw [hc] at hnc; cases hnc
  | .uncapped (text_ok := ht1) .., .uncapped (text_ok := ht2) .. =>
    rw [ht1, Result.ok.injEq] at ht2; exact ht2

private def recoveryIsTimeout : congestion.Recovery → Bool
  | .Timeout => true
  | _ => false

private def recoveryIsFast : congestion.Recovery → Bool
  | .Fast => true
  | _ => false

private theorem single_iw_seg_of_rec {self : conn.Conn B E}
    {r : congestion.Recovery} {b : Bool}
    (hrec : self.incarnation.congestion.recovery = r)
    (hb : recoveryIsTimeout r = b) :
    (decide (self.incarnation.congestion.cwnd ≤ self.incarnation.congestion.mss) &&
      decide (¬ (b = true))) = sendableSingleIwSeg self := by
  subst hb
  unfold sendableSingleIwSeg
  rw [hrec]
  cases r <;> rfl

private theorem single_iw_seg_true {self : conn.Conn B E}
    (hrec : self.incarnation.congestion.recovery = .Timeout) :
    (decide (self.incarnation.congestion.cwnd ≤ self.incarnation.congestion.mss) &&
      decide (¬ True)) = sendableSingleIwSeg self := by
  unfold sendableSingleIwSeg; rw [hrec]
  simp only [decide_not, decide_true, Bool.not_true, Bool.and_false]

private theorem iw_cap_guard_true {self : conn.Conn B E} {iss1 segments : U64}
    (hrec : self.incarnation.congestion.recovery = .Fast) :
    ((decide (self.incarnation.send.una = iss1) && decide (¬ True)) &&
      decide (self.incarnation.send_cold.iw_sent ≥ segments)) =
    sendableIwCapGuard self iss1 segments := by
  unfold sendableIwCapGuard; rw [hrec]
  simp only [decide_not, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]

private theorem iw_cap_guard_of_rec {self : conn.Conn B E} {iss1 segments : U64}
    {r : congestion.Recovery} {b1 : Bool}
    (hrec : self.incarnation.congestion.recovery = r)
    (hb1 : recoveryIsFast r = b1) :
    ((decide (self.incarnation.send.una = iss1) &&
      decide (¬ (b1 = true))) &&
      decide (self.incarnation.send_cold.iw_sent ≥ segments)) =
    sendableIwCapGuard self iss1 segments := by
  subst hb1
  unfold sendableIwCapGuard
  rw [hrec]
  cases r <;> rfl

theorem sendable_counted_to_run {self : conn.Conn B E} {unsent mss out : U64}
    (h : output.Conn.sendable_counted iR iM eR eM self unsent mss = ok out) :
    SendableCountedRun iR iM eR eM self unsent mss out := by
  unfold output.Conn.sendable_counted at h
  obtain ⟨text, htext, h1⟩ := Library.bind_ok_inv h
  cases hrec : self.incarnation.congestion.recovery with
  | None =>
    rw [hrec] at h1
    simp only [bind_ok, uncurry_apply_pair] at h1
    rw [single_iw_seg_of_rec hrec (b := false) rfl] at h1
    obtain ⟨segments, hseg, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨iss1, hiss1, h3⟩ := Library.bind_ok_inv h2
    rw [iw_cap_guard_of_rec hrec (b1 := false) rfl] at h3
    cases hcap : sendableIwCapGuard self iss1 segments with
    | true =>
      simp only [hcap, ↓reduceIte] at h3
      obtain ⟨rem, hrem, hmin⟩ := Library.bind_ok_inv h3
      exact .capped htext hseg hiss1 hcap hrem hmin
    | false =>
      simp only [hcap, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h3
      subst h3
      exact .uncapped htext hseg hiss1 hcap
  | Fast =>
    rw [hrec] at h1
    simp only [bind_ok, uncurry_apply_pair] at h1
    rw [single_iw_seg_of_rec hrec (b := false) rfl] at h1
    obtain ⟨segments, hseg, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨iss1, hiss1, h3⟩ := Library.bind_ok_inv h2
    rw [iw_cap_guard_true hrec] at h3
    cases hcap : sendableIwCapGuard self iss1 segments with
    | true =>
      simp only [hcap, ↓reduceIte] at h3
      obtain ⟨rem, hrem, hmin⟩ := Library.bind_ok_inv h3
      exact .capped htext hseg hiss1 hcap hrem hmin
    | false =>
      simp only [hcap, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h3
      subst h3
      exact .uncapped htext hseg hiss1 hcap
  | Timeout =>
    rw [hrec] at h1
    simp only [bind_ok, uncurry_apply_pair] at h1
    rw [single_iw_seg_true hrec] at h1
    obtain ⟨segments, hseg, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨iss1, hiss1, h3⟩ := Library.bind_ok_inv h2
    rw [iw_cap_guard_of_rec hrec (b1 := false) rfl] at h3
    cases hcap : sendableIwCapGuard self iss1 segments with
    | true =>
      simp only [hcap, ↓reduceIte] at h3
      obtain ⟨rem, hrem, hmin⟩ := Library.bind_ok_inv h3
      exact .capped htext hseg hiss1 hcap hrem hmin
    | false =>
      simp only [hcap, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h3
      subst h3
      exact .uncapped htext hseg hiss1 hcap

theorem sendable_counted_of_run {self : conn.Conn B E} {unsent mss out : U64}
    (run : SendableCountedRun iR iM eR eM self unsent mss out) :
    output.Conn.sendable_counted iR iM eR eM self unsent mss = ok out := by
  unfold output.Conn.sendable_counted
  match run with
  | .capped (text_ok := htext) (seg_ok := hseg) (iss1_ok := hiss1)
      (cap_guard := hcap) (rem_ok := hrem) (min_ok := hmin) =>
    rw [htext, bind_ok]
    cases hrec : self.incarnation.congestion.recovery with
    | None =>
      simp only [bind_ok, uncurry_apply_pair]
      rw [single_iw_seg_of_rec hrec (b := false) rfl, hseg, bind_ok, hiss1, bind_ok,
        iw_cap_guard_of_rec hrec (b1 := false) rfl]
      simp only [hcap, ↓reduceIte]
      rw [hrem, bind_ok]
      exact hmin
    | Fast =>
      simp only [bind_ok, uncurry_apply_pair]
      rw [single_iw_seg_of_rec hrec (b := false) rfl, hseg, bind_ok, hiss1, bind_ok,
        iw_cap_guard_true hrec]
      simp only [hcap, ↓reduceIte]
      rw [hrem, bind_ok]
      exact hmin
    | Timeout =>
      simp only [bind_ok, uncurry_apply_pair]
      rw [single_iw_seg_true hrec, hseg, bind_ok, hiss1, bind_ok,
        iw_cap_guard_of_rec hrec (b1 := false) rfl]
      simp only [hcap, ↓reduceIte]
      rw [hrem, bind_ok]
      exact hmin
  | .uncapped (text_ok := htext) (seg_ok := hseg) (iss1_ok := hiss1) (no_cap := hcap) =>
    rw [htext, bind_ok]
    cases hrec : self.incarnation.congestion.recovery with
    | None =>
      simp only [bind_ok, uncurry_apply_pair]
      rw [single_iw_seg_of_rec hrec (b := false) rfl, hseg, bind_ok, hiss1, bind_ok,
        iw_cap_guard_of_rec hrec (b1 := false) rfl]
      simp only [hcap, Bool.false_eq_true, ↓reduceIte]
    | Fast =>
      simp only [bind_ok, uncurry_apply_pair]
      rw [single_iw_seg_of_rec hrec (b := false) rfl, hseg, bind_ok, hiss1, bind_ok,
        iw_cap_guard_true hrec]
      simp only [hcap, Bool.false_eq_true, ↓reduceIte]
    | Timeout =>
      simp only [bind_ok, uncurry_apply_pair]
      rw [single_iw_seg_true hrec, hseg, bind_ok, hiss1, bind_ok,
        iw_cap_guard_of_rec hrec (b1 := false) rfl]
      simp only [hcap, Bool.false_eq_true, ↓reduceIte]

/-- The effect lemma of `sendable_counted`, the only proof that unfolds it. -/
theorem sendable_counted_effect (self : conn.Conn B E) (unsent mss out : U64) :
    output.Conn.sendable_counted iR iM eR eM self unsent mss = ok out ↔
      SendableCountedRun iR iM eR eM self unsent mss out :=
  ⟨sendable_counted_to_run iR iM eR eM, sendable_counted_of_run iR iM eR eM⟩

end TcpEffect
