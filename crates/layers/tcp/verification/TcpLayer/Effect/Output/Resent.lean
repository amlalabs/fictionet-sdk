module

public import FictionetLayerTcp.Groups.output_Conn_resent
public import Library
import all FictionetLayerTcp.Groups.output_Conn_resent

@[expose] public section

/-! # `Conn::resent`, the one place proofs read it

`resent` updates retransmission state after a segment `(start, text)` is
emitted given `prev_max`: clears `resend` when `start ≥ prev_max ∨ text = 0`;
otherwise computes `endSeq = start + text` and bumps `sack_resent` in SACK
repair mode, clearing `resend` and recording `rxt := endSeq` for `.First`, or
debiting `room` and clearing `resend` when `room' < mss ∨ ep_seg_sent + 1 ≥
ep_seg_budget` otherwise.

`resent_effect` states all three outcomes as `ResentRun`. This is the only file
that unfolds `output.Conn.resent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Updated `sack_resent` counter after resending `text` bytes. -/
def resentSackCount (self : conn.Conn B E) (text : U64) : U64 :=
  match self.incarnation.congestion.repair with
  | .Partial => self.incarnation.send_cold.sack_resent
  | .Sack => core.num.U64.saturating_add self.incarnation.send_cold.sack_resent text

/-- Post-state on the `.First` resend branch. -/
abbrev resentFirstRow (self : conn.Conn B E) (endSeq text : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      resend := .No,
      send_cold := { self.incarnation.send_cold with
        rxt := endSeq, sack_resent := resentSackCount self text } } }

/-- Post-state on the non-`.First` resend branch given `room'` and next `resend`. -/
abbrev resentLostRow (self : conn.Conn B E) (endSeq text room' : U64) : conn.Conn B E :=
  let segNext := core.num.U64.saturating_add self.incarnation.send_cold.ep_seg_sent 1#u64
  let nextResend :=
    if decide (room' < self.incarnation.congestion.mss) ||
        decide (segNext ≥ self.incarnation.send_cold.ep_seg_budget) then
      conn.Resend.No
    else self.incarnation.resend
  { self with incarnation := { self.incarnation with
      resend := nextResend,
      send_cold := { self.incarnation.send_cold with
        rxt := endSeq, room := room', sack_resent := resentSackCount self text } } }

/-- What a run of `resent` answers. -/
inductive ResentRun (self : conn.Conn B E) (start text prevMax : U64) : conn.Conn B E → Prop
  | not_resend
      (guard : (decide (start ≥ prevMax) || decide (text = 0#u64)) = true) :
      ResentRun self start text prevMax
        { self with incarnation := { self.incarnation with resend := .No } }
  | first {endSeq : U64}
      (is_resend : (decide (start ≥ prevMax) || decide (text = 0#u64)) = false)
      (end_ok : start + text = ok endSeq)
      (was_first : self.incarnation.resend = .First) :
      ResentRun self start text prevMax (resentFirstRow self endSeq text)
  | other {endSeq room' : U64}
      (is_resend : (decide (start ≥ prevMax) || decide (text = 0#u64)) = false)
      (end_ok : start + text = ok endSeq)
      (not_first : self.incarnation.resend ≠ .First)
      (room_ok : seq.sub0 self.incarnation.send_cold.room text = ok room') :
      ResentRun self start text prevMax (resentLostRow self endSeq text room')

/-- `ResentRun` is deterministic. -/
theorem ResentRun.det {self : conn.Conn B E} {start text prevMax : U64} {r1 r2 : conn.Conn B E}
    (h1 : ResentRun self start text prevMax r1)
    (h2 : ResentRun self start text prevMax r2) : r1 = r2 := by
  match h1, h2 with
  | .not_resend .., .not_resend .. => rfl
  | .not_resend (guard := hg), .first (is_resend := hn) ..
  | .not_resend (guard := hg), .other (is_resend := hn) ..
  | .first (is_resend := hn) .., .not_resend (guard := hg)
  | .other (is_resend := hn) .., .not_resend (guard := hg) =>
    rw [hg] at hn; cases hn
  | .first (end_ok := he1) .., .first (end_ok := he2) .. =>
    rw [he1, Result.ok.injEq] at he2; subst he2; rfl
  | .first (was_first := hf) .., .other (not_first := hnf) ..
  | .other (not_first := hnf) .., .first (was_first := hf) .. =>
    exact absurd hf hnf
  | .other (end_ok := he1) (room_ok := hr1) .., .other (end_ok := he2) (room_ok := hr2) .. =>
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rfl

private theorem with_repair_eq (c : conn.Conn B E) (r : congestion.Repair)
    (hr : c.incarnation.congestion.repair = r)
    (res : conn.Resend) (sc : conn.SendCold) :
    { c with incarnation := { c.incarnation with
      resend := res,
      congestion := { c.incarnation.congestion with repair := r },
      send_cold := sc } } =
    { c with incarnation := { c.incarnation with resend := res, send_cold := sc } } := by
  rw [← hr]

theorem resent_to_run {self : conn.Conn B E} {start text prevMax : U64} {out : conn.Conn B E}
    (h : output.Conn.resent iR iM eR eM self start text prevMax = ok out) :
    ResentRun self start text prevMax out := by
  unfold output.Conn.resent at h
  cases hg : (decide (start ≥ prevMax) || decide (text = 0#u64)) with
  | true =>
    simp only [hg, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .not_resend hg
  | false =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨endSeq, hend, h1⟩ := Library.bind_ok_inv h
    cases hrr : self.incarnation.congestion.repair with
    | Partial | Sack =>
      rw [hrr] at h1
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true] at h1
      cases hres : self.incarnation.resend with
      | First =>
        rw [hres] at h1
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Result.ok.injEq] at h1
        subst h1
        rw [with_repair_eq self _ hrr]
        simpa [resentFirstRow, resentSackCount, hrr] using ResentRun.first hg hend hres
      | No | Lost =>
        rw [hres] at h1
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨room', hroom, h2⟩ := Library.bind_ok_inv h1
        simp only [lift, bind_ok] at h2
        have hnf : self.incarnation.resend ≠ .First := fun e => by rw [hres] at e; cases e
        by_cases hc : decide (room' < self.incarnation.congestion.mss) ||
            decide (core.num.U64.saturating_add self.incarnation.send_cold.ep_seg_sent 1#u64 ≥
              self.incarnation.send_cold.ep_seg_budget)
        · simp only [hc, ↓reduceIte, Result.ok.injEq] at h2
          subst h2
          rw [with_repair_eq self _ hrr]
          have hrun := ResentRun.other hg hend hnf hroom
          simp only [resentLostRow, resentSackCount, hrr, hc, ↓reduceIte] at hrun
          exact hrun
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2
          subst h2
          rw [with_repair_eq self _ hrr]
          have hrun := ResentRun.other hg hend hnf hroom
          simp only [resentLostRow, resentSackCount, hrr, hc, Bool.false_eq_true, ↓reduceIte,
            hres] at hrun
          exact hrun

theorem resent_of_run {self : conn.Conn B E} {start text prevMax : U64} {out : conn.Conn B E}
    (run : ResentRun self start text prevMax out) :
    output.Conn.resent iR iM eR eM self start text prevMax = ok out := by
  unfold output.Conn.resent
  match run with
  | .not_resend (guard := hg) =>
    simp only [hg, ↓reduceIte]
  | .first (is_resend := hg) (end_ok := hend) (was_first := hres) =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    rw [hend, bind_ok]
    cases hrr : self.incarnation.congestion.repair <;>
      (simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hres]
       rw [with_repair_eq self _ hrr]
       simp only [resentFirstRow, resentSackCount, hrr])
  | .other (room' := room') (is_resend := hg) (end_ok := hend) (not_first := hnf)
      (room_ok := hroom) =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    rw [hend, bind_ok]
    cases hrr : self.incarnation.congestion.repair with
    | Partial | Sack =>
      cases hres : self.incarnation.resend with
      | First => exact absurd hres hnf
      | No | Lost =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        rw [hroom, bind_ok]
        simp only [lift, bind_ok]
        by_cases hc : decide (room' < self.incarnation.congestion.mss) ||
            decide (core.num.U64.saturating_add self.incarnation.send_cold.ep_seg_sent 1#u64 ≥
              self.incarnation.send_cold.ep_seg_budget)
        · simp only [hc, ↓reduceIte]
          rw [with_repair_eq self _ hrr]
          simp only [resentLostRow, resentSackCount, hrr, hc, ↓reduceIte]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          rw [with_repair_eq self _ hrr]
          simp only [resentLostRow, resentSackCount, hrr, hc, Bool.false_eq_true, ↓reduceIte, hres]

/-- The effect lemma of `resent`, the only proof that unfolds it. -/
theorem resent_effect (self : conn.Conn B E) (start text prevMax : U64) (out : conn.Conn B E) :
    output.Conn.resent iR iM eR eM self start text prevMax = ok out ↔
      ResentRun self start text prevMax out :=
  ⟨resent_to_run iR iM eR eM, resent_of_run iR iM eR eM⟩

end TcpEffect
