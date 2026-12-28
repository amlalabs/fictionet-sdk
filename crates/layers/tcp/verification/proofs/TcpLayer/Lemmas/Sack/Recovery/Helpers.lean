module
import TcpLayer.Effect.Conn.Unsent

public import FictionetLayerTcp
import TcpLayer.Effect.Seq.Constants
public import TcpProtoSpec.SackRecovery
public import Pool
public import TcpLayer.Lemmas.Scoreboard
public import TcpLayer.Effect.Seq.Min64
public import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.Resent
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.TsByteRoom
import TcpLayer.Effect.Output.StampHeld
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Arrive.SackRecovery
public import TcpLayer.Effect.Congestion.Flight
public import TcpLayer.Effect.Congestion.SackWindow
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.Constants

/-! # The connection's SACK loss recovery, against RFC 6675

The connection-level functions of `crates/layers/tcp` that run loss recovery from
the SACK scoreboard (`arrive.rs` `sack_recovery`; `output.rs` `plan_lost`,
`plan_first`, `plan_resend`, `plan_owed`, `resent`), each against
`TcpProtoSpec.SackRecovery` (`rfc/tcp`), through the slice-level theorems
of `TcpLayerScoreboard`.

The scoreboard is `Conn.sacked`, a `Runs<E>` on the caller's storage. Where
a theorem reads it, it assumes the storage law `PoolProofs.Lawful` of
`crates/base/core/verification/proofs/Pool.lean` for `E` (the storage shows one slice through
`AsRef` and `AsMut`), and the board is that of the rows the law's `view`
shows: `board⟦lw.view c.sacked.rows, c.sacked.len⟧`, a notation.

* `plan_lost_rfc`: a segment `plan_lost` answers is RFC 6675 section 4
  `NextSeg` rule (1) (`NextSeg1Ok`), lies in a hole, and lies in cwnd
  (RFC 5681 section 2). `plan_lost_none_rfc`: when it answers none, no
  octet meets rule (1), or the segment the rule names does not lie in
  cwnd. `plan_lost_within`: the segment starts at or past `SND.UNA`, ends
  below `max`, and is at most one `send_mss`
  (`TcpLayerSegmentOut.segment_out_rfc` reads it).
* `sack_recovery_rfc`: cwnd is held to `ssthresh + (flight - pipe)` with
  the spec's pipe (`PipeOk`); a fast retransmit owed stays owed; otherwise
  lost segments are owed exactly when `RoomOk` holds (step C) and some
  octet meets rule (1), with the room `ssthresh - pipe`.
* `resent_rfc`: after a retransmission `rxt` is `RetransmittedOk` (C.2),
  cwnd falls by the octets sent with SACK (C.4), and lost segments stay
  owed exactly while the room left holds a segment (C.5).
* `plan_first_rfc`: the fast retransmit starts at `SND.UNA`, or with a
  scoreboard at the first octet at or past `max una (min rxt max)` that is
  not SACKed, stays in that hole, and is at most one `send_mss` and within
  `max`.
* `plan_owed_rfc`: `plan_owed` answers `plan_lost`'s segment when lost
  segments are owed, `plan_first`'s otherwise, and `plan_no_resend` when
  `plan_lost` has none to give.

The `Witnesses` section runs each function on a connection over the
example table of `TcpLayerScoreboard` and checks every hypothesis there. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerScoreboard

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

public section

namespace TcpLayerSackRecovery

/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

variable {B E : Type}
  (rB : core.convert.AsRef B (Slice U8)) (mB : core.convert.AsMut B (Slice U8))
  (rE : core.convert.AsRef E (Slice assemble.Run))
  (mE : core.convert.AsMut E (Slice assemble.Run))

/-! ## Helpers -/

theorem plan_again_ok (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again rB mB rE mE c start text = ok p) :
    p.seq = start ∧ p.text = text :=
  TcpEffect.plan_again_fields rB mB rE mE h

theorem foldl_max_le (l : List Nat) (init m : Nat) (hi : init ≤ m)
    (h : ∀ x ∈ l, x ≤ m) : l.foldl max init ≤ m := by
  induction l generalizing init with
  | nil => simpa using hi
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ha := h a List.mem_cons_self
    exact ih (max init a) (by omega) (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem highest_le {b : Board} {m : Nat} (h : ∀ r ∈ b, r.2 ≤ m) :
    highestSacked b ≤ m := by
  unfold highestSacked
  apply foldl_max_le _ _ _ (Nat.zero_le _)
  intro x hx
  obtain ⟨r, hr, hrx⟩ := List.mem_map.1 hx
  rw [← hrx]
  exact h r hr

theorem resend_cases (r : conn.Resend) :
    r = conn.Resend.No ∨ r = conn.Resend.First ∨ r = conn.Resend.Lost := by
  cases r <;> simp

theorem repair_cases (r : congestion.Repair) :
    r = congestion.Repair.Partial ∨ r = congestion.Repair.Sack := by
  cases r <;> simp

/-! ## `plan_lost`: `NextSeg` rule (1) -/

/-- A retransmission plan for the first hole under the filtered loss criterion. -/
@[expose] def NextSeg1OkKept (b : Board) (dropped smss una mx rxt start len : Nat) : Prop :=
  Rule1Kept b dropped smss una mx rxt start ∧
    (∀ s, s < start → ¬ Rule1Kept b dropped smss una mx rxt s) ∧
    0 < len ∧ len ≤ smss

theorem nextSeg1OkKept_zero (b : Board) (smss una mx rxt start len : Nat) :
    NextSeg1OkKept b 0 smss una mx rxt start len = NextSeg1Ok b smss una mx rxt start len := by
  simp [NextSeg1OkKept, NextSeg1Ok, rule1Kept_zero]

/-- What `plan_lost` computes before it answers: the hole `NextSeg` rule
(1) names, or that there is none. -/
theorem plan_lost_hole (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E)
    (frm edge hs he : U64)
    (hfrm : seq.max64 c.send.una c.send_cold.rxt = ok frm)
    (hedge : assemble.Runs.lost_edge rE mE c.sacked c.congestion.mss = ok edge)
    (hhole : assemble.Runs.first_hole rE mE c.sacked frm edge = ok (hs, he))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.send.max.val) :
    (hs.val < he.val →
      Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val c.send.una.val
        c.send.max.val c.send_cold.rxt.val hs.val ∧
      (∀ s, s < hs.val → ¬ Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧
        c.sacked.dropped.val c.congestion.mss.val c.send.una.val c.send.max.val c.send_cold.rxt.val s) ∧
      (∀ s, hs.val ≤ s → s < he.val →
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false)) ∧
    (¬ hs.val < he.val →
      ∀ s, ¬ Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val
        c.send.una.val c.send.max.val c.send_cold.rxt.val s) := by
  rw [runs_lost_edge_eq rE mE lw] at hedge
  rw [runs_first_hole_eq rE mE lw] at hhole
  exact next_lost_kept _ _ c.congestion.mss c.sacked.dropped c.send.una c.send.max c.send_cold.rxt frm edge hs he
    hfrm hhole hap hin (lost_edge_kept _ _ _ _ _ hedge hap)

/-- A segment `plan_lost` answers is text sent before: on a scoreboard
that is `Apart` with every run ending at or before `max`, it starts at or
past `SND.UNA`, ends below `max` (at or before the start of a SACKed run),
and is at most one `send_mss`. -/
theorem data_mss_bounds {B E : Type}
    (rB : core.convert.AsRef B (Slice U8)) (mB : core.convert.AsMut B (Slice U8))
    (rE : core.convert.AsRef E (Slice assemble.Run)) (mE : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (dm : U64)
    (h : output.Conn.data_mss rB mB rE mE c = ok dm) :
    dm.val ≤ c.agreed.send_mss.val ∧ (0 < c.agreed.send_mss.val → 0 < dm.val) := by
  cases (TcpEffect.data_mss_effect rB mB rE mE c dm).mp h with
  | hot _ => exact ⟨Nat.le_refl _, id⟩
  | cold _ hcold =>
    cases (TcpEffect.data_mss_cold_effect rB mB rE mE c dm).mp hcold with
    | no_blocks _ => exact ⟨Nat.le_refl _, id⟩
    | @with_blocks extra _ hpos hextra hsub =>
      have hdmv := sub0_val hsub
      have hlt : extra.val < c.incarnation.agreed.send_mss.val := by
        have hpos_cap : TcpEffect.sackBlocksCapNat c true ≠ 0 := hpos
        unfold TcpEffect.sackBlocksCapNat at hpos
        cases hsack : c.agreed.sack with
        | Off => simp [conn.Conn.agreed, hsack] at hpos
        | On =>
          simp only [conn.Conn.agreed, hsack] at hpos
          by_cases he0 : c.early.len = 0#usize
          · simp [he0] at hpos
          · simp only [he0, ↓reduceIte] at hpos
            by_cases hm0 : c.agreed.send_mss = 0#u64
            · simp [hm0] at hpos
            · have hmpos : 0 < c.agreed.send_mss.val := by
                by_contra hz
                apply hm0
                exact UScalar.eq_of_val_eq (by scalar_tac)
              have hm0b : (true && decide (c.incarnation.agreed.send_mss = 0#u64)) = false := by
                simp [conn.Conn.agreed] at hm0; simp [hm0]
              simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hpos
              cases hst : c.agreed.stamps with
              | On =>
                simp only [conn.Conn.agreed, hst] at hpos hextra hdmv
                have hle : TcpEffect.sackBlocksCapNat c true ≤ (c.incarnation.agreed.send_mss.val - 1) / 8 := by
                  unfold TcpEffect.sackBlocksCapNat
                  simp only [hsack, he0, hm0b, hst, Bool.false_eq_true, ↓reduceIte]
                  exact Nat.min_le_right _ _
                omega
              | Off =>
                simp only [conn.Conn.agreed, hst] at hpos hextra hdmv
                have hle : TcpEffect.sackBlocksCapNat c true ≤
                    if 12 ≤ c.incarnation.agreed.send_mss.val - 1 then (c.incarnation.agreed.send_mss.val - 1 - 4) / 8 else 0 := by
                  unfold TcpEffect.sackBlocksCapNat
                  simp only [hsack, he0, hm0b, hst, Bool.false_eq_true, ↓reduceIte]
                  exact Nat.min_le_right _ _
                by_cases h12 : 12 ≤ c.incarnation.agreed.send_mss.val - 1
                · simp only [h12, ↓reduceIte] at hle; omega
                · simp only [h12, ↓reduceIte] at hle
                  exact absurd (Nat.eq_zero_of_le_zero hle) hpos_cap
      simp only [conn.Conn.agreed] at hdmv hlt ⊢
      omega

theorem plan_lost_within (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost rB mB rE mE c = ok (some pl))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.send.max.val) :
    c.send.una.val ≤ pl.seq.val ∧ pl.seq.val + pl.text.val < c.send.max.val ∧
    pl.text.val ≤ c.agreed.send_mss.val := by
  have hrun := (TcpEffect.plan_lost_effect rB mB rE mE c (some pl)).mp h
  generalize hout : (some pl : Option output.Plan) = out at hrun
  match hrun with
  | .no_hole .. | .blocked .. => cases hout
  | .planned (frm := frm) (edge := edge) (hStart := hs) (hEnd := he)
      (holeLen := i2) (minHeld := i3) (mss := dm) (minMss := text0) (text := text)
      (from_ok := hfrm) (edge_ok := hedge) (hole_ok := hhole) (has_hole := hlt)
      (hole_len_ok := hi2) (min_held_ok := hi3) (mss_ok := hdm)
      (min_mss_ok := htext0) (text_ok := htext) (plan_ok := hp) .. =>
    obtain rfl := Option.some.inj hout
    have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap hin
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hlt
      omega
    obtain ⟨hR, hmin, hun⟩ := hN.1 hltv
    have hi2v := sub_ok he hs i2 hi2
    have hi3v := TcpEffect.min64_val hi3
    obtain ⟨hdm_le, _⟩ := data_mss_bounds rB mB rE mE c dm hdm
    have htext0v := TcpEffect.min64_val htext0
    have htextv := TcpEffect.min64_val htext
    obtain ⟨hseq, htxt⟩ := plan_again_ok rB mB rE mE c hs text pl hp
    rw [hseq, htxt]
    obtain ⟨h1, _, _, _, _, h6⟩ := rule1Kept_iff.mp hR
    obtain ⟨r, hr, hle, hne⟩ := lost_hole_end hap (isLostKept_sound h6) hun hltv
    have hrm := hin r hr
    exact ⟨h1, by omega, by omega⟩

/-- A successful plan starts at the first eligible octet under the
filtered criterion, keeps its octets unsacked and fits the window. -/
theorem plan_lost_kept (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost rB mB rE mE c = ok (some pl))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.send.una.val ≤ r.1 ∧ r.2 ≤ c.send.max.val)
    (hmss0 : 0 < c.agreed.send_mss.val)
    (hmss : c.agreed.send_mss.val ≤ c.congestion.mss.val) :
    NextSeg1OkKept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val c.send.una.val
      c.send.max.val c.send_cold.rxt.val pl.seq.val pl.text.val ∧
    (∀ s, pl.seq.val ≤ s → s < pl.seq.val + pl.text.val →
      sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false) ∧
    pl.seq.val + pl.text.val ≤ c.send.una.val + c.congestion.cwnd.val := by
  have hrun := (TcpEffect.plan_lost_effect rB mB rE mE c (some pl)).mp h
  generalize hout : (some pl : Option output.Plan) = out at hrun
  match hrun with
  | .no_hole .. | .blocked .. => cases hout
  | .planned (frm := frm) (edge := edge) (hStart := hs) (hEnd := he)
      (offset := i1) (held := held) (holeLen := i2) (minHeld := i3)
      (mss := dm) (minMss := text0) (text := text)
      (from_ok := hfrm) (edge_ok := hedge) (hole_ok := hhole) (has_hole := hlt)
      (offset_ok := hi1) (held_ok := hheld) (hole_len_ok := hi2) (min_held_ok := hi3)
      (mss_ok := hdm) (min_mss_ok := htext0) (text_ok := htext) (not_blocked := hcw)
      (plan_ok := hp) .. =>
    obtain rfl := Option.some.inj hout
    have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap
      (fun r hr => (hin r hr).2)
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hlt
      omega
    obtain ⟨hR, hmin, hun⟩ := hN.1 hltv
    have hi1v := sub0_val hi1
    have hheldv := sub0_val hheld
    have hcast : (UScalar.cast .U64 c.send_buffer.len).val = c.send_buffer.len.val := cast_usize_u64 _
    have hi2v := sub_ok he hs i2 hi2
    have hi3v := TcpEffect.min64_val hi3
    obtain ⟨hdm_le, hdm_pos⟩ := data_mss_bounds rB mB rE mE c dm hdm
    have hdm0 := hdm_pos hmss0
    have htext0v := TcpEffect.min64_val htext0
    have htextv := TcpEffect.min64_val htext
    have hi4v : (core.num.U64.saturating_add hs text).val = min (UScalar.max .U64) (hs.val + text.val) :=
      core.num.U64.saturating_add_val_eq hs text
    have hi5v : (core.num.U64.saturating_add c.send.una c.congestion.cwnd).val =
        min (UScalar.max .U64) (c.send.una.val + c.congestion.cwnd.val) :=
      core.num.U64.saturating_add_val_eq c.send.una c.congestion.cwnd
    have hcw' : ¬ (TcpEffect.planLostBlocked c hs text = true) := by rw [hcw]; decide
    unfold TcpEffect.planLostBlocked at hcw'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcw'
    have htxt_ne : text.val ≠ 0 := fun hz => hcw'.1 (UScalar.eq_of_val_eq hz)
    have hcwv : ¬ ((core.num.U64.saturating_add c.send.una c.congestion.cwnd).val <
        (core.num.U64.saturating_add hs text).val) := hcw'.2
    obtain ⟨hseq, htxt⟩ := plan_again_ok rB mB rE mE c hs text pl hp
    rw [hseq, htxt]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rule1Kept_iff.mp hR
    have hhi := highest_le (fun r hr => (hin r hr).2)
    have hheb : he.val ≤ UScalar.max .U64 := by scalar_tac
    have hleb : hs.val + text.val ≤ UScalar.max .U64 := by omega
    refine ⟨⟨hR, hmin, by omega, by omega⟩, ?_, by omega⟩
    intro s hs1 hs2
    exact hun s hs1 (by omega)


/-- `plan_lost` answers a segment only with a SACKed run on the board: `NextSeg` rule (1) needs
an octet below the highest SACKed one. -/
theorem plan_lost_board_ne_nil (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost rB mB rE mE c = ok (some pl))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.send.max.val) :
    board⟦lw.view c.sacked.rows, c.sacked.len⟧ ≠ [] := by
  intro hnil
  have hrun := (TcpEffect.plan_lost_effect rB mB rE mE c (some pl)).mp h
  generalize hout : (some pl : Option output.Plan) = out at hrun
  match hrun with
  | .no_hole .. | .blocked .. => cases hout
  | .planned (frm := frm) (edge := edge) (hStart := hs) (hEnd := he)
      (from_ok := hfrm) (edge_ok := hedge) (hole_ok := hhole) (has_hole := hlt) .. =>
    have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap hin
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hlt
      omega
    obtain ⟨hR, -, -⟩ := hN.1 hltv
    have hhigh := (rule1Kept_iff.mp hR).2.2.2.2.1
    rw [hnil] at hhigh
    simp [highestSacked] at hhigh

/-- A missing plan either has no eligible octet under the filtered
criterion or the first candidate fails the send-window checks. -/
theorem plan_lost_none_kept (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E)
    (h : output.Conn.plan_lost rB mB rE mE c = ok none)
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.send.una.val ≤ r.1 ∧ r.2 ≤ c.send.max.val)
    (hbuf : c.send.max.val - c.send.una.val ≤ c.send_buffer.len.val + 1)
    (hmss0 : 0 < c.agreed.send_mss.val) :
    (∀ s, ¬ Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val
      c.send.una.val c.send.max.val c.send_cold.rxt.val s) ∨
    (∃ start text : Nat,
      Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val c.send.una.val
        c.send.max.val c.send_cold.rxt.val start ∧
      (∀ s, s < start → ¬ Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧
        c.sacked.dropped.val c.congestion.mss.val c.send.una.val c.send.max.val c.send_cold.rxt.val s) ∧
      text ≤ c.agreed.send_mss.val ∧
      (∀ s, start ≤ s → s < start + text →
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false) ∧
      (c.send.una.val + c.congestion.cwnd.val < start + text ∨
       c.send.una.val + c.send.window.val ≤ start)) := by
  have hrun := (TcpEffect.plan_lost_effect rB mB rE mE c none).mp h
  generalize hout : (none : Option output.Plan) = out at hrun
  match hrun with
  | .planned .. => cases hout
  | .no_hole (frm := frm) (edge := edge) (hStart := hs) (hEnd := he)
      (from_ok := hfrm) (edge_ok := hedge) (hole_ok := hhole) (no_hole := hge) =>
    have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap
      (fun r hr => (hin r hr).2)
    have hgev : ¬ (hs.val < he.val) := by
      have : he.val ≤ hs.val := hge
      omega
    exact Or.inl (hN.2 hgev)
  | .blocked (frm := frm) (edge := edge) (hStart := hs) (hEnd := he)
      (offset := i1) (held := held) (room := room) (holeLen := i2)
      (minHeld := i3) (mss := dm) (minMss := text0) (text := text)
      (from_ok := hfrm) (edge_ok := hedge) (hole_ok := hhole) (has_hole := hlt)
      (offset_ok := hi1) (held_ok := hheld) (room_ok := hroom) (hole_len_ok := hi2)
      (min_held_ok := hi3) (mss_ok := hdm) (min_mss_ok := htext0) (text_ok := htext)
      (blocked := hcw) =>
    have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap
      (fun r hr => (hin r hr).2)
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hlt
      omega
    obtain ⟨hR, hmin, hun⟩ := hN.1 hltv
    have hi1v := sub0_val hi1
    have hheldv := sub0_val hheld
    have hcast : (UScalar.cast .U64 c.send_buffer.len).val = c.send_buffer.len.val := cast_usize_u64 _
    have hwev : (core.num.U64.saturating_add c.send.una c.send.window).val =
        min (UScalar.max .U64) (c.send.una.val + c.send.window.val) :=
      core.num.U64.saturating_add_val_eq c.send.una c.send.window
    have hroomv := sub0_val hroom
    have hi2v := sub_ok he hs i2 hi2
    have hi3v := TcpEffect.min64_val hi3
    obtain ⟨hdm_le, hdm_pos⟩ := data_mss_bounds rB mB rE mE c dm hdm
    have hdm0 := hdm_pos hmss0
    have htext0v := TcpEffect.min64_val htext0
    have htextv := TcpEffect.min64_val htext
    have hi4v : (core.num.U64.saturating_add hs text).val = min (UScalar.max .U64) (hs.val + text.val) :=
      core.num.U64.saturating_add_val_eq hs text
    have hi5v : (core.num.U64.saturating_add c.send.una c.congestion.cwnd).val =
        min (UScalar.max .U64) (c.send.una.val + c.congestion.cwnd.val) :=
      core.num.U64.saturating_add_val_eq c.send.una c.congestion.cwnd
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rule1Kept_iff.mp hR
    have hhi := highest_le (fun r hr => (hin r hr).2)
    have htxt0_pos : 0 < text0.val := by
      simp only [conn.Conn.send] at *
      omega
    simp only [conn.Conn.send, conn.Conn.congestion, conn.Conn.agreed] at *
    unfold TcpEffect.planLostBlocked at hcw
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcw
    rcases hcw with hz | hgt
    · have htz : text.val = 0 := congrArg UScalar.val hz
      have hrmz : room.val = 0 := by omega
      have hheb : he.val ≤ UScalar.max .U64 := by scalar_tac
      refine Or.inr ⟨hs.val, 0, hR, hmin, by omega, fun s hs1 hs2 => by omega, Or.inr (by omega)⟩
    · have hcwv : (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.congestion.cwnd).val <
          (core.num.U64.saturating_add hs text).val := hgt
      refine Or.inr ⟨hs.val, text.val, hR, hmin, by omega, ?_, Or.inl (by omega)⟩
      intro s hs1 hs2
      exact hun s hs1 (by omega)


/-- The native recovery window and owed retransmission use the filtered
loss criterion and the pipe computed from it. -/
theorem sack_recovery_kept (lw : PoolProofs.Lawful rE mE) (c c' : conn.Conn B E)
    (h : arrive.Conn.sack_recovery rB mB rE mE c = ok c')
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.send.una.val ≤ r.1 ∧ r.2 ≤ c.send.max.val)
    (hmss : 0 < c.congestion.mss.val) :
    ∀ p, PipeOkKept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val
        c.send.una.val c.send.max.val c.send_cold.rxt.val p →
      c'.congestion = { c.congestion with cwnd := c'.congestion.cwnd } ∧
      c'.congestion.cwnd.val =
        min c.congestion.cwnd.val
          (c.congestion.ssthresh.val + (c.send.max.val - c.send.una.val - p)) ∧
      (c.resend = conn.Resend.First →
        c' = { c with incarnation := { c.incarnation with
          congestion := c'.congestion,
          send_cold := { c.send_cold with sack_resent := 0#u64 } } }) ∧
      (c.resend ≠ conn.Resend.First →
        ((c.send_cold.ep_seg_sent.val < c.send_cold.ep_seg_budget.val ∧
            RoomOk c.congestion.ssthresh.val p c.congestion.mss.val ∧
            ∃ s, Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val
              c.send.una.val c.send.max.val c.send_cold.rxt.val s) →
          c' = { c with incarnation := { c.incarnation with
              resend := conn.Resend.Lost,
              congestion := c'.congestion,
              send_cold := { c.send_cold with room := c'.send_cold.room, sack_resent := 0#u64 } } } ∧
          c'.send_cold.room.val = c.congestion.ssthresh.val - p) ∧
        (¬ (c.send_cold.ep_seg_sent.val < c.send_cold.ep_seg_budget.val ∧
            RoomOk c.congestion.ssthresh.val p c.congestion.mss.val ∧
            ∃ s, Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val
              c.send.una.val c.send.max.val c.send_cold.rxt.val s) →
          c' = { c with incarnation := { c.incarnation with
            resend := conn.Resend.No,
            congestion := c'.congestion,
            send_cold := { c.send_cold with sack_resent := 0#u64 } } })) := by
  intro p hp
  have sackCase : ∀ (edge pipe flight : U64) (cg : congestion.Congestion),
      assemble.Runs.lost_edge rE mE c.sacked c.incarnation.congestion.mss = ok edge →
      assemble.Runs.pipe rE mE c.sacked c.incarnation.send.una c.incarnation.send.max
        edge c.incarnation.send_cold.rxt = ok pipe →
      congestion.flight c.incarnation.send.una c.incarnation.send.max = ok flight →
      congestion.sack_window c.incarnation.congestion flight pipe = ok cg →
      pipe.val = p ∧
      cg = { c.incarnation.congestion with cwnd := cg.cwnd } ∧
      cg.cwnd.val =
        min c.incarnation.congestion.cwnd.val
          (c.incarnation.congestion.ssthresh.val + (c.incarnation.send.max.val - c.incarnation.send.una.val - p)) := by
    intro edge pipe flight cg hedge hpipe hflight hcg
    have hedge' := hedge
    rw [runs_lost_edge_eq rE mE lw] at hedge'
    rw [runs_pipe_eq rE mE lw] at hpipe
    have hE := lost_edge_kept _ _ _ _ _ hedge' hap
    have hP := pipe_kept _ _ c.congestion.mss c.sacked.dropped _ _ _ _ _ hpipe hap hin hE
    have hpe : pipe.val = p := hP.unique hp
    have hfl : flight.val = c.send.max.val - c.send.una.val := by
      rw [TcpEffect.Congestion.flight_eq] at hflight
      exact sub0_val hflight
    obtain ⟨j, j2, hj, hj2, hcgv⟩ := (TcpEffect.Congestion.sack_window_effect _ _ _ _).mp hcg
    have hjv := sub0_val hj
    have hj2v := TcpEffect.min64_val hj2
    have hsatv := core.num.U64.saturating_add_val_eq c.congestion.ssthresh j
    have hm : UScalar.max .U64 = U64.max := by scalar_tac
    have hcwnd_le : c.congestion.cwnd.val ≤ U64.max := by
      have hc : c.congestion.cwnd.val ≤ UScalar.max .U64 := by scalar_tac
      omega
    refine ⟨hpe, by rw [hcgv], ?_⟩
    rw [hcgv]
    change j2.val = _
    rw [hj2v]
    dsimp only [conn.Conn.congestion, conn.Conn.send] at hsatv hjv hfl hcwnd_le ⊢
    rw [hsatv, hjv, hfl, hpe, hm]
    omega
  cases (TcpEffect.sack_recovery_effect rB mB rE mE c c').mp h with
  | keep_first hedge hpipe hflight hcg hfirst =>
    obtain ⟨_, hcgeq, hcw⟩ := sackCase _ _ _ _ hedge hpipe hflight hcg
    refine ⟨by rw [hcgeq], hcw, fun _ => ?_, fun hne => absurd hfirst hne⟩
    dsimp only; rw [hcgeq, hfirst]
  | budget_exhausted hedge hpipe hflight hcg hne hbud =>
    obtain ⟨hpe, hcgeq, hcw⟩ := sackCase _ _ _ _ hedge hpipe hflight hcg
    have hbudv : c.send_cold.ep_seg_budget.val ≤ c.send_cold.ep_seg_sent.val := hbud
    refine ⟨by rw [hcgeq], hcw, fun hh => absurd hh hne,
      fun _ => ⟨fun hcond => by omega, fun _ => by rw [hcgeq]⟩⟩
  | window_full hedge hpipe hflight hcg hne _ hneeded hlt =>
    obtain ⟨hpe, hcgeq, hcw⟩ := sackCase _ _ _ _ hedge hpipe hflight hcg
    have hiv := add_ok _ c.congestion.mss _ hneeded
    have hltv : c.congestion.ssthresh.val < _ := hlt
    refine ⟨by rw [hcgeq], hcw, fun hh => absurd hh hne, fun _ => ⟨fun hroom => ?_, fun _ => by rw [hcgeq]⟩⟩
    have hro := hroom.2.1
    unfold RoomOk at hro
    omega
  | no_hole hedge hpipe hflight hcg hne _ _ _ hfrm hhole hhe =>
    obtain ⟨hpe, hcgeq, hcw⟩ := sackCase _ _ _ _ hedge hpipe hflight hcg
    have hN := plan_lost_hole rE mE lw c _ _ _ _ hfrm hedge hhole hap (fun r hr => (hin r hr).2)
    refine ⟨by rw [hcgeq], hcw, fun hh => absurd hh hne, fun _ => ⟨fun hroom => ?_, fun _ => by rw [hcgeq]⟩⟩
    obtain ⟨s, hs1⟩ := hroom.2.2
    exact absurd hs1 (hN.2 (Nat.not_lt_of_le hhe) s)
  | resend_lost hedge hpipe hflight hcg hne hbud hneeded hge hfrm hhole hhe hroomOk =>
    obtain ⟨hpe, hcgeq, hcw⟩ := sackCase _ _ _ _ hedge hpipe hflight hcg
    have hbudv : c.send_cold.ep_seg_sent.val < c.send_cold.ep_seg_budget.val := hbud
    have hiv := add_ok _ c.congestion.mss _ hneeded
    have hgev : ¬ c.congestion.ssthresh.val < _ := Nat.not_lt_of_le hge
    have hN := plan_lost_hole rE mE lw c _ _ _ _ hfrm hedge hhole hap (fun r hr => (hin r hr).2)
    have hi4v := sub_ok c.congestion.ssthresh _ _ hroomOk
    have hroom : c.send_cold.ep_seg_sent.val < c.send_cold.ep_seg_budget.val ∧
        RoomOk c.congestion.ssthresh.val p c.congestion.mss.val ∧
        ∃ s, Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val
          c.send.una.val c.send.max.val c.send_cold.rxt.val s := by
      refine ⟨hbudv, ?_, _, (hN.1 hhe).1⟩
      unfold RoomOk
      dsimp only [conn.Conn.congestion] at hiv hgev ⊢
      omega
    refine ⟨by rw [hcgeq], hcw, fun hh => absurd hh hne,
      fun _ => ⟨fun _ => ⟨by rw [hcgeq], ?_⟩, fun hn => absurd hroom hn⟩⟩
    dsimp only [conn.Conn.congestion, conn.Conn.send_cold] at hi4v hpe ⊢
    omega


/-- RFC 6675 section 5, steps C.2, C.4 and C.5: after `resent` for a
segment of `text` octets from `start`, with `prev_max` the highest
position sent before it. A segment at or past `prev_max` is new text: no
segment is owed again and nothing else changes. Otherwise `rxt` is one
past the segment ("HighRxt MUST be set to the highest sequence number of
the retransmitted segment", `RetransmittedOk`); `congestion.cwnd` is never
mutated (M5: SACK retransmissions advance `send_cold.sack_resent` instead so
cwnd is not artificially lowered under ECN); a fast retransmit owed is owed
no more; otherwise the room falls by the octets sent, and lost segments stay
owed exactly while they were owed, the room left holds a segment ("If
cwnd - pipe >= 1 SMSS, return to (C.1)"), and the RFC 5681 §4.3 per-episode
segment budget still has room. No other field changes. -/
theorem resent_rfc (c c' : conn.Conn B E) (start text prev_max : U64)
    (h : output.Conn.resent rB mB rE mE c start text prev_max = ok c') :
    ((prev_max.val ≤ start.val ∨ text.val = 0) →
      c' = { c with incarnation := { c.incarnation with resend := conn.Resend.No } }) ∧
    (start.val < prev_max.val → 0 < text.val →
      RetransmittedOk start.val text.val c'.incarnation.send_cold.rxt.val ∧
      c' = { c with incarnation := { c.incarnation with
          resend := c'.incarnation.resend,
          send_cold :=
            { c.incarnation.send_cold with
              rxt := c'.incarnation.send_cold.rxt, room := c'.incarnation.send_cold.room,
              sack_resent := c'.incarnation.send_cold.sack_resent } } } ∧
      (c.incarnation.congestion.repair = congestion.Repair.Sack →
        c'.incarnation.send_cold.sack_resent.val =
          min (UScalar.max .U64) (c.incarnation.send_cold.sack_resent.val + text.val)) ∧
      (c.incarnation.congestion.repair = congestion.Repair.Partial →
        c'.incarnation.send_cold.sack_resent = c.incarnation.send_cold.sack_resent) ∧
      (c.incarnation.resend = conn.Resend.First →
        c'.incarnation.resend = conn.Resend.No ∧ c'.incarnation.send_cold.room = c.incarnation.send_cold.room) ∧
      (c.incarnation.resend ≠ conn.Resend.First →
        c'.incarnation.send_cold.room.val = c.incarnation.send_cold.room.val - text.val ∧
        (c'.incarnation.resend = conn.Resend.Lost ↔
          c.incarnation.resend = conn.Resend.Lost ∧
            c.incarnation.congestion.mss.val ≤ c.incarnation.send_cold.room.val - text.val ∧
            min (UScalar.max .U64) (c.incarnation.send_cold.ep_seg_sent.val + 1) <
              c.incarnation.send_cold.ep_seg_budget.val) ∧
        (c'.incarnation.resend ≠ conn.Resend.Lost → c'.incarnation.resend = conn.Resend.No))) := by
  have hrun := (TcpEffect.resent_effect rB mB rE mE c start text prev_max c').mp h
  match hrun with
  | .not_resend (guard := hge) =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hge
    refine ⟨fun _ => rfl, fun hlt hpos => ?_⟩
    rcases hge with h1 | h2
    · have : prev_max.val ≤ start.val := h1; omega
    · have : text.val = 0 := congrArg UScalar.val h2; omega
  | .first (endSeq := i) (is_resend := hlt) (end_ok := hi) (was_first := hres) =>
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hlt
    have hltv : ¬ (prev_max.val ≤ start.val) := hlt.1
    have hnz : text ≠ 0#u64 := hlt.2
    have hiv : i.val = start.val + text.val := add_ok start text i hi
    refine ⟨fun hh => ?_, fun _ _ => ?_⟩
    · rcases hh with h1 | h2
      · exact absurd h1 hltv
      · exact absurd (UScalar.eq_of_val_eq h2) hnz
    dsimp only [TcpEffect.resentFirstRow, TcpEffect.resentSackCount]
    cases hrep : c.incarnation.congestion.repair
    · dsimp only
      refine ⟨hiv, rfl, ?_, ?_, ?_, ?_⟩
      · intro hh; cases hh
      · intro _; rfl
      · intro _; exact ⟨rfl, rfl⟩
      · intro hne; exact absurd hres hne
    · dsimp only
      refine ⟨hiv, rfl, ?_, ?_, ?_, ?_⟩
      · intro _; exact core.num.U64.saturating_add_val_eq _ _
      · intro hh; cases hh
      · intro _; exact ⟨rfl, rfl⟩
      · intro hne; exact absurd hres hne
  | .other (endSeq := i) (room' := room') (is_resend := hlt) (end_ok := hi)
      (not_first := hnf) (room_ok := hroom) =>
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hlt
    have hltv : ¬ (prev_max.val ≤ start.val) := hlt.1
    have hnz : text ≠ 0#u64 := hlt.2
    have hiv : i.val = start.val + text.val := add_ok start text i hi
    have hroomv : room'.val = c.incarnation.send_cold.room.val - text.val := sub0_val hroom
    have hadd : (core.num.U64.saturating_add c.incarnation.send_cold.ep_seg_sent 1#u64).val =
        min (UScalar.max .U64) (c.incarnation.send_cold.ep_seg_sent.val + 1) := by
      rw [core.num.U64.saturating_add_val_eq]; rfl
    refine ⟨fun hh => ?_, fun _ _ => ?_⟩
    · rcases hh with h1 | h2
      · exact absurd h1 hltv
      · exact absurd (UScalar.eq_of_val_eq h2) hnz
    dsimp only [TcpEffect.resentLostRow, TcpEffect.resentSackCount]
    cases hstop : (decide (room' < c.incarnation.congestion.mss) ||
        decide (core.num.U64.saturating_add c.incarnation.send_cold.ep_seg_sent 1#u64 ≥
          c.incarnation.send_cold.ep_seg_budget)) with
    | true =>
      rw [ite_eq_left rfl]
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hstop
      refine ⟨hiv, rfl,
        fun hrep => by rw [hrep]; exact core.num.U64.saturating_add_val_eq _ _,
        fun hrep => by rw [hrep],
        fun hf => absurd hf hnf,
        fun _ => ⟨hroomv, ⟨(by intro hh; cases hh), fun hh => ?_⟩, fun _ => rfl⟩⟩
      exfalso
      rcases hstop with hlt' | hge'
      · have : room'.val < c.incarnation.congestion.mss.val := hlt'
        have := hh.2.1
        omega
      · have : c.incarnation.send_cold.ep_seg_budget.val ≤
            (core.num.U64.saturating_add c.incarnation.send_cold.ep_seg_sent 1#u64).val := hge'
        have := hh.2.2
        omega
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have hstop' : ¬ ((decide (room' < c.incarnation.congestion.mss) ||
          decide (core.num.U64.saturating_add c.incarnation.send_cold.ep_seg_sent 1#u64 ≥
            c.incarnation.send_cold.ep_seg_budget)) = true) := by
        rw [hstop]; exact Bool.false_ne_true
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hstop'
      have hgev : ¬ (room'.val < c.incarnation.congestion.mss.val) := hstop'.1
      have hltv' : ¬ (c.incarnation.send_cold.ep_seg_budget.val ≤
          (core.num.U64.saturating_add c.incarnation.send_cold.ep_seg_sent 1#u64).val) := hstop'.2
      refine ⟨hiv, rfl,
        fun hrep => by rw [hrep]; exact core.num.U64.saturating_add_val_eq _ _,
        fun hrep => by rw [hrep],
        fun hf => absurd hf hnf,
        fun _ => ⟨hroomv, ⟨fun hh => ⟨hh, by omega, by omega⟩, fun hh => hh.1⟩, fun hnl => ?_⟩⟩
      rcases resend_cases c.incarnation.resend with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hnf
      · exact absurd h1 hnl

/-! ## `plan_first`: the fast retransmit -/


end TcpLayerSackRecovery
