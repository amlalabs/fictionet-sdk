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

The connection-level functions of `layers/tcp` that run loss recovery from
the SACK scoreboard (`arrive.rs` `sack_recovery`; `output.rs` `plan_lost`,
`plan_first`, `plan_resend`, `plan_owed`, `resent`), each against
`TcpProtoSpec.SackRecovery` (`rfc/tcp`), through the slice-level theorems
of `TcpLayerScoreboard`.

The scoreboard is `Conn.sacked`, a `Runs<E>` on the caller's storage. Where
a theorem reads it, it assumes the storage law `PoolProofs.Lawful` of
`base/core/verification/Pool.lean` for `E` (the storage shows one slice through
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
  segments are owed, `plan_first`'s otherwise, and `plan_new` when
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

private theorem plan_again_ok (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again rB mB rE mE c start text = ok p) :
    p.seq = start ∧ p.text = text :=
  TcpEffect.plan_again_fields rB mB rE mE h

private theorem foldl_max_le (l : List Nat) (init m : Nat) (hi : init ≤ m)
    (h : ∀ x ∈ l, x ≤ m) : l.foldl max init ≤ m := by
  induction l generalizing init with
  | nil => simpa using hi
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ha := h a List.mem_cons_self
    exact ih (max init a) (by omega) (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem highest_le {b : Board} {m : Nat} (h : ∀ r ∈ b, r.2 ≤ m) :
    highestSacked b ≤ m := by
  unfold highestSacked
  apply foldl_max_le _ _ _ (Nat.zero_le _)
  intro x hx
  obtain ⟨r, hr, hrx⟩ := List.mem_map.1 hx
  rw [← hrx]
  exact h r hr

private theorem resend_cases (r : conn.Resend) :
    r = conn.Resend.No ∨ r = conn.Resend.First ∨ r = conn.Resend.Lost := by
  cases r <;> simp

private theorem repair_cases (r : congestion.Repair) :
    r = congestion.Repair.Partial ∨ r = congestion.Repair.Sack := by
  cases r <;> simp

/-! ## `plan_lost`: `NextSeg` rule (1) -/

/-- A retransmission plan for the first hole under the filtered loss criterion. -/
def NextSeg1OkKept (b : Board) (dropped smss una mx rxt start len : Nat) : Prop :=
  Rule1Kept b dropped smss una mx rxt start ∧
    (∀ s, s < start → ¬ Rule1Kept b dropped smss una mx rxt s) ∧
    0 < len ∧ len ≤ smss

theorem nextSeg1OkKept_zero (b : Board) (smss una mx rxt start len : Nat) :
    NextSeg1OkKept b 0 smss una mx rxt start len = NextSeg1Ok b smss una mx rxt start len := by
  simp [NextSeg1OkKept, NextSeg1Ok, rule1Kept_zero]

/-- What `plan_lost` computes before it answers: the hole `NextSeg` rule
(1) names, or that there is none. -/
private theorem plan_lost_hole (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E)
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
private theorem data_mss_bounds {B E : Type}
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

/-- RFC 6675 section 4, `NextSeg` rule (1), and RFC 5681 section 2: a
segment `plan_lost` answers, on a scoreboard that is `Apart` and within
`una ≤ start`, `stop ≤ max` (under the storage law `PoolProofs.Lawful` for
the scoreboard's storage), starts at the smallest octet that meets rule
(1) and is "one segment of up to SMSS octets" (`NextSeg1Ok`); none of its
octets is SACKed; and it lies in cwnd ("the sum of the highest
acknowledged sequence number and the minimum of cwnd and rwnd"). Its
length is positive because the send buffer holds every octet sent and not
acknowledged, but for a FIN (`hbuf`), and `send_mss` is positive; it is at
most SMSS because `send_mss` is at most the congestion control's `mss`. -/
theorem plan_lost_rfc (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost rB mB rE mE c = ok (some pl))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.incarnation.send.una.val ≤ r.1 ∧ r.2 ≤ c.incarnation.send.max.val)
    (_hbuf : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ c.send_buffer.len.val + 1)
    (hmss0 : 0 < c.incarnation.agreed.send_mss.val)
    (hmss : c.incarnation.agreed.send_mss.val ≤ c.incarnation.congestion.mss.val)
    (noDrops : c.sacked.dropped = 0#u64) :
    NextSeg1Ok board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val c.incarnation.send.una.val
      c.incarnation.send.max.val c.incarnation.send_cold.rxt.val pl.seq.val pl.text.val ∧
    (∀ s, pl.seq.val ≤ s → s < pl.seq.val + pl.text.val →
      sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false) ∧
    pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val := by
  have zero : c.sacked.dropped.val = 0 := congrArg UScalar.val noDrops
  simpa only [zero, nextSeg1OkKept_zero] using
    plan_lost_kept rB mB rE mE lw c pl h hap hin hmss0 hmss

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

/-- RFC 6675 section 4, `NextSeg` rule (1), and RFC 5681 section 2: when
`plan_lost` answers none, either no octet meets rule (1), or the segment
the rule names (from the smallest octet that meets it, at most `send_mss`
octets, none SACKed) does not lie in cwnd. -/
theorem plan_lost_none_rfc (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E)
    (h : output.Conn.plan_lost rB mB rE mE c = ok none)
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.incarnation.send.una.val ≤ r.1 ∧ r.2 ≤ c.incarnation.send.max.val)
    (_hbuf : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ c.send_buffer.len.val + 1)
    (hmss0 : 0 < c.incarnation.agreed.send_mss.val)
    (noDrops : c.sacked.dropped = 0#u64) :
    (∀ s, ¬ Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val
      c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val s) ∨
    (∃ start text : Nat,
      Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val c.incarnation.send.una.val
        c.incarnation.send.max.val c.incarnation.send_cold.rxt.val start ∧
      (∀ s, s < start → ¬ Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧
        c.incarnation.congestion.mss.val c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val s) ∧
      text ≤ c.incarnation.agreed.send_mss.val ∧
      (∀ s, start ≤ s → s < start + text →
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false) ∧
      (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val < start + text ∨
       c.incarnation.send.una.val + c.incarnation.send.window.val ≤ start)) := by
  have zero : c.sacked.dropped.val = 0 := congrArg UScalar.val noDrops
  simpa only [zero, rule1Kept_zero] using
    plan_lost_none_kept rB mB rE mE lw c h hap hin _hbuf hmss0

/-! ## `sack_recovery`: the window and step C -/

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

/-- RFC 6675 section 5, steps B and C: after `sack_recovery`, on a
scoreboard that is `Apart` and within `una ≤ start`, `stop ≤ max` (under
the storage law `PoolProofs.Lawful` for the scoreboard's storage), and
with a positive SMSS, for the pipe `p` that `SetPipe ()` gives (`PipeOk`):
cwnd is the smaller of cwnd and `ssthresh + (flight - p)`, with `flight =
max - una`, and nothing else of the congestion state changes; a fast
retransmit owed stays owed and nothing else changes; otherwise the lost
segments are owed exactly when "cwnd - pipe >= 1 SMSS" (`RoomOk`, with
ssthresh, the cwnd of RFC 6675 in loss recovery) and some octet meets
`NextSeg` rule (1), with the room `ssthresh - p`, and no segment is owed
when not. No other field changes. -/
theorem sack_recovery_rfc (lw : PoolProofs.Lawful rE mE) (c c' : conn.Conn B E)
    (h : arrive.Conn.sack_recovery rB mB rE mE c = ok c')
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.incarnation.send.una.val ≤ r.1 ∧ r.2 ≤ c.incarnation.send.max.val)
    (hmss : 0 < c.incarnation.congestion.mss.val)
    (noDrops : c.sacked.dropped = 0#u64) :
    ∀ p, PipeOk board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val
        c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val p →
      c'.incarnation.congestion = { c.incarnation.congestion with cwnd := c'.incarnation.congestion.cwnd } ∧
      c'.incarnation.congestion.cwnd.val =
        min c.incarnation.congestion.cwnd.val
          (c.incarnation.congestion.ssthresh.val + (c.incarnation.send.max.val - c.incarnation.send.una.val - p)) ∧
      (c.incarnation.resend = conn.Resend.First →
        c' = { c with incarnation := { c.incarnation with
          congestion := c'.incarnation.congestion,
          send_cold := { c.incarnation.send_cold with sack_resent := 0#u64 } } }) ∧
      (c.incarnation.resend ≠ conn.Resend.First →
        ((c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
            RoomOk c.incarnation.congestion.ssthresh.val p c.incarnation.congestion.mss.val ∧
            ∃ s, Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val
              c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val s) →
          c' = { c with incarnation := { c.incarnation with
              resend := conn.Resend.Lost,
              congestion := c'.incarnation.congestion,
              send_cold := { c.incarnation.send_cold with room := c'.incarnation.send_cold.room, sack_resent := 0#u64 } } } ∧
          c'.incarnation.send_cold.room.val = c.incarnation.congestion.ssthresh.val - p) ∧
        (¬ (c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
            RoomOk c.incarnation.congestion.ssthresh.val p c.incarnation.congestion.mss.val ∧
            ∃ s, Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val
              c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val s) →
          c' = { c with incarnation := { c.incarnation with
            resend := conn.Resend.No,
            congestion := c'.incarnation.congestion,
            send_cold := { c.incarnation.send_cold with sack_resent := 0#u64 } } })) := by
  have zero : c.sacked.dropped.val = 0 := congrArg UScalar.val noDrops
  simpa only [zero, pipeOkKept_zero, rule1Kept_zero] using
    sack_recovery_kept rB mB rE mE lw c c' h hap hin hmss

/-! ## `resent`: steps C.2, C.4 and C.5 -/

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

/-- RFC 5681 section 3.2, step 3 ("The lost segment starting at SND.UNA
MUST be retransmitted"), with the scoreboard of RFC 6675: the segment
`plan_first` answers, on a scoreboard that is `Apart` (under the storage
law `PoolProofs.Lawful` for the scoreboard's storage) and with `una ≤
max`, is at most `send_mss` octets and ends at or before `max`. With no
scoreboard runs, or with nothing sent again past `una` and `una` not
SACKed, it starts at `SND.UNA`. With runs, when some octet at or past
`max una (min rxt max)` and below `max` is not SACKed, it starts at the
first such octet and none of its octets is SACKed; when every such octet
is SACKed, it starts at `SND.UNA`. -/
theorem plan_first_rfc (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first rB mB rE mE c = ok (some pl))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hum : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) :
    pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
    pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val ∧
    ((c.sacked.len.val = 0 ∨
        (c.incarnation.send_cold.rxt.val ≤ c.incarnation.send.una.val ∧
          sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.send.una.val = false)) →
      pl.seq = c.incarnation.send.una) ∧
    ((c.incarnation.send.window = 0#u64 ∧ c.incarnation.send.next = c.incarnation.send.una ∧
        c.incarnation.send.una.val < c.incarnation.send.max.val ∧
        c.incarnation.congestion.recovery = .None ∧
        pl.seq = c.incarnation.send.una ∧ pl.text.val = 1) ∨
    (0 < c.sacked.len.val →
      (∀ s, max c.incarnation.send.una.val (min c.incarnation.send_cold.rxt.val c.incarnation.send.max.val) ≤ s →
        s < c.incarnation.send.max.val →
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false →
        max c.incarnation.send.una.val (min c.incarnation.send_cold.rxt.val c.incarnation.send.max.val) ≤ pl.seq.val ∧
        pl.seq.val ≤ s ∧
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ pl.seq.val = false ∧
        ∀ t, pl.seq.val ≤ t → t < pl.seq.val + pl.text.val →
          sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ t = false) ∧
      ((∀ s, max c.incarnation.send.una.val (min c.incarnation.send_cold.rxt.val c.incarnation.send.max.val) ≤ s →
          s < c.incarnation.send.max.val →
          sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = true) →
        pl.seq = c.incarnation.send.una))) := by
  have hrun := (TcpEffect.plan_first_effect rB mB rE mE c (some pl)).mp h
  generalize hout : (some pl : Option output.Plan) = out at hrun
  match hrun with
  | .probe (mss := d0) (mss_ok := hd0) (probe := hc) .. =>
    obtain rfl := Option.some.inj hout
    obtain ⟨hd_le, _⟩ := data_mss_bounds rB mB rE mE _ d0 hd0
    dsimp only [TcpEffect.planFirstZeroWinProbe] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hw, hn⟩, hum'⟩, hrec_bool⟩, _⟩, hdpos⟩ := hc
    have hrec : c.incarnation.congestion.recovery = .None := by
      cases hrc : c.incarnation.congestion.recovery
      · rfl
      all_goals (rw [hrc] at hrec_bool; simp [TcpEffect.planFirstNotRecovering] at hrec_bool)
    have hd1 : 0 < d0.val := hdpos
    have hum'' : c.incarnation.send.una.val < c.incarnation.send.max.val := hum'
    refine ⟨?_, ?_, fun _ => rfl, Or.inl ⟨hw, hn, hum'', hrec, rfl, rfl⟩⟩
    · show (1#u64).val ≤ _
      have : d0.val ≤ c.agreed.send_mss.val := hd_le
      simp only [conn.Conn.agreed] at this
      simp; omega
    · show c.incarnation.send.una.val + (1#u64).val ≤ _
      simp; omega
  | .dropped .. => cases hout
  | .planned (mss := dm) (rxtClamped := i) (fromSeq := frm) (hStart := hs) (hEnd := he)
      (start := start) (avail := avail) (availMss := i0) (text := i1) (p := p)
      (mss_ok := hdm) (rxt_ok := hi) (from_ok := hfrm) (hole_ok := hhole) (span := hspan)
      (min1_ok := hi0) (min2_ok := hi1) (again_ok := hp) .. =>
    have hpl_eq : p = pl := (Option.some.inj hout).symm
    subst hpl_eq
    have hiv := TcpEffect.min64_val hi
    have hfrmv := TcpEffect.max64_val hfrm
    obtain ⟨hdm_le, _⟩ := data_mss_bounds rB mB rE mE c dm hdm
    have hi0v := TcpEffect.min64_val hi0
    have hi1v : i1.val ≤ min avail.val dm.val := by
      have := TcpEffect.min64_val hi1; omega
    obtain ⟨hseq, htext⟩ := plan_again_ok rB mB rE mE c start i1 p hp
    rw [runs_first_hole_eq rE mE lw] at hhole
    have hF := first_hole_rfc _ _ frm c.send.max hs he hhole hap
    match hspan with
    | .hole (holeLen := j3) (has_hole := hc) (hole_len_ok := hj3) (avail_ok := hj4) .. =>
      rw [hseq, htext]
      dsimp only [TcpEffect.planFirstHasHole] at hc
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
      have hlen : 0 < c.sacked.len.val := hc.1
      have hlt : hs.val < he.val := hc.2
      have hj3v := sub_ok he hs j3 hj3
      have hj4v := TcpEffect.min64_val hj4
      simp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.agreed] at *
      rcases hF with ⟨_, e1, e2⟩ | ⟨f1, f2, f3, f4⟩
      · omega
      rcases f4 with ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
      swap
      · omega
      refine ⟨by omega, by omega, ?_, Or.inr (fun _ => ⟨?_, ?_⟩)⟩
      · intro hh
        rcases hh with h0 | ⟨hr, hu⟩
        · omega
        · have hsu : hs.val = c.incarnation.send.una.val := by
            by_contra hne
            have hsk := f3 c.incarnation.send.una.val (by omega) (by omega)
            rw [hu] at hsk
            cases hsk
          exact UScalar.eq_of_val_eq hsu
      · intro s0 h1 h2 h3
        refine ⟨by omega, ?_, g3 hs.val (Nat.le_refl _) g1, fun t ht1 ht2 => g3 t ht1 (by omega)⟩
        by_contra hne
        have hsk := f3 s0 (by omega) (by omega)
        rw [h3] at hsk
        cases hsk
      · intro hall
        have hsk := hall hs.val (by omega) (by omega)
        rw [g3 hs.val (Nat.le_refl _) g1] at hsk
        cases hsk
    | .no_hole (sent := k1) (no_hole := hc) (sent_ok := hk1) (avail_ok := hk3) =>
      rw [hseq, htext]
      have hc' : ¬ (0 < c.sacked.len.val ∧ hs.val < he.val) := by
        intro ⟨h1, h2⟩
        have ht : TcpEffect.planFirstHasHole c hs he = true := by
          dsimp only [TcpEffect.planFirstHasHole]
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨h1, h2⟩
        rw [ht] at hc
        cases hc
      have hk1v := sub0_val hk1
      have hk3v := TcpEffect.min64_val hk3
      simp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.agreed] at *
      refine ⟨by omega, by omega, fun _ => trivial, Or.inr (fun hlen => ⟨?_, fun _ => trivial⟩)⟩
      intro s0 h1 h2 h3
      exfalso
      rcases hF with ⟨e0, _, _⟩ | ⟨f1, f2, f3, f4⟩
      · omega
      rcases f4 with ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
      · exact hc' ⟨hlen, g1⟩
      · have hsk := f3 s0 (by omega) (by omega)
        rw [h3] at hsk
        cases hsk

/-! ## `plan_owed`: which segment is owed -/

/-- RFC 6675 section 5, step C, and RFC 5681 section 3.2, step 3: when
lost segments are owed (`Resend.Lost`), `plan_owed` answers the segment of
`plan_lost` when it has one, and exactly what `plan_new` answers when it
has none; otherwise it answers the segment of `plan_first` when it has one,
and `plan_new` when it has none. -/
theorem plan_owed_rfc (c : conn.Conn B E) (hts : c.agreed.stamps = conn.Stamps.Off) :
    (c.resend = conn.Resend.Lost →
      ∀ pl, output.Conn.plan_lost rB mB rE mE c = ok (some pl) →
        output.Conn.plan_owed rB mB rE mE c = ok (output.Planned.Segment pl)) ∧
    (c.resend = conn.Resend.Lost →
      output.Conn.plan_lost rB mB rE mE c = ok none →
        output.Conn.plan_owed rB mB rE mE c = output.Conn.plan_new rB mB rE mE c) ∧
    (c.resend ≠ conn.Resend.Lost →
      ∀ pl, output.Conn.plan_first rB mB rE mE c = ok (some pl) →
        output.Conn.plan_owed rB mB rE mE c = ok (output.Planned.Segment pl)) := by
  have hroom : output.Conn.ts_byte_room rB mB rE mE c = ok seq.FAR :=
    (TcpEffect.ts_byte_room_effect rB mB rE mE c seq.FAR).mpr (.stamps_off hts)
  have hnot_gt : ∀ p : output.Plan, ((p.text > 0#u64) && (p.text > seq.FAR)) = false := by
    intro p
    have hle : ¬ (p.text > seq.FAR) := by
      show ¬ (seq.FAR.val < p.text.val)
      have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      have hb := p.text.hBounds
      simp only [UScalarTy.numBits, UScalar.cMax] at hb
      omega
    simp [hle]
  have hheld : ∀ p : output.Plan, output.Conn.stamp_held rB mB rE mE c p = ok false := fun p => by
    have hr := (TcpEffect.stamp_held_effect rB mB rE mE c p _).mpr (.mk hroom)
    rw [hnot_gt p] at hr
    exact hr
  refine ⟨fun hr pl hl => ?_, fun hr hl => ?_, fun hr pl hf => ?_⟩
  · have hres := (TcpEffect.plan_resend_effect rB mB rE mE c (some pl)).mpr (.lost hr hl)
    exact (TcpEffect.plan_owed_effect rB mB rE mE c (.Segment pl)).mpr (.direct hres (hheld pl))
  · have hres := (TcpEffect.plan_resend_effect rB mB rE mE c none).mpr (.lost hr hl)
    exact TcpEffect.plan_owed_of_resend_none rB mB rE mE hres
  · have hres := (TcpEffect.plan_resend_effect rB mB rE mE c (some pl)).mpr (.first hr hf)
    exact (TcpEffect.plan_owed_effect rB mB rE mE c (.Segment pl)).mpr (.direct hres (hheld pl))

/-! ## Witnesses

A connection in loss recovery over the example table of
`TcpLayerScoreboard` (one run, `[12, 20)`): `una = 10`, `max = 24`,
nothing sent again (`rxt = 10`), SMSS and `send_mss` 2, ssthresh 6, a send
buffer of 14 octets, SACK agreed. Every field the functions do not read is
that of any connection `c0`, so each witness holds from any connection.
The octets 10 and 11 are lost, pipe is 4, and the room is `6 - 4 = 2`: one
segment. -/

section Witnesses

/-- Storage that is a slice of runs: `AsRef` shows it as it is. -/
@[expose] def runsRef : core.convert.AsRef (Slice assemble.Run) (Slice assemble.Run) :=
  ⟨fun s => ok s⟩

/-- Storage that is a slice of runs: `AsMut` shows it as it is. -/
@[expose] def runsMut : core.convert.AsMut (Slice assemble.Run) (Slice assemble.Run) :=
  ⟨fun s => ok (s, fun y => y)⟩

/-- A slice of runs keeps the storage law. -/
@[expose] def runsLawful : PoolProofs.Lawful runsRef runsMut where
  view := fun s => s
  as_ref := fun _ => rfl
  as_mut := fun _ => ⟨fun y => y, rfl, fun _ _ => rfl⟩

/-- A send buffer on a slice of octets. -/
@[expose] def bufRef : core.convert.AsRef (Slice U8) (Slice U8) := ⟨fun s => ok s⟩

/-- A send buffer on a slice of octets. -/
@[expose] def bufMut : core.convert.AsMut (Slice U8) (Slice U8) := ⟨fun s => ok (s, fun y => y)⟩

/-- The example connection: `c0` with the loss recovery state above, the
segment owed `r` and the congestion window `cwnd`. -/
@[expose] def exConn (c0 : conn.Conn (Slice U8) (Slice assemble.Run)) (r : conn.Resend)
    (cwnd : U64) : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { c0 with
    incarnation := { c0.incarnation with
      cold_mask := 0#u8
      resend := r
      send :=
        { c0.send with
          una := 10#u64, max := 24#u64, window := 20#u64, fin := conn.Fin.None }
      send_cold :=
        { c0.send_cold with
          rxt := 10#u64, room := 2#u64, sack_resent := 0#u64,
          ep_seg_budget := 2#u64, ep_seg_sent := 0#u64 }
      congestion :=
        { c0.congestion with
          cwnd := cwnd, ssthresh := 6#u64, mss := 2#u64, repair := congestion.Repair.Sack }
      agreed := { c0.agreed with send_mss := 2#u64, stamps := conn.Stamps.Off } }
    send_buffer := { c0.send_buffer with len := 14#usize }
    sacked := { rows := exRows, len := 1#usize, dropped := 0#u64 } }

variable (c0 : conn.Conn (Slice U8) (Slice assemble.Run)) (r : conn.Resend) (w : U64)

/-- The example's scoreboard is `Apart`. -/
theorem ex_apart :
    Apart board⟦runsLawful.view (exConn c0 r w).sacked.rows, (exConn c0 r w).sacked.len⟧ :=
  witness_apart

/-- The example's run lies in `una ≤ start` and `stop ≤ max`. -/
theorem ex_within :
    ∀ q ∈ board⟦runsLawful.view (exConn c0 r w).sacked.rows, (exConn c0 r w).sacked.len⟧,
      (exConn c0 r w).send.una.val ≤ q.1 ∧ q.2 ≤ (exConn c0 r w).send.max.val :=
  witness_within

/-- The example's send buffer holds the 14 octets from `una` to `max`. -/
theorem ex_buffer :
    (exConn c0 r w).send.max.val - (exConn c0 r w).send.una.val ≤
      (exConn c0 r w).send_buffer.len.val + 1 := by
  simp [exConn]

theorem ex_send_mss_pos : 0 < (exConn c0 r w).agreed.send_mss.val := by
  simp [exConn]

theorem ex_send_mss_le :
    (exConn c0 r w).agreed.send_mss.val ≤ (exConn c0 r w).congestion.mss.val := by
  simp [exConn]

theorem ex_mss_pos : 0 < (exConn c0 r w).congestion.mss.val := by
  simp [exConn]

theorem ex_una_le_max : (exConn c0 r w).send.una.val ≤ (exConn c0 r w).send.max.val := by
  simp [exConn]

private theorem sat_add_lit {x y z : U64} (h : x.val + y.val = z.val) :
    core.num.U64.saturating_add x y = z := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U64.saturating_add_val_eq]
  have hz : z.val ≤ UScalar.max .U64 := by scalar_tac
  omega

/-- `plan_lost` on the example with cwnd 8: it answers a segment. -/
theorem witness_plan_lost :
    ∃ pl, output.Conn.plan_lost bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.Lost 8#u64) = ok (some pl) := by
  let c := exConn c0 conn.Resend.Lost 8#u64
  let pl : output.Plan :=
    { seq := 10#u64, text := 2#u64, flags := TcpEffect.planAgainBaseFlags 2#u64 }
  have hfrm : seq.max64 c.incarnation.send.una c.incarnation.send_cold.rxt = ok 10#u64 := by
    simp [c, exConn, TcpEffect.max64_eq, TcpEffect.greater]
  have hedge : assemble.Runs.lost_edge runsRef runsMut c.sacked c.incarnation.congestion.mss =
      ok 12#u64 := by
    simp [c, exConn, runs_lost_edge_eq runsRef runsMut runsLawful, runsLawful, witness_lost_edge]
  have hhole : assemble.Runs.first_hole runsRef runsMut c.sacked 10#u64 12#u64 =
      ok (10#u64, 12#u64) := by
    simp [c, exConn, runs_first_hole_eq runsRef runsMut runsLawful, runsLawful, witness_first_hole]
  have hhas : ¬ (10#u64 ≥ 12#u64) := by decide
  have hoff : seq.sub0 10#u64 c.incarnation.send.una = ok 0#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq, sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp)]
  have hheld : seq.sub0 (UScalar.cast .U64 c.send_buffer.len) 0#u64 = ok 14#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq, cast_lit (x := 14#usize) (z := 14#u64) (by simp),
      sat_lit (x := 14#u64) (y := 0#u64) (z := 14#u64) (by simp)]
  have hroom : seq.sub0
      (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window) 10#u64 =
      ok 20#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq,
      sat_add_lit (x := 10#u64) (y := 20#u64) (z := 30#u64) (by simp),
      sat_lit (x := 30#u64) (y := 10#u64) (z := 20#u64) (by simp)]
  have hlen : 12#u64 - 10#u64 = ok 2#u64 := by
    simp [sub_lit (x := 12#u64) (y := 10#u64) (z := 2#u64) (by simp)]
  have hmin1 : seq.min64 2#u64 14#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hmss : output.Conn.data_mss bufRef bufMut runsRef runsMut c = ok 2#u64 := by
    simpa [c, exConn] using
      TcpEffect.data_mss_hot bufRef bufMut runsRef runsMut c (by simp [c, exConn, conn.COLD_TX_eq])
  have hmin2 : seq.min64 2#u64 2#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have htext : seq.min64 2#u64 20#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hblk : TcpEffect.planLostBlocked c 10#u64 2#u64 = false := by
    simp [TcpEffect.planLostBlocked, c, exConn,
      sat_add_lit (x := 10#u64) (y := 2#u64) (z := 12#u64) (by simp),
      sat_add_lit (x := 10#u64) (y := 8#u64) (z := 18#u64) (by simp)]
  have hagain : output.Conn.plan_again bufRef bufMut runsRef runsMut c 10#u64 2#u64 = ok pl :=
    (TcpEffect.plan_again_effect bufRef bufMut runsRef runsMut c 10#u64 2#u64 pl).mpr
      (.not_sent (fun _ h => by simp [c, exConn] at h))
  exact ⟨pl, (TcpEffect.plan_lost_effect bufRef bufMut runsRef runsMut c (some pl)).mpr
    (.planned hfrm hedge hhole hhas hoff hheld hroom hlen hmin1 hmss hmin2 htext hblk hagain)⟩

/-- `plan_lost_rfc` on the example: its hypotheses hold together. -/
example (pl : output.Plan)
    (h : output.Conn.plan_lost bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.Lost 8#u64) = ok (some pl)) :=
  plan_lost_rfc bufRef bufMut runsRef runsMut runsLawful _ pl h (ex_apart c0 _ _)
    (ex_within c0 _ _) (ex_buffer c0 _ _) (ex_send_mss_pos c0 _ _) (ex_send_mss_le c0 _ _) rfl

/-- `plan_lost` on the example with cwnd 0: the segment rule (1) names,
`[10, 12)`, does not lie in cwnd, and it answers none. -/
theorem witness_plan_lost_none :
    output.Conn.plan_lost bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.Lost 0#u64) = ok none := by
  let c := exConn c0 conn.Resend.Lost 0#u64
  have hfrm : seq.max64 c.incarnation.send.una c.incarnation.send_cold.rxt = ok 10#u64 := by
    simp [c, exConn, TcpEffect.max64_eq, TcpEffect.greater]
  have hedge : assemble.Runs.lost_edge runsRef runsMut c.sacked c.incarnation.congestion.mss =
      ok 12#u64 := by
    simp [c, exConn, runs_lost_edge_eq runsRef runsMut runsLawful, runsLawful, witness_lost_edge]
  have hhole : assemble.Runs.first_hole runsRef runsMut c.sacked 10#u64 12#u64 =
      ok (10#u64, 12#u64) := by
    simp [c, exConn, runs_first_hole_eq runsRef runsMut runsLawful, runsLawful, witness_first_hole]
  have hhas : ¬ (10#u64 ≥ 12#u64) := by decide
  have hoff : seq.sub0 10#u64 c.incarnation.send.una = ok 0#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq, sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp)]
  have hheld : seq.sub0 (UScalar.cast .U64 c.send_buffer.len) 0#u64 = ok 14#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq, cast_lit (x := 14#usize) (z := 14#u64) (by simp),
      sat_lit (x := 14#u64) (y := 0#u64) (z := 14#u64) (by simp)]
  have hroom : seq.sub0
      (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window) 10#u64 =
      ok 20#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq,
      sat_add_lit (x := 10#u64) (y := 20#u64) (z := 30#u64) (by simp),
      sat_lit (x := 30#u64) (y := 10#u64) (z := 20#u64) (by simp)]
  have hlen : 12#u64 - 10#u64 = ok 2#u64 := by
    simp [sub_lit (x := 12#u64) (y := 10#u64) (z := 2#u64) (by simp)]
  have hmin1 : seq.min64 2#u64 14#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hmss : output.Conn.data_mss bufRef bufMut runsRef runsMut c = ok 2#u64 := by
    simpa [c, exConn] using
      TcpEffect.data_mss_hot bufRef bufMut runsRef runsMut c (by simp [c, exConn, conn.COLD_TX_eq])
  have hmin2 : seq.min64 2#u64 2#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have htext : seq.min64 2#u64 20#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hblk : TcpEffect.planLostBlocked c 10#u64 2#u64 = true := by
    simp [TcpEffect.planLostBlocked, c, exConn,
      sat_add_lit (x := 10#u64) (y := 2#u64) (z := 12#u64) (by simp),
      sat_add_lit (x := 10#u64) (y := 0#u64) (z := 10#u64) (by simp)]
  exact (TcpEffect.plan_lost_effect bufRef bufMut runsRef runsMut c none).mpr
    (.blocked hfrm hedge hhole hhas hoff hheld hroom hlen hmin1 hmss hmin2 htext hblk)

/-- `plan_lost_none_rfc` on the example: its hypotheses hold together. -/
example :=
  plan_lost_none_rfc bufRef bufMut runsRef runsMut runsLawful _ (witness_plan_lost_none c0)
    (ex_apart c0 _ _) (ex_within c0 _ _) (ex_buffer c0 _ _) (ex_send_mss_pos c0 _ _) rfl

/-- `sack_recovery` on the example with nothing owed: pipe 4 leaves one
segment of room under ssthresh 6, and the lost segments are owed. -/
theorem witness_sack_recovery :
    ∃ c', arrive.Conn.sack_recovery bufRef bufMut runsRef runsMut
        (exConn c0 conn.Resend.No 8#u64) = ok c' ∧
      c'.resend = conn.Resend.Lost := by
  have hedge : assemble.Runs.lost_edge runsRef runsMut
      (exConn c0 conn.Resend.No 8#u64).sacked
      (exConn c0 conn.Resend.No 8#u64).incarnation.congestion.mss = ok 12#u64 := by
    rw [runs_lost_edge_eq runsRef runsMut runsLawful]
    simpa [exConn, runsLawful] using witness_lost_edge
  have hpipe : assemble.Runs.pipe runsRef runsMut
      (exConn c0 conn.Resend.No 8#u64).sacked 10#u64 24#u64 12#u64 10#u64 = ok 4#u64 := by
    rw [runs_pipe_eq runsRef runsMut runsLawful]
    simpa [exConn, runsLawful] using witness_pipe
  have hfl : congestion.flight 10#u64 24#u64 = ok 14#u64 := by
    rw [TcpEffect.Congestion.flight_eq]
    simp [TcpEffect.sub0_eq, sat_lit (x := 24#u64) (y := 10#u64) (z := 14#u64) (by simp)]
  have hsw : congestion.sack_window (exConn c0 conn.Resend.No 8#u64).incarnation.congestion
      14#u64 4#u64 = ok { (exConn c0 conn.Resend.No 8#u64).incarnation.congestion with cwnd := 8#u64 } := by
    have hsat : core.num.U64.saturating_add 6#u64 10#u64 = 16#u64 := by
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.saturating_add_val_eq]
      have h16 : (16#u64).val ≤ UScalar.max .U64 := by scalar_tac
      have h16v : (16#u64).val = 16 := rfl
      change min (UScalar.max .U64) (6 + 10) = 16
      omega
    have hwin := TcpEffect.Congestion.sack_window_of_sub0
      (c := (exConn c0 conn.Resend.No 8#u64).incarnation.congestion) (flight := 14#u64)
      (pipe := 4#u64) (diff := 10#u64)
      (by simp [TcpEffect.sub0_eq, sat_lit (x := 14#u64) (y := 4#u64) (z := 10#u64) (by simp)])
    simpa [exConn, hsat, TcpEffect.min64_eq, TcpEffect.lesser] using hwin
  have hneeded : (4#u64 + 2#u64 : Result U64) = ok 6#u64 :=
    add_lit (x := 4#u64) (y := 2#u64) (z := 6#u64) (by simp)
  have hfrom : seq.max64 10#u64 10#u64 = ok 10#u64 := by
    simp [TcpEffect.max64_eq, TcpEffect.greater]
  have hhole : assemble.Runs.first_hole runsRef runsMut
      (exConn c0 conn.Resend.No 8#u64).sacked 10#u64 12#u64 = ok (10#u64, 12#u64) := by
    rw [runs_first_hole_eq runsRef runsMut runsLawful]
    simpa [exConn, runsLawful] using witness_first_hole
  have hroom : (6#u64 - 4#u64 : Result U64) = ok 2#u64 :=
    sub_lit (x := 6#u64) (y := 4#u64) (z := 2#u64) (by simp)
  exact ⟨_, (TcpEffect.sack_recovery_effect bufRef bufMut runsRef runsMut _ _).mpr
    (.resend_lost hedge hpipe hfl hsw (by simp [exConn]) (by simp [exConn]) hneeded (by simp [exConn])
      hfrom hhole (by decide) hroom), rfl⟩

/-- `sack_recovery_rfc` on the example: its hypotheses hold together. -/
example (c' : conn.Conn (Slice U8) (Slice assemble.Run))
    (h : arrive.Conn.sack_recovery bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.No 8#u64) = ok c') :=
  sack_recovery_rfc bufRef bufMut runsRef runsMut runsLawful _ c' h (ex_apart c0 _ _)
    (ex_within c0 _ _) (ex_mss_pos c0 _ _) rfl

/-- `resent` on the example for the segment `[10, 12)` sent again while
lost segments are owed: the room of 2 is used up, and none is owed. -/
theorem witness_resent :
    ∃ c', output.Conn.resent bufRef bufMut runsRef runsMut
        (exConn c0 conn.Resend.Lost 8#u64) 10#u64 2#u64 24#u64 = ok c' ∧
      c'.resend = conn.Resend.No := by
  let c := exConn c0 conn.Resend.Lost 8#u64
  let c' := TcpEffect.resentLostRow c 12#u64 2#u64 0#u64
  have hlt : decide (0#u64 < 2#u64) = true := decide_eq_true (by simp)
  have hres : c'.resend = conn.Resend.No := by
    simp [c', TcpEffect.resentLostRow, c, exConn, hlt]
  have hrun : TcpEffect.ResentRun c 10#u64 2#u64 24#u64 c' :=
    .other (by decide)
      (by simp [add_lit (x := 10#u64) (y := 2#u64) (z := 12#u64) (by simp)])
      (by simp [c, exConn])
      (by simp [c, exConn, TcpEffect.sub0_eq, sat_lit (x := 2#u64) (y := 2#u64) (z := 0#u64) (by simp)])
  exact ⟨c', (TcpEffect.resent_effect bufRef bufMut runsRef runsMut c 10#u64 2#u64 24#u64 c').mpr
    hrun, hres⟩

/-- `assemble.first_hole` on the example table from 10 up to `max = 24`:
the hole `[10, 12)`. -/
theorem witness_first_hole_max :
    assemble.first_hole exRows 1#usize 10#u64 24#u64 = ok (10#u64, 12#u64) := by
  have hmin : seq.min64 12#u64 24#u64 = ok 12#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  exact (TcpEffect.first_hole_effect exRows 1#usize 10#u64 24#u64 (10#u64, 12#u64)).mpr <|
    .scan (by decide)
      (.done (.gap (run := { start := 12#u64, «end» := 20#u64 })
        (by decide) exRows_index (by decide) (by decide) hmin))

/-- `plan_first` on the example with a fast retransmit owed: it answers a
segment. -/
theorem witness_plan_first :
    ∃ pl, output.Conn.plan_first bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.First 8#u64) = ok (some pl) := by
  let c := exConn c0 conn.Resend.First 8#u64
  let unsent : U64 := core.num.U64.saturating_sub 14#u64 (core.num.U64.saturating_sub c0.send.next 10#u64)
  let pl : output.Plan :=
    { seq := 10#u64, text := 2#u64, flags := TcpEffect.planAgainBaseFlags 2#u64 }
  have hunsent : conn.Conn.unsent bufRef bufMut runsRef runsMut c = ok unsent := by
    simp [conn.Conn.unsent_eq, c, exConn, TcpEffect.sub0_eq, lift,
      cast_lit (x := 14#usize) (z := 14#u64) (by simp), unsent]
  have hmss : output.Conn.data_mss bufRef bufMut runsRef runsMut c = ok 2#u64 := by
    simpa [c, exConn] using
      TcpEffect.data_mss_hot bufRef bufMut runsRef runsMut c (by simp [c, exConn, conn.COLD_TX_eq])
  have hnw : decide (20#u64 = 0#u64) = false := decide_eq_false (by simp)
  have hnot_probe : TcpEffect.planFirstZeroWinProbe c unsent 2#u64 = false := by
    simp [TcpEffect.planFirstZeroWinProbe, c, exConn, hnw]
  have hrxt : seq.min64 c.incarnation.send_cold.rxt c.incarnation.send.max = ok 10#u64 := by
    simp [c, exConn, TcpEffect.min64_eq, TcpEffect.lesser]
  have hfrom : seq.max64 c.incarnation.send.una 10#u64 = ok 10#u64 := by
    simp [c, exConn, TcpEffect.max64_eq, TcpEffect.greater]
  have hhole : assemble.Runs.first_hole runsRef runsMut c.sacked 10#u64 c.incarnation.send.max =
      ok (10#u64, 12#u64) := by
    simp [c, exConn, runs_first_hole_eq runsRef runsMut runsLawful, runsLawful,
      witness_first_hole_max]
  have hspan : TcpEffect.PlanFirstSpan c 10#u64 12#u64 10#u64 2#u64 :=
    .hole (off := 0#u64) (held := 14#u64) (holeLen := 2#u64)
      (has_hole := by simp [TcpEffect.planFirstHasHole, c, exConn])
      (off_ok := by
        simp [c, exConn, TcpEffect.sub0_eq, sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp)])
      (held_ok := by
        simp [c, exConn, TcpEffect.sub0_eq, cast_lit (x := 14#usize) (z := 14#u64) (by simp),
          sat_lit (x := 14#u64) (y := 0#u64) (z := 14#u64) (by simp)])
      (hole_len_ok := by simp [sub_lit (x := 12#u64) (y := 10#u64) (z := 2#u64) (by simp)])
      (avail_ok := by simp [TcpEffect.min64_eq, TcpEffect.lesser])
  have hroom : seq.sub0
      (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window) 10#u64 =
      ok 20#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq,
      sat_add_lit (x := 10#u64) (y := 20#u64) (z := 30#u64) (by simp),
      sat_lit (x := 30#u64) (y := 10#u64) (z := 20#u64) (by simp)]
  have hmin1 : seq.min64 2#u64 2#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hmin2 : seq.min64 2#u64 20#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hagain : output.Conn.plan_again bufRef bufMut runsRef runsMut c 10#u64 2#u64 = ok pl :=
    (TcpEffect.plan_again_effect bufRef bufMut runsRef runsMut c 10#u64 2#u64 pl).mpr
      (.not_sent (fun _ h => by simp [c, exConn] at h))
  have hnz : decide (2#u64 = 0#u64) = false := decide_eq_false (by simp)
  have hng : decide (10#u64 > 10#u64) = false := decide_eq_false (by simp)
  have hkeep : TcpEffect.planFirstDropped c 10#u64 pl = false := by
    simp [TcpEffect.planFirstDropped, pl, c, exConn, hnz, hng]
  exact ⟨pl, (TcpEffect.plan_first_effect bufRef bufMut runsRef runsMut c (some pl)).mpr
    (.planned hunsent hmss hnot_probe hrxt hfrom hhole hspan hroom hmin1 hmin2 hagain hkeep)⟩

/-- `plan_first_rfc` on the example: its hypotheses hold together. -/
example (pl : output.Plan)
    (h : output.Conn.plan_first bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.First 8#u64) = ok (some pl)) :=
  plan_first_rfc bufRef bufMut runsRef runsMut runsLawful _ pl h (ex_apart c0 _ _)
    (ex_una_le_max c0 _ _)

/-- `plan_owed_rfc` on the example: with lost segments owed and a segment
from `plan_lost`, `plan_owed` answers that segment. -/
theorem witness_plan_owed_lost :
    ∃ pl, output.Conn.plan_owed bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.Lost 8#u64) = ok (output.Planned.Segment pl) := by
  obtain ⟨pl, hpl⟩ := witness_plan_lost c0
  exact ⟨pl, (plan_owed_rfc bufRef bufMut runsRef runsMut _ (by simp [exConn])).1 rfl pl hpl⟩

/-- `plan_owed_rfc` on the example: with lost segments owed and none in
cwnd, `plan_owed` answers what `plan_new` answers. -/
theorem witness_plan_owed_new :
    output.Conn.plan_owed bufRef bufMut runsRef runsMut (exConn c0 conn.Resend.Lost 0#u64) =
      output.Conn.plan_new bufRef bufMut runsRef runsMut (exConn c0 conn.Resend.Lost 0#u64) :=
  (plan_owed_rfc bufRef bufMut runsRef runsMut _ (by simp [exConn])).2.1 rfl (witness_plan_lost_none c0)

/-- `plan_owed_rfc` on the example: with a fast retransmit owed,
`plan_owed` answers the segment of `plan_first`. -/
theorem witness_plan_owed_first :
    ∃ pl, output.Conn.plan_owed bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.First 8#u64) = ok (output.Planned.Segment pl) := by
  obtain ⟨pl, hpl⟩ := witness_plan_first c0
  exact ⟨pl, (plan_owed_rfc bufRef bufMut runsRef runsMut _ (by simp [exConn])).2.2 (by simp [exConn]) pl hpl⟩

end Witnesses

end TcpLayerSackRecovery

end
