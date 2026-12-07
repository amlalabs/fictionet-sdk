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
    p.seq = start ∧ p.text = text := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  obtain ⟨flags, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨f1, _, h⟩ := bind_ok_inv h
    have hp := ok_inj h
    subst hp
    exact ⟨rfl, rfl⟩
  · have hp := ok_inj h
    subst hp
    exact ⟨rfl, rfl⟩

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
  unfold output.Conn.data_mss at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨Nat.le_refl _, id⟩
  · unfold output.Conn.data_mss_cold at h
    obtain ⟨blk, hblk, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · obtain rfl := ok_inj h; exact ⟨Nat.le_refl _, id⟩
    · rename_i hne0
      have hblkv : (UScalar.cast .U64 blk).val = blk.val := cast_usize_u64 blk
      have hblk_pos : 0 < blk.val := by
        by_contra h0
        apply hne0
        apply UScalar.eq_of_val_eq
        rw [hblkv]; exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
      have hcap_le :
          blk.val ≤ 4 ∧
          (c.agreed.stamps = conn.Stamps.On → 8 * blk.val < c.agreed.send_mss.val) ∧
          (c.agreed.stamps = conn.Stamps.Off → 4 + 8 * blk.val < c.agreed.send_mss.val) := by
        unfold output.Conn.sack_blocks_cap at hblk
        obtain ⟨bs, hbs, hblk⟩ := bind_ok_inv hblk
        split at hblk
        · have h0 := ok_inj hblk; subst h0; simp at hblk_pos
        · obtain ⟨st, hst, hblk⟩ := bind_ok_inv hblk
          obtain ⟨mb, hmb, hblk⟩ := bind_ok_inv hblk
          obtain ⟨raw, hraw, hblk⟩ := bind_ok_inv hblk
          simp only [↓reduceIte] at hblk
          split at hblk
          · have h0 := ok_inj hblk; subst h0; simp at hblk_pos
          · rename_i hmne
            have hmpos : 0 < c.agreed.send_mss.val := by
              by_contra hz
              apply hmne
              have h0 : c.agreed.send_mss = 0#u64 := UScalar.eq_of_val_eq (by scalar_tac)
              simp [h0]
            obtain ⟨avail, hav, hblk⟩ := bind_ok_inv hblk
            have havv : avail.val = c.agreed.send_mss.val - 1 :=
              (sub_ok c.agreed.send_mss 1#u64 avail hav).2
            obtain ⟨fit, hfit, hblk⟩ := bind_ok_inv hblk
            have hraw_le : raw.val ≤ 4 := by
              have hmbv : mb.val ≤ 4 := by
                cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hmb <;>
                  (obtain rfl := ok_inj hmb; decide)
              split at hraw
              · rename_i hlt; obtain rfl := ok_inj hraw; have : c.early.len.val < mb.val := hlt; omega
              · obtain rfl := ok_inj hraw; exact hmbv
            have hblk_le_both : blk.val ≤ fit.val ∧ blk.val ≤ raw.val := by
              simp only [lift, bind_ok] at hblk
              split at hblk
              · rename_i hlt
                obtain rfl := ok_inj hblk
                have hltv : (UScalar.cast .U64 raw).val < fit.val := hlt
                rw [cast_usize_u64] at hltv; omega
              · rename_i hge
                have hfit_le : fit.val ≤ raw.val := by
                  have : ¬ ((UScalar.cast .U64 raw).val < fit.val) := hge
                  rw [cast_usize_u64] at this; omega
                obtain rfl := ok_inj hblk
                have hcast : (UScalar.cast .Usize fit).val = fit.val := by
                  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
                  have : 4 < 2 ^ UScalarTy.Usize.numBits := by
                    simp only [UScalarTy.numBits]
                    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
                  omega
                omega
            refine ⟨by omega, ?_, ?_⟩
            · intro hon
              rw [hon] at hst; obtain rfl := ok_inj hst
              simp only [↓reduceIte] at hfit
              obtain ⟨q, hq, hqv⟩ := UScalar.div_spec avail (y := 8#u64) (by decide)
              rw [hq] at hfit; obtain rfl := ok_inj hfit
              have hqeq : q.val = avail.val / 8 := hqv
              omega
            · intro hoff
              rw [hoff] at hst; obtain rfl := ok_inj hst
              simp only [Bool.false_eq_true, ↓reduceIte] at hfit
              split at hfit
              · rename_i hge12
                have hge12v : 12 ≤ avail.val := hge12
                obtain ⟨a4, ha4, hfit⟩ := bind_ok_inv hfit
                have ha4v : a4.val = avail.val - 4 := (sub_ok avail 4#u64 a4 ha4).2
                obtain ⟨q, hq, hqv⟩ := UScalar.div_spec a4 (y := 8#u64) (by decide)
                rw [hq] at hfit; obtain rfl := ok_inj hfit
                have hqeq : q.val = a4.val / 8 := hqv
                omega
              · obtain rfl := ok_inj hfit
                have : (0#u64).val = 0 := rfl
                omega
      obtain ⟨b, hb, h⟩ := bind_ok_inv h
      obtain ⟨extra, hextra, h⟩ := bind_ok_inv h
      have hdmv := sub0_val h
      cases hst : c.agreed.stamps with
      | On =>
        rw [hst] at hb; obtain rfl := ok_inj hb
        simp only [↓reduceIte] at hextra
        have hm := UScalar.mul_equiv 8#u64 (UScalar.cast .U64 blk)
        have hmeq : 8#u64 * (UScalar.cast .U64 blk) = UScalar.mul 8#u64 (UScalar.cast .U64 blk) := rfl
        rw [← hmeq, hextra] at hm; simp only [Result.match.ok] at hm
        have hexv : extra.val = 8 * blk.val := by rw [hm.2.1, hblkv]; rfl
        have hlt := hcap_le.2.1 hst
        simp only [conn.Conn.agreed] at hdmv hlt ⊢
        omega
      | Off =>
        rw [hst] at hb; obtain rfl := ok_inj hb
        simp only [Bool.false_eq_true, ↓reduceIte] at hextra
        obtain ⟨m1, hm1, hextra⟩ := bind_ok_inv hextra
        have hm := UScalar.mul_equiv 8#u64 (UScalar.cast .U64 blk)
        have hmeq : 8#u64 * (UScalar.cast .U64 blk) = UScalar.mul 8#u64 (UScalar.cast .U64 blk) := rfl
        rw [← hmeq, hm1] at hm; simp only [Result.match.ok] at hm
        have hm1v : m1.val = 8 * blk.val := by rw [hm.2.1, hblkv]; rfl
        have hexv : extra.val = 4 + m1.val := add_ok 4#u64 m1 extra hextra
        have hlt := hcap_le.2.2 hst
        simp only [conn.Conn.agreed] at hdmv hlt ⊢
        omega

theorem plan_lost_within (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost rB mB rE mE c = ok (some pl))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.send.max.val) :
    c.send.una.val ≤ pl.seq.val ∧ pl.seq.val + pl.text.val < c.send.max.val ∧
    pl.text.val ≤ c.agreed.send_mss.val := by
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap hin
  simp only [uncurry_apply_pair] at h
  split at h
  · cases ok_inj h
  · rename_i hlt
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hlt
      omega
    obtain ⟨hR, hmin, hun⟩ := hN.1 hltv
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨held, hheld, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨room, _, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hi2v := sub_ok he hs i2 hi2
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    have hi3v := TcpEffect.min64_val hi3
    obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
    obtain ⟨hdm_le, _⟩ := data_mss_bounds rB mB rE mE c dm hdm
    obtain ⟨text0, htext0, h⟩ := bind_ok_inv h
    have htext0v := TcpEffect.min64_val htext0
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htextv := TcpEffect.min64_val htext
    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain ⟨p, hp, h⟩ := bind_ok_inv h
      have hpl : p = pl := Option.some.inj (ok_inj h)
      subst hpl
      obtain ⟨hseq, htxt⟩ := plan_again_ok rB mB rE mE c hs text p hp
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
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap
    (fun r hr => (hin r hr).2)
  simp only [uncurry_apply_pair] at h
  split at h
  · cases ok_inj h
  · rename_i hlt
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hlt
      omega
    obtain ⟨hR, hmin, hun⟩ := hN.1 hltv
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv : i.val = c.send_buffer.len.val := by
      rw [← ok_inj hi]; exact cast_usize_u64 _
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    have hi1v := sub0_val hi1
    obtain ⟨held, hheld, h⟩ := bind_ok_inv h
    have hheldv := sub0_val hheld
    obtain ⟨w_edge, hw_edge, h⟩ := bind_ok_inv h
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hi2v := sub_ok he hs i2 hi2
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    have hi3v := TcpEffect.min64_val hi3
    obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
    obtain ⟨hdm_le, hdm_pos⟩ := data_mss_bounds rB mB rE mE c dm hdm
    have hdm0 := hdm_pos hmss0
    obtain ⟨text0, htext0, h⟩ := bind_ok_inv h
    have htext0v := TcpEffect.min64_val htext0
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htextv := TcpEffect.min64_val htext
    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
    have hi4v : i4.val = min (UScalar.max .U64) (hs.val + text.val) := by
      rw [← ok_inj hi4, core.num.U64.saturating_add_val_eq]
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    have hi5v : i5.val = min (UScalar.max .U64) (c.send.una.val + c.congestion.cwnd.val) := by
      rw [← ok_inj hi5, core.num.U64.saturating_add_val_eq]
    split at h
    · cases ok_inj h
    · rename_i hcw
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcw
      have htxt_ne : text.val ≠ 0 := fun hz => hcw.1 (UScalar.eq_of_val_eq hz)
      have hcwv : ¬ (i5.val < i4.val) := hcw.2
      obtain ⟨p, hp, h⟩ := bind_ok_inv h
      have hpl : p = pl := Option.some.inj (ok_inj h)
      subst hpl
      obtain ⟨hseq, htxt⟩ := plan_again_ok rB mB rE mE c hs text p hp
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
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap hin
  simp only [uncurry_apply_pair] at h
  split at h
  · cases ok_inj h
  · rename_i hlt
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
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap
    (fun r hr => (hin r hr).2)
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i hge
    have hgev : ¬ (hs.val < he.val) := by
      have : he.val ≤ hs.val := hge
      omega
    exact Or.inl (hN.2 hgev)
  · rename_i hlt
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hlt
      omega
    obtain ⟨hR, hmin, hun⟩ := hN.1 hltv
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv : i.val = c.send_buffer.len.val := by
      rw [← ok_inj hi]; exact cast_usize_u64 _
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    have hi1v := sub0_val hi1
    obtain ⟨held, hheld, h⟩ := bind_ok_inv h
    have hheldv := sub0_val hheld
    obtain ⟨w_edge, hw_edge, h⟩ := bind_ok_inv h
    have hwev : w_edge.val = min (UScalar.max .U64) (c.send.una.val + c.send.window.val) := by
      rw [← ok_inj hw_edge, core.num.U64.saturating_add_val_eq]
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    have hroomv := sub0_val hroom
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hi2v := sub_ok he hs i2 hi2
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    have hi3v := TcpEffect.min64_val hi3
    obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
    obtain ⟨hdm_le, hdm_pos⟩ := data_mss_bounds rB mB rE mE c dm hdm
    have hdm0 := hdm_pos hmss0
    obtain ⟨text0, htext0, h⟩ := bind_ok_inv h
    have htext0v := TcpEffect.min64_val htext0
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htextv := TcpEffect.min64_val htext
    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
    have hi4v : i4.val = min (UScalar.max .U64) (hs.val + text.val) := by
      rw [← ok_inj hi4, core.num.U64.saturating_add_val_eq]
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    have hi5v : i5.val = min (UScalar.max .U64) (c.send.una.val + c.congestion.cwnd.val) := by
      rw [← ok_inj hi5, core.num.U64.saturating_add_val_eq]
    split at h
    · rename_i hcw
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rule1Kept_iff.mp hR
      have hhi := highest_le (fun r hr => (hin r hr).2)
      have htxt0_pos : 0 < text0.val := by
        simp only [conn.Conn.send] at *
        omega
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcw
      rcases hcw with hz | hgt
      · have htz : text.val = 0 := congrArg UScalar.val hz
        have hrmz : room.val = 0 := by omega
        have hheb : he.val ≤ UScalar.max .U64 := by scalar_tac
        refine Or.inr ⟨hs.val, 0, hR, hmin, by omega, fun s hs1 hs2 => by omega, Or.inr (by omega)⟩
      · have hcwv : i5.val < i4.val := hgt
        refine Or.inr ⟨hs.val, text.val, hR, hmin, by omega, ?_, Or.inl (by omega)⟩
        intro s hs1 hs2
        exact hun s hs1 (by omega)
    · obtain ⟨p, hp, h⟩ := bind_ok_inv h
      cases ok_inj h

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
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  obtain ⟨pv, hpipe, h⟩ := bind_ok_inv h
  obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  have hedge' := hedge
  rw [runs_lost_edge_eq rE mE lw] at hedge'
  rw [runs_pipe_eq rE mE lw] at hpipe
  have hE := lost_edge_kept _ _ _ _ _ hedge' hap
  have hP := pipe_kept _ _ c.congestion.mss c.sacked.dropped _ _ _ _ _ hpipe hap hin hE
  have hpe : pv.val = p := hP.unique hp
  have hfl : flight.val = c.send.max.val - c.send.una.val := by
    rw [TcpEffect.Congestion.flight_eq] at hflight
    exact sub0_val hflight
  obtain ⟨j, j2, hj, hj2, hcgv⟩ := (TcpEffect.Congestion.sack_window_effect _ _ _ _).mp hcg
  have hjv := sub0_val hj
  have hj2v := TcpEffect.min64_val hj2
  subst hcgv
  have hsatv := core.num.U64.saturating_add_val_eq c.congestion.ssthresh j
  have hcwnd_le : c.congestion.cwnd.val ≤ UScalar.max .U64 := by scalar_tac
  have hcw : j2.val = min c.congestion.cwnd.val
      (c.congestion.ssthresh.val + (c.send.max.val - c.send.una.val - p)) := by
    simp only [conn.Conn.congestion] at hsatv hj2v hcwnd_le ⊢
    omega
  rcases resend_cases c.resend with hr | hr | hr
  rotate_left
  · -- A fast retransmit is owed.
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    have hc := ok_inj h
    subst hc
    refine ⟨rfl, hcw, fun _ => ?_, fun hne => absurd hr hne⟩
    simp [hr]
  all_goals
    have hne : c.resend ≠ conn.Resend.First := by rw [hr]; simp
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true] at h
    split at h
    · rename_i hbud
      have hbudv : c.send_cold.ep_seg_budget.val ≤ c.send_cold.ep_seg_sent.val := hbud
      have hc := ok_inj h
      subst hc
      refine ⟨rfl, hcw, fun hh => absurd hh hne, fun _ => ⟨fun hcond => ?_, fun _ => rfl⟩⟩
      omega
    · rename_i hbud
      have hbudv : c.send_cold.ep_seg_sent.val < c.send_cold.ep_seg_budget.val := by
        have : ¬ (c.send_cold.ep_seg_budget.val ≤ c.send_cold.ep_seg_sent.val) := hbud
        omega
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      have hiv := add_ok pv c.congestion.mss i hi
      split at h
      · rename_i hlt
        have hltv : c.congestion.ssthresh.val < i.val := hlt
        have hc := ok_inj h
        subst hc
        refine ⟨rfl, hcw, fun hh => absurd hh hne, fun _ => ⟨fun hroom => ?_, fun _ => rfl⟩⟩
        have hro := hroom.2.1
        unfold RoomOk at hro
        omega
      · rename_i hge
        have hgev : ¬ (c.congestion.ssthresh.val < i.val) := hge
        obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
        obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
        have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap
          (fun r hr => (hin r hr).2)
        simp only [uncurry_apply_pair] at h
        split at h
        · rename_i hhe
          have hhev : ¬ (hs.val < he.val) := by
            have : he.val ≤ hs.val := hhe
            omega
          have hc := ok_inj h
          subst hc
          refine ⟨rfl, hcw, fun hh => absurd hh hne, fun _ => ⟨fun hroom => ?_, fun _ => rfl⟩⟩
          obtain ⟨s, hs1⟩ := hroom.2.2
          exact absurd hs1 (hN.2 hhev s)
        · rename_i hhe
          have hhev : hs.val < he.val := by
            have : ¬ (he.val ≤ hs.val) := hhe
            omega
          obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
          have hi4v := sub_ok c.congestion.ssthresh pv i4 hi4
          have hc := ok_inj h
          subst hc
          have hroom : c.send_cold.ep_seg_sent.val < c.send_cold.ep_seg_budget.val ∧
              RoomOk c.congestion.ssthresh.val p c.congestion.mss.val ∧
              ∃ s, Rule1Kept board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.sacked.dropped.val c.congestion.mss.val
                c.send.una.val c.send.max.val c.send_cold.rxt.val s := by
            refine ⟨hbudv, ?_, hs.val, (hN.1 hhev).1⟩
            unfold RoomOk
            omega
          refine ⟨rfl, hcw, fun hh => absurd hh hne,
            fun _ => ⟨fun _ => ⟨rfl, ?_⟩, fun hn => absurd hroom hn⟩⟩
          show i4.val = c.congestion.ssthresh.val - p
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

/-- What `resent` leaves when no fast retransmit was owed. -/
private theorem resent_else (c c' : conn.Conn B E) (i S text : U64) (R : conn.Resend)
    (hR : R = c.resend) (hne : c.resend ≠ conn.Resend.First)
    (h : (if (decide (core.num.U64.saturating_sub c.send_cold.room text < c.congestion.mss) ||
        decide (core.num.U64.saturating_add c.send_cold.ep_seg_sent 1#u64 ≥
          c.send_cold.ep_seg_budget)) = true then
        ok
          { c with incarnation := { c.incarnation with
            resend := conn.Resend.No,
            send_cold :=
              { c.send_cold with
                rxt := i, room := core.num.U64.saturating_sub c.send_cold.room text,
                sack_resent := S } } }
      else
        ok
          { c with incarnation := { c.incarnation with
            resend := R,
            send_cold :=
              { c.send_cold with
                rxt := i, room := core.num.U64.saturating_sub c.send_cold.room text,
                sack_resent := S } } }) =
      ok c') :
    c' = { c with incarnation := { c.incarnation with
        resend := c'.resend,
        send_cold :=
          { c.send_cold with
            rxt := c'.send_cold.rxt, room := c'.send_cold.room,
            sack_resent := c'.send_cold.sack_resent } } } ∧
    c'.send_cold.sack_resent = S ∧ c'.send_cold.rxt = i ∧
    c'.send_cold.room.val = c.send_cold.room.val - text.val ∧
    (c'.resend = conn.Resend.Lost ↔
      c.resend = conn.Resend.Lost ∧
        c.congestion.mss.val ≤ c.send_cold.room.val - text.val ∧
        min (UScalar.max .U64) (c.send_cold.ep_seg_sent.val + 1) <
          c.send_cold.ep_seg_budget.val) ∧
    (c'.resend ≠ conn.Resend.Lost → c'.resend = conn.Resend.No) := by
  subst hR
  have hsat := sat_val c.send_cold.room text
  have hadd : (core.num.U64.saturating_add c.send_cold.ep_seg_sent 1#u64).val =
      min (UScalar.max .U64) (c.send_cold.ep_seg_sent.val + 1) := by
    rw [core.num.U64.saturating_add_val_eq]; rfl
  split at h
  · rename_i hstop
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
    have hc := ok_inj h
    subst hc
    refine ⟨rfl, rfl, rfl, hsat, ⟨fun hh => ?_, fun hh => ?_⟩, fun _ => rfl⟩
    · cases hh
    · exfalso
      rcases hstop with hlt | hge
      · have hltv : (core.num.U64.saturating_sub c.send_cold.room text).val <
            c.congestion.mss.val := hlt
        have := hh.2.1
        omega
      · have hgev : c.send_cold.ep_seg_budget.val ≤
            (core.num.U64.saturating_add c.send_cold.ep_seg_sent 1#u64).val := hge
        have := hh.2.2
        omega
  · rename_i hgo
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hgo
    have hgev : ¬ ((core.num.U64.saturating_sub c.send_cold.room text).val <
        c.congestion.mss.val) := hgo.1
    have hltv : ¬ (c.send_cold.ep_seg_budget.val ≤
        (core.num.U64.saturating_add c.send_cold.ep_seg_sent 1#u64).val) := hgo.2
    have hc := ok_inj h
    subst hc
    refine ⟨rfl, rfl, rfl, hsat, ⟨fun hh => ⟨hh, by omega, by omega⟩, fun hh => hh.1⟩, fun hnl => ?_⟩
    rcases resend_cases c.resend with h1 | h1 | h1
    · exact h1
    · exact absurd h1 hne
    · exact absurd h1 hnl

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
  unfold output.Conn.resent at h
  split at h
  · rename_i hge
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hge
    have hc := ok_inj h
    subst hc
    refine ⟨fun _ => rfl, fun hlt hpos => ?_⟩
    rcases hge with h1 | h2
    · have : prev_max.val ≤ start.val := h1; omega
    · have : text.val = 0 := congrArg UScalar.val h2; omega
  · rename_i hlt
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlt
    have hltv : ¬ (prev_max.val ≤ start.val) := hlt.1
    have hnz : text ≠ 0#u64 := hlt.2
    refine ⟨fun hh => ?_, fun _ _ => ?_⟩
    · rcases hh with h1 | h2
      · exact absurd h1 hltv
      · exact absurd (UScalar.eq_of_val_eq h2) hnz
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv : i.val = start.val + text.val := add_ok start text i hi
    simp only [conn.Conn.congestion, conn.Conn.resend, conn.Conn.send_cold] at *
    rcases repair_cases c.incarnation.congestion.repair with hrep | hrep <;>
      rcases resend_cases c.incarnation.resend with hres | hres | hres <;>
      simp only [hrep, hres, TcpEffect.sub0_eq, lift, bind_ok, uncurry_apply_pair,
        ↓reduceIte, Bool.false_eq_true] at h <;>
      rw [← hrep] at h
    · -- without SACK, nothing owed
      obtain ⟨E1, E2, E3, E4, E5, E6⟩ :=
        resent_else c c' i _ text _ hres.symm (by change c.incarnation.resend ≠ _; rw [hres]; simp) h
      simp only [conn.Conn.congestion, conn.Conn.resend, conn.Conn.send_cold] at E1 E2 E3 E4 E5 E6
      exact ⟨(by rw [E3]; exact hiv), E1, fun hh => (by rw [hrep] at hh; cases hh), fun _ => E2,
        fun hh => (by rw [hres] at hh; cases hh), fun _ => ⟨E4, E5, E6⟩⟩
    · -- without SACK, a fast retransmit owed
      have hc := ok_inj h
      subst hc
      exact ⟨hiv, rfl, fun hh => (by rw [hrep] at hh; cases hh), fun _ => rfl,
        fun _ => ⟨rfl, rfl⟩, fun hne => absurd hres hne⟩
    · -- without SACK, lost segments owed
      obtain ⟨E1, E2, E3, E4, E5, E6⟩ :=
        resent_else c c' i _ text _ hres.symm (by change c.incarnation.resend ≠ _; rw [hres]; simp) h
      simp only [conn.Conn.congestion, conn.Conn.resend, conn.Conn.send_cold] at E1 E2 E3 E4 E5 E6
      exact ⟨(by rw [E3]; exact hiv), E1, fun hh => (by rw [hrep] at hh; cases hh), fun _ => E2,
        fun hh => (by rw [hres] at hh; cases hh), fun _ => ⟨E4, E5, E6⟩⟩
    · -- with SACK, nothing owed
      obtain ⟨E1, E2, E3, E4, E5, E6⟩ :=
        resent_else c c' i _ text _ hres.symm (by change c.incarnation.resend ≠ _; rw [hres]; simp) h
      simp only [conn.Conn.congestion, conn.Conn.resend, conn.Conn.send_cold] at E1 E2 E3 E4 E5 E6
      exact ⟨(by rw [E3]; exact hiv), E1,
        fun _ => by rw [E2, core.num.U64.saturating_add_val_eq],
        fun hh => (by rw [hrep] at hh; cases hh),
        fun hh => (by rw [hres] at hh; cases hh), fun _ => ⟨E4, E5, E6⟩⟩
    · -- with SACK, a fast retransmit owed
      have hc := ok_inj h
      subst hc
      exact ⟨hiv, rfl, fun _ => core.num.U64.saturating_add_val_eq _ _,
        fun hh => (by rw [hrep] at hh; cases hh),
        fun _ => ⟨rfl, rfl⟩, fun hne => absurd hres hne⟩
    · -- with SACK, lost segments owed
      obtain ⟨E1, E2, E3, E4, E5, E6⟩ :=
        resent_else c c' i _ text _ hres.symm (by change c.incarnation.resend ≠ _; rw [hres]; simp) h
      simp only [conn.Conn.congestion, conn.Conn.resend, conn.Conn.send_cold] at E1 E2 E3 E4 E5 E6
      exact ⟨(by rw [E3]; exact hiv), E1,
        fun _ => by rw [E2, core.num.U64.saturating_add_val_eq],
        fun hh => (by rw [hrep] at hh; cases hh),
        fun hh => (by rw [hres] at hh; cases hh), fun _ => ⟨E4, E5, E6⟩⟩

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
  unfold output.Conn.plan_first at h
  obtain ⟨⟨r0, b0⟩, hr0, h⟩ := bind_ok_inv h
  obtain ⟨u0, -, h⟩ := bind_ok_inv h
  obtain ⟨d0, hd0, h⟩ := bind_ok_inv h
  split at h
  · -- The zero-window probe (output.rs `plan_first`): one octet at SND.UNA.
    rename_i hc
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    obtain ⟨hd_le, _⟩ := data_mss_bounds rB mB rE mE _ d0 hd0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hw, hn⟩, hum'⟩, hb0⟩, _⟩, hdpos⟩ := hc
    have hrec : c.incarnation.congestion.recovery = .None := by
      cases hrc : c.incarnation.congestion.recovery
      · rfl
      all_goals (rw [hrc] at hr0; simp at hr0; obtain ⟨_, hb⟩ := hr0; subst hb; cases hb0)
    have hd1 : 0 < d0.val := hdpos
    have hum'' : c.incarnation.send.una.val < c.incarnation.send.max.val := hum'
    refine ⟨?_, ?_, fun _ => rfl, Or.inl ⟨hw, hn, hum'', hrec, rfl, rfl⟩⟩
    · show (1#u64).val ≤ _
      have : d0.val ≤ c.agreed.send_mss.val := hd_le
      simp only [conn.Conn.agreed] at this
      simp; omega
    · show c.incarnation.send.una.val + (1#u64).val ≤ _
      simp; omega
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv := TcpEffect.min64_val hi
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  have hfrmv := TcpEffect.max64_val hfrm
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨room, _, h⟩ := bind_ok_inv h
  obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
  obtain ⟨hdm_le, _⟩ := data_mss_bounds rB mB rE mE c dm hdm
  obtain ⟨i0, hi0, h⟩ := bind_ok_inv h
  have hi0v := TcpEffect.min64_val hi0
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v : i1.val ≤ min avail.val dm.val := by
    have := TcpEffect.min64_val hi1; omega
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · have hpl_eq : p = pl := Option.some.inj (ok_inj h)
    subst hpl_eq
    obtain ⟨hseq, htext⟩ := plan_again_ok rB mB rE mE c start i1 p hp
    rw [runs_first_hole_eq rE mE lw] at hhole
    have hF := first_hole_rfc _ _ frm c.send.max hs he hhole hap
    rw [hseq, htext]
    split at hsa
    · -- The scoreboard has runs and a hole at or past `from`.
      rename_i hc
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
      obtain ⟨hc1, hc2⟩ := hc
      have hlen : 0 < c.sacked.len.val := hc1
      have hlt : hs.val < he.val := hc2
      obtain ⟨j1, hj1, hsa⟩ := bind_ok_inv hsa
      obtain ⟨j2, hj2, hsa⟩ := bind_ok_inv hsa
      obtain ⟨held, hheld, hsa⟩ := bind_ok_inv hsa
      obtain ⟨j3, hj3, hsa⟩ := bind_ok_inv hsa
      have hj3v := sub_ok he hs j3 hj3
      obtain ⟨j4, hj4, hsa⟩ := bind_ok_inv hsa
      have hj4v := TcpEffect.min64_val hj4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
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
    · -- No runs, or no hole: from `SND.UNA`.
      rename_i hc
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
      have hc' : ¬ (0 < c.sacked.len.val ∧ hs.val < he.val) := hc
      obtain ⟨k1, hk1, hsa⟩ := bind_ok_inv hsa
      have hk1v := sub0_val hk1
      obtain ⟨k2, hk2, hsa⟩ := bind_ok_inv hsa
      obtain ⟨k3, hk3, hsa⟩ := bind_ok_inv hsa
      have hk3v := TcpEffect.min64_val hk3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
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
  have hroom : output.Conn.ts_byte_room rB mB rE mE c = ok seq.FAR := by
    unfold output.Conn.ts_byte_room
    simp [hts]
  have hnot_gt : ∀ p : output.Plan, ((p.text > 0#u64) && (p.text > seq.FAR)) = false := by
    intro p
    have hle : ¬ (p.text > seq.FAR) := by
      show ¬ (seq.FAR.val < p.text.val)
      have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      have hb := p.text.hBounds
      simp only [UScalarTy.numBits, UScalar.cMax] at hb
      omega
    simp [hle]
  refine ⟨fun hr pl hl => ?_, fun hr hl => ?_, fun hr pl hf => ?_⟩
  · have hc : ({ c with incarnation := { c.incarnation with resend := conn.Resend.Lost } } : conn.Conn B E) = c := by rw [← hr]
    unfold output.Conn.plan_owed output.Conn.plan_resend
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte, hc, hl, output.Conn.stamp_held, hroom, hnot_gt, Bool.false_eq_true]
  · have hc : ({ c with incarnation := { c.incarnation with resend := conn.Resend.Lost } } : conn.Conn B E) = c := by rw [← hr]
    unfold output.Conn.plan_owed output.Conn.plan_resend
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte, hc, hl]
  · rcases resend_cases c.resend with h1 | h1 | h1
    · have hc : ({ c with incarnation := { c.incarnation with resend := conn.Resend.No } } : conn.Conn B E) = c := by rw [← h1]
      unfold output.Conn.plan_owed output.Conn.plan_resend
      simp only [h1, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, hc, hf, output.Conn.stamp_held, hroom, hnot_gt]
    · have hc : ({ c with incarnation := { c.incarnation with resend := conn.Resend.First } } : conn.Conn B E) = c := by rw [← h1]
      unfold output.Conn.plan_owed output.Conn.plan_resend
      simp only [h1, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, hc, hf, output.Conn.stamp_held, hroom, hnot_gt]
    · exact absurd h1 hr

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
  simp [output.Conn.plan_lost, output.Conn.plan_again, output.Conn.data_mss, conn.COLD_TX_eq,
    runs_lost_edge_eq runsRef runsMut runsLawful, runs_first_hole_eq runsRef runsMut runsLawful,
    runsLawful, exConn, witness_lost_edge, witness_first_hole, TcpEffect.max64_eq, TcpEffect.greater,
    TcpEffect.min64_eq, TcpEffect.lesser, TcpEffect.sub0_eq, lift,
    cast_lit (x := 14#usize) (z := 14#u64) (by simp),
    sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp),
    sat_lit (x := 14#u64) (y := 0#u64) (z := 14#u64) (by simp),
    sat_add_lit (x := 10#u64) (y := 20#u64) (z := 30#u64) (by simp),
    sat_lit (x := 30#u64) (y := 10#u64) (z := 20#u64) (by simp),
    sub_lit (x := 12#u64) (y := 10#u64) (z := 2#u64) (by simp),
    sat_add_lit (x := 10#u64) (y := 2#u64) (z := 12#u64) (by simp),
    sat_add_lit (x := 10#u64) (y := 8#u64) (z := 18#u64) (by simp)]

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
  simp [output.Conn.plan_lost, output.Conn.plan_again, output.Conn.data_mss, conn.COLD_TX_eq,
    runs_lost_edge_eq runsRef runsMut runsLawful, runs_first_hole_eq runsRef runsMut runsLawful,
    runsLawful, exConn, witness_lost_edge, witness_first_hole, TcpEffect.max64_eq, TcpEffect.greater,
    TcpEffect.min64_eq, TcpEffect.lesser, TcpEffect.sub0_eq, lift,
    cast_lit (x := 14#usize) (z := 14#u64) (by simp),
    sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp),
    sat_lit (x := 14#u64) (y := 0#u64) (z := 14#u64) (by simp),
    sat_add_lit (x := 10#u64) (y := 20#u64) (z := 30#u64) (by simp),
    sat_lit (x := 30#u64) (y := 10#u64) (z := 20#u64) (by simp),
    sub_lit (x := 12#u64) (y := 10#u64) (z := 2#u64) (by simp),
    sat_add_lit (x := 10#u64) (y := 2#u64) (z := 12#u64) (by simp),
    sat_add_lit (x := 10#u64) (y := 0#u64) (z := 10#u64) (by simp)]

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
  simp [arrive.Conn.sack_recovery, runs_lost_edge_eq runsRef runsMut runsLawful,
    runs_pipe_eq runsRef runsMut runsLawful, runs_first_hole_eq runsRef runsMut runsLawful,
    runsLawful, exConn, witness_lost_edge, witness_pipe,
    witness_first_hole, TcpEffect.Congestion.flight_eq,
    TcpEffect.Congestion.sack_window_of_sub0 (flight := 14#u64) (pipe := 4#u64) (diff := 10#u64)
      (by simp [TcpEffect.sub0_eq, sat_lit (x := 14#u64) (y := 4#u64) (z := 10#u64) (by simp)]),
    TcpEffect.sub0_eq, TcpEffect.min64_eq, TcpEffect.lesser,
    TcpEffect.max64_eq, TcpEffect.greater, lift,
    sat_lit (x := 24#u64) (y := 10#u64) (z := 14#u64) (by simp),
    sat_lit (x := 14#u64) (y := 4#u64) (z := 10#u64) (by simp),
    show core.num.U64.saturating_add 6#u64 10#u64 = 16#u64 by
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.saturating_add_val_eq]
      have h16 : (16#u64).val ≤ UScalar.max .U64 := by scalar_tac
      have h16v : (16#u64).val = 16 := rfl
      change min (UScalar.max .U64) (6 + 10) = 16
      omega,
    add_lit (x := 4#u64) (y := 2#u64) (z := 6#u64) (by simp),
    sub_lit (x := 6#u64) (y := 4#u64) (z := 2#u64) (by simp)]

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
  simp [output.Conn.resent, exConn, TcpEffect.sub0_eq, lift,
    add_lit (x := 10#u64) (y := 2#u64) (z := 12#u64) (by simp),
    sat_add_lit (x := 0#u64) (y := 2#u64) (z := 2#u64) (by simp),
    sat_add_lit (x := 0#u64) (y := 1#u64) (z := 1#u64) (by simp),
    sat_lit (x := 2#u64) (y := 2#u64) (z := 0#u64) (by simp)]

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
  cases hrc : c0.congestion.recovery <;>
  simp [hrc, output.Conn.plan_first, output.Conn.plan_again, output.Conn.data_mss, conn.COLD_TX_eq, conn.Conn.unsent_eq,
    runs_first_hole_eq runsRef runsMut runsLawful, runsLawful, exConn, witness_first_hole_max,
    TcpEffect.max64_eq, TcpEffect.greater, TcpEffect.min64_eq, TcpEffect.lesser, TcpEffect.sub0_eq, lift,
    cast_lit (x := 14#usize) (z := 14#u64) (by simp),
    sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp),
    sat_lit (x := 14#u64) (y := 0#u64) (z := 14#u64) (by simp),
    sat_add_lit (x := 10#u64) (y := 20#u64) (z := 30#u64) (by simp),
    sat_lit (x := 30#u64) (y := 10#u64) (z := 20#u64) (by simp),
    sub_lit (x := 12#u64) (y := 10#u64) (z := 2#u64) (by simp)]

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
