import TcpLayer.Lemmas.Row.Path.SizeRefusal.LimitSegment
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Effect.Congestion.LoweredAfterSyn
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec

/-! # The row a size refusal writes, in the terms the path readers use

`SegmentLimitWrite row after cap options`: the native write of a size
refusal `cap` (RFC 9293 section 3.7.1: IP's MMS_S) with `options` on every
segment. It is `PathMtuWrite` with the raw MSS `cap - 20` in place of the
floored `max (room - ip - 20) 512`: the path MSS is lowered to `cap - 20`,
the send MSS and the SMSS to that less the options, each lowered only, and
the congestion window follows the SMSS (`PathMtuWindow`).

`SegmentLimitRun.write`: a run of `limit_segment` with `Limit::Segment cap`
leaves the row as it was or is that write.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- The native write of a size refusal `cap` with `options` on every segment. -/
def SegmentLimitWrite {B E : Type} (row after : conn.Conn B E) (cap options : Nat) : Prop :=
  ∃ pmss smss cmss : U64, ∃ owes : Bool,
    pmss.val = min row.send_cold.path_mss.val (cap - 20) ∧
    smss.val = min row.agreed.send_mss.val (cap - 20 - options) ∧
    cmss.val = min row.congestion.mss.val (cap - 20 - options) ∧
    smss.val ≤ row.agreed.send_mss.val ∧
    cmss.val ≤ row.congestion.mss.val ∧
    (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
    (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
    (row.owes = true → owes = true) ∧
    PathMtuWindow row cmss after.congestion.cwnd ∧
    after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := after.congestion.cwnd },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } }

private theorem minRead (current candidate : U64) :
    (if candidate < current then candidate else current).val = min current.val candidate.val := by
  by_cases below : candidate < current
  · rw [ite_eq_left below, Nat.min_eq_right (Nat.le_of_lt below)]
  · rw [ite_eq_right below, Nat.min_eq_left (Nat.le_of_not_gt below)]

/-- A run of `limit_segment` with `Limit::Segment cap` leaves the row as it
was (a limit leaving fewer than 48 octets) or writes it. -/
theorem SegmentLimitRun.write {B E : Type} {row after : conn.Conn B E} {cap : U32}
    (run : SegmentLimitRun row cap after) :
    (after = row ∧ cap.val - 20 < 48) ∨
      (48 ≤ cap.val - 20 ∧ SegmentLimitWrite row after cap.val
        (match row.agreed.stamps with | .Off => 0 | .On => 12)) := by
  cases run with
  | small below => exact Or.inl ⟨rfl, below⟩
  | written atLeast rawVal mssVal window =>
    rename_i rawMss mss c
    refine Or.inr ⟨atLeast, ?_⟩
    have optVal : (segmentOptions row).val = (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
      rw [segmentOptions_val]; rfl
    rw [optVal] at mssVal
    have cMss : c.mss.val = min row.congestion.mss.val
        (cap.val - 20 - (match row.agreed.stamps with | .Off => 0 | .On => 12)) ∧
        c = { row.congestion with mss := c.mss, cwnd := c.cwnd } := by
      cases window with
      | kept notBelow =>
        refine ⟨?_, rfl⟩
        rw [← rawVal, ← mssVal]
        exact (Nat.min_eq_left (Nat.le_of_not_gt notBelow)).symm
      | beforeData below before lowered =>
        obtain ⟨cwnd, loweredRun, _, _⟩ :=
          TcpLayerCongestion.lowered_before_data_spec row.incarnation.congestion mss
        obtain rfl := Result.ok_injective (lowered.symm.trans loweredRun)
        refine ⟨?_, rfl⟩
        change mss.val = _
        rw [← rawVal, ← mssVal]
        exact (Nat.min_eq_right (Nat.le_of_lt below)).symm
      | afterSyn below after synAcked lowered =>
        have positive : row.incarnation.congestion.mss.val ≠ 0 := by
          have : mss.val < row.incarnation.congestion.mss.val := below
          omega
        obtain rfl := Result.ok_injective
          (lowered.symm.trans (TcpEffect.lowered_after_syn_eq _ mss positive))
        refine ⟨?_, rfl⟩
        change mss.val = _
        rw [← rawVal, ← mssVal]
        exact (Nat.min_eq_right (Nat.le_of_lt below)).symm
      | afterData below after dataAcked =>
        refine ⟨?_, rfl⟩
        change mss.val = _
        rw [← rawVal, ← mssVal]
        exact (Nat.min_eq_right (Nat.le_of_lt below)).symm
    have pathRead := minRead row.incarnation.send_cold.path_mss rawMss
    have sendRead := minRead row.incarnation.agreed.send_mss mss
    refine ⟨if rawMss < row.incarnation.send_cold.path_mss then rawMss
        else row.incarnation.send_cold.path_mss,
      if mss < row.incarnation.agreed.send_mss then mss else row.incarnation.agreed.send_mss,
      c.mss, if mss < row.incarnation.agreed.send_mss then true else row.owes,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pathRead, rawVal]
    · rw [sendRead, mssVal, rawVal]
    · rw [cMss.1]
    · rw [sendRead]; exact Nat.min_le_left _ _
    · rw [cMss.1]; exact Nat.min_le_left _ _
    · intro le
      have sendSame : row.agreed.send_mss.val = row.incarnation.agreed.send_mss.val := rfl
      have mssSame : row.congestion.mss.val = row.incarnation.congestion.mss.val := rfl
      rw [sendRead, cMss.1, mssVal, rawVal]
      omega
    · intro same
      apply UScalar.eq_of_val_eq
      rw [sendRead, cMss.1, mssVal, rawVal]
      change min row.agreed.send_mss.val _ = min row.congestion.mss.val _
      rw [same]
    · intro owed
      split
      · rfl
      · exact owed
    · show PathMtuWindow row c.mss c.cwnd
      cases window with
      | kept notBelow =>
        exact ⟨fun _ lowered => absurd lowered (lt_irrefl _),
          fun _ lowered => absurd lowered (lt_irrefl _),
          fun _ lowered => absurd lowered (lt_irrefl _), fun _ => rfl⟩
      | beforeData below before lowered =>
        obtain ⟨cwnd, loweredRun, one, many⟩ :=
          TcpLayerCongestion.lowered_before_data_spec row.incarnation.congestion mss
        obtain rfl := Result.ok_injective (lowered.symm.trans loweredRun)
        exact ⟨fun _ _ small => one small, fun _ _ wide => many wide,
          fun notBefore => (notBefore before).elim,
          fun notLowered => (notLowered ⟨below, Or.inl before⟩).elim⟩
      | afterSyn below after synAcked lowered =>
        have positive : row.incarnation.congestion.mss.val ≠ 0 := by
          have : mss.val < row.incarnation.congestion.mss.val := below
          omega
        obtain rfl := Result.ok_injective
          (lowered.symm.trans (TcpEffect.lowered_after_syn_eq _ mss positive))
        exact ⟨fun before => (after before).elim, fun before => (after before).elim,
          fun _ _ _ => TcpEffect.afterSynCwnd_val _ mss (Nat.le_of_lt below),
          fun notLowered => (notLowered ⟨below, Or.inr synAcked⟩).elim⟩
      | afterData below after dataAcked =>
        exact ⟨fun before => (after before).elim, fun before => (after before).elim,
          fun _ _ acked => (dataAcked acked).elim, fun _ => rfl⟩
    · unfold TcpEffect.pathWritten
      rw [cMss.2]

/-- The send MSS a written size refusal leaves. -/
theorem SegmentLimitWrite.send_mss_val {B E : Type} {row after : conn.Conn B E} {cap options : Nat}
    (write : SegmentLimitWrite row after cap options) :
    after.agreed.send_mss.val = min row.agreed.send_mss.val (cap - 20 - options) := by
  obtain ⟨_, smss, _, _, _, sendRead, _, _, _, _, _, _, _, shape⟩ := write
  rw [shape]; exact sendRead

/-- The path MSS a written size refusal leaves. -/
theorem SegmentLimitWrite.path_mss_val {B E : Type} {row after : conn.Conn B E} {cap options : Nat}
    (write : SegmentLimitWrite row after cap options) :
    after.send_cold.path_mss.val = min row.send_cold.path_mss.val (cap - 20) := by
  obtain ⟨pmss, _, _, _, pathRead, _, _, _, _, _, _, _, _, shape⟩ := write
  rw [shape]; exact pathRead

/-- The SMSS a written size refusal leaves. -/
theorem SegmentLimitWrite.congestion_mss_val {B E : Type} {row after : conn.Conn B E} {cap options : Nat}
    (write : SegmentLimitWrite row after cap options) :
    after.congestion.mss.val = min row.congestion.mss.val (cap - 20 - options) := by
  obtain ⟨_, _, cmss, _, _, _, mssRead, _, _, _, _, _, _, shape⟩ := write
  rw [shape]; exact mssRead

end TcpLayerSizeRefusal
