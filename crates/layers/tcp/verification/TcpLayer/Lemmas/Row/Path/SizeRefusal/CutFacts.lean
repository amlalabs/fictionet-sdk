import TcpLayer.Lemmas.Row.Path.SizeRefusal.Write

/-! # The row facts of a size-refusal write that the row records read

`SegmentLimitWrite.cut_facts`: a written size refusal leaves the row in the
shape the path-cut readers take (path MSS, send MSS, SMSS and window
changed, `owes` possibly set, the flight table as it was), with the
window facts they need: the window follows the new SMSS before data
(`PathMtuWindow`), neither the SMSS nor the window grows, a cut SMSS is
positive, a window of at least one SMSS stays at least one new SMSS, and at
SND.UNA = ISS + 1 a window of one SMSS stays one new SMSS (RFC 5681 section
3.1). These are the premises of `rowRecords_of_path_cut` for a log that
gains `.wire (.pathMtuReduced t cap)`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem cut_facts_options_le {B E : Type} (row : conn.Conn B E) :
    (match row.agreed.stamps with | .Off => 0 | .On => 12) ≤ 12 := by
  cases row.agreed.stamps <;> decide

/-- The facts of a written size refusal that the row records read. -/
theorem SegmentLimitWrite.cut_facts {B E : Type} {row after : conn.Conn B E} {cap : Nat}
    (write : SegmentLimitWrite row after cap (match row.agreed.stamps with | .Off => 0 | .On => 12))
    (atLeast : 28 ≤ cap - 20)
    (maxLimit : row.send.max.val < seq.LIMIT.val) (unaMax : row.send.una.val ≤ row.send.max.val) :
    ∃ (pathMss sendMss congestionMss congestionWindow : U64) (owes : Bool),
      (row.agreed.send_mss = row.congestion.mss → sendMss = congestionMss) ∧
      (row.state = .SynReceived ∨ row.send.una = row.send.iss →
        PathMtuWindow row congestionMss congestionWindow) ∧
      congestionMss.val ≤ row.congestion.mss.val ∧
      congestionWindow.val ≤ row.congestion.cwnd.val ∧
      (congestionMss.val < row.congestion.mss.val → 0 < congestionMss.val) ∧
      (row.congestion.mss.val ≤ row.congestion.cwnd.val →
        congestionMss.val ≤ congestionWindow.val) ∧
      (row.send.una.val = row.send.iss.val + 1 →
        row.congestion.cwnd.val ≤ row.congestion.mss.val →
        congestionWindow.val ≤ congestionMss.val) ∧
      after = { row with
        owes := owes,
        incarnation.agreed := { row.agreed with send_mss := sendMss },
        incarnation.send_cold := { row.send_cold with path_mss := pathMss },
        incarnation.congestion := { row.congestion with
          cwnd := congestionWindow, mss := congestionMss },
        flight := row.flight } := by
  obtain ⟨pathMss, sendMss, congestionMss, owes, _, _, cmssRead, _, cmssLe, _, mssEq, _, window,
    shape⟩ := id write
  have options := cut_facts_options_le row
  refine ⟨pathMss, sendMss, congestionMss, after.congestion.cwnd, owes, mssEq,
    fun _ => window, cmssLe, window.cwnd_le, ?_, fun floor => window.mss_le_cwnd cmssLe floor, ?_, ?_⟩
  · intro lowered
    rw [cmssRead] at lowered ⊢
    omega
  · intro una small
    have synAcked : PathSynAcked row := by
      apply UScalar.eq_of_val_eq
      rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
        show (1#u64 : U64).val = 1 from rfl, ← una]
      have limit : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      rw [seq.FAR_val]
      exact (Nat.min_eq_left (by omega)).symm
    exact window.small_of_opening cmssLe (Or.inr synAcked) small
  · rw [shape]

end TcpLayerSizeRefusal
