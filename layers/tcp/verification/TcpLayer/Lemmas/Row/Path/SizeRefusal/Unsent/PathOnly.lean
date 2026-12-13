import TcpLayer.Lemmas.Row.Path.SizeRefusal.Write

/-! # A size refusal that keeps the send MSS writes only the path MSS

When the row's SMSS is at most its send MSS (native `Tcp::assert_flights`
holds this on every live row in the TCP suite), a size refusal that leaves
the send MSS as it was leaves the congestion state as it was too: the new
SMSS `min SMSS (cap - 20 - options)` is the old one, since the send MSS
already fits `cap - 20 - options`, and the window follows an unchanged SMSS
(`PathMtuWindow.kept`). So the written row is the old row with its path MSS
and `owes` flag written.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- A written size refusal that keeps the send MSS, on a row whose SMSS is at
most its send MSS, writes only the path MSS and `owes`. -/
theorem SegmentLimitWrite.path_only {B E : Type} {row after : conn.Conn B E} {cap options : Nat}
    (write : SegmentLimitWrite row after cap options)
    (smssLe : row.congestion.mss.val ≤ row.agreed.send_mss.val)
    (kept : after.agreed.send_mss = row.agreed.send_mss) :
    after = { row with
      owes := after.owes,
      incarnation.send_cold := { row.send_cold with path_mss := after.send_cold.path_mss } } := by
  obtain ⟨pmss, smss, cmss, owes, _, sendRead, mssRead, _, _, _, _, _, window, shape⟩ := write
  have sendEq : smss = row.agreed.send_mss := by
    have h := congrArg (fun c : conn.Conn B E => c.agreed.send_mss) shape
    simp only at h
    exact h.symm.trans kept
  have fits : row.agreed.send_mss.val ≤ cap - 20 - options := by
    have h := sendRead
    rw [sendEq] at h
    omega
  have cmssEq : cmss = row.congestion.mss := by
    apply UScalar.eq_of_val_eq
    rw [mssRead]
    exact Nat.min_eq_left (by omega)
  have cwndEq : after.congestion.cwnd = row.congestion.cwnd :=
    window.kept (fun h => by rw [cmssEq] at h; exact lt_irrefl _ h.1)
  rw [shape]
  rw [shape] at cwndEq
  simp only at cwndEq
  subst sendEq
  subst cmssEq
  rw [cwndEq]
  rfl

end TcpLayerSizeRefusal
