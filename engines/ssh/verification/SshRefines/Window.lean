import SshRefines.Ring
import SshEngineSpec
import CreditProofs

/-! # Growing a channel window (RFC 4254 section 5.2)

`grant_window_spec`: `connection::grant_window`, which both window grants
use (the peer's WINDOW_ADJUST and the application's grant), returns the
grown window exactly when it stays within 2^32 - 1, and nothing otherwise.
It is core's `Credit::grant` on an account with nothing counted, so the
proof goes through `CreditProofs.grant_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

/-- RFC 4254 section 5.2: the window grown by `b`, or `none` past
`SshSpec.windowLimit`. -/
theorem grant_window_spec (w b : Std.U32) :
    ∃ r, connection.grant_window w b = ok r ∧
      match r with
      | none => SshSpec.windowLimit < w.val + b.val
      | some n => n.val = w.val + b.val ∧ w.val + b.val ≤ SshSpec.windowLimit := by
  have hw : (UScalar.hcast .I64 w).val = (w.val : Int) := by
    have h := UScalar.hcast_inBounds_spec .I64 w (by scalar_tac)
    simpa [lift] using h
  have bv : (UScalar.cast .U64 b).val = b.val := by simp
  have lim : connection.WINDOW_LIMIT.val = SshSpec.windowLimit := by
    simp [connection.WINDOW_LIMIT, SshSpec.windowLimit]
  have hw32 : w.val < 2 ^ 32 := by scalar_tac
  have hb32 : b.val < 2 ^ 32 := by scalar_tac
  have hv : CreditProofs.view ⟨UScalar.hcast .I64 w, 0#u64⟩ = ByteStream.Credit.ofWindow w.val := by
    simp [CreditProofs.view, ByteStream.Credit.ofWindow, hw]
  obtain ⟨g, hg, hgv⟩ := CreditProofs.grant_spec ⟨UScalar.hcast .I64 w, 0#u64⟩
    (UScalar.cast .U64 b) connection.WINDOW_LIMIT
  rw [hv, bv, lim] at hgv
  unfold connection.grant_window
  simp only [lift, bind_ok, CreditProofs.new_spec, hg]
  unfold SshSpec.windowLimit at hgv ⊢
  by_cases over : 2 ^ 32 - 1 < w.val + b.val
  · have spec : (ByteStream.Credit.ofWindow w.val).grant b.val (2 ^ 32 - 1) = none := by
      unfold ByteStream.Credit.grant ByteStream.Credit.available ByteStream.Credit.ofWindow
      simp only [ite_eq_left_iff]
      omega
    rw [spec] at hgv
    have : g = none := by cases g <;> simp_all
    subst this
    exact ⟨none, rfl, over⟩
  · have spec : (ByteStream.Credit.ofWindow w.val).grant b.val (2 ^ 32 - 1) =
        some ⟨(w.val : Int) + b.val, 0⟩ := by
      unfold ByteStream.Credit.grant ByteStream.Credit.available ByteStream.Credit.ofWindow
      simp only [ite_eq_right_iff]
      intro h
      omega
    have inRange : CreditProofs.limitInRange ⟨(w.val : Int) + b.val, 0⟩ = true := by
      unfold CreditProofs.limitInRange
      simp only [decide_eq_true_eq]
      omega
    rw [spec, Option.filter_some, inRange] at hgv
    obtain ⟨n, rfl⟩ : ∃ n, g = some n := by cases g <;> simp_all
    have nl : n.limit.val = (w.val : Int) + b.val := by
      simp only [Option.map_some, ite_true, Option.some.injEq] at hgv
      have := congrArg ByteStream.Credit.limit hgv
      simpa [CreditProofs.view] using this
    have hn : ((IScalar.hcast .U32 n.limit).val : Int) = w.val + b.val := by
      have h := IScalar.hcast_inBounds_spec .U32 n.limit (by rw [nl]; constructor <;> scalar_tac)
      simp only [lift, WP.spec_ok] at h
      rw [h, nl]
    refine ⟨some (IScalar.hcast .U32 n.limit), ?_, by omega, by omega⟩
    simp [CreditProofs.limit_spec]

end SshRefines

#print axioms SshRefines.grant_window_spec
