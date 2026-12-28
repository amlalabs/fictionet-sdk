import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil

/-! # The user timeout's deadline and the choice of the ISS

A SYN that has not left has SND.UNA, SND.NXT and SND.MAX at the ISS. Its ISS is chosen again when it goes, and the
three move with it. The user timeout reads them against each other only, so its deadline stays.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {B E : Type} {row : conn.Conn B E}

/-- The row with its unsent SYN at `start`. -/
abbrev seatedAt (row : conn.Conn B E) (start : U64) : conn.Conn B E :=
  { row with incarnation.send := { row.incarnation.send with
      iss := start, una := start, next := start, max := start, wl2 := start } }

theorem undelivered_seatedAt (una : row.send.una = row.send.iss) (max : row.send.max = row.send.iss) (start : U64) :
    TcpEffect.undelivered (seatedAt row start) = TcpEffect.undelivered row := by
  have none_ : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val :=
    Nat.not_lt_of_le (Nat.le_of_eq (congrArg UScalar.val (max.trans una.symm)))
  rw [Bool.eq_iff_iff, TcpEffect.undelivered_iff, TcpEffect.undelivered_iff]
  simp only [lt_self_iff_false, none_]

theorem userTimeoutDeadline_seatedAt (una : row.send.una = row.send.iss) (next : row.send.next = row.send.iss)
    (max : row.send.max = row.send.iss) (start : U64) :
    userTimeoutDeadline (seatedAt row start) = userTimeoutDeadline row := by
  have left_ : TcpEffect.resendLeft (seatedAt row start) = TcpEffect.resendLeft row := by
    have same : row.incarnation.send.next = row.incarnation.send.una := next.trans una.symm
    simp [TcpEffect.resendLeft, same]
  have since : TcpEffect.undeliveredSince (seatedAt row start) = TcpEffect.undeliveredSince row :=
    (TcpEffect.undeliveredSince_of_syn rfl).trans (TcpEffect.undeliveredSince_of_syn una).symm
  unfold userTimeoutDeadline
  rw [undelivered_seatedAt una max, since, left_, una,
    TcpEffect.probing_of_una_le_iss (row := seatedAt row start) le_rfl,
    TcpEffect.probing_of_una_le_iss (row := row) (congrArg UScalar.val una).le]
  simp only [beq_self_eq_true, Bool.true_eq_false, and_false, ↓reduceIte]
  rfl

end TcpLayerTopInv
