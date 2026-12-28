import FictionetLayerTcp.Groups.output_SWS_OVERRIDE_MS
import TcpLayer.Effect.Conn.RtoMs

/-! # `Conn::persist_ms`, the one place proofs read it

`persist_ms` returns the persist interval: `SWS_OVERRIDE_MS` when the send
window is nonzero and `rto_ms` exceeds `SWS_OVERRIDE_MS`, and `rto_ms`
otherwise.

`persist_ms_effect` states a run as `PersistMsRun`. This is the only file that
unfolds `output.Conn.persist_ms`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The persist interval selected from `self` and its `rto`. -/
def persistMsOf (self : conn.Conn B E) (rto : U64) : U64 :=
  if (self.incarnation.send.window != 0#u64) && decide (rto > output.SWS_OVERRIDE_MS) then
    output.SWS_OVERRIDE_MS
  else rto

/-- With the window open that is the override timeout at the latest. -/
theorem persistMsOf_open {self : conn.Conn B E} (window : self.incarnation.send.window ≠ 0#u64) (rto : U64) :
    (persistMsOf self rto).val ≤ output.SWS_OVERRIDE_MS.val := by
  unfold persistMsOf
  split
  · exact le_rfl
  · rename_i short
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at short
    exact Nat.le_of_not_lt (short window)

/-- What a run of `persist_ms` answers. -/
inductive PersistMsRun (self : conn.Conn B E) : U64 → Prop
  | mk {rto : U64}
      (rto_ok : conn.Conn.rto_ms iR iM eR eM self = ok rto) :
      PersistMsRun self (persistMsOf self rto)

/-- `PersistMsRun` is deterministic. -/
theorem PersistMsRun.det {self : conn.Conn B E} {r1 r2 : U64}
    (h1 : PersistMsRun iR iM eR eM self r1)
    (h2 : PersistMsRun iR iM eR eM self r2) : r1 = r2 := by
  match h1, h2 with
  | .mk (rto_ok := hr1), .mk (rto_ok := hr2) =>
    rw [hr1, Result.ok.injEq] at hr2
    subst hr2
    rfl

theorem persist_ms_to_run {self : conn.Conn B E} {out : U64}
    (h : output.Conn.persist_ms iR iM eR eM self = ok out) :
    PersistMsRun iR iM eR eM self out := by
  unfold output.Conn.persist_ms at h
  obtain ⟨rto, hrto, h1⟩ := Library.bind_ok_inv h
  have hcond : (if (self.incarnation.send.window != 0#u64) &&
      decide (rto > output.SWS_OVERRIDE_MS) then ok output.SWS_OVERRIDE_MS else ok rto) =
      ok (persistMsOf self rto) := by
    unfold persistMsOf
    split <;> rfl
  rw [hcond, Result.ok.injEq] at h1
  subst h1
  exact .mk hrto

theorem persist_ms_of_run {self : conn.Conn B E} {out : U64}
    (run : PersistMsRun iR iM eR eM self out) :
    output.Conn.persist_ms iR iM eR eM self = ok out := by
  unfold output.Conn.persist_ms
  match run with
  | .mk (rto_ok := hrto) =>
    rw [hrto, bind_ok]
    unfold persistMsOf
    split <;> rfl

/-- The effect lemma of `persist_ms`, the only proof that unfolds it. -/
theorem persist_ms_effect (self : conn.Conn B E) (out : U64) :
    output.Conn.persist_ms iR iM eR eM self = ok out ↔
      PersistMsRun iR iM eR eM self out :=
  ⟨persist_ms_to_run iR iM eR eM, persist_ms_of_run iR iM eR eM⟩

/-- `persist_ms` always answers. -/
theorem persist_ms_eq (self : conn.Conn B E) :
    output.Conn.persist_ms iR iM eR eM self = ok (persistMsOf self (rtoMs self)) :=
  persist_ms_of_run iR iM eR eM (.mk (rto_ms_eq iR iM eR eM self))

end TcpEffect
