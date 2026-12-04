import FictionetLayerTcp

/-! # A segment heard with keep-alives off (`Conn::heard`, the off branch)

With keep-alives off, `heard` touches nothing but the last keep-alive sent:
the segment answers it, so none is outstanding (`last_keep_alive := FAR`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerAliveHeardOff

/-- The off branch of `heard`: only `last_keep_alive` changes, to `FAR`. -/
theorem off_branch {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    (if (c.incarnation.last_keep_alive != seq.FAR) = true
      then alive.Conn.forget_keep_alive iR iM eR eM c else ok c) =
      ok { c with incarnation := { c.incarnation with last_keep_alive := seq.FAR } } := by
  by_cases h : c.incarnation.last_keep_alive = seq.FAR
  · have hb : (c.incarnation.last_keep_alive != seq.FAR) = false := by simp [h]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [← h]
  · have hb : (c.incarnation.last_keep_alive != seq.FAR) = true := by simp [h]
    simp only [hb, ↓reduceIte, alive.Conn.forget_keep_alive]

/-- `heard` with keep-alives off: only `last_keep_alive` changes, to `FAR`. -/
theorem heard_off_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) (h : c.incarnation.idle = conn.Idle.Off) :
    alive.Conn.heard iR iM eR eM c now =
      ok { c with incarnation := { c.incarnation with last_keep_alive := seq.FAR } } := by
  have hoff : alive.Conn.idle_on iR iM eR eM c = ok false := by
    unfold alive.Conn.idle_on; rw [h]
  unfold alive.Conn.heard
  rw [hoff]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  exact off_branch iR iM eR eM c

/-- `heard` with keep-alives off and no keep-alive outstanding leaves the row as it was. -/
theorem heard_off_far {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) (h : c.incarnation.idle = conn.Idle.Off)
    (hk : c.incarnation.last_keep_alive = seq.FAR) :
    alive.Conn.heard iR iM eR eM c now = ok c := by
  rw [heard_off_eq iR iM eR eM c now h, ← hk]

#print axioms off_branch
#print axioms heard_off_eq
#print axioms heard_off_far

end TcpLayerAliveHeardOff
