import TcpEngineSpec.CoreRoom

/-!
# The core with the quiet-time guard

RFC 9293 section 3.4.3: after a restart with no saved sequence knowledge a
TCP waits one MSL before it emits segments (`quietUntil`). `step` applies
that guard between `advance` and `finalize`: a blocked event leaves the TCB
as it was, emits nothing and asks for no refresh, and otherwise it is
`stepCore`. The engine's core functions decide the guard themselves
(`active_open`, `accept`, `request` and the arrival path test the quiet
deadline; the settle tests it before `dispatch`), so the event core a
refinement proves is this guarded core, not bare `stepCore`.

This file names what `step` already says and changes no definition:
`guardedCore` and `guardedRelease`, `step_guarded` (by `rfl`),
`guarded_room` (the `core_room` split for the guarded core), and the
rewrites for the 28 events quiet time never blocks (`blockable`), so a core
stated against `stepCore` for one of them is a core of the guarded step
as it is.
-/

namespace TcpSpec

/-- The core of `step`: blocked by quiet time, the TCB as it was, no
effects and no refresh; otherwise `stepCore`. -/
def guardedCore (t : Tcb) (c : Choice) (e : Event) : Tcb × List Effect × Bool :=
  if quietBlocked t e then (t, [], false) else stepCore t c e

/-- The deferred segments the guarded core releases: none when blocked. -/
def guardedRelease (t : Tcb) (c : Choice) (e : Event) : List Effect :=
  if quietBlocked t e then [] else releasedBy t c e

/-- `step` is `advance`, the guarded core, then `finalize`. -/
theorem step_guarded (t : Tcb) (c : Choice) (now : Tick) (e : Event) :
    step t c now e =
      let u := advance t now
      let r := guardedCore u c e
      finalize u c r.2.2 r.1 r.2.1 := rfl

/-- `core_room` for the guarded core: the released segments, then at most
14 effects of the event's own. -/
theorem guarded_room (t : Tcb) (c : Choice) (e : Event) :
    ∃ fx, fx.length ≤ 14 ∧ (guardedCore t c e).2.1 = guardedRelease t c e ++ fx := by
  by_cases h : quietBlocked t e = true
  · exact ⟨[], by simp, by simp [guardedCore, guardedRelease, h]⟩
  · simp only [guardedCore, guardedRelease, h, Bool.false_eq_true, ↓reduceIte]
    exact core_room t c e

/-- `core_room_of` for the guarded core: two more effects fit the 24
places. -/
theorem guarded_room_of {t : Tcb} {c : Choice} {e : Event} {fx : List Effect}
    (h : (guardedCore t c e).2.1 = guardedRelease t c e ++ fx) : fx.length + 2 ≤ 24 := by
  obtain ⟨fx', le, h'⟩ := guarded_room t c e
  rw [h', List.append_cancel_left_eq] at h
  subst h
  omega

/-- The five events quiet time can block (RFC 9293 section 3.4.3: those
that may emit a segment of a new or continuing connection). -/
def blockable : Event → Bool
  | .activeOpen _ _ | .accept _ | .request _ _ | .segment _ _ | .dispatch _ => true
  | _ => false

/-- Quiet time never blocks the other 28 events. -/
theorem quietBlocked_of_unblockable (t : Tcb) {e : Event} (h : blockable e = false) :
    quietBlocked t e = false := by
  cases e <;> simp_all [quietBlocked, blockable]

/-- For the 28 events the guarded core is `stepCore`. -/
theorem guardedCore_of_unblockable (t : Tcb) (c : Choice) {e : Event} (h : blockable e = false) :
    guardedCore t c e = stepCore t c e := by
  simp [guardedCore, quietBlocked_of_unblockable t h]

/-- For the 28 events the guarded release is `releasedBy`. -/
theorem guardedRelease_of_unblockable (t : Tcb) (c : Choice) {e : Event}
    (h : blockable e = false) : guardedRelease t c e = releasedBy t c e := by
  simp [guardedRelease, quietBlocked_of_unblockable t h]

/-- An event quiet time blocks: nothing changes, nothing is released. -/
theorem guarded_blocked (t : Tcb) (c : Choice) {e : Event} (h : quietBlocked t e = true) :
    guardedCore t c e = (t, [], false) ∧ guardedRelease t c e = [] := by
  simp [guardedCore, guardedRelease, h]

/-- An event quiet time lets through: the guarded core is `stepCore`. -/
theorem guarded_open (t : Tcb) (c : Choice) {e : Event} (h : quietBlocked t e = false) :
    guardedCore t c e = stepCore t c e ∧ guardedRelease t c e = releasedBy t c e := by
  simp [guardedCore, guardedRelease, h]

end TcpSpec
