import FictionetLayerTcp
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Alive.ForgetKeepAlive

/-! # `Conn::heard`, the one place proofs read it

A segment arrived for the row at `now`. With keep-alives and the user timeout
off, the segment answers any keep-alive still outstanding: `last_keep_alive`
goes to `FAR` and nothing else changes. With either on, the row is heard now
(no keep-alive owed or unanswered, the next one waits from `now`) and its idle
timer is armed again (`arm_idle`).

`heard_effect` states a run as `Run`, one constructor per outcome; it is the
only proof that unfolds `alive.Conn.heard`. A proof builds a run with
`(heard_effect …).mpr (.on idleOn arm)` or `.off idleOn`, and reads one with
`cases (heard_effect …).mp h with | on idleOn arm => … | off idleOn => …`.
`heard_on_eq` (an equation over the whole result, failures included),
`heard_off_eq` and `heard_off_far` are the two outcomes as equations.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerHeard

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `heard` on `row` at `now` answered. -/
inductive Run (row : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  /-- Keep-alives or the user timeout on: the row heard at `now`, its idle timer armed. -/
  | on {row' : conn.Conn B E}
      (idleOn : alive.Conn.idle_on iR iM eR eM row = ok true)
      (arm : alive.Conn.arm_idle iR iM eR eM
        { row with
          incarnation :=
            { row.incarnation with
              keep_alive_owed := conn.KeepAlive.No,
              probes_unanswered := 0#u8,
              last_heard := now,
              idle_timeout_from := now,
              keep_alive_from := now,
              last_keep_alive := seq.FAR } } = ok row') :
      Run row now row'
  /-- Both off: only the outstanding keep-alive is answered. -/
  | off (idleOn : alive.Conn.idle_on iR iM eR eM row = ok false) :
      Run row now { row with incarnation := { row.incarnation with last_keep_alive := seq.FAR } }

/-- The off branch of the translation: the keep-alive forgotten whether or not one was sent. -/
private theorem off_branch (row : conn.Conn B E) :
    (if (row.incarnation.last_keep_alive != seq.FAR) = true
      then alive.Conn.forget_keep_alive iR iM eR eM row else ok row) =
      ok { row with incarnation := { row.incarnation with last_keep_alive := seq.FAR } } := by
  by_cases sent : row.incarnation.last_keep_alive = seq.FAR
  · have unsent : (row.incarnation.last_keep_alive != seq.FAR) = false := by simp [sent]
    simp only [unsent, Bool.false_eq_true, ↓reduceIte]
    rw [← sent]
  · have hb : (row.incarnation.last_keep_alive != seq.FAR) = true := by simp [sent]
    simp only [hb, ↓reduceIte]
    exact TcpLayerForgetKeepAlive.forget_keep_alive_eq iR iM eR eM row

theorem of_run {row row' : conn.Conn B E} {now : U64} (run : Run iR iM eR eM row now row') :
    alive.Conn.heard iR iM eR eM row now = ok row' := by
  unfold alive.Conn.heard
  cases run with
  | on idleOn arm =>
    rw [idleOn, bind_ok]
    simp only [↓reduceIte]
    exact arm
  | off idleOn =>
    rw [idleOn, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact off_branch iR iM eR eM row

theorem to_run {row row' : conn.Conn B E} {now : U64}
    (h : alive.Conn.heard iR iM eR eM row now = ok row') : Run iR iM eR eM row now row' := by
  unfold alive.Conn.heard at h
  cases hi : row.incarnation.idle with
  | On =>
    have idleOn := TcpLayerIdleOn.idle_on_of_on iR iM eR eM hi
    rw [idleOn, bind_ok] at h
    simp only [↓reduceIte] at h
    exact .on idleOn h
  | Off =>
    have idleOn := TcpLayerIdleOn.idle_on_of_off iR iM eR eM hi
    rw [idleOn, bind_ok] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [off_branch] at h
    have answered := (by simpa using h :
      { row with incarnation := { row.incarnation with last_keep_alive := seq.FAR } } = row')
    subst answered
    exact .off idleOn

/-- The effect lemma of `Conn::heard`. -/
theorem heard_effect (row : conn.Conn B E) (now : U64) (row' : conn.Conn B E) :
    alive.Conn.heard iR iM eR eM row now = ok row' ↔ Run iR iM eR eM row now row' :=
  ⟨to_run iR iM eR eM, of_run iR iM eR eM⟩

/-- `heard` with keep-alives or the user timeout on is `arm_idle` of the row heard at
`now`, failures included. -/
theorem heard_on_eq (row : conn.Conn B E) (now : U64) (h : row.incarnation.idle = conn.Idle.On) :
    alive.Conn.heard iR iM eR eM row now =
      alive.Conn.arm_idle iR iM eR eM
        { row with
          incarnation :=
            { row.incarnation with
              keep_alive_owed := conn.KeepAlive.No,
              probes_unanswered := 0#u8,
              last_heard := now,
              idle_timeout_from := now,
              keep_alive_from := now,
              last_keep_alive := seq.FAR } } := by
  unfold alive.Conn.heard
  rw [TcpLayerIdleOn.idle_on_of_on iR iM eR eM h, bind_ok]
  simp only [↓reduceIte]

/-- `heard` with keep-alives and the user timeout off: only `last_keep_alive` changes, to `FAR`. -/
theorem heard_off_eq (row : conn.Conn B E) (now : U64) (h : row.incarnation.idle = conn.Idle.Off) :
    alive.Conn.heard iR iM eR eM row now =
      ok { row with incarnation := { row.incarnation with last_keep_alive := seq.FAR } } :=
  of_run iR iM eR eM (.off (TcpLayerIdleOn.idle_on_of_off iR iM eR eM h))

/-- `heard` with both off and no keep-alive outstanding leaves the row as it was. -/
theorem heard_off_far (row : conn.Conn B E) (now : U64) (h : row.incarnation.idle = conn.Idle.Off)
    (hk : row.incarnation.last_keep_alive = seq.FAR) :
    alive.Conn.heard iR iM eR eM row now = ok row := by
  rw [heard_off_eq iR iM eR eM row now h, ← hk]

end TcpLayerHeard
