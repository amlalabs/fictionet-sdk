import FictionetLayerTcp.Groups.alive_Conn_set_keep_alive_intvl
import TcpLayer.Effect.Alive.Constants
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Alive.ArmIdle

/-! # `Conn::set_keep_alive_intvl`, the one place proofs read it

`set_keep_alive_intvl` clamps `interval_ms` strictly into `[1, MAX_IDLE_MS]`,
stores it in `settings.keep_alive_intvl_ms`, and rearms idle deadlines when
idle tracking is on. `set_keep_alive_intvl_eq` is the only proof that unfolds
`alive.Conn.set_keep_alive_intvl`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerIdleOn (idleOn idle_on_eq)

set_option autoImplicit false

namespace TcpEffect

/-- Clamp `ms` strictly into `[1, maxIdleMs]` so repeat probes never stall at `FAR`. -/
def clampedKeepAliveIntvlMs (ms : U64) : U64 :=
  if ms = 0#u64 then 1#u64
  else if ms > maxIdleMs then maxIdleMs
  else ms

/-- Effect lemma for `Conn::set_keep_alive_intvl`. -/
theorem set_keep_alive_intvl_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (ms : U64) :
    alive.Conn.set_keep_alive_intvl iR iM eR eM row ms =
      let next := { row with settings := { row.settings with keep_alive_intvl_ms := clampedKeepAliveIntvlMs ms } }
      ok (if idleOn next then armed next else next) := by
  unfold alive.Conn.set_keep_alive_intvl clampedKeepAliveIntvlMs
  by_cases hzero : ms = 0#u64
  · simp only [hzero, ↓reduceIte, bind_ok, idle_on_eq]
    by_cases hi : idleOn { row with settings := { row.settings with keep_alive_intvl_ms := 1#u64 } } = true
    · simp only [hi, ↓reduceIte, arm_idle_eq]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
  · simp only [hzero, ↓reduceIte, max_idle_ms_eq, bind_ok]
    by_cases hgt : ms > maxIdleMs
    · simp only [hgt, ↓reduceIte, bind_ok, idle_on_eq]
      by_cases hi : idleOn { row with settings := { row.settings with keep_alive_intvl_ms := maxIdleMs } } = true
      · simp only [hi, ↓reduceIte, arm_idle_eq]
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]
    · simp only [hgt, ↓reduceIte, bind_ok, idle_on_eq]
      by_cases hi : idleOn { row with settings := { row.settings with keep_alive_intvl_ms := ms } } = true
      · simp only [hi, ↓reduceIte, arm_idle_eq]
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]

end TcpEffect
