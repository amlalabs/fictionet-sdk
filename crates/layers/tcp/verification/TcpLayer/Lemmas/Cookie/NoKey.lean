import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.StepClock

/-! # The cookie hooks of a host without a cookie key

`Tcp::take_general` calls `cookie_overflow` at both "no row" exits and
`open_cookie_listener` before a row takes a segment. On a host with no cookie
key (`cookies = none`) both leave the host as it is (RFC 4987 3.6 is not in
use): `cookie_overflow_no_key`, `open_cookie_listener_no_key`. A cookie answer
of `none` leaves the host whatever the key (`cookie_overflow_none`), and
`tick_row_for_take` keeps the key (`tick_row_for_take_cookies`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookie

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Without a key, `cookie_overflow` answers nothing and keeps the host. -/
theorem cookie_overflow_no_key {s : Tcp M Bf Rn Rw Ow}
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (now : U64) (mtu : U32) (key : s.cookies = none) :
    cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (none, s) :=
  (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu _).mpr (.noKey key)

/-- A `cookie_overflow` that answers nothing keeps the host. -/
theorem cookie_overflow_none {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {now : U64} {mtu : U32}
    (run : cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (none, s')) : s' = s := by
  generalize answer : (none, s') = r at run
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu r).mp run <;>
    first
    | (cases answer; rfl)
    | (cases answer)

/-- `tick_row_for_take` keeps the cookie key. -/
theorem tick_row_for_take_cookies {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (b, s')) : s'.cookies = s.cookies := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now _ _).mp tick <;> rfl

theorem tick_row_for_take_cookie_ack_mtu {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (b, s')) : s'.cookie_ack_mtu = s.cookie_ack_mtu := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now _ _).mp tick <;> rfl

theorem tick_row_for_take_device_mtu {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (b, s')) : s'.device_mtu = s.device_mtu := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now _ _).mp tick <;> rfl

/-- `step_clock` keeps the cookie key. -/
theorem step_clock_cookies {s s' : Tcp M Bf Rn Rw Ow} {now e : U64}
    (h : Tcp.step_clock mem s now = ok (e, s')) : s'.cookies = s.cookies := by
  obtain ⟨-, rfl⟩ := TcpLayerStepClock.step_clock_ok mem h
  rfl

theorem step_clock_cookie_ack_mtu {s s' : Tcp M Bf Rn Rw Ow} {now e : U64}
    (h : Tcp.step_clock mem s now = ok (e, s')) : s'.cookie_ack_mtu = s.cookie_ack_mtu := by
  obtain ⟨-, rfl⟩ := TcpLayerStepClock.step_clock_ok mem h
  rfl

theorem step_clock_device_mtu {s s' : Tcp M Bf Rn Rw Ow} {now e : U64}
    (h : Tcp.step_clock mem s now = ok (e, s')) : s'.device_mtu = s.device_mtu := by
  obtain ⟨-, rfl⟩ := TcpLayerStepClock.step_clock_ok mem h
  rfl

/-- A host with no key has none after `step_clock`. -/
theorem key_after_clock {s s' : Tcp M Bf Rn Rw Ow} {now e : U64} (noKey : s.cookies = none)
    (h : Tcp.step_clock mem s now = ok (e, s')) : s'.cookies = none := by
  rw [step_clock_cookies mem h]; exact noKey

/-- A host with no key has none after `tick_row_for_take`. -/
theorem key_after_tick {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    (noKey : s.cookies = none) (h : Tcp.tick_row_for_take mem s at_ now = ok (b, s')) :
    s'.cookies = none := by
  rw [tick_row_for_take_cookies mem h]; exact noKey

end TcpLayerCookie
