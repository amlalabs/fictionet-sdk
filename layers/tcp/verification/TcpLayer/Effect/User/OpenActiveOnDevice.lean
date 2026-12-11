import FictionetLayerTcp.Groups.user_invalid_remote

/-! # `Conn::open_active_on_device`, the one place proofs read it

`open_active_on_device` opens the row actively: with no device MTU
(`mtu = 0`) through `open_active`, else through `open_active_with_mtu`.

`open_active_on_device_effect` states a run as `OpenActiveOnDeviceRun`. It is
the only proof that unfolds `user.Conn.open_active_on_device`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `user.Conn.open_active_on_device` answers. -/
inductive OpenActiveOnDeviceRun (self : conn.Conn B E) (ends : conn.Ends) (now generation : U64)
    (mtu : U32) : core.result.Result Unit user.CallError × conn.Conn B E → Prop
  /-- No device MTU: `open_active`. -/
  | plain {out : core.result.Result Unit user.CallError × conn.Conn B E}
      (zero : mtu = 0#u32)
      (opened : user.Conn.open_active iR iM eR eM self ends now generation = ok out) :
      OpenActiveOnDeviceRun self ends now generation mtu out
  /-- A device MTU: `open_active_with_mtu`. -/
  | withMtu {out : core.result.Result Unit user.CallError × conn.Conn B E}
      (nonzero : mtu ≠ 0#u32)
      (opened : user.Conn.open_active_with_mtu iR iM eR eM self ends now generation mtu = ok out) :
      OpenActiveOnDeviceRun self ends now generation mtu out

theorem open_active_on_device_effect (self : conn.Conn B E) (ends : conn.Ends)
    (now generation : U64) (mtu : U32)
    (out : core.result.Result Unit user.CallError × conn.Conn B E) :
    user.Conn.open_active_on_device iR iM eR eM self ends now generation mtu = ok out ↔
      OpenActiveOnDeviceRun iR iM eR eM self ends now generation mtu out := by
  unfold user.Conn.open_active_on_device
  constructor
  · intro h
    by_cases zero : mtu = 0#u32
    · rw [ite_eq_left zero] at h
      exact .plain zero h
    · rw [ite_eq_right zero] at h
      exact .withMtu zero h
  · intro run
    cases run with
    | plain zero opened => rw [ite_eq_left zero]; exact opened
    | withMtu nonzero opened => rw [ite_eq_right nonzero]; exact opened

end TcpEffect
