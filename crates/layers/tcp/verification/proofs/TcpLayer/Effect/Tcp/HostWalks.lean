import FictionetLayerTcp

/-! # The host's row walks, named once

`Tcp::earliest` and `Tcp::earliest_deferred` take every field of the host
`Tcp` as a separate argument in the translation. Proofs name the walk on a
host `s` through `walk` and `dwalk`, so a change to the host's fields
changes these two definitions and nothing else.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerHostWalks

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The row walk of `Tcp::earliest` over the host `s`'s rows. -/
abbrev walk (s : Tcp M Bf Rn Rw Ow) (count : Usize) (wake : U64) (at_ : Usize) : Result U64 :=
  Tcp.earliest_loop mem s.rows s.owed s.owed_start s.owed_len s.owed_behind s.key s.cookies
    s.cookie_sent_at s.cookie_ack_mtu
    s.generation s.turn s.prepared s.built s.reports_owed s.advice_owed s.too_big s.device_mtu s.micros s.deferred_mask
    s.deferred_at s.text_untimed s.clock s.flows s.sizes count wake at_

/-- The row walk of `Tcp::earliest_deferred` over the host `s`'s rows. -/
abbrev dwalk (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool)
    (floor : U64) (ringFree : Bool) (count : Usize) (wake : U64) (at_ : Usize) : Result U64 :=
  Tcp.earliest_deferred_loop1 mem far1 s.rows s.owed s.owed_start s.owed_len s.owed_behind s.key
    s.cookies s.cookie_sent_at s.cookie_ack_mtu s.generation s.turn s.prepared s.built s.reports_owed s.advice_owed
    s.too_big s.device_mtu s.micros s.deferred_mask s.deferred_at s.text_untimed s.clock s.flows s.sizes false hasDef floor ringFree count wake at_

/-- The row walk of `Tcp::earliest_deferred` when the clock has moved. -/
abbrev dwalkAdvanced (s : Tcp M Bf Rn Rw Ow) (far1 : U64) (hasDef : Bool)
    (floor : U64) (ringFree : Bool) (count : Usize) (wake : U64) (at_ : Usize) : Result U64 :=
  Tcp.earliest_deferred_loop0 mem far1 s.rows s.owed s.owed_start s.owed_len s.owed_behind s.key
    s.cookies s.cookie_sent_at s.cookie_ack_mtu s.generation s.turn s.prepared s.built s.reports_owed s.advice_owed
    s.too_big s.device_mtu s.micros s.deferred_mask s.deferred_at s.text_untimed s.clock s.flows s.sizes true hasDef floor ringFree count wake at_

end TcpLayerHostWalks
