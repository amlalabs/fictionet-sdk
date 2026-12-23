import FictionetLayerUdp.Groups.memory_Config
import UdpLayer.Record.Build.BootstrapMode

/-! # The builder of `fictionet_layer_udp.Udp`

The one place proofs and checks build a `Udp` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- A UDP layer on `rows` and `addresses` with the largest datagram sizes given: by default no source address, no chosen row, no send error, no deferred wake and no bootstrap mode, as `Udp::new` leaves it, and a configuration of zeros. -/
@[simp] abbrev udp
    {X M P R AD : Type}
    (rows : R)
    (addresses : AD)
    (size4_max : Usize)
    (size6_max : Usize)
    (turn : Usize := 0#usize)
    (chosen : Usize := core.num.Usize.MAX)
    (source4 : U32 := 0#u32)
    (source6 : U128 := 0#u128)
    (send_error : Option fictionet_interface_datagrams.SendRefusal := none)
    (send_error_at : Usize := 0#usize)
    (ephemeral_key : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8)
    (ephemeral_binds : U64 := 0#u64)
    (deferred_at : U64 := core.num.U64.MAX)
    (bootstrap : BootstrapMode X := bootstrapMode Bootstrap.Off)
    (config : memory.Config := { sockets := 0#usize, entries := 0#usize, payload_bytes := 0#usize }) :
    Udp X M P R AD :=
  { rows := rows,
    turn := turn,
    chosen := chosen,
    source4 := source4,
    source6 := source6,
    addresses := addresses,
    size4_max := size4_max,
    size6_max := size6_max,
    send_error := send_error,
    send_error_at := send_error_at,
    too_big := none,
    ephemeral_key := ephemeral_key,
    ephemeral_binds := ephemeral_binds,
    deferred_at := deferred_at,
    bootstrap := bootstrap,
    config := config }

end UdpBuild
